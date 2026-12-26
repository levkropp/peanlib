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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
* 10 0
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 3 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
v n3
s 27
+ 28 1
v n4
s 30
* 31 0
s 32
= 29 33
imp 34 5
all 35
imp 36 5
* 1 33
+ 38 27
= 3 39
imp 40 5
all 41
imp 42 5
imp 43 5
imp 37 44
imp 45 5
s 0
+ 47 1
v n5
= 48 49
imp 50 5
all 51
imp 52 5
s 3
+ 54 1
* 28 30
s 56
= 55 57
imp 58 5
all 59
imp 60 5
* 1 57
+ 62 3
= 49 63
imp 64 5
all 65
imp 66 5
imp 67 5
imp 61 68
imp 69 5
v n7
+ 71 1
v n12
= 72 73
imp 74 5
all 75
imp 76 5
v n6
+ 78 27
v n11
= 79 80
imp 77 81
+ 73 1
= 83 71
imp 84 5
all 85
imp 86 5
= 27 9
imp 87 88
imp 89 5
imp 82 90
imp 91 5
s 71
v n13
* 93 94
s 95
= 29 96
imp 97 5
all 98
imp 99 5
v n14
* 1 96
+ 102 27
= 101 103
imp 104 5
all 105
imp 106 5
imp 107 5
imp 100 108
imp 109 5
s 73
+ 111 1
= 112 71
imp 113 5
all 114
imp 115 5
= 0 9
imp 116 117
v n10
+ 119 27
v n15
= 120 121
s 10
+ 123 1
= 124 13
imp 125 5
all 126
imp 127 5
+ 18 10
= 3 129
imp 130 5
all 131
imp 132 5
imp 133 5
imp 128 134
imp 135 5
v n20
= 55 137
imp 138 5
all 139
imp 140 5
* 54 27
s 142
= 48 143
imp 144 5
all 145
imp 146 5
* 1 143
+ 148 0
= 30 149
imp 150 5
all 151
imp 152 5
imp 153 5
imp 147 154
imp 155 5
* 54 0
s 157
+ 158 1
s 54
* 160 27
s 161
= 159 162
imp 163 5
all 164
imp 165 5
* 1 162
+ 167 157
= 30 168
imp 169 5
all 170
imp 171 5
imp 172 5
imp 166 173
imp 174 5
imp 156 175
imp 141 176
all 177
all 178
s 49
+ 180 1
v n18
s 182
* 183 0
s 184
= 181 185
imp 186 5
all 187
imp 188 5
* 1 185
+ 190 49
= 3 191
imp 192 5
all 193
imp 194 5
imp 195 5
imp 189 196
imp 197 5
imp 198 5
imp 179 199
imp 200 5
imp 201 5
imp 136 202
imp 203 5
imp 204 5
all 205
imp 206 5
imp 207 5
all 208
imp 209 5
= 55 121
imp 211 5
all 212
imp 213 5
imp 214 176
all 215
all 216
+ 31 1
s 94
* 219 0
s 220
= 218 221
imp 222 5
all 223
imp 224 5
* 1 221
+ 226 30
= 3 227
imp 228 5
all 229
imp 230 5
imp 231 5
imp 225 232
imp 233 5
imp 234 5
imp 217 235
imp 236 5
imp 237 5
imp 136 238
imp 239 5
imp 240 5
all 241
imp 242 5
imp 243 5
all 244
imp 245 5
v n8
= 55 247
imp 248 5
all 249
imp 250 5
imp 251 176
all 252
all 253
s 78
* 255 0
s 256
= 29 257
imp 258 5
all 259
imp 260 5
* 1 257
+ 262 27
= 3 263
imp 264 5
all 265
imp 266 5
imp 267 5
imp 261 268
imp 269 5
imp 270 5
imp 254 271
imp 272 5
imp 273 5
imp 136 274
imp 275 5
imp 276 5
all 277
imp 278 5
imp 279 5
all 280
imp 281 5
* 0 1
* 283 49
= 284 3
imp 285 5
imp 282 286
imp 287 5
imp 288 5
imp 246 289
imp 290 5
imp 291 5
imp 210 292
imp 293 5
imp 294 5
imp 122 295
imp 296 5
imp 297 5
all 298
imp 299 5
imp 300 5
all 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
imp 77 309
imp 310 5
imp 118 311
imp 312 5
* 0 9
s 314
+ 315 1
= 316 162
imp 317 5
all 318
imp 319 5
+ 167 314
= 30 321
imp 322 5
all 323
imp 324 5
imp 325 5
imp 320 326
imp 327 5
imp 156 328
imp 251 329
all 330
all 331
imp 332 271
imp 333 5
imp 334 5
imp 136 335
imp 336 5
imp 337 5
all 338
imp 339 5
imp 340 5
all 341
imp 342 5
* 3 0
* 344 1
= 30 345
imp 346 5
imp 343 347
imp 348 5
imp 349 5
imp 313 350
imp 351 5
imp 352 5
imp 110 353
imp 354 5
imp 355 5
imp 92 356
imp 357 5
imp 358 5
all 359
imp 360 5
imp 361 5
all 362
imp 363 5
imp 364 5
all 365
imp 366 5
imp 367 5
all 368
imp 369 5
+ 3 0
s 371
+ 372 1
s 28
* 374 30
s 375
= 373 376
imp 377 5
all 378
imp 379 5
* 1 376
+ 381 371
= 49 382
imp 383 5
all 384
imp 385 5
imp 386 5
imp 380 387
imp 388 5
imp 389 5
imp 370 390
imp 391 5
imp 392 5
imp 70 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 53 401
all 402
imp 403 5
imp 46 404
imp 405 5
imp 406 5
imp 26 407
imp 408 5
imp 409 5
all 410
imp 411 5
imp 412 5
all 413
imp 414 5
= 1 9
imp 415 416
all 417
imp 8 418
all 419
all 420
all 421
all 422
+ 93 1
s 119
s 425
* 426 0
s 427
= 424 428
imp 429 5
all 430
imp 431 5
* 1 428
+ 433 71
= 3 434
imp 435 5
all 436
imp 437 5
imp 438 5
imp 432 439
imp 440 5
s 80
= 48 442
imp 443 5
all 444
imp 445 5
v n17
s 447
= 72 448
imp 449 5
all 450
imp 451 5
v n16
s 453
= 79 454
imp 452 455
+ 448 1
= 457 71
imp 458 5
all 459
imp 460 5
imp 461 88
imp 462 5
imp 456 463
imp 464 5
* 93 137
s 466
= 29 467
imp 468 5
all 469
imp 470 5
v n21
* 1 467
+ 473 27
= 472 474
imp 475 5
all 476
imp 477 5
imp 478 5
imp 471 479
imp 480 5
s 448
+ 482 1
= 483 71
imp 484 5
all 485
imp 486 5
imp 487 117
s 137
= 120 489
v n25
s 491
= 55 492
imp 493 5
all 494
imp 495 5
imp 496 176
all 497
all 498
v n23
s 500
s 501
* 502 0
s 503
= 181 504
imp 505 5
all 506
imp 507 5
* 1 504
+ 509 49
= 3 510
imp 511 5
all 512
imp 513 5
imp 514 5
imp 508 515
imp 516 5
imp 517 5
imp 499 518
imp 519 5
imp 520 5
imp 136 521
imp 522 5
imp 523 5
all 524
imp 525 5
imp 526 5
all 527
imp 528 5
imp 529 292
imp 530 5
imp 531 5
imp 490 532
imp 533 5
imp 534 5
all 535
imp 536 5
imp 537 5
all 538
imp 539 5
imp 540 5
all 541
imp 542 5
imp 543 5
all 544
imp 545 5
imp 452 546
imp 547 5
imp 488 548
imp 549 5
v n19
* 0 551
s 552
+ 553 1
= 554 162
imp 555 5
all 556
imp 557 5
+ 167 552
= 30 559
imp 560 5
all 561
imp 562 5
imp 563 5
imp 558 564
imp 565 5
imp 156 566
imp 251 567
all 568
all 569
imp 570 271
imp 571 5
imp 572 5
imp 136 573
imp 574 5
imp 575 5
all 576
imp 577 5
imp 578 5
all 579
imp 580 5
imp 581 347
imp 582 5
imp 583 5
imp 550 584
imp 585 5
imp 586 5
imp 481 587
imp 588 5
imp 589 5
imp 465 590
imp 591 5
imp 592 5
all 593
imp 594 5
imp 595 5
all 596
imp 597 5
imp 598 5
all 599
imp 600 5
imp 601 5
all 602
imp 603 5
imp 604 390
imp 605 5
imp 606 5
imp 70 607
imp 608 5
imp 609 5
all 610
imp 611 5
imp 612 5
all 613
imp 614 5
imp 446 615
all 616
imp 617 5
imp 441 618
imp 619 5
imp 620 5
imp 26 621
imp 622 5
imp 623 5
all 624
imp 625 5
imp 626 5
all 627
imp 628 5
+ 255 1
= 630 428
imp 631 5
all 632
imp 633 5
+ 433 78
= 3 635
imp 636 5
all 637
imp 638 5
imp 639 5
imp 634 640
imp 641 5
* 93 182
s 643
= 29 644
imp 645 5
all 646
imp 647 5
* 1 644
+ 649 27
= 551 650
imp 651 5
all 652
imp 653 5
imp 654 5
imp 648 655
imp 656 5
imp 657 587
imp 658 5
imp 659 5
imp 465 660
imp 661 5
imp 662 5
all 663
imp 664 5
imp 665 5
all 666
imp 667 5
imp 668 5
all 669
imp 670 5
imp 671 5
all 672
imp 673 5
imp 674 390
imp 675 5
imp 676 5
imp 70 677
imp 678 5
imp 679 5
all 680
imp 681 5
imp 682 5
all 683
imp 684 5
imp 446 685
all 686
imp 687 5
imp 642 688
imp 689 5
imp 690 5
imp 26 691
imp 692 5
imp 693 5
all 694
imp 695 5
imp 696 5
all 697
imp 698 5
= 181 428
imp 700 5
all 701
imp 702 5
+ 433 49
= 3 704
imp 705 5
all 706
imp 707 5
imp 708 5
imp 703 709
imp 710 5
s 551
* 0 712
s 713
+ 714 1
= 715 162
imp 716 5
all 717
imp 718 5
+ 167 713
= 30 720
imp 721 5
all 722
imp 723 5
imp 724 5
imp 719 725
imp 726 5
imp 156 727
imp 251 728
all 729
all 730
imp 731 271
imp 732 5
imp 733 5
imp 136 734
imp 735 5
imp 736 5
all 737
imp 738 5
imp 739 5
all 740
imp 741 5
imp 742 347
imp 743 5
imp 744 5
imp 550 745
imp 746 5
imp 747 5
imp 481 748
imp 749 5
imp 750 5
imp 465 751
imp 752 5
imp 753 5
all 754
imp 755 5
imp 756 5
all 757
imp 758 5
imp 759 5
all 760
imp 761 5
imp 762 5
all 763
imp 764 5
imp 765 390
imp 766 5
imp 767 5
imp 70 768
imp 769 5
imp 770 5
all 771
imp 772 5
imp 773 5
all 774
imp 775 5
imp 446 776
all 777
imp 778 5
imp 711 779
imp 780 5
imp 781 5
imp 26 782
imp 783 5
imp 784 5
all 785
imp 786 5
imp 787 5
all 788
imp 789 5
= 218 428
imp 791 5
all 792
imp 793 5
+ 433 30
= 3 795
imp 796 5
all 797
imp 798 5
imp 799 5
imp 794 800
imp 801 5
imp 657 748
imp 803 5
imp 804 5
imp 465 805
imp 806 5
imp 807 5
all 808
imp 809 5
imp 810 5
all 811
imp 812 5
imp 813 5
all 814
imp 815 5
imp 816 5
all 817
imp 818 5
imp 819 390
imp 820 5
imp 821 5
imp 70 822
imp 823 5
imp 824 5
all 825
imp 826 5
imp 827 5
all 828
imp 829 5
imp 446 830
all 831
imp 832 5
imp 802 833
imp 834 5
imp 835 5
imp 26 836
imp 837 5
imp 838 5
all 839
imp 840 5
imp 841 5
all 842
imp 843 5
= 55 73
imp 845 5
all 846
imp 847 5
* 0 425
s 849
+ 850 1
= 851 162
imp 852 5
all 853
imp 854 5
+ 167 849
= 30 856
imp 857 5
all 858
imp 859 5
imp 860 5
imp 855 861
imp 862 5
imp 156 863
imp 848 864
all 865
all 866
* 425 0
s 868
= 29 869
imp 870 5
all 871
imp 872 5
* 1 869
+ 874 27
= 3 875
imp 876 5
all 877
imp 878 5
imp 879 5
imp 873 880
imp 881 5
imp 882 5
imp 867 883
imp 884 5
imp 885 5
imp 136 886
imp 887 5
imp 888 5
all 889
imp 890 5
imp 891 5
all 892
imp 893 5
+ 3 27
+ 0 30
* 93 78
* 897 1
+ 896 898
= 895 899
imp 894 900
imp 844 901
imp 790 902
imp 699 903
imp 629 904
all 905
all 906
all 907
all 908
all 909
all 910
s 247
s 912
* 913 0
s 914
= 181 915
imp 916 5
all 917
imp 918 5
* 1 915
+ 920 49
= 3 921
imp 922 5
all 923
imp 924 5
imp 925 5
imp 919 926
imp 927 5
v n9
s 929
= 48 930
imp 931 5
all 932
imp 933 5
s 121
= 72 935
imp 936 5
all 937
imp 938 5
s 101
= 79 940
imp 939 941
+ 935 1
= 943 71
imp 944 5
all 945
imp 946 5
imp 947 88
imp 948 5
imp 942 949
imp 950 5
s 935
+ 952 1
= 953 71
imp 954 5
all 955
imp 956 5
imp 957 117
= 120 183
= 55 501
imp 960 5
all 961
imp 962 5
imp 963 176
all 964
all 965
s 472
s 967
* 968 0
s 969
= 181 970
imp 971 5
all 972
imp 973 5
* 1 970
+ 975 49
= 3 976
imp 977 5
all 978
imp 979 5
imp 980 5
imp 974 981
imp 982 5
imp 983 5
imp 966 984
imp 985 5
imp 986 5
imp 136 987
imp 988 5
imp 989 5
all 990
imp 991 5
imp 992 5
all 993
imp 994 5
imp 995 292
imp 996 5
imp 997 5
imp 959 998
imp 999 5
imp 1000 5
all 1001
imp 1002 5
imp 1003 5
all 1004
imp 1005 5
imp 1006 5
all 1007
imp 1008 5
imp 1009 5
all 1010
imp 1011 5
imp 939 1012
imp 1013 5
imp 958 1014
imp 1015 5
* 0 447
s 1017
+ 1018 1
= 1019 162
imp 1020 5
all 1021
imp 1022 5
+ 167 1017
= 30 1024
imp 1025 5
all 1026
imp 1027 5
imp 1028 5
imp 1023 1029
imp 1030 5
imp 156 1031
imp 251 1032
all 1033
all 1034
imp 1035 271
imp 1036 5
imp 1037 5
imp 136 1038
imp 1039 5
imp 1040 5
all 1041
imp 1042 5
imp 1043 5
all 1044
imp 1045 5
imp 1046 347
imp 1047 5
imp 1048 5
imp 1016 1049
imp 1050 5
imp 1051 5
imp 657 1052
imp 1053 5
imp 1054 5
imp 951 1055
imp 1056 5
imp 1057 5
all 1058
imp 1059 5
imp 1060 5
all 1061
imp 1062 5
imp 1063 5
all 1064
imp 1065 5
imp 1066 5
all 1067
imp 1068 5
imp 1069 390
imp 1070 5
imp 1071 5
imp 70 1072
imp 1073 5
imp 1074 5
all 1075
imp 1076 5
imp 1077 5
all 1078
imp 1079 5
imp 934 1080
all 1081
imp 1082 5
imp 928 1083
imp 1084 5
imp 1085 5
imp 26 1086
imp 1087 5
imp 1088 5
all 1089
imp 1090 5
imp 1091 5
all 1092
imp 1093 5
= 218 915
imp 1095 5
all 1096
imp 1097 5
+ 920 30
= 3 1099
imp 1100 5
all 1101
imp 1102 5
imp 1103 5
imp 1098 1104
imp 1105 5
* 93 453
s 1107
= 29 1108
imp 1109 5
all 1110
imp 1111 5
* 1 1108
+ 1113 27
= 447 1114
imp 1115 5
all 1116
imp 1117 5
imp 1118 5
imp 1112 1119
imp 1120 5
imp 1121 1052
imp 1122 5
imp 1123 5
imp 951 1124
imp 1125 5
imp 1126 5
all 1127
imp 1128 5
imp 1129 5
all 1130
imp 1131 5
imp 1132 5
all 1133
imp 1134 5
imp 1135 5
all 1136
imp 1137 5
imp 1138 390
imp 1139 5
imp 1140 5
imp 70 1141
imp 1142 5
imp 1143 5
all 1144
imp 1145 5
imp 1146 5
all 1147
imp 1148 5
imp 934 1149
all 1150
imp 1151 5
imp 1106 1152
imp 1153 5
imp 1154 5
imp 26 1155
imp 1156 5
imp 1157 5
all 1158
imp 1159 5
imp 1160 5
all 1161
imp 1162 5
= 48 71
imp 1164 5
all 1165
imp 1166 5
* 0 93
s 1168
+ 1169 1
= 1170 162
imp 1171 5
all 1172
imp 1173 5
+ 167 1168
= 30 1175
imp 1176 5
all 1177
imp 1178 5
imp 1179 5
imp 1174 1180
imp 1181 5
imp 156 1182
imp 214 1183
all 1184
all 1185
= 29 221
imp 1187 5
all 1188
imp 1189 5
+ 226 27
= 3 1191
imp 1192 5
all 1193
imp 1194 5
imp 1195 5
imp 1190 1196
imp 1197 5
imp 1198 5
imp 1186 1199
imp 1200 5
imp 1201 5
imp 136 1202
imp 1203 5
imp 1204 5
all 1205
imp 1206 5
imp 1207 5
all 1208
imp 1209 5
imp 1210 390
imp 1211 5
imp 1212 5
imp 70 1213
imp 1214 5
imp 1215 5
all 1216
imp 1217 5
imp 1218 5
all 1219
imp 1220 5
imp 1167 1221
all 1222
imp 1223 5
imp 270 1224
imp 1225 5
imp 1226 5
imp 26 1227
imp 1228 5
imp 1229 5
all 1230
imp 1231 5
imp 1232 5
all 1233
imp 1234 5
* 180 30
* 1236 1
+ 0 1237
= 3 1238
imp 1235 1239
imp 1163 1240
imp 1094 1241
all 1242
all 1243
all 1244
all 1245
imp 911 1246
all 1247
all 1248
all 1249
all 1250
all 1251
all 1252
imp 423 1253"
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
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
s 112
+ 247 1
s 127
* 249 5
s 250
= 248 251
imp 252 89
all 253
imp 254 89
* 1 251
+ 256 112
= 17 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
v n5
= 7 265
imp 266 89
all 267
imp 268 89
* 247 127
s 270
= 169 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 17
= 265 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n7
+ 285 1
v n12
= 286 287
imp 288 89
all 289
imp 290 89
v n6
+ 292 112
v n11
= 293 294
imp 291 295
+ 287 1
= 297 285
imp 298 89
all 299
imp 300 89
= 112 0
imp 301 302
imp 303 89
imp 296 304
imp 305 89
s 285
v n13
* 307 308
s 309
= 248 310
imp 311 89
all 312
imp 313 89
v n14
* 1 310
+ 316 112
= 315 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 314 322
imp 323 89
s 287
+ 325 1
= 326 285
imp 327 89
all 328
imp 329 89
= 5 0
imp 330 331
v n10
+ 333 112
v n15
= 334 335
s 51
+ 337 1
= 338 233
imp 339 89
all 340
imp 341 89
+ 238 51
= 17 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 342 348
imp 349 89
v n20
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
s 265
+ 394 1
v n18
s 396
* 397 5
s 398
= 395 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 265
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
+ 249 1
s 308
* 433 5
s 434
= 432 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 127
= 17 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 448 89
imp 431 449
imp 450 89
imp 451 89
imp 350 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
v n8
= 169 461
imp 462 89
all 463
imp 464 89
imp 465 390
all 466
all 467
s 292
* 469 5
s 470
= 248 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 350 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
* 59 265
= 497 17
imp 498 89
imp 496 499
imp 500 89
imp 501 89
imp 460 502
imp 503 89
imp 504 89
imp 424 505
imp 506 89
imp 507 89
imp 336 508
imp 509 89
imp 510 89
all 511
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
imp 291 522
imp 523 89
imp 332 524
imp 525 89
* 5 0
s 527
+ 528 1
= 529 376
imp 530 89
all 531
imp 532 89
+ 381 527
= 127 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 533 539
imp 540 89
imp 370 541
imp 465 542
all 543
all 544
imp 545 485
imp 546 89
imp 547 89
imp 350 548
imp 549 89
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
= 127 82
imp 557 89
imp 556 558
imp 559 89
imp 560 89
imp 526 561
imp 562 89
imp 563 89
imp 324 564
imp 565 89
imp 566 89
imp 306 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 575 89
all 576
imp 577 89
imp 578 89
all 579
imp 580 89
s 18
+ 582 1
s 247
* 584 127
s 585
= 583 586
imp 587 89
all 588
imp 589 89
* 1 586
+ 591 18
= 265 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 590 597
imp 598 89
imp 599 89
imp 581 600
imp 601 89
imp 602 89
imp 284 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 269 611
all 612
imp 613 89
imp 264 614
imp 615 89
imp 616 89
imp 246 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 191
all 626
imp 204 627
all 628
all 629
all 630
all 631
imp 632 632
= 7 17
imp 634 89
all 635
imp 636 89
imp 200 637
all 638
all 639
= 432 394
imp 641 89
all 642
imp 643 89
+ 250 112
= 645 265
* 249 1
+ 647 17
= 648 265
imp 649 204
imp 646 650
imp 644 651
all 652
all 653
all 654
all 655
all 656
all 657
= 169 247
imp 659 89
all 660
imp 661 89
* 247 1
+ 663 17
= 664 127
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 247
imp 672 89
all 673
imp 674 89
+ 663 5
= 676 127
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
* 357 1
+ 690 5
= 691 127
imp 692 89
all 693
imp 694 89
imp 695 89
imp 361 696
imp 697 89
imp 370 698
all 699
all 700
all 701
all 702
= 7 271
imp 704 89
all 705
imp 706 89
+ 276 5
= 265 708
imp 709 89
all 710
imp 711 89
imp 712 89
imp 707 713
imp 714 89
imp 715 104
imp 284 716
all 717
all 718
all 719
all 720
all 721
= 248 233
imp 723 89
all 724
imp 725 89
+ 238 112
= 17 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
= 7 0
imp 735 89
all 736
imp 737 89
= 169 294
imp 739 89
all 740
imp 741 89
* 5 307
s 743
+ 744 1
= 745 376
imp 746 89
all 747
imp 748 89
+ 381 743
= 127 750
imp 751 89
all 752
imp 753 89
imp 754 89
imp 749 755
imp 756 89
imp 370 757
imp 742 758
all 759
all 760
v n9
s 762
* 763 5
s 764
= 248 765
imp 766 89
all 767
imp 768 89
* 1 765
+ 770 112
= 17 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
imp 778 89
imp 761 779
imp 780 89
imp 781 89
imp 350 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 600
imp 791 89
imp 792 89
imp 284 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 738 801
all 802
imp 803 89
imp 734 804
imp 805 89
imp 806 89
imp 246 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 815 191
all 816
all 817
s 249
* 819 5
s 820
= 248 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 112
= 17 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
= 7 394
imp 835 89
all 836
imp 837 89
= 169 287
imp 839 89
all 840
imp 841 89
imp 842 758
all 843
all 844
s 333
* 846 5
s 847
= 248 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 112
= 17 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
imp 861 89
imp 845 862
imp 863 89
imp 864 89
imp 350 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 873 600
imp 874 89
imp 875 89
imp 284 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 838 884
all 885
imp 886 89
imp 834 887
imp 888 89
imp 889 89
imp 246 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
= 432 471
imp 899 89
all 900
imp 901 89
+ 476 127
= 17 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 902 908
imp 909 89
= 7 285
imp 911 89
all 912
imp 913 89
= 169 315
imp 915 89
all 916
imp 917 89
imp 918 758
all 919
all 920
* 325 5
s 922
= 248 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 112
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 936 89
imp 921 937
imp 938 89
imp 939 89
imp 350 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 600
imp 949 89
imp 950 89
imp 284 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 914 959
all 960
imp 961 89
imp 910 962
imp 963 89
imp 964 89
imp 246 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 89
all 971
imp 972 89
= 169 762
imp 974 89
all 975
imp 976 89
s 461
* 5 978
s 979
+ 980 1
= 981 376
imp 982 89
all 983
imp 984 89
+ 381 979
= 127 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 370 993
imp 977 994
all 995
all 996
* 307 5
s 998
= 248 999
imp 1000 89
all 1001
imp 1002 89
* 1 999
+ 1004 112
= 17 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1003 1010
imp 1011 89
imp 1012 89
imp 997 1013
imp 1014 89
imp 1015 89
imp 350 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
= 17 8
imp 1025 89
imp 1024 1026
imp 1027 89
imp 1028 89
imp 973 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 898 1037
all 1038
all 1039
all 1040
= 231 6
imp 1042 89
all 1043
imp 1044 89
all 1045
= 286 294
imp 1047 89
all 1048
imp 1049 89
= 293 333
imp 1050 1051
+ 294 1
= 1053 285
imp 1054 89
all 1055
imp 1056 89
imp 1057 302
imp 1058 89
imp 1052 1059
imp 1060 89
* 307 287
s 1062
= 248 1063
imp 1064 89
all 1065
imp 1066 89
* 1 1063
+ 1068 112
= 308 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1067 1074
imp 1075 89
s 294
+ 1077 1
= 1078 285
imp 1079 89
all 1080
imp 1081 89
imp 1082 331
= 334 315
v n19
= 169 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 390
all 1090
all 1091
v n17
s 1093
* 1094 5
s 1095
= 395 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 265
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
imp 1109 89
imp 1092 1110
imp 1111 89
imp 1112 89
imp 350 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 505
imp 1122 89
imp 1123 89
imp 1084 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1050 1138
imp 1139 89
imp 1083 1140
imp 1141 89
* 5 315
s 1143
+ 1144 1
= 1145 376
imp 1146 89
all 1147
imp 1148 89
+ 381 1143
= 127 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1149 1155
imp 1156 89
imp 370 1157
imp 465 1158
all 1159
all 1160
imp 1161 485
imp 1162 89
imp 1163 89
imp 350 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 558
imp 1173 89
imp 1174 89
imp 1142 1175
imp 1176 89
imp 1177 89
imp 1076 1178
imp 1179 89
imp 1180 89
imp 1061 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 600
imp 1196 89
imp 1197 89
imp 284 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 738 1206
all 1207
imp 1208 89
imp 246 1209
imp 1210 89
imp 1211 89
imp 246 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
all 1220
all 1221
all 1222
all 1223
= 25 112
imp 1225 89
all 1226
imp 1227 89
imp 1228 201
imp 117 191
imp 1230 89
imp 1229 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
all 1236
all 1237
= 676 17
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 675 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
all 1248
all 1249
imp 698 370
all 1251
all 1252
all 1253
all 1254
imp 370 89
all 1256
imp 1257 89
all 1258
all 1259
all 1260
= 0 0
imp 186 1262
+ 127 112
= 1264 265
= 169 333
imp 1266 89
all 1267
imp 1268 89
imp 1269 390
all 1270
all 1271
* 978 5
s 1273
= 395 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 265
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 89
imp 1272 1288
imp 1289 89
imp 1290 89
imp 350 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 977 390
all 1300
all 1301
= 432 999
imp 1303 89
all 1304
imp 1305 89
+ 1004 127
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 1302 1315
imp 1316 89
imp 1317 89
imp 350 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
* 59 0
= 1327 17
imp 1328 89
imp 496 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 1334 89
imp 1299 1335
imp 1336 89
imp 1337 89
imp 1265 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 204 1352
imp 1353 89
imp 1263 1354
imp 1355 89
imp 186 1356
all 1357
all 1358
= 169 0
imp 1360 89
all 1361
imp 1362 89
imp 1363 390
all 1364
all 1365
imp 350 89
imp 1366 1367
imp 1368 89
imp 1369 89
imp 350 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 231 17
imp 1379 89
all 1380
imp 1381 89
= 231 5
imp 1383 89
all 1384
imp 1385 89
= 231 69
imp 1387 89
all 1388
imp 1389 89
imp 1386 1390
imp 1382 1391
all 1392
all 1393
* 112 1
= 1395 17
imp 1396 89
all 1397
imp 1398 89
= 1395 69
imp 1400 89
all 1401
imp 1402 89
imp 1399 1403
all 1404
all 1405
all 1406
imp 173 108
all 1408
all 1409
= 25 69
imp 1411 89
all 1412
imp 1413 89
imp 1386 1414
all 1415
all 1416
= 8 112
imp 1418 89
all 1419
imp 1420 89
= 59 17
imp 1422 89
all 1423
imp 1424 89
imp 1421 1425
imp 1386 1426
all 1427
imp 121 89
imp 1428 1429
imp 1430 89
imp 1431 89
imp 1386 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
all 1437
all 1438
imp 1386 197
all 1440
* 5 5
* 5 1442
s 1443
= 58 1444
imp 1445 89
all 1446
imp 1447 89
imp 1386 1448
all 1449
* 112 17
* 1451 59
* 148 70
= 1452 1453
all 1454
all 1455
all 1456
all 1457
= 231 127
imp 1459 89
all 1460
imp 1461 89
= 8 127
imp 1463 89
all 1464
imp 1465 89
= 59 265
imp 1467 89
all 1468
imp 1469 89
imp 1466 1470
imp 1386 1471
all 1472
* 168 265
s 1474
* 1475 5
* 247 265
s 1477
* 1478 1
s 1479
= 1476 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 637 1487
imp 1228 1488
imp 1473 1489
imp 1462 1490
all 1491
all 1492
all 1493
all 1494
s 70
* 5 1496
+ 1497 1
* 17 1498
s 1499
s 69
* 1501 1496
= 1500 1502
all 1503
all 1504
all 1505
= 59 112
imp 1507 89
all 1508
imp 1509 89
imp 204 1510
imp 1386 1511
all 1512
= 7 112
imp 1514 89
all 1515
imp 1516 89
* 6 127
s 1518
* 1519 1
* 271 17
s 1521
= 1520 1522
imp 1523 89
all 1524
imp 1525 89
imp 1517 1526
all 1527
imp 1528 89
all 1529
imp 1530 89
imp 1513 1531
imp 1382 1532
all 1533
all 1534
s 663
+ 1451 5
* 1536 1537
+ 17 1538
* 1 1537
+ 1540 17
* 1541 247
+ 1542 5
= 1539 1543
all 1544
all 1545
all 1546
all 1547
* 271 1
= 1549 5
imp 1550 89
all 1551
imp 1552 89
+ 265 5
= 1554 277
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 275 1559
imp 1560 89
imp 1553 1561
imp 284 1562
all 1563
all 1564
all 1565
all 1566
all 1567
= 231 112
imp 1569 89
all 1570
imp 1571 89
= 59 127
imp 1573 89
all 1574
imp 1575 89
imp 1421 1576
imp 1386 1577
all 1578
= 5 277
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 275 1584
imp 1585 89
= 169 265
imp 1587 89
all 1588
imp 1589 89
* 168 292
s 1591
= 7 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 5
= 285 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
= 112 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1596 1610
imp 1611 89
imp 1605 1612
imp 1590 1613
all 1614
all 1615
imp 1616 89
imp 1586 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1421 1622
imp 1579 1623
imp 1572 1624
all 1625
all 1626
all 1627
all 1628
imp 370 1466
all 1630
all 1631
all 1632
all 1633
= 128 5
imp 1635 89
all 1636
imp 1637 89
* 168 127
s 1639
= 7 1640
imp 1641 89
all 1642
imp 1643 89
* 1 1640
+ 1645 5
= 112 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1644 1651
imp 1652 89
imp 1605 1653
imp 1590 1654
all 1655
all 1656
imp 1657 89
all 1658
imp 1659 89
imp 1638 1660
imp 1428 1661
imp 1386 1662
all 1663
all 1664
all 1665
all 1666
= 169 292
imp 1668 89
all 1669
imp 1670 89
* 168 285
s 1672
= 7 1673
imp 1674 89
all 1675
imp 1676 89
* 1 1673
+ 1678 5
= 461 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1677 1684
imp 1685 89
imp 1686 370
imp 1671 1687
all 1688
all 1689
imp 1690 89
imp 264 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
all 1699
all 1700
all 1701
all 1702
* 168 461
s 1704
= 7 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 5
= 762 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
imp 1718 1605
imp 1590 1719
all 1720
all 1721
= 169 112
imp 1723 89
all 1724
imp 1725 89
= 265 1646
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1644 1731
imp 1732 89
imp 1733 1605
imp 1726 1734
imp 1722 1735
all 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
imp 1671 390
all 1744
all 1745
imp 264 89
imp 1746 1747
imp 1748 89
imp 1749 89
imp 350 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
= 169 469
imp 1759 89
all 1760
imp 1761 89
imp 1762 390
all 1763
all 1764
* 249 112
s 1766
+ 1767 1
= 1768 821
imp 1769 89
all 1770
imp 1771 89
+ 826 1766
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1779 89
imp 1780 89
imp 1765 1781
imp 1782 89
imp 1783 89
imp 350 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1758 1792
all 1793
all 1794
imp 1758 89
all 1796
imp 1797 89
all 1798
+ 265 112
= 1800 292
imp 742 390
all 1802
all 1803
= 395 765
imp 1805 89
all 1806
imp 1807 89
+ 770 265
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 89
imp 1804 1817
imp 1818 89
imp 1819 89
imp 350 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
= 432 1274
imp 1829 89
all 1830
imp 1831 89
+ 1279 127
= 17 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1832 1838
imp 1839 89
imp 1840 89
imp 1272 1841
imp 1842 89
imp 1843 89
imp 350 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
* 59 127
= 1853 17
+ 307 1
= 1855 292
imp 1856 89
all 1857
imp 1858 89
= 127 0
imp 1859 1860
+ 292 1
= 1862 285
imp 1863 89
all 1864
imp 1865 89
+ 762 112
= 1867 333
= 395 435
imp 1869 89
all 1870
imp 1871 89
+ 440 265
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 89
imp 431 1881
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
imp 918 390
all 1893
all 1894
= 432 923
imp 1896 89
all 1897
imp 1898 89
+ 928 127
= 17 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1906 89
imp 1907 89
imp 1895 1908
imp 1909 89
imp 1910 89
imp 350 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
* 59 461
= 1920 17
imp 1921 89
imp 496 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 1927 89
imp 1892 1928
imp 1929 89
imp 1930 89
imp 1868 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1866 1945
imp 1946 89
imp 1861 1947
imp 1948 89
imp 1854 1949
imp 496 1950
imp 1852 1951
imp 1828 1952
imp 1801 1953
all 1954
all 1955
all 1956
all 1957
all 1958
all 1959
all 1960
= 51 0
imp 738 1962
+ 0 112
= 1964 127
= 395 999
imp 1966 89
all 1967
imp 1968 89
+ 1004 265
= 17 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1969 1975
imp 1976 89
imp 1977 89
imp 1302 1978
imp 1979 89
imp 1980 89
imp 350 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
= 432 233
imp 1990 89
all 1991
imp 1992 89
+ 238 127
= 17 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1993 1999
imp 2000 89
imp 2001 89
imp 1366 2002
imp 2003 89
imp 2004 89
imp 350 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
* 59 51
= 2014 17
imp 2015 89
imp 496 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
imp 2021 89
imp 1989 2022
imp 2023 89
imp 2024 89
imp 1965 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 97 2039
imp 2040 89
imp 1963 2041
imp 2042 89
all 2043
imp 186 89
imp 2045 204
all 2046
all 2047
imp 734 89
imp 1366 2049
imp 2050 89
imp 2051 89
imp 350 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
= 1 51
imp 2060 2061
all 2062
imp 834 89
imp 1765 2064
imp 2065 89
imp 2066 89
imp 350 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 169 285
imp 2076 89
all 2077
imp 2078 89
imp 2079 390
all 2080
all 2081
* 394 5
s 2083
= 248 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 112
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
imp 2097 89
imp 2082 2098
imp 2099 89
imp 2100 89
imp 350 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
* 168 1
= 5 2110
imp 2111 89
imp 2109 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2075 2117
all 2118
all 2119
= 432 2084
imp 2121 89
all 2122
imp 2123 89
+ 2089 127
= 17 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2124 2130
imp 2131 89
imp 2132 89
imp 2082 2133
imp 2134 89
imp 2135 89
imp 350 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2109 104
imp 2144 2145
all 2146
all 2147
all 2148
imp 496 1854
imp 1852 2150
imp 1828 2151
imp 1801 2152
imp 1949 2153
all 2154
all 2155
all 2156
all 2157
all 2158
all 2159
all 2160
+ 247 17
= 2162 127
= 395 127
imp 2164 89
all 2165
imp 2166 89
imp 2167 331
= 128 265
imp 2169 89
all 2170
imp 2171 89
+ 285 112
= 2173 461
= 169 308
imp 2175 89
all 2176
imp 2177 89
imp 2178 390
all 2179
all 2180
* 1077 5
s 2182
= 395 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 265
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
imp 2196 89
imp 2181 2197
imp 2198 89
imp 2199 89
imp 350 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 842 390
all 2209
all 2210
= 432 848
imp 2212 89
all 2213
imp 2214 89
+ 853 127
= 17 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2215 2221
imp 2222 89
imp 2223 89
imp 2211 2224
imp 2225 89
imp 2226 89
imp 350 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 502
imp 2236 89
imp 2237 89
imp 2208 2238
imp 2239 89
imp 2240 89
imp 2174 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2172 2255
imp 2256 89
imp 2168 2257
imp 2258 89
= 395 249
imp 2260 89
all 2261
imp 2262 89
imp 2263 191
= 432 265
imp 2265 89
all 2266
imp 2267 89
+ 307 112
= 2269 461
= 169 325
imp 2271 89
all 2272
imp 2273 89
imp 2274 390
all 2275
all 2276
s 846
* 2278 5
s 2279
= 432 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 127
= 17 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
imp 2293 89
imp 2277 2294
imp 2295 89
imp 2296 89
imp 350 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 1854 89
imp 496 2306
imp 2307 89
imp 2308 89
imp 2305 2309
imp 2310 89
imp 2311 89
imp 2208 2312
imp 2313 89
imp 2314 89
imp 2270 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2268 2329
imp 2330 89
imp 2264 2331
imp 2332 89
s 394
+ 2334 1
= 2335 249
imp 2336 89
all 2337
imp 2338 89
imp 2339 216
= 2269 978
= 169 433
imp 2342 89
all 2343
imp 2344 89
imp 2345 390
all 2346
all 2347
s 1077
* 2349 5
s 2350
= 395 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 265
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
imp 2364 89
imp 2348 2365
imp 2366 89
imp 2367 89
imp 350 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
+ 265 127
* 59 2377
= 2378 17
imp 2379 89
imp 496 2380
imp 2381 89
imp 2382 89
imp 2305 2383
imp 2384 89
imp 2385 89
imp 2376 2386
imp 2387 89
imp 2388 89
imp 2341 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 644 2403
imp 2404 89
imp 2340 2405
imp 2406 89
imp 2333 2407
imp 2259 2408
imp 2163 2409
all 2410
all 2411
all 2412
all 2413
all 2414
imp 1758 1386
all 2416
all 2417
= 248 17
imp 2419 89
all 2420
imp 2421 89
imp 2422 191
imp 1852 2309
imp 2424 89
imp 2425 89
imp 1828 2426
imp 2427 89
imp 2428 89
imp 1801 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 1228 2443
imp 2444 89
imp 2423 2445
imp 2446 89
imp 2447 191
imp 2422 2448
all 2449
all 2450
all 2451
= 432 112
imp 2453 89
all 2454
imp 2455 89
imp 2456 331
= 113 127
imp 2458 89
all 2459
imp 2460 89
= 293 285
= 395 848
imp 2463 89
all 2464
imp 2465 89
+ 853 265
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2466 2472
imp 2473 89
imp 2474 89
imp 2211 2475
imp 2476 89
imp 2477 89
imp 350 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
= 432 765
imp 2487 89
all 2488
imp 2489 89
+ 770 127
= 17 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 2498 89
imp 1804 2499
imp 2500 89
imp 2501 89
imp 350 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 502
imp 2511 89
imp 2512 89
imp 2486 2513
imp 2514 89
imp 2515 89
imp 2462 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2461 2530
imp 2531 89
imp 2457 2532
imp 2533 89
imp 2456 191
imp 2510 2309
imp 2536 89
imp 2537 89
imp 2486 2538
imp 2539 89
imp 2540 89
imp 2462 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2461 2555
imp 2556 89
imp 2535 2557
imp 2558 89
imp 2559 104
imp 2534 2560
all 2561
all 2562
all 2563
all 2564
imp 180 1962
= 1264 127
imp 1326 2019
imp 2568 89
imp 2569 89
imp 1989 2570
imp 2571 89
imp 2572 89
imp 2567 2573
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
imp 2584 89
all 2585
imp 2586 89
imp 92 2587
imp 2588 89
imp 2566 2589
imp 2590 89
all 2591
= 432 247
imp 2593 89
all 2594
imp 2595 89
imp 2596 191
= 248 127
imp 2598 89
all 2599
imp 2600 89
+ 469 112
= 2602 285
= 169 1077
imp 2604 89
all 2605
imp 2606 89
imp 2607 390
all 2608
all 2609
s 763
* 2611 5
s 2612
= 432 2613
imp 2614 89
all 2615
imp 2616 89
* 1 2613
+ 2618 127
= 17 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2617 2624
imp 2625 89
imp 2626 89
imp 2610 2627
imp 2628 89
imp 2629 89
imp 350 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 2309
imp 2639 89
imp 2640 89
imp 2486 2641
imp 2642 89
imp 2643 89
imp 2603 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2601 2658
imp 2659 89
imp 2597 2660
imp 2661 89
+ 819 1
= 2663 247
imp 2664 89
all 2665
imp 2666 89
imp 2667 216
= 248 249
imp 2669 89
all 2670
imp 2671 89
= 2602 307
= 395 2280
imp 2674 89
all 2675
imp 2676 89
+ 2285 265
= 17 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2677 2683
imp 2684 89
imp 2685 89
imp 2277 2686
imp 2687 89
imp 2688 89
imp 350 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2638 2383
imp 2698 89
imp 2699 89
imp 2697 2700
imp 2701 89
imp 2702 89
imp 2673 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2672 2717
imp 2718 89
imp 2668 2719
imp 2720 89
imp 2662 2721
imp 2534 2722
all 2723
all 2724
all 2725
all 2726
imp 2447 89
all 2728
imp 2729 89
all 2730
all 2731
* 5 265
s 2733
+ 2734 1
= 2735 376
imp 2736 89
all 2737
imp 2738 89
+ 381 2733
= 127 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2739 2745
imp 2746 89
imp 370 2747
imp 1363 2748
all 2749
all 2750
imp 2751 1367
imp 2752 89
imp 2753 89
imp 350 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
all 2762
* 5 285
s 2764
+ 2765 1
= 2766 376
imp 2767 89
all 2768
imp 2769 89
+ 381 2764
= 127 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
imp 370 2778
imp 1671 2779
all 2780
all 2781
imp 2782 1747
imp 2783 89
imp 2784 89
imp 350 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 1762 2779
all 2794
all 2795
* 112 265
s 2797
+ 2798 1
= 2799 821
imp 2800 89
all 2801
imp 2802 89
+ 826 2797
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
imp 2811 89
imp 2796 2812
imp 2813 89
imp 2814 89
imp 350 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2793 2823
all 2824
all 2825
all 2826
imp 2793 89
all 2828
imp 2829 89
all 2830
all 2831
= 1862 461
imp 2833 89
all 2834
imp 2835 89
= 1800 285
imp 2836 2837
+ 461 1
= 2839 292
imp 2840 89
all 2841
imp 2842 89
imp 2843 302
imp 2844 89
imp 2838 2845
imp 2846 89
* 469 762
s 2848
= 248 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 112
= 333 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
+ 978 1
= 2863 292
imp 2864 89
all 2865
imp 2866 89
imp 2867 331
= 1867 294
v n16
= 169 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 390
all 2875
all 2876
s 315
* 2878 5
s 2879
= 395 2880
imp 2881 89
all 2882
imp 2883 89
* 1 2880
+ 2885 265
= 17 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2884 2891
imp 2892 89
imp 2893 89
imp 2877 2894
imp 2895 89
imp 2896 89
imp 350 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 1919 502
imp 2906 89
imp 2907 89
imp 2905 2908
imp 2909 89
imp 2910 89
imp 2869 2911
imp 2912 89
imp 2913 89
all 2914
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
imp 2836 2925
imp 2926 89
imp 2868 2927
imp 2928 89
* 5 294
s 2930
+ 2931 1
= 2932 376
imp 2933 89
all 2934
imp 2935 89
+ 381 2930
= 127 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 370 2944
imp 465 2945
all 2946
all 2947
imp 2948 485
imp 2949 89
imp 2950 89
imp 350 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 558
imp 2960 89
imp 2961 89
imp 2929 2962
imp 2963 89
imp 2964 89
imp 2862 2965
imp 2966 89
imp 2967 89
imp 2847 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
all 2985
all 2986
all 2987
all 2988
all 2989
= 7 292
imp 2991 89
all 2992
imp 2993 89
= 286 315
imp 2995 89
all 2996
imp 2997 89
= 293 308
imp 2998 2999
+ 315 1
= 3001 285
imp 3002 89
all 3003
imp 3004 89
imp 3005 302
imp 3006 89
imp 3000 3007
imp 3008 89
* 307 335
s 3010
= 248 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 112
= 2870 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
+ 2878 1
= 3025 285
imp 3026 89
all 3027
imp 3028 89
imp 3029 331
= 334 1093
v n22
= 169 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 390
all 3037
all 3038
s 351
* 3040 5
s 3041
= 395 3042
imp 3043 89
all 3044
imp 3045 89
* 1 3042
+ 3047 265
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3046 3053
imp 3054 89
imp 3055 89
imp 3039 3056
imp 3057 89
imp 3058 89
imp 350 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 505
imp 3068 89
imp 3069 89
imp 3031 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 2998 3084
imp 3085 89
imp 3030 3086
imp 3087 89
* 5 1093
s 3089
+ 3090 1
= 3091 376
imp 3092 89
all 3093
imp 3094 89
+ 381 3089
= 127 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 370 3103
imp 465 3104
all 3105
all 3106
imp 3107 485
imp 3108 89
imp 3109 89
imp 350 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 558
imp 3119 89
imp 3120 89
imp 3088 3121
imp 3122 89
imp 3123 89
imp 3024 3124
imp 3125 89
imp 3126 89
imp 3009 3127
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
imp 3141 600
imp 3142 89
imp 3143 89
imp 284 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 2994 3152
all 3153
imp 3154 89
imp 2132 3155
imp 3156 89
imp 3157 89
imp 246 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
= 286 762
imp 3167 89
all 3168
imp 3169 89
= 293 461
imp 3170 3171
+ 762 1
= 3173 285
imp 3174 89
all 3175
imp 3176 89
imp 3177 302
imp 3178 89
imp 3172 3179
imp 3180 89
* 307 333
s 3182
= 248 3183
imp 3184 89
all 3185
imp 3186 89
* 1 3183
+ 3188 112
= 294 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3187 3194
imp 3195 89
+ 763 1
= 3197 285
imp 3198 89
all 3199
imp 3200 89
imp 3201 331
= 334 287
= 169 1093
imp 3204 89
all 3205
imp 3206 89
imp 3207 390
all 3208
all 3209
s 335
* 3211 5
s 3212
= 395 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 265
= 17 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
imp 3226 89
imp 3210 3227
imp 3228 89
imp 3229 89
imp 350 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 505
imp 3239 89
imp 3240 89
imp 3203 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3170 3255
imp 3256 89
imp 3202 3257
imp 3258 89
* 5 287
s 3260
+ 3261 1
= 3262 376
imp 3263 89
all 3264
imp 3265 89
+ 381 3260
= 127 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
imp 370 3274
imp 465 3275
all 3276
all 3277
imp 3278 485
imp 3279 89
imp 3280 89
imp 350 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 558
imp 3290 89
imp 3291 89
imp 3259 3292
imp 3293 89
imp 3294 89
imp 3196 3295
imp 3296 89
imp 3297 89
imp 3181 3298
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
s 1264
+ 3313 1
* 2334 5
s 3315
= 3314 3316
imp 3317 89
all 3318
imp 3319 89
* 1 3316
+ 3321 1264
= 17 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
= 7 469
imp 3330 89
all 3331
imp 3332 89
imp 3333 3152
all 3334
imp 3335 89
imp 3329 3336
imp 3337 89
imp 3338 89
imp 246 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3312 3347
imp 3166 3348
all 3349
all 3350
all 3351
all 3352
all 3353
all 3354
all 3355
= 286 308
imp 3357 89
all 3358
imp 3359 89
= 293 287
imp 3360 3361
+ 308 1
= 3363 285
imp 3364 89
all 3365
imp 3366 89
imp 3367 302
imp 3368 89
imp 3362 3369
imp 3370 89
* 307 315
s 3372
= 248 3373
imp 3374 89
all 3375
imp 3376 89
* 1 3373
+ 3378 112
= 335 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3377 3384
imp 3385 89
+ 433 1
= 3387 285
imp 3388 89
all 3389
imp 3390 89
imp 3391 331
= 334 2870
v n21
= 169 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 390
all 3399
all 3400
s 1085
* 3402 5
s 3403
= 395 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 265
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
imp 3417 89
imp 3401 3418
imp 3419 89
imp 3420 89
imp 350 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 505
imp 3430 89
imp 3431 89
imp 3393 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3360 3446
imp 3447 89
imp 3392 3448
imp 3449 89
* 5 2870
s 3451
+ 3452 1
= 3453 376
imp 3454 89
all 3455
imp 3456 89
+ 381 3451
= 127 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3457 3463
imp 3464 89
imp 370 3465
imp 465 3466
all 3467
all 3468
imp 3469 485
imp 3470 89
imp 3471 89
imp 350 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 558
imp 3481 89
imp 3482 89
imp 3450 3483
imp 3484 89
imp 3485 89
imp 3386 3486
imp 3487 89
imp 3488 89
imp 3371 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 600
imp 3504 89
imp 3505 89
imp 284 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 269 3514
all 3515
imp 3516 89
imp 264 3517
imp 3518 89
imp 3519 89
imp 246 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
all 3531
all 3532
all 3533
all 3534
all 3535
s 978
* 3537 5
s 3538
= 395 3539
imp 3540 89
all 3541
imp 3542 89
* 1 3539
+ 3544 265
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3543 3550
imp 3551 89
= 7 763
imp 3553 89
all 3554
imp 3555 89
= 286 3211
imp 3557 89
all 3558
imp 3559 89
= 293 2878
imp 3560 3561
+ 3211 1
= 3563 285
imp 3564 89
all 3565
imp 3566 89
imp 3567 302
imp 3568 89
imp 3562 3569
imp 3570 89
* 307 396
s 3572
= 248 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 112
= 1085 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
s 3211
+ 3587 1
= 3588 285
imp 3589 89
all 3590
imp 3591 89
imp 3592 331
= 334 397
v n23
s 3595
= 169 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 390
all 3601
all 3602
s 3394
s 3604
* 3605 5
s 3606
= 395 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 265
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
imp 3620 89
imp 3603 3621
imp 3622 89
imp 3623 89
imp 350 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 505
imp 3633 89
imp 3634 89
imp 3594 3635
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
imp 3560 3649
imp 3650 89
imp 3593 3651
imp 3652 89
imp 3653 3121
imp 3654 89
imp 3655 89
imp 3586 3656
imp 3657 89
imp 3658 89
imp 3571 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 600
imp 3674 89
imp 3675 89
imp 284 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3556 3684
all 3685
imp 3686 89
imp 3552 3687
imp 3688 89
imp 3689 89
imp 246 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
= 432 3539
imp 3699 89
all 3700
imp 3701 89
+ 3544 127
= 17 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3702 3708
imp 3709 89
* 307 2870
s 3711
= 248 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 112
= 1093 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
imp 3725 3656
imp 3726 89
imp 3727 89
imp 3571 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 600
imp 3743 89
imp 3744 89
imp 284 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3556 3753
all 3754
imp 3755 89
imp 3710 3756
imp 3757 89
imp 3758 89
imp 246 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 428 758
all 3768
all 3769
= 248 435
imp 3771 89
all 3772
imp 3773 89
+ 440 112
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
imp 3782 89
imp 3770 3783
imp 3784 89
imp 3785 89
imp 350 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 600
imp 3795 89
imp 3796 89
imp 284 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 914 3805
all 3806
imp 3807 89
imp 484 3808
imp 3809 89
imp 3810 89
imp 246 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
* 394 127
* 3820 1
+ 5 3821
= 17 3822
imp 3819 3823
imp 3767 3824
imp 3698 3825
all 3826
all 3827
all 3828
* 5 1094
s 3830
+ 3831 1
= 3832 376
imp 3833 89
all 3834
imp 3835 89
+ 381 3830
= 127 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
imp 370 3844
imp 465 3845
all 3846
all 3847
imp 3848 485
imp 3849 89
imp 3850 89
imp 350 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 558
imp 3860 89
imp 3861 89
imp 3653 3862
imp 3863 89
imp 3864 89
imp 3586 3865
imp 3866 89
imp 3867 89
imp 3571 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 600
imp 3883 89
imp 3884 89
imp 284 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3556 3893
all 3894
imp 3895 89
imp 3552 3896
imp 3897 89
imp 3898 89
imp 246 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3725 3865
imp 3908 89
imp 3909 89
imp 3571 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 600
imp 3925 89
imp 3926 89
imp 284 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3556 3935
all 3936
imp 3937 89
imp 3710 3938
imp 3939 89
imp 3940 89
imp 246 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
s 469
* 3950 5
s 3951
= 248 3952
imp 3953 89
all 3954
imp 3955 89
* 1 3952
+ 3957 112
= 17 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3956 3963
imp 3964 89
= 7 307
imp 3966 89
all 3967
imp 3968 89
imp 3969 3805
all 3970
imp 3971 89
imp 3965 3972
imp 3973 89
imp 3974 89
imp 246 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 3823
imp 3949 3984
imp 3907 3985
all 3986
all 3987
all 3988
imp 3829 3989
all 3990
s 307
* 3992 5
s 3993
= 395 3994
imp 3995 89
all 3996
imp 3997 89
* 1 3994
+ 3999 265
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3998 4005
imp 4006 89
= 7 978
imp 4008 89
all 4009
imp 4010 89
= 286 2878
imp 4012 89
all 4013
imp 4014 89
= 293 433
imp 4015 4016
imp 3029 302
imp 4018 89
imp 4017 4019
imp 4020 89
* 307 1093
s 4022
= 248 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 112
= 396 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
s 2878
+ 4037 1
= 4038 285
imp 4039 89
all 4040
imp 4041 89
imp 4042 331
= 334 1094
s 3032
= 169 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 390
all 4050
all 4051
s 3040
* 4053 5
s 4054
= 395 4055
imp 4056 89
all 4057
imp 4058 89
* 1 4055
+ 4060 265
= 17 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4059 4066
imp 4067 89
imp 4068 89
imp 4052 4069
imp 4070 89
imp 4071 89
imp 350 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 505
imp 4081 89
imp 4082 89
imp 4044 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4015 4097
imp 4098 89
imp 4043 4099
imp 4100 89
imp 4101 561
imp 4102 89
imp 4103 89
imp 4036 4104
imp 4105 89
imp 4106 89
imp 4021 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 600
imp 4122 89
imp 4123 89
imp 284 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4011 4132
all 4133
imp 4134 89
imp 4007 4135
imp 4136 89
imp 4137 89
imp 246 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
= 432 3994
imp 4147 89
all 4148
imp 4149 89
+ 3999 127
= 17 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4150 4156
imp 4157 89
imp 3024 4104
imp 4159 89
imp 4160 89
imp 4021 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 600
imp 4176 89
imp 4177 89
imp 284 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4011 4186
all 4187
imp 4188 89
imp 4158 4189
imp 4190 89
imp 4191 89
imp 246 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 738 959
all 4201
imp 4202 89
imp 734 4203
imp 4204 89
imp 4205 89
imp 246 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
* 1766 1
+ 5 4215
= 17 4216
imp 4214 4217
imp 4200 4218
imp 4146 4219
all 4220
all 4221
all 4222
ind 3829
= 112 1
* 3820 5
+ 1 4226
= 0 4227
= 1 17
= 248 3539
imp 4230 89
all 4231
imp 4232 89
+ 3544 112
= 17 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4233 4239
imp 4240 89
imp 3653 561
imp 4242 89
imp 4243 89
imp 3725 4244
imp 4245 89
imp 4246 89
imp 3571 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 600
imp 4262 89
imp 4263 89
imp 284 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 3556 4272
all 4273
imp 4274 89
imp 4241 4275
imp 4276 89
imp 4277 89
imp 246 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 191
= 395 394
imp 4288 89
all 4289
imp 4290 89
= 8 469
imp 4292 89
all 4293
imp 4294 89
s 2870
= 286 4296
imp 4297 89
all 4298
imp 4299 89
= 293 3211
imp 4300 4301
+ 4296 1
= 4303 285
imp 4304 89
all 4305
imp 4306 89
imp 4307 302
imp 4308 89
imp 4302 4309
imp 4310 89
s 4296
+ 4312 1
= 4313 285
imp 4314 89
all 4315
imp 4316 89
imp 4317 331
= 334 3402
v n24
s 4320
= 169 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 390
all 4326
all 4327
s 4045
* 4329 5
s 4330
= 395 4331
imp 4332 89
all 4333
imp 4334 89
* 1 4331
+ 4336 265
= 17 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4335 4342
imp 4343 89
imp 4344 89
imp 4328 4345
imp 4346 89
imp 4347 89
imp 350 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 505
imp 4357 89
imp 4358 89
imp 4319 4359
imp 4360 89
imp 4361 89
all 4362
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
imp 4300 4373
imp 4374 89
imp 4318 4375
imp 4376 89
imp 4377 561
imp 4378 89
imp 4379 89
imp 4036 4380
imp 4381 89
imp 4382 89
imp 4311 4383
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
imp 4394 89
all 4395
imp 4396 89
imp 4397 600
imp 4398 89
imp 4399 89
imp 284 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 269 4408
all 4409
imp 4410 89
imp 264 4411
imp 4412 89
imp 4413 89
imp 246 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 191
all 4423
imp 4295 4424
imp 3586 564
imp 4426 89
imp 4427 89
imp 306 4428
imp 4429 89
imp 4430 89
all 4431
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
imp 4442 600
imp 4443 89
imp 4444 89
imp 284 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 269 4453
all 4454
imp 4455 89
imp 264 4456
imp 4457 89
imp 4458 89
imp 246 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 191
all 4468
imp 204 4469
all 4470
= 351 317
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 314 4476
imp 4477 89
imp 4478 564
imp 4479 89
imp 4480 89
imp 306 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 600
imp 4496 89
imp 4497 89
imp 284 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 269 4506
all 4507
imp 4508 89
imp 264 4509
imp 4510 89
imp 4511 89
imp 246 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 191
all 4521
imp 204 4522
all 4523
all 4524
hyp
mp 632 4526 4526
spec 631 292 4527
spec 4525 265 4528
spec 4471 249 4529
spec 4425 249 4530
spec 92 249 4526
mp 4291 4531 4532
spec 4287 5 4533
mp 4200 4534 4526
refl 5
law 4536
subst 4229 5 0 4535 4537
+ 0 3821
= 0 4539
= 1 5
imp 738 3805
all 4542
imp 4543 89
imp 734 4544
imp 4545 89
imp 4546 89
imp 246 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 191
spec 817 127 4526
spec 4556 1 4557
mp 4214 4558 4526
refl 1
law 4560
subst 4541 1 0 4559 4561
* 3820 0
+ 0 4563
= 1 4564
* 1766 0
+ 0 4566
= 4564 1
+ 0 0
add0 0
law 4570
= 4564 2
= 4563 1
* 112 127
+ 112 4574
* 4575 0
mul0 4575
law 4577
* 1 0
= 4563 4579
= 3820 1
+ 51 127
* 4582 112
+ 51 265
* 4584 127
= 4585 1
* 51 112
* 127 112
+ 4587 4588
* 51 127
* 265 127
+ 4590 4591
= 4592 1
+ 112 4588
+ 127 4591
= 4595 128
* 265 1
* 1 265
= 4597 4598
spec 66 127 4526
spec 4599 112 4600
refl 4594
law 4602
subst 4596 4588 4574 4601 4603
+ 1 4591
= 4592 4605
spec 56 112 4526
refl 4589
law 4608
subst 4606 4587 112 4607 4609
subst 4593 4594 4575 4604 4610
* 4584 1
+ 55 4597
= 4612 4613
+ 51 5
* 4615 1
+ 55 59
= 4616 4617
all 4618
spec 80 51 4526
spec 4619 127 4620
spec 4614 112 4621
subst 4586 4589 4575 4611 4622
* 1 127
= 3820 4624
= 394 1
+ 127 51
+ 265 1
+ 1 265
= 4628 4629
spec 15 127 4526
spec 4630 51 4631
+ 265 51
= 1 4633
= 4633 1
+ 127 0
s 4636
+ 265 0
s 4638
= 4639 193
add0 127
law 4641
refl 4637
law 4643
subst 4640 4636 127 4642 4644
addS 127 0
law 4646
subst 4635 4637 249 4645 4647
refl 4627
law 4649
subst 4634 4627 249 4648 4650
subst 4626 4627 4582 4632 4651
refl 1766
law 4653
subst 4625 249 4582 4652 4654
subst 4581 4583 4575 4623 4655
refl 4566
law 4657
subst 4580 1766 4575 4656 4658
subst 4573 4576 0 4578 4659
refl 4567
law 4661
subst 4572 4566 0 4660 4662
subst 4568 4569 0 4571 4663
subst 4565 4567 0 4664 4662
subst 4540 0 1 4562 4665
subst 4228 0 5 4538 4666
imp 3586 4244
imp 4668 89
imp 4669 89
imp 3571 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 600
imp 4685 89
imp 4686 89
imp 284 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 3556 4695
all 4696
imp 4697 89
imp 4241 4698
imp 4699 89
imp 4700 89
imp 246 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 191
* 307 1085
s 4711
= 248 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 112
= 351 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
imp 4725 4380
imp 4726 89
imp 4727 89
imp 4311 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 600
imp 4743 89
imp 4744 89
imp 284 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 269 4753
all 4754
imp 4755 89
imp 264 4756
imp 4757 89
imp 4758 89
imp 246 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 191
all 4768
imp 4295 4769
* 307 351
s 4771
= 248 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 112
= 3394 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
imp 4785 564
imp 4786 89
imp 4787 89
imp 306 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 600
imp 4803 89
imp 4804 89
imp 284 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 269 4813
all 4814
imp 4815 89
imp 264 4816
imp 4817 89
imp 4818 89
imp 246 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 191
all 4828
imp 204 4829
all 4830
= 3032 317
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 314 4836
imp 4837 89
imp 4838 564
imp 4839 89
imp 4840 89
imp 306 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 600
imp 4856 89
imp 4857 89
imp 284 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 269 4866
all 4867
imp 4868 89
imp 264 4869
imp 4870 89
imp 4871 89
imp 246 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 191
all 4881
imp 204 4882
all 4883
all 4884
spec 631 461 4527
spec 4885 285 4886
spec 4831 249 4887
spec 4770 249 4888
mp 4291 4889 4532
spec 4710 17 4890
mp 4146 4891 4526
subst 4225 0 4216 4667 4892
intro 4893
intro 4894
intro 4895
gen 4896
gen 4897
gen 4898
mp 4223 4224 4899
= 7 762
imp 4901 89
all 4902
imp 4903 89
imp 3207 758
all 4905
all 4906
= 248 3213
imp 4908 89
all 4909
imp 4910 89
+ 3218 112
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4911 4917
imp 4918 89
imp 4919 89
imp 4907 4920
imp 4921 89
imp 4922 89
imp 350 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 600
imp 4932 89
imp 4933 89
imp 284 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4904 4942
all 4943
imp 4944 89
imp 1840 4945
imp 4946 89
imp 4947 89
imp 246 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
* 5 846
s 4957
+ 4958 1
= 4959 376
imp 4960 89
all 4961
imp 4962 89
+ 381 4957
= 127 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4963 4969
imp 4970 89
imp 370 4971
imp 842 4972
all 4973
all 4974
imp 4975 862
imp 4976 89
imp 4977 89
imp 350 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 1026
imp 4987 89
imp 4988 89
imp 4956 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
= 248 3994
imp 4997 89
all 4998
imp 4999 89
+ 3999 112
= 17 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 5000 5006
imp 5007 89
imp 2874 758
all 5009
all 5010
= 248 2880
imp 5012 89
all 5013
imp 5014 89
+ 2885 112
= 17 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5015 5021
imp 5022 89
imp 5023 89
imp 5011 5024
imp 5025 89
imp 5026 89
imp 350 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 600
imp 5036 89
imp 5037 89
imp 284 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 4011 5046
all 5047
imp 5048 89
imp 5008 5049
imp 5050 89
imp 5051 89
imp 246 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
= 7 333
imp 5061 89
all 5062
imp 5063 89
= 169 396
imp 5065 89
all 5066
imp 5067 89
imp 5068 758
all 5069
all 5070
* 4296 5
s 5072
= 248 5073
imp 5074 89
all 5075
imp 5076 89
* 1 5073
+ 5078 112
= 17 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5077 5084
imp 5085 89
imp 5086 89
imp 5071 5087
imp 5088 89
imp 5089 89
imp 350 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 600
imp 5099 89
imp 5100 89
imp 284 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5064 5109
all 5110
imp 5111 89
imp 2498 5112
imp 5113 89
imp 5114 89
imp 246 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
* 5 1077
s 5124
+ 5125 1
= 5126 376
imp 5127 89
all 5128
imp 5129 89
+ 381 5124
= 127 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5130 5136
imp 5137 89
imp 370 5138
imp 2178 5139
all 5140
all 5141
= 248 2183
imp 5143 89
all 5144
imp 5145 89
+ 2188 112
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
imp 5154 89
imp 5142 5155
imp 5156 89
imp 5157 89
imp 350 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 1026
imp 5167 89
imp 5168 89
imp 5123 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5060 5177
imp 838 4942
all 5179
imp 5180 89
imp 834 5181
imp 5182 89
imp 5183 89
imp 246 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 1089 758
all 5193
all 5194
= 248 1096
imp 5196 89
all 5197
imp 5198 89
+ 1101 112
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 5195 5208
imp 5209 89
imp 5210 89
imp 350 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 600
imp 5220 89
imp 5221 89
imp 284 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 914 5230
all 5231
imp 5232 89
imp 910 5233
imp 5234 89
imp 5235 89
imp 246 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 918 994
all 5245
all 5246
imp 5247 937
imp 5248 89
imp 5249 89
imp 350 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 1026
imp 5259 89
imp 5260 89
imp 5244 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5192 5269
all 5270
spec 1040 265 4526
spec 5271 112 5272
spec 5178 1 5273
mp 3983 5274 4526
* 469 265
* 5276 5
+ 17 5277
= 112 5278
* 307 292
* 5280 17
+ 112 5281
= 127 5282
= 248 2351
imp 5284 89
all 5285
imp 5286 89
+ 2356 112
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5287 5293
imp 5294 89
= 7 325
imp 5296 89
all 5297
imp 5298 89
= 286 397
imp 5300 89
all 5301
imp 5302 89
= 293 1094
imp 5303 5304
+ 397 1
= 5306 285
imp 5307 89
all 5308
imp 5309 89
imp 5310 302
imp 5311 89
imp 5305 5312
imp 5313 89
* 307 3394
s 5315
= 248 5316
imp 5317 89
all 5318
imp 5319 89
* 1 5316
+ 5321 112
= 3032 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5320 5327
imp 5328 89
s 397
+ 5330 1
= 5331 285
imp 5332 89
all 5333
imp 5334 89
imp 5335 331
= 334 3604
v n26
s 5338
= 169 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 390
all 5344
all 5345
s 4321
* 5347 5
s 5348
= 395 5349
imp 5350 89
all 5351
imp 5352 89
* 1 5349
+ 5354 265
= 17 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5353 5360
imp 5361 89
imp 5362 89
imp 5346 5363
imp 5364 89
imp 5365 89
imp 350 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 505
imp 5375 89
imp 5376 89
imp 5337 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5303 5391
imp 5392 89
imp 5336 5393
imp 5394 89
* 5 351
s 5396
+ 5397 1
= 5398 376
imp 5399 89
all 5400
imp 5401 89
+ 381 5396
= 127 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
imp 370 5410
imp 465 5411
all 5412
all 5413
imp 5414 485
imp 5415 89
imp 5416 89
imp 350 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 558
imp 5426 89
imp 5427 89
imp 5395 5428
imp 5429 89
imp 5430 89
imp 5329 5431
imp 5432 89
imp 5433 89
imp 5314 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 600
imp 5449 89
imp 5450 89
imp 284 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5299 5459
all 5460
imp 5461 89
imp 5295 5462
imp 5463 89
imp 5464 89
imp 246 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
= 286 3402
imp 5476 89
all 5477
imp 5478 89
= 293 397
imp 5479 5480
+ 3402 1
= 5482 285
imp 5483 89
all 5484
imp 5485 89
imp 5486 302
imp 5487 89
imp 5481 5488
imp 5489 89
* 307 3032
s 5491
= 248 5492
imp 5493 89
all 5494
imp 5495 89
* 1 5492
+ 5497 112
= 3595 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5496 5503
imp 5504 89
s 3402
+ 5506 1
= 5507 285
imp 5508 89
all 5509
imp 5510 89
imp 5511 331
= 334 4045
v n27
s 5514
= 169 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 390
all 5520
all 5521
v n25
s 5523
s 5524
* 5525 5
s 5526
= 395 5527
imp 5528 89
all 5529
imp 5530 89
* 1 5527
+ 5532 265
= 17 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5531 5538
imp 5539 89
imp 5540 89
imp 5522 5541
imp 5542 89
imp 5543 89
imp 350 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 505
imp 5553 89
imp 5554 89
imp 5513 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5479 5569
imp 5570 89
imp 5512 5571
imp 5572 89
* 5 3394
s 5574
+ 5575 1
= 5576 376
imp 5577 89
all 5578
imp 5579 89
+ 381 5574
= 127 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5580 5586
imp 5587 89
imp 370 5588
imp 465 5589
all 5590
all 5591
imp 5592 485
imp 5593 89
imp 5594 89
imp 350 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 558
imp 5604 89
imp 5605 89
imp 5573 5606
imp 5607 89
imp 5608 89
imp 5505 5609
imp 5610 89
imp 5611 89
imp 5490 5612
imp 5613 89
imp 5614 89
all 5615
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
imp 5626 600
imp 5627 89
imp 5628 89
imp 284 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 269 5637
all 5638
imp 5639 89
imp 264 5640
imp 5641 89
imp 5642 89
imp 246 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
= 286 3040
imp 5655 89
all 5656
imp 5657 89
= 293 3402
imp 5658 5659
+ 3040 1
= 5661 285
imp 5662 89
all 5663
imp 5664 89
imp 5665 302
imp 5666 89
imp 5660 5667
imp 5668 89
* 307 3595
s 5670
= 248 5671
imp 5672 89
all 5673
imp 5674 89
* 1 5671
+ 5676 112
= 4320 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5675 5682
imp 5683 89
+ 4053 1
= 5685 285
imp 5686 89
all 5687
imp 5688 89
imp 5689 331
= 334 3596
v n28
s 5692
= 169 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 390
all 5698
all 5699
s 5339
* 5701 5
s 5702
= 395 5703
imp 5704 89
all 5705
imp 5706 89
* 1 5703
+ 5708 265
= 17 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5707 5714
imp 5715 89
imp 5716 89
imp 5700 5717
imp 5718 89
imp 5719 89
imp 350 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 505
imp 5729 89
imp 5730 89
imp 5691 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5658 5745
imp 5746 89
imp 5690 5747
imp 5748 89
imp 5749 3483
imp 5750 89
imp 5751 89
imp 5684 5752
imp 5753 89
imp 5754 89
imp 5669 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 600
imp 5770 89
imp 5771 89
imp 284 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 269 5780
all 5781
imp 5782 89
imp 264 5783
imp 5784 89
imp 5785 89
imp 246 5786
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
all 5797
* 307 4320
s 5799
= 248 5800
imp 5801 89
all 5802
imp 5803 89
* 1 5800
+ 5805 112
= 5523 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5804 5811
imp 5812 89
imp 5813 3486
imp 5814 89
imp 5815 89
imp 3371 5816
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
imp 5830 600
imp 5831 89
imp 5832 89
imp 284 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 269 5841
all 5842
imp 5843 89
imp 264 5844
imp 5845 89
imp 5846 89
imp 246 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
all 5858
all 5859
= 5338 3379
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 3377 5865
imp 5866 89
imp 5867 3486
imp 5868 89
imp 5869 89
imp 3371 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 600
imp 5885 89
imp 5886 89
imp 284 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 269 5895
all 5896
imp 5897 89
imp 264 5898
imp 5899 89
imp 5900 89
imp 246 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
all 5912
all 5913
all 5914
spec 3535 294 4526
spec 5915 333 5916
spec 5860 307 5917
spec 5798 265 5918
spec 5654 307 5919
* 978 285
* 5921 112
+ 127 5922
= 265 5923
s 325
* 5925 5
s 5926
= 248 5927
imp 5928 89
all 5929
imp 5930 89
* 1 5927
+ 5932 112
= 17 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5931 5938
imp 5939 89
= 7 433
imp 5941 89
all 5942
imp 5943 89
imp 4785 5609
imp 5945 89
imp 5946 89
imp 5490 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 600
imp 5962 89
imp 5963 89
imp 284 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5944 5972
all 5973
imp 5974 89
imp 5940 5975
imp 5976 89
imp 5977 89
imp 246 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
* 5 3032
s 5989
+ 5990 1
= 5991 376
imp 5992 89
all 5993
imp 5994 89
+ 381 5989
= 127 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5995 6001
imp 6002 89
imp 370 6003
imp 465 6004
all 6005
all 6006
imp 6007 485
imp 6008 89
imp 6009 89
imp 350 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 558
imp 6019 89
imp 6020 89
imp 5749 6021
imp 6022 89
imp 6023 89
imp 5329 6024
imp 6025 89
imp 6026 89
imp 5669 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 600
imp 6042 89
imp 6043 89
imp 284 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 269 6052
all 6053
imp 6054 89
imp 264 6055
imp 6056 89
imp 6057 89
imp 246 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 286 3604
imp 6070 89
all 6071
imp 6072 89
= 293 3040
imp 6073 6074
+ 3604 1
= 6076 285
imp 6077 89
all 6078
imp 6079 89
imp 6080 302
imp 6081 89
imp 6075 6082
imp 6083 89
+ 3605 1
= 6085 285
imp 6086 89
all 6087
imp 6088 89
imp 6089 331
= 334 4321
v n29
s 6092
= 169 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 390
all 6098
all 6099
s 5515
* 6101 5
s 6102
= 395 6103
imp 6104 89
all 6105
imp 6106 89
* 1 6103
+ 6108 265
= 17 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
imp 6116 89
imp 6100 6117
imp 6118 89
imp 6119 89
imp 350 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 505
imp 6129 89
imp 6130 89
imp 6091 6131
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
imp 6142 89
all 6143
imp 6144 89
imp 6073 6145
imp 6146 89
imp 6090 6147
imp 6148 89
imp 6149 3483
imp 6150 89
imp 6151 89
imp 5505 6152
imp 6153 89
imp 6154 89
imp 6084 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 600
imp 6170 89
imp 6171 89
imp 284 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 269 6180
all 6181
imp 6182 89
imp 264 6183
imp 6184 89
imp 6185 89
imp 246 6186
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
all 6197
imp 5684 3486
imp 6199 89
imp 6200 89
imp 3371 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 600
imp 6216 89
imp 6217 89
imp 284 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 269 6226
all 6227
imp 6228 89
imp 264 6229
imp 6230 89
imp 6231 89
imp 246 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
all 6243
all 6244
= 5523 3379
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 3377 6250
imp 6251 89
imp 6252 3486
imp 6253 89
imp 6254 89
imp 3371 6255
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
imp 6266 89
all 6267
imp 6268 89
imp 6269 600
imp 6270 89
imp 6271 89
imp 284 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 269 6280
all 6281
imp 6282 89
imp 264 6283
imp 6284 89
imp 6285 89
imp 246 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
all 6297
all 6298
all 6299
spec 3535 333 4526
spec 6300 762 6301
spec 6245 978 6302
spec 6198 292 6303
spec 6069 978 6304
* 763 461
* 6306 127
+ 265 6307
= 292 6308
+ 6308 1
= 1862 6310
* 846 762
* 6312 265
+ 292 6313
+ 6314 1
= 286 6315
= 285 6314
imp 6316 6317
= 2839 8
= 461 5
imp 6319 6320
all 6321
spec 40 292 4526
spec 6322 6308 6323
spec 6318 1 6324
+ 285 5
= 6326 1
* 6306 17
+ 1554 6328
+ 292 17
* 6312 112
+ 6330 6331
= 6332 1
* 6306 112
+ 1 6334
+ 265 6335
+ 6336 6328
* 6312 127
+ 5 6338
+ 292 6339
+ 6340 6331
= 6341 1
+ 112 17
* 6306 6343
+ 265 6344
+ 6345 1
* 6312 1
+ 292 6347
+ 6348 5
+ 6314 5
= 6349 6350
= 1 1264
= 1 265
refl 127
law 6354
subst 6353 127 6343 4526 6355
refl 6343
law 6357
subst 6352 6343 127 6356 6358
refl 6310
law 6360
subst 6351 127 6343 6359 6361
* 17 461
* 461 762
* 17 6364
* 112 461
* 112 6364
+ 6367 265
+ 6366 6368
+ 6365 6369
+ 6363 6370
+ 1 6371
* 6312 1264
+ 292 6373
+ 6374 5
= 1 6375
= 6375 1
+ 6371 1
* 112 762
* 762 333
* 112 6380
* 127 762
* 127 6380
+ 6383 292
+ 6382 6384
+ 6381 6385
+ 6379 6386
+ 6387 5
= 6388 1
+ 1 6370
+ 6363 6390
+ 6379 8
+ 6379 1
+ 5 6393
= 6392 6394
* 127 333
+ 6396 8
+ 6396 1
+ 5 6398
= 6397 6399
all 6400
spec 34 6363 4526
spec 6401 1 6402
spec 6395 6370 6403
+ 6370 1
+ 6363 6405
+ 6386 5
+ 6379 6407
= 6408 6393
= 6407 1
+ 1 6369
+ 6365 6411
+ 6381 8
+ 6381 1
+ 5 6414
= 6413 6415
* 333 294
* 127 6417
+ 6418 8
+ 6418 1
+ 5 6420
= 6419 6421
all 6422
spec 34 6365 4526
spec 6423 1 6424
spec 6416 6369 6425
+ 6369 1
+ 6365 6427
+ 6385 5
+ 6381 6429
= 6430 6414
= 6429 1
+ 1 6368
+ 6366 6433
+ 6382 8
+ 6382 1
+ 5 6436
= 6435 6437
* 265 333
+ 6439 8
+ 6439 1
+ 5 6441
= 6440 6442
all 6443
spec 34 6366 4526
spec 6444 1 6445
spec 6438 6368 6446
+ 6368 1
+ 6366 6448
+ 6384 5
+ 6382 6450
= 6451 6436
= 6450 1
+ 6367 4629
+ 6383 8
+ 6383 1
+ 5 6456
= 6455 6457
* 265 6417
+ 6459 8
+ 6459 1
+ 5 6461
= 6460 6462
all 6463
spec 34 6367 4526
spec 6464 1 6465
spec 6458 265 6466
+ 6367 4628
+ 292 5
+ 6383 6469
= 6470 6456
+ 1 292
= 1862 6472
spec 15 265 4526
spec 6473 1 6474
refl 6468
law 6476
subst 6471 4628 4629 6475 6477
+ 6384 1
+ 6383 1862
= 6479 6480
+ 6459 5
+ 6482 1
= 6483 6460
all 6484
spec 23 6367 4526
spec 6485 265 6486
spec 6481 1 6487
subst 6453 6468 6454 6478 6488
subst 6453 6454 6433 6467 6489
refl 6449
law 6491
subst 6452 6448 6433 6490 6492
+ 6385 1
+ 6382 6479
= 6494 6495
+ 6439 5
+ 6497 1
= 6498 6440
all 6499
spec 23 6366 4526
spec 6500 6368 6501
spec 6496 1 6502
subst 6432 6449 6434 6493 6503
subst 6432 6434 6411 6447 6504
refl 6428
law 6506
subst 6431 6427 6411 6505 6507
+ 6386 1
+ 6381 6494
= 6509 6510
+ 6418 5
+ 6512 1
= 6513 6419
all 6514
spec 23 6365 4526
spec 6515 6369 6516
spec 6511 1 6517
subst 6410 6428 6412 6508 6518
subst 6410 6412 6390 6426 6519
refl 6406
law 6521
subst 6409 6405 6390 6520 6522
+ 6387 1
+ 6379 6509
= 6524 6525
+ 6396 5
+ 6527 1
= 6528 6397
all 6529
spec 23 6363 4526
spec 6530 6370 6531
spec 6526 1 6532
subst 6389 6406 6391 6523 6533
subst 6389 6391 6372 6404 6534
= 6375 13
= 6374 1
+ 6366 6367
+ 6365 6538
+ 6363 6539
+ 265 6540
+ 6382 6383
+ 6381 6542
+ 6379 6543
+ 292 6544
= 6545 1
+ 265 6539
+ 6363 6547
+ 292 6543
+ 6379 6549
= 6550 6393
= 6549 1
+ 265 6538
+ 6365 6553
+ 292 6542
+ 6381 6555
= 6556 6414
= 6555 1
+ 265 6367
+ 6366 6559
+ 292 6383
+ 6382 6561
= 6562 6436
spec 6473 6367 6474
refl 6560
law 6565
subst 6563 6559 6368 6564 6566
+ 292 6436
+ 6382 1862
= 6568 6569
+ 285 8
+ 5 286
= 6571 6572
all 6573
spec 34 265 4526
spec 6574 6366 6575
spec 6570 6367 6576
subst 6558 6560 6369 6567 6577
refl 6554
law 6579
subst 6557 6553 6369 6578 6580
+ 292 6414
+ 6381 1862
= 6582 6583
spec 6574 6365 6575
spec 6584 6538 6585
subst 6552 6554 6370 6581 6586
refl 6548
law 6588
subst 6551 6547 6370 6587 6589
+ 292 6393
+ 6379 1862
= 6591 6592
spec 6574 6363 6575
spec 6593 6539 6594
subst 6546 6548 6371 6590 6595
= 6374 1862
= 6373 1
+ 461 6364
+ 17 112
* 6599 6600
+ 762 6380
+ 112 127
* 6602 6603
= 6604 1
+ 6363 6366
+ 6365 6367
+ 6606 6607
+ 6379 6382
+ 6381 6383
+ 6609 6610
= 6611 1
+ 6366 6607
+ 6363 6613
+ 6382 6610
+ 6379 6615
= 6616 6393
+ 6382 6414
+ 6381 6436
= 6618 6619
spec 6444 6365 6445
spec 6620 6367 6621
refl 6614
law 6623
subst 6617 6613 6539 6622 6624
+ 6609 1
+ 6379 6436
= 6626 6627
spec 6530 6366 6531
spec 6628 6607 6629
subst 6612 6614 6540 6625 6630
* 461 6600
* 6364 6600
+ 6632 6633
* 762 6603
* 6380 6603
+ 6635 6636
= 6637 1
+ 6606 6633
+ 6609 6636
= 6640 6626
= 6636 1
* 6364 17
* 6364 112
+ 6643 6644
* 6380 112
* 6380 127
+ 6646 6647
= 6648 1
+ 6365 6644
+ 6381 6647
= 6651 6414
= 6647 1
* 461 6379
* 762 6396
= 6655 1
* 6366 762
* 6382 1
* 762 1
* 127 6659
= 6658 6660
* 265 5
* 6662 1
* 265 59
= 6663 6664
all 6665
spec 86 112 4526
spec 6666 461 6667
spec 6661 762 6668
* 461 112
* 6670 762
* 762 127
* 6672 333
* 1 333
= 6673 6674
* 1 762
= 6659 6676
spec 66 461 4526
spec 6677 112 6678
refl 6671
law 6680
subst 6675 6670 6366 6679 6681
= 1 6673
* 6672 1
* 127 1
* 762 6685
= 6684 6686
* 333 5
* 6688 1
* 333 59
= 6689 6690
all 6691
spec 86 461 4526
spec 6692 112 6693
spec 6687 762 6694
subst 6683 6671 6654 6695 6681
subst 6656 6671 6657 6682 6696
subst 6656 6657 6367 6669 6697
* 762 112
* 461 6699
* 333 127
* 762 6701
= 6702 6659
* 333 1
= 6704 6674
spec 66 762 4526
spec 6705 112 6706
refl 6700
law 6708
subst 6703 6699 6379 6707 6709
* 6380 1
* 762 6704
= 6711 6712
spec 6692 762 6693
spec 6713 112 6714
subst 6653 6700 6654 6710 6715
subst 6653 6654 6367 6698 6716
refl 6650
law 6718
subst 6652 6644 6367 6717 6719
+ 1 6647
= 6648 6721
= 6646 1
* 17 762
* 461 6724
* 112 333
* 762 6726
= 6727 1
* 6363 762
* 6379 1
* 112 6659
= 6730 6731
* 127 5
* 6733 1
* 127 59
= 6734 6735
all 6736
spec 86 17 4526
spec 6737 461 6738
spec 6732 762 6739
* 461 17
* 6741 762
* 6699 333
= 6743 6674
spec 6677 17 6678
refl 6742
law 6746
subst 6744 6741 6363 6745 6747
= 1 6743
* 6699 1
* 762 1395
= 6750 6751
spec 6692 17 6693
spec 6752 762 6753
subst 6749 6742 6725 6754 6747
subst 6728 6742 6729 6748 6755
subst 6728 6729 6365 6740 6756
* 762 17
* 461 6758
* 333 112
* 762 6760
= 6761 6659
spec 6705 17 6706
refl 6759
law 6764
subst 6762 6758 6724 6763 6765
spec 6713 17 6714
subst 6723 6759 6725 6766 6767
subst 6723 6725 6365 6757 6768
refl 6645
law 6770
subst 6722 6643 6365 6769 6771
subst 6649 6650 6607 6720 6772
* 6380 113
+ 6646 6711
= 6774 6775
* 6417 8
* 6417 5
* 6417 1
+ 6778 6779
= 6777 6780
all 6781
spec 74 6364 4526
spec 6782 17 6783
spec 6776 112 6784
subst 6642 6645 6607 6773 6785
refl 6639
law 6787
subst 6641 6633 6607 6786 6788
+ 1 6636
= 6637 6790
= 6635 1
+ 6741 6670
+ 6699 6672
= 6794 1
+ 6363 6670
+ 6379 6672
= 6797 6393
refl 6796
law 6799
subst 6798 6670 6366 6679 6800
+ 1 6672
= 6794 6802
refl 6793
law 6804
subst 6803 6741 6363 6745 6805
subst 6795 6796 6606 6801 6806
* 762 113
+ 6699 6659
= 6808 6809
* 333 8
+ 6688 6704
= 6811 6812
all 6813
spec 74 461 4526
spec 6814 17 6815
spec 6810 112 6816
subst 6792 6793 6606 6807 6817
refl 6634
law 6819
subst 6791 6632 6606 6818 6820
subst 6638 6639 6608 6789 6821
* 6602 1
+ 6659 6711
= 6823 6824
+ 333 5
* 6826 1
+ 6704 59
= 6827 6828
all 6829
spec 80 461 4526
spec 6830 6364 6831
spec 6825 6600 6832
subst 6605 6634 6608 6822 6833
subst 6605 6608 6540 6631 6834
* 6599 6343
* 6602 1264
= 6837 6823
+ 1 127
= 128 6839
spec 15 112 4526
spec 6840 17 6841
refl 6836
law 6843
subst 6838 6343 6600 6842 6844
* 1 1264
= 6373 6846
= 6312 1
+ 51 762
* 6849 461
+ 51 333
* 6851 762
= 6852 1
* 51 461
* 762 461
+ 6854 6855
* 51 762
* 333 762
+ 6857 6858
= 6859 1
+ 461 6855
+ 762 6858
= 6862 3173
spec 6705 461 6706
refl 6861
law 6865
subst 6863 6855 6364 6864 6866
+ 1 6858
= 6859 6868
spec 56 461 4526
refl 6856
law 6871
subst 6869 6854 461 6870 6872
subst 6860 6861 6599 6867 6873
* 6851 1
+ 55 6704
= 6875 6876
spec 4619 762 4620
spec 6877 461 6878
subst 6853 6856 6599 6874 6879
= 6312 6676
= 846 1
+ 762 51
+ 333 1
+ 1 333
= 6884 6885
spec 15 762 4526
spec 6886 51 6887
+ 333 51
= 1 6889
= 6889 1
+ 762 0
s 6892
+ 333 0
s 6894
= 6895 193
add0 762
law 6897
refl 6893
law 6899
subst 6896 6892 762 6898 6900
addS 762 0
law 6902
subst 6891 6893 763 6901 6903
refl 6883
law 6905
subst 6890 6883 763 6904 6906
subst 6882 6883 6849 6888 6907
refl 6306
law 6909
subst 6881 763 6849 6908 6910
subst 6848 6850 6599 6880 6911
refl 6344
law 6913
subst 6847 6306 6599 6912 6914
subst 6598 6836 6601 6845 6915
subst 6598 6601 6540 6835 6916
refl 6345
law 6918
subst 6597 6344 6540 6917 6919
subst 6537 6541 6371 6596 6920
refl 6346
law 6922
subst 6536 6345 6371 6921 6923
subst 6377 6378 6372 6535 6924
subst 6376 6346 6372 6925 6923
+ 6363 6365
+ 6411 6927
+ 5 6385
+ 6379 6381
+ 6929 6930
= 6931 1
+ 6369 6927
+ 1 6933
+ 6385 6930
+ 5 6935
= 6936 8
= 6935 1
+ 6365 6368
+ 6363 6939
+ 6366 6940
+ 6381 6384
+ 6379 6942
+ 6382 6943
= 6944 1
+ 6366 6939
+ 6363 6946
+ 6382 6942
+ 6379 6948
= 6949 6393
spec 6620 6368 6621
refl 6947
law 6952
subst 6950 6946 6370 6951 6953
+ 6382 6393
= 6955 6627
spec 6444 6363 6445
spec 6956 6939 6957
subst 6945 6947 6371 6954 6958
+ 6368 6927
+ 6366 6960
+ 6384 6930
+ 6382 6962
= 6963 6436
= 6962 1
+ 6365 265
+ 6363 6966
+ 6367 6967
+ 6381 292
+ 6379 6969
+ 6383 6970
= 6971 1
+ 6367 6966
+ 6363 6973
+ 6383 6969
+ 6379 6975
= 6976 6393
+ 6383 6414
+ 6381 6456
= 6978 6979
spec 6464 6365 6465
spec 6980 265 6981
refl 6974
law 6983
subst 6977 6973 6939 6982 6984
+ 6383 6393
+ 6379 6456
= 6986 6987
spec 6464 6363 6465
spec 6988 6966 6989
subst 6972 6974 6940 6985 6990
+ 265 6927
+ 6367 6992
+ 292 6930
+ 6383 6994
= 6995 6456
= 6994 1
+ 265 6365
+ 6363 6998
+ 292 6381
+ 6379 7000
= 7001 6393
spec 6473 6365 6474
refl 6999
law 7004
subst 7002 6998 6966 7003 7005
spec 6593 6365 6594
subst 6997 6999 6967 7006 7007
refl 6993
law 7009
subst 6996 6992 6967 7008 7010
spec 6481 6927 6487
subst 6965 6993 6968 7011 7012
subst 6965 6968 6940 6991 7013
refl 6961
law 7015
subst 6964 6960 6940 7014 7016
spec 6496 6927 6502
subst 6938 6961 6941 7017 7018
subst 6938 6941 6371 6959 7019
refl 6934
law 7021
subst 6937 6933 6371 7020 7022
+ 6929 1
+ 5 6494
= 7024 7025
spec 23 1 4526
spec 22 6369 7027
spec 7026 6927 7028
subst 6932 6934 6372 7023 7029
+ 6411 6328
+ 6929 6331
= 7032 7024
= 6331 1
* 6599 17
* 6602 112
= 7036 1
+ 6741 6643
+ 6699 6646
= 7039 1
+ 6363 6643
+ 6379 6646
= 7042 6393
refl 7041
law 7044
subst 7043 6643 6365 6769 7045
+ 1 6646
= 7039 7047
refl 7038
law 7049
subst 7048 6741 6363 6745 7050
subst 7040 7041 6927 7046 7051
spec 6825 17 6832
subst 7037 7038 6927 7052 7053
* 1 112
= 6331 7055
refl 6328
law 7057
subst 7056 6306 6599 6912 7058
subst 7034 7035 6927 7054 7059
refl 7031
law 7061
subst 7033 6328 6927 7060 7062
+ 1 6331
= 6341 7064
= 6340 1
+ 1 6538
+ 265 7067
+ 5 6542
+ 292 7069
= 7070 1
+ 1 6553
+ 5 6555
= 7073 8
refl 7072
law 7075
subst 7074 6553 6369 6578 7076
+ 292 8
+ 5 1862
= 7078 7079
spec 6574 1 6575
spec 7080 6538 7081
subst 7071 7072 6411 7077 7082
= 6340 1862
= 6339 8
= 6338 1
* 6599 112
* 6602 127
= 7088 1
+ 6670 6644
+ 6672 6647
= 7091 1
+ 6366 6644
+ 6382 6647
= 7094 6436
refl 7093
law 7096
subst 7095 6644 6367 6717 7097
= 7091 6721
refl 7090
law 7100
subst 7099 6670 6366 6679 7101
subst 7092 7093 6538 7098 7102
spec 6825 112 6832
subst 7089 7090 6538 7103 7104
= 6338 4624
refl 6334
law 7107
subst 7106 6306 6599 6912 7108
subst 7086 7087 6538 7105 7109
refl 6335
law 7111
subst 7085 6334 6538 7110 7112
refl 6336
law 7114
subst 7084 6335 7067 7113 7115
subst 7066 7068 6411 7083 7116
refl 6337
law 7118
subst 7065 6336 6411 7117 7119
subst 6342 7031 6928 7063 7120
subst 6342 6928 6372 7030 7121
subst 6342 6372 6346 6926 7122
subst 6342 6346 6310 6362 7123
+ 1862 6331
= 7125 6341
+ 469 1
= 7127 848
imp 7128 89
all 7129
imp 7130 89
+ 853 292
= 17 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
= 7 294
imp 7140 89
all 7141
imp 7142 89
imp 7143 5230
all 7144
imp 7145 89
imp 7139 7146
imp 7147 89
imp 7148 89
imp 246 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
= 432 5927
imp 7158 89
all 7159
imp 7160 89
+ 5932 127
= 17 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 5944 5637
all 7170
imp 7171 89
imp 7169 7172
imp 7173 89
imp 7174 89
imp 246 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
s 433
* 7184 5
s 7185
= 395 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 265
= 17 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
= 7 2878
imp 7200 89
all 7201
imp 7202 89
imp 5684 6024
imp 7204 89
imp 7205 89
imp 5669 7206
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
imp 7220 600
imp 7221 89
imp 7222 89
imp 284 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7203 7231
all 7232
imp 7233 89
imp 7199 7234
imp 7235 89
imp 7236 89
imp 246 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
= 432 7186
imp 7246 89
all 7247
imp 7248 89
+ 7191 127
= 17 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
imp 7203 6052
all 7258
imp 7259 89
imp 7257 7260
imp 7261 89
imp 7262 89
imp 246 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
= 7 287
imp 7272 89
all 7273
imp 7274 89
imp 355 758
all 7276
all 7277
= 248 399
imp 7279 89
all 7280
imp 7281 89
+ 404 112
= 17 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7282 7288
imp 7289 89
imp 7290 89
imp 7278 7291
imp 7292 89
imp 7293 89
imp 350 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 600
imp 7303 89
imp 7304 89
imp 284 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7275 7313
all 7314
imp 7315 89
imp 5154 7316
imp 7317 89
imp 7318 89
imp 246 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
+ 5 6347
= 17 7328
imp 7327 7329
imp 7271 7330
imp 7245 7331
* 4037 5
s 7333
= 7127 7334
imp 7335 89
all 7336
imp 7337 89
* 1 7334
+ 7339 292
= 17 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
= 7 3211
imp 7348 89
all 7349
imp 7350 89
* 5 3595
s 7352
+ 7353 1
= 7354 376
imp 7355 89
all 7356
imp 7357 89
+ 381 7352
= 127 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
imp 370 7366
imp 465 7367
all 7368
all 7369
imp 7370 485
imp 7371 89
imp 7372 89
imp 350 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 558
imp 7382 89
imp 7383 89
imp 6149 7384
imp 7385 89
imp 7386 89
imp 5813 7387
imp 7388 89
imp 7389 89
imp 6084 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 600
imp 7405 89
imp 7406 89
imp 284 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7351 7415
all 7416
imp 7417 89
imp 7347 7418
imp 7419 89
imp 7420 89
imp 246 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
= 432 7334
imp 7430 89
all 7431
imp 7432 89
+ 7339 127
= 17 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
imp 5505 7387
imp 7442 89
imp 7443 89
imp 6084 7444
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
imp 7455 89
all 7456
imp 7457 89
imp 7458 600
imp 7459 89
imp 7460 89
imp 284 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7351 7469
all 7470
imp 7471 89
imp 7441 7472
imp 7473 89
imp 7474 89
imp 246 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
= 7 308
imp 7484 89
all 7485
imp 7486 89
imp 3398 758
all 7488
all 7489
= 248 3404
imp 7491 89
all 7492
imp 7493 89
+ 3409 112
= 17 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7494 7500
imp 7501 89
imp 7502 89
imp 7490 7503
imp 7504 89
imp 7505 89
imp 350 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 600
imp 7515 89
imp 7516 89
imp 284 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7487 7525
all 7526
imp 7527 89
imp 936 7528
imp 7529 89
imp 7530 89
imp 246 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
* 1077 333
* 7540 1
+ 5 7541
= 112 7542
imp 7539 7543
imp 7483 7544
imp 7429 7545
all 7546
* 3587 5
s 7548
= 395 7549
imp 7550 89
all 7551
imp 7552 89
* 1 7549
+ 7554 265
= 17 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7553 7560
imp 7561 89
= 7 4296
imp 7563 89
all 7564
imp 7565 89
= 286 4045
imp 7567 89
all 7568
imp 7569 89
= 293 3604
imp 7570 7571
+ 4045 1
= 7573 285
imp 7574 89
all 7575
imp 7576 89
imp 7577 302
imp 7578 89
imp 7572 7579
imp 7580 89
* 307 5523
s 7582
= 248 7583
imp 7584 89
all 7585
imp 7586 89
* 1 7583
+ 7588 112
= 5338 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7587 7594
imp 7595 89
+ 4329 1
= 7597 285
imp 7598 89
all 7599
imp 7600 89
imp 7601 331
= 334 5524
v n30
s 7604
= 169 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 390
all 7610
all 7611
s 5693
* 7613 5
s 7614
= 395 7615
imp 7616 89
all 7617
imp 7618 89
* 1 7615
+ 7620 265
= 17 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7619 7626
imp 7627 89
imp 7628 89
imp 7612 7629
imp 7630 89
imp 7631 89
imp 350 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 505
imp 7641 89
imp 7642 89
imp 7603 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7570 7657
imp 7658 89
imp 7602 7659
imp 7660 89
* 5 4320
s 7662
+ 7663 1
= 7664 376
imp 7665 89
all 7666
imp 7667 89
+ 381 7662
= 127 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7668 7674
imp 7675 89
imp 370 7676
imp 465 7677
all 7678
all 7679
imp 7680 485
imp 7681 89
imp 7682 89
imp 350 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 558
imp 7692 89
imp 7693 89
imp 7661 7694
imp 7695 89
imp 7696 89
imp 7596 7697
imp 7698 89
imp 7699 89
imp 7581 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 600
imp 7715 89
imp 7716 89
imp 284 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7566 7725
all 7726
imp 7727 89
imp 7562 7728
imp 7729 89
imp 7730 89
imp 246 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
= 432 7549
imp 7740 89
all 7741
imp 7742 89
+ 7554 127
= 17 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7743 7749
imp 7750 89
imp 5684 7697
imp 7752 89
imp 7753 89
imp 7581 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 600
imp 7769 89
imp 7770 89
imp 284 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7566 7779
all 7780
imp 7781 89
imp 7751 7782
imp 7783 89
imp 7784 89
imp 246 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
= 7 315
imp 7794 89
all 7795
imp 7796 89
imp 3036 758
all 7798
all 7799
= 248 3042
imp 7801 89
all 7802
imp 7803 89
+ 3047 112
= 17 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
imp 7812 89
imp 7800 7813
imp 7814 89
imp 7815 89
imp 350 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 600
imp 7825 89
imp 7826 89
imp 284 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7797 7835
all 7836
imp 7837 89
imp 3782 7838
imp 7839 89
imp 7840 89
imp 246 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
* 325 294
* 7850 1
+ 5 7851
= 17 7852
imp 7849 7853
imp 7793 7854
imp 7739 7855
all 7856
all 7857
spec 7858 5 4526
spec 7547 1 7859
spec 7332 112 7860
mp 7183 7861 4526
mp 5986 7862 4526
mp 7157 7863 4526
subst 4229 5 6335 7864 4537
subst 7126 6335 5 7865 7119
subst 6333 6337 6310 7124 7866
* 5 325
s 7868
+ 7869 1
= 7870 376
imp 7871 89
all 7872
imp 7873 89
+ 381 7868
= 127 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7874 7880
imp 7881 89
imp 370 7882
imp 918 7883
all 7884
all 7885
= 395 923
imp 7887 89
all 7888
imp 7889 89
+ 928 265
= 17 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7898 89
imp 7886 7899
imp 7900 89
imp 7901 89
imp 350 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
= 2863 5927
imp 7911 89
all 7912
imp 7913 89
+ 5932 461
= 17 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
* 5 3604
s 7923
+ 7924 1
= 7925 376
imp 7926 89
all 7927
imp 7928 89
+ 381 7923
= 127 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
imp 370 7937
imp 465 7938
all 7939
all 7940
imp 7941 485
imp 7942 89
imp 7943 89
imp 350 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 558
imp 7953 89
imp 7954 89
imp 5573 7955
imp 7956 89
imp 7957 89
imp 4785 7958
imp 7959 89
imp 7960 89
imp 5490 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 600
imp 7976 89
imp 7977 89
imp 284 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 5944 7986
all 7987
imp 7988 89
imp 7922 7989
imp 7990 89
imp 7991 89
imp 246 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
= 3197 5927
imp 8001 89
all 8002
imp 8003 89
+ 5932 762
= 17 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
imp 5505 7958
imp 8013 89
imp 8014 89
imp 5490 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 600
imp 8030 89
imp 8031 89
imp 284 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 5944 8040
all 8041
imp 8042 89
imp 8012 8043
imp 8044 89
imp 8045 89
imp 246 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
+ 846 1
= 8055 7186
imp 8056 89
all 8057
imp 8058 89
+ 7191 333
= 17 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
* 5 4045
s 8068
+ 8069 1
= 8070 376
imp 8071 89
all 8072
imp 8073 89
+ 381 8068
= 127 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 8074 8080
imp 8081 89
imp 370 8082
imp 465 8083
all 8084
all 8085
imp 8086 485
imp 8087 89
imp 8088 89
imp 350 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 558
imp 8098 89
imp 8099 89
imp 5749 8100
imp 8101 89
imp 8102 89
imp 5684 8103
imp 8104 89
imp 8105 89
imp 5669 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 600
imp 8121 89
imp 8122 89
imp 284 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 7203 8131
all 8132
imp 8133 89
imp 8067 8134
imp 8135 89
imp 8136 89
imp 246 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
= 3197 7186
imp 8146 89
all 8147
imp 8148 89
+ 7191 762
= 17 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 5329 8103
imp 8158 89
imp 8159 89
imp 5669 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 600
imp 8175 89
imp 8176 89
imp 284 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 7203 8185
all 8186
imp 8187 89
imp 8157 8188
imp 8189 89
imp 8190 89
imp 246 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
* 5 433
s 8200
+ 8201 1
= 8202 376
imp 8203 89
all 8204
imp 8205 89
+ 381 8200
= 127 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8206 8212
imp 8213 89
imp 370 8214
imp 428 8215
all 8216
all 8217
imp 8218 3783
imp 8219 89
imp 8220 89
imp 350 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
+ 6330 6347
= 6326 8230
imp 8229 8231
imp 8199 8232
imp 8145 8233
imp 7271 8234
imp 7245 8235
= 395 7334
imp 8237 89
all 8238
imp 8239 89
+ 7339 265
= 17 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8240 8246
imp 8247 89
imp 8248 7472
imp 8249 89
imp 8250 89
imp 246 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
= 1078 7334
imp 8260 89
all 8261
imp 8262 89
+ 7339 294
= 17 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8263 8269
imp 8270 89
* 5 3596
s 8272
+ 8273 1
= 8274 376
imp 8275 89
all 8276
imp 8277 89
+ 381 8272
= 127 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 8278 8284
imp 8285 89
imp 370 8286
imp 465 8287
all 8288
all 8289
imp 8290 485
imp 8291 89
imp 8292 89
imp 350 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 558
imp 8302 89
imp 8303 89
imp 6149 8304
imp 8305 89
imp 8306 89
imp 5813 8307
imp 8308 89
imp 8309 89
imp 6084 8310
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
imp 8321 89
all 8322
imp 8323 89
imp 8324 600
imp 8325 89
imp 8326 89
imp 284 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 7351 8335
all 8336
imp 8337 89
imp 8271 8338
imp 8339 89
imp 8340 89
imp 246 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 5505 8307
imp 8350 89
imp 8351 89
imp 6084 8352
imp 8353 89
imp 8354 89
all 8355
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
imp 8366 600
imp 8367 89
imp 8368 89
imp 284 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 7351 8377
all 8378
imp 8379 89
imp 7441 8380
imp 8381 89
imp 8382 89
imp 246 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
* 5 2878
s 8392
+ 8393 1
= 8394 376
imp 8395 89
all 8396
imp 8397 89
+ 381 8392
= 127 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 8398 8404
imp 8405 89
imp 370 8406
imp 2874 8407
all 8408
all 8409
imp 8410 5024
imp 8411 89
imp 8412 89
imp 350 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
+ 461 17
+ 5 112
+ 8423 7541
= 8422 8424
imp 8421 8425
imp 8391 8426
imp 8349 8427
imp 8259 8428
imp 7429 8429
all 8430
= 1855 7549
imp 8432 89
all 8433
imp 8434 89
+ 7554 285
= 17 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8435 8441
imp 8442 89
imp 8443 7728
imp 8444 89
imp 8445 89
imp 246 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
= 7127 7549
imp 8455 89
all 8456
imp 8457 89
+ 7554 292
= 17 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8458 8464
imp 8465 89
imp 8466 7782
imp 8467 89
imp 8468 89
imp 246 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
* 5 4321
s 8478
+ 8479 1
= 8480 376
imp 8481 89
all 8482
imp 8483 89
+ 381 8478
= 127 8485
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 8484 8490
imp 8491 89
imp 370 8492
imp 465 8493
all 8494
all 8495
imp 8496 485
imp 8497 89
imp 8498 89
imp 350 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 558
imp 8508 89
imp 8509 89
imp 7661 8510
imp 8511 89
imp 8512 89
imp 7596 8513
imp 8514 89
imp 8515 89
imp 7581 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 600
imp 8531 89
imp 8532 89
imp 284 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 7566 8541
all 8542
imp 8543 89
imp 7562 8544
imp 8545 89
imp 8546 89
imp 246 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 5684 8513
imp 8556 89
imp 8557 89
imp 7581 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 600
imp 8573 89
imp 8574 89
imp 284 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 7566 8583
all 8584
imp 8585 89
imp 7751 8586
imp 8587 89
imp 8588 89
imp 246 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
* 5 3211
s 8598
+ 8599 1
= 8600 376
imp 8601 89
all 8602
imp 8603 89
+ 381 8598
= 127 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8604 8610
imp 8611 89
imp 370 8612
imp 3207 8613
all 8614
all 8615
imp 8616 4920
imp 8617 89
imp 8618 89
imp 350 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
+ 5 127
+ 8628 7851
= 6600 8629
imp 8627 8630
imp 8597 8631
imp 8555 8632
imp 8477 8633
imp 8454 8634
all 8635
all 8636
* 4312 5
s 8638
= 2863 8639
imp 8640 89
all 8641
imp 8642 89
* 1 8639
+ 8644 461
= 17 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8643 8650
imp 8651 89
= 7 1094
imp 8653 89
all 8654
imp 8655 89
= 286 3596
imp 8657 89
all 8658
imp 8659 89
= 293 4045
imp 8660 8661
+ 3596 1
= 8663 285
imp 8664 89
all 8665
imp 8666 89
imp 8667 302
imp 8668 89
imp 8662 8669
imp 8670 89
* 307 5338
s 8672
= 248 8673
imp 8674 89
all 8675
imp 8676 89
* 1 8673
+ 8678 112
= 5514 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8677 8684
imp 8685 89
s 3596
+ 8687 1
= 8688 285
imp 8689 89
all 8690
imp 8691 89
imp 8692 331
= 334 5339
v n31
s 8695
= 169 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 390
all 8701
all 8702
s 6093
* 8704 5
s 8705
= 395 8706
imp 8707 89
all 8708
imp 8709 89
* 1 8706
+ 8711 265
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
imp 8719 89
imp 8703 8720
imp 8721 89
imp 8722 89
imp 350 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 505
imp 8732 89
imp 8733 89
imp 8694 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8660 8748
imp 8749 89
imp 8693 8750
imp 8751 89
* 5 5523
s 8753
+ 8754 1
= 8755 376
imp 8756 89
all 8757
imp 8758 89
+ 381 8753
= 127 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8759 8765
imp 8766 89
imp 370 8767
imp 465 8768
all 8769
all 8770
imp 8771 485
imp 8772 89
imp 8773 89
imp 350 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 558
imp 8783 89
imp 8784 89
imp 8752 8785
imp 8786 89
imp 8787 89
imp 8686 8788
imp 8789 89
imp 8790 89
imp 8671 8791
imp 8792 89
imp 8793 89
all 8794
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
imp 8805 600
imp 8806 89
imp 8807 89
imp 284 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8656 8816
all 8817
imp 8818 89
imp 8652 8819
imp 8820 89
imp 8821 89
imp 246 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
= 7127 8639
imp 8831 89
all 8832
imp 8833 89
+ 8644 292
= 17 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8834 8840
imp 8841 89
imp 5813 8788
imp 8843 89
imp 8844 89
imp 8671 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 600
imp 8860 89
imp 8861 89
imp 284 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8656 8870
all 8871
imp 8872 89
imp 8842 8873
imp 8874 89
imp 8875 89
imp 246 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
= 395 8639
imp 8885 89
all 8886
imp 8887 89
+ 8644 265
= 17 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8888 8894
imp 8895 89
* 5 5524
s 8897
+ 8898 1
= 8899 376
imp 8900 89
all 8901
imp 8902 89
+ 381 8897
= 127 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8903 8909
imp 8910 89
imp 370 8911
imp 465 8912
all 8913
all 8914
imp 8915 485
imp 8916 89
imp 8917 89
imp 350 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 558
imp 8927 89
imp 8928 89
imp 8752 8929
imp 8930 89
imp 8931 89
imp 8686 8932
imp 8933 89
imp 8934 89
imp 8671 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 600
imp 8950 89
imp 8951 89
imp 284 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8656 8960
all 8961
imp 8962 89
imp 8896 8963
imp 8964 89
imp 8965 89
imp 246 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
= 432 8639
imp 8975 89
all 8976
imp 8977 89
+ 8644 127
= 17 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8978 8984
imp 8985 89
imp 5813 8932
imp 8987 89
imp 8988 89
imp 8671 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 600
imp 9004 89
imp 9005 89
imp 284 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 8656 9014
all 9015
imp 9016 89
imp 8986 9017
imp 9018 89
imp 9019 89
imp 246 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
* 5 4296
s 9029
+ 9030 1
= 9031 376
imp 9032 89
all 9033
imp 9034 89
+ 381 9029
= 127 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9035 9041
imp 9042 89
imp 370 9043
imp 5068 9044
all 9045
all 9046
imp 9047 5087
imp 9048 89
imp 9049 89
imp 350 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
+ 5 265
* 433 287
* 9060 1
+ 9059 9061
= 6600 9062
imp 9058 9063
imp 9028 9064
imp 8974 9065
imp 8884 9066
imp 8830 9067
all 9068
all 9069
all 9070
s 1094
* 9072 5
s 9073
= 1855 9074
imp 9075 89
all 9076
imp 9077 89
* 1 9074
+ 9079 285
= 17 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9078 9085
imp 9086 89
= 7 397
imp 9088 89
all 9089
imp 9090 89
= 286 4321
imp 9092 89
all 9093
imp 9094 89
= 293 3596
imp 9095 9096
+ 4321 1
= 9098 285
imp 9099 89
all 9100
imp 9101 89
imp 9102 302
imp 9103 89
imp 9097 9104
imp 9105 89
* 307 5514
s 9107
= 248 9108
imp 9109 89
all 9110
imp 9111 89
* 1 9108
+ 9113 112
= 5692 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9112 9119
imp 9120 89
+ 5347 1
= 9122 285
imp 9123 89
all 9124
imp 9125 89
imp 9126 331
= 334 5515
v n32
s 9129
= 169 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 390
all 9135
all 9136
s 7605
* 9138 5
s 9139
= 395 9140
imp 9141 89
all 9142
imp 9143 89
* 1 9140
+ 9145 265
= 17 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
imp 9144 9151
imp 9152 89
imp 9153 89
imp 9137 9154
imp 9155 89
imp 9156 89
imp 350 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 505
imp 9166 89
imp 9167 89
imp 9128 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9095 9182
imp 9183 89
imp 9127 9184
imp 9185 89
* 5 5338
s 9187
+ 9188 1
= 9189 376
imp 9190 89
all 9191
imp 9192 89
+ 381 9187
= 127 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 370 9201
imp 465 9202
all 9203
all 9204
imp 9205 485
imp 9206 89
imp 9207 89
imp 350 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 558
imp 9217 89
imp 9218 89
imp 9186 9219
imp 9220 89
imp 9221 89
imp 9121 9222
imp 9223 89
imp 9224 89
imp 9106 9225
imp 9226 89
imp 9227 89
all 9228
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
imp 9239 600
imp 9240 89
imp 9241 89
imp 284 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9091 9250
all 9251
imp 9252 89
imp 9087 9253
imp 9254 89
imp 9255 89
imp 246 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
= 7127 9074
imp 9265 89
all 9266
imp 9267 89
+ 9079 292
= 17 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 9268 9274
imp 9275 89
imp 7596 9222
imp 9277 89
imp 9278 89
imp 9106 9279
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
imp 9290 89
all 9291
imp 9292 89
imp 9293 600
imp 9294 89
imp 9295 89
imp 284 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9091 9304
all 9305
imp 9306 89
imp 9276 9307
imp 9308 89
imp 9309 89
imp 246 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
= 395 9074
imp 9319 89
all 9320
imp 9321 89
+ 9079 265
= 17 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9322 9328
imp 9329 89
* 5 5339
s 9331
+ 9332 1
= 9333 376
imp 9334 89
all 9335
imp 9336 89
+ 381 9331
= 127 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9337 9343
imp 9344 89
imp 370 9345
imp 465 9346
all 9347
all 9348
imp 9349 485
imp 9350 89
imp 9351 89
imp 350 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 558
imp 9361 89
imp 9362 89
imp 9186 9363
imp 9364 89
imp 9365 89
imp 9121 9366
imp 9367 89
imp 9368 89
imp 9106 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 600
imp 9384 89
imp 9385 89
imp 284 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9091 9394
all 9395
imp 9396 89
imp 9330 9397
imp 9398 89
imp 9399 89
imp 246 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
= 432 9074
imp 9409 89
all 9410
imp 9411 89
+ 9079 127
= 17 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 9412 9418
imp 9419 89
imp 7596 9366
imp 9421 89
imp 9422 89
imp 9106 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 600
imp 9438 89
imp 9439 89
imp 284 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9091 9448
all 9449
imp 9450 89
imp 9420 9451
imp 9452 89
imp 9453 89
imp 246 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 1089 3845
all 9463
all 9464
imp 9465 5208
imp 9466 89
imp 9467 89
imp 350 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
* 2878 308
* 9477 1
+ 8628 9478
= 6600 9479
imp 9476 9480
imp 9462 9481
imp 9408 9482
imp 9318 9483
imp 9264 9484
all 9485
all 9486
all 9487
all 9488
* 5330 5
s 9490
= 1855 9491
imp 9492 89
all 9493
imp 9494 89
* 1 9491
+ 9496 285
= 17 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9495 9502
imp 9503 89
= 7 3402
imp 9505 89
all 9506
imp 9507 89
= 286 5524
imp 9509 89
all 9510
imp 9511 89
= 293 4321
imp 9512 9513
+ 5524 1
= 9515 285
imp 9516 89
all 9517
imp 9518 89
imp 9519 302
imp 9520 89
imp 9514 9521
imp 9522 89
* 307 5692
s 9524
= 248 9525
imp 9526 89
all 9527
imp 9528 89
* 1 9525
+ 9530 112
= 6092 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9529 9536
imp 9537 89
+ 5525 1
= 9539 285
imp 9540 89
all 9541
imp 9542 89
imp 9543 331
= 334 5693
v n33
s 9546
= 169 9547
imp 9548 89
all 9549
imp 9550 89
imp 9551 390
all 9552
all 9553
s 8696
* 9555 5
s 9556
= 395 9557
imp 9558 89
all 9559
imp 9560 89
* 1 9557
+ 9562 265
= 17 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9561 9568
imp 9569 89
imp 9570 89
imp 9554 9571
imp 9572 89
imp 9573 89
imp 350 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 505
imp 9583 89
imp 9584 89
imp 9545 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9512 9599
imp 9600 89
imp 9544 9601
imp 9602 89
* 5 1085
s 9604
+ 9605 1
= 9606 376
imp 9607 89
all 9608
imp 9609 89
+ 381 9604
= 127 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 9610 9616
imp 9617 89
imp 370 9618
imp 465 9619
all 9620
all 9621
imp 9622 485
imp 9623 89
imp 9624 89
imp 350 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 558
imp 9634 89
imp 9635 89
imp 9603 9636
imp 9637 89
imp 9638 89
imp 9538 9639
imp 9640 89
imp 9641 89
imp 9523 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 600
imp 9657 89
imp 9658 89
imp 284 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9508 9667
all 9668
imp 9669 89
imp 9504 9670
imp 9671 89
imp 9672 89
imp 246 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
= 7127 9491
imp 9682 89
all 9683
imp 9684 89
+ 9496 292
= 17 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
imp 8686 9639
imp 9694 89
imp 9695 89
imp 9523 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 9710 600
imp 9711 89
imp 9712 89
imp 284 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9508 9721
all 9722
imp 9723 89
imp 9693 9724
imp 9725 89
imp 9726 89
imp 246 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
= 395 9491
imp 9736 89
all 9737
imp 9738 89
+ 9496 265
= 17 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9739 9745
imp 9746 89
* 5 3402
s 9748
+ 9749 1
= 9750 376
imp 9751 89
all 9752
imp 9753 89
+ 381 9748
= 127 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9754 9760
imp 9761 89
imp 370 9762
imp 465 9763
all 9764
all 9765
imp 9766 485
imp 9767 89
imp 9768 89
imp 350 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 558
imp 9778 89
imp 9779 89
imp 9603 9780
imp 9781 89
imp 9782 89
imp 9538 9783
imp 9784 89
imp 9785 89
imp 9523 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 600
imp 9801 89
imp 9802 89
imp 284 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9508 9811
all 9812
imp 9813 89
imp 9747 9814
imp 9815 89
imp 9816 89
imp 246 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
= 432 9491
imp 9826 89
all 9827
imp 9828 89
+ 9496 127
= 17 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9829 9835
imp 9836 89
imp 8686 9783
imp 9838 89
imp 9839 89
imp 9523 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 600
imp 9855 89
imp 9856 89
imp 284 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9508 9865
all 9866
imp 9867 89
imp 9837 9868
imp 9869 89
imp 9870 89
imp 246 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 355 4972
all 9880
all 9881
imp 9882 7291
imp 9883 89
imp 9884 89
imp 350 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
* 3211 315
* 9894 1
+ 8628 9895
= 6600 9896
imp 9893 9897
imp 9879 9898
imp 9825 9899
imp 9735 9900
imp 9681 9901
all 9902
all 9903
all 9904
all 9905
all 9906
spec 9907 285 4526
spec 9489 5 9908
spec 9071 1 9909
spec 8637 292 9910
spec 8431 265 9911
spec 8236 17 9912
mp 7183 9913 4526
mp 5986 9914 4526
mp 8054 9915 4526
mp 8000 9916 4526
mp 7910 9917 4526
subst 6327 6329 6310 7867 9918
mp 6311 6325 9919
mp 6309 4526 9920
intro 9921
gen 9922
mp 5988 6305 9923
intro 9924
dne 9925
mp 5924 4526 9926
intro 9927
gen 9928
mp 5475 5920 9929
intro 9930
dne 9931
intro 9932
mp 1025 4526 4526
intro 9934
intro 9935
mp 4987 4526 9936
intro 9937
dne 9938
mp 1025 9933 9939
intro 9940
mp 4986 4526 4526
intro 9942
intro 9943
mp 4987 4526 9944
intro 9945
dne 9946
mp 4986 9941 9947
intro 9948
mp 4988 4526 4526
intro 9950
intro 9951
mp 4990 4526 9952
intro 9953
dne 9954
mp 4988 9949 9955
intro 9956
mp 4956 4526 4526
intro 9958
intro 9959
mp 4990 4526 9960
intro 9961
dne 9962
mp 4956 9957 9963
intro 9964
mp 4991 9965 4526
mp 5283 4526 9966
intro 9967
gen 9968
mp 4993 4526 9969
intro 9970
dne 9971
mp 5279 4526 9972
intro 9973
gen 9974
mp 4996 5275 9975
intro 9976
dne 9977
intro 9978
intro 9979
intro 9980
gen 9981
gen 9982
gen 9983
intro 9984
gen 9985
mp 3991 4900 9986
intro 9987
gen 9988
gen 9989
gen 9990
gen 9991
gen 9992
gen 9993
intro 9994
intro 9995
imp 838 3514
all 9997
imp 9998 89
imp 834 9999
imp 10000 89
imp 10001 89
imp 246 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 3531 10013
all 10014
* 5 335
s 10016
+ 10017 1
= 10018 376
imp 10019 89
all 10020
imp 10021 89
+ 381 10016
= 127 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 10022 10028
imp 10029 89
imp 370 10030
imp 465 10031
all 10032
all 10033
imp 10034 485
imp 10035 89
imp 10036 89
imp 350 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 558
imp 10046 89
imp 10047 89
imp 526 10048
imp 10049 89
imp 10050 89
imp 324 10051
imp 10052 89
imp 10053 89
imp 306 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 600
imp 10069 89
imp 10070 89
imp 284 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 738 10079
all 10080
imp 10081 89
imp 734 10082
imp 10083 89
imp 10084 89
imp 246 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
ind 3531
spec 10094 0 4526
imp 526 1175
imp 10099 89
imp 10100 89
imp 324 10101
imp 10102 89
imp 10103 89
imp 306 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 600
imp 10119 89
imp 10120 89
imp 284 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 738 10129
all 10130
imp 10131 89
imp 246 10132
imp 10133 89
imp 10134 89
imp 246 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 3386 1178
imp 10144 89
imp 10145 89
imp 1061 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 600
imp 10161 89
imp 10162 89
imp 284 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 738 10171
all 10172
imp 10173 89
imp 246 10174
imp 10175 89
imp 10176 89
imp 246 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
all 10185
= 2870 1069
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 1067 10191
imp 10192 89
imp 10193 1178
imp 10194 89
imp 10195 89
imp 1061 10196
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
imp 10207 89
all 10208
imp 10209 89
imp 10210 600
imp 10211 89
imp 10212 89
imp 284 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 738 10221
all 10222
imp 10223 89
imp 246 10224
imp 10225 89
imp 10226 89
imp 246 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
all 10235
all 10236
spec 1223 112 4526
spec 10237 17 10238
spec 10186 5 10239
spec 10143 1 10240
mp 1220 10098 10241
intro 10242
mp 10096 10097 10243
= 248 3316
imp 10245 89
all 10246
imp 10247 89
+ 3321 112
= 17 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10248 10254
imp 10255 89
imp 10256 3336
imp 10257 89
imp 10258 89
imp 246 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 3312 89
all 10271
= 1862 333
imp 10273 89
all 10274
imp 10275 89
= 1800 762
imp 10276 10277
= 6884 292
imp 10279 89
all 10280
imp 10281 89
imp 10282 302
imp 10283 89
imp 10278 10284
imp 10285 89
* 469 294
s 10287
= 248 10288
imp 10289 89
all 10290
imp 10291 89
* 1 10288
+ 10293 112
= 287 10294
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 10292 10299
imp 10300 89
= 8055 292
imp 10302 89
all 10303
imp 10304 89
imp 10305 331
= 1867 308
imp 5068 390
all 10308
all 10309
= 395 5073
imp 10311 89
all 10312
imp 10313 89
+ 5078 265
= 17 10315
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 10314 10320
imp 10321 89
imp 10322 89
imp 10310 10323
imp 10324 89
imp 10325 89
imp 350 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 2908
imp 10335 89
imp 10336 89
imp 10307 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10276 10351
imp 10352 89
imp 10306 10353
imp 10354 89
* 5 308
s 10356
+ 10357 1
= 10358 376
imp 10359 89
all 10360
imp 10361 89
+ 381 10356
= 127 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10362 10368
imp 10369 89
imp 370 10370
imp 465 10371
all 10372
all 10373
imp 10374 485
imp 10375 89
imp 10376 89
imp 350 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 558
imp 10386 89
imp 10387 89
imp 10355 10388
imp 10389 89
imp 10390 89
imp 10301 10391
imp 10392 89
imp 10393 89
imp 10286 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
= 1862 294
imp 10412 89
all 10413
imp 10414 89
= 1800 333
imp 10415 10416
= 1053 292
imp 10418 89
all 10419
imp 10420 89
imp 10421 302
imp 10422 89
imp 10417 10423
imp 10424 89
* 469 287
s 10426
= 248 10427
imp 10428 89
all 10429
imp 10430 89
* 1 10427
+ 10432 112
= 308 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 10431 10438
imp 10439 89
= 1078 292
imp 10441 89
all 10442
imp 10443 89
imp 10444 331
= 1867 315
imp 1121 2908
imp 10447 89
imp 10448 89
imp 10446 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10415 10463
imp 10464 89
imp 10445 10465
imp 10466 89
imp 10467 2962
imp 10468 89
imp 10469 89
imp 10440 10470
imp 10471 89
imp 10472 89
imp 10425 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
all 10490
* 469 308
s 10492
= 248 10493
imp 10494 89
all 10495
imp 10496 89
* 1 10493
+ 10498 112
= 315 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10497 10504
imp 10505 89
imp 10506 2965
imp 10507 89
imp 10508 89
imp 2847 10509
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
imp 10523 89
all 10524
imp 10525 89
all 10526
all 10527
= 335 2855
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 2853 10533
imp 10534 89
imp 10535 2965
imp 10536 89
imp 10537 89
imp 2847 10538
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
imp 10552 89
all 10553
imp 10554 89
all 10555
all 10556
all 10557
spec 2989 265 4526
spec 10558 127 10559
spec 10528 112 10560
spec 10491 17 10561
spec 10411 5 10562
= 286 335
imp 10564 89
all 10565
imp 10566 89
= 293 315
imp 10567 10568
+ 335 1
= 10570 285
imp 10571 89
all 10572
imp 10573 89
imp 10574 302
imp 10575 89
imp 10569 10576
imp 10577 89
imp 3567 331
= 334 396
= 169 3595
imp 10581 89
all 10582
imp 10583 89
imp 10584 390
all 10585
all 10586
* 3604 5
s 10588
= 395 10589
imp 10590 89
all 10591
imp 10592 89
* 1 10589
+ 10594 265
= 17 10595
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 10593 10600
imp 10601 89
imp 10602 89
imp 10587 10603
imp 10604 89
imp 10605 89
imp 350 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 505
imp 10615 89
imp 10616 89
imp 10580 10617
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
imp 10567 10631
imp 10632 89
imp 10579 10633
imp 10634 89
* 5 396
s 10636
+ 10637 1
= 10638 376
imp 10639 89
all 10640
imp 10641 89
+ 381 10636
= 127 10643
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 10642 10648
imp 10649 89
imp 370 10650
imp 465 10651
all 10652
all 10653
imp 10654 485
imp 10655 89
imp 10656 89
imp 350 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 558
imp 10666 89
imp 10667 89
imp 10635 10668
imp 10669 89
imp 10670 89
imp 3725 10671
imp 10672 89
imp 10673 89
imp 10578 10674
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
imp 10685 89
all 10686
imp 10687 89
imp 10688 600
imp 10689 89
imp 10690 89
imp 284 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 3969 10699
all 10700
imp 10701 89
imp 3965 10702
imp 10703 89
imp 10704 89
imp 246 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
spec 10714 8 4526
= 395 471
imp 10718 89
all 10719
imp 10720 89
+ 476 265
= 17 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10721 10727
imp 10728 89
imp 914 10699
all 10730
imp 10731 89
imp 10729 10732
imp 10733 89
imp 10734 89
imp 246 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
= 2839 333
imp 10744 89
all 10745
imp 10746 89
= 2173 762
imp 10747 10748
= 6884 461
imp 10750 89
all 10751
imp 10752 89
imp 10753 302
imp 10754 89
imp 10749 10755
imp 10756 89
* 978 294
s 10758
= 248 10759
imp 10760 89
all 10761
imp 10762 89
* 1 10759
+ 10764 112
= 287 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 10763 10770
imp 10771 89
= 8055 461
imp 10773 89
all 10774
imp 10775 89
imp 10776 331
+ 294 112
= 10778 308
= 432 2880
imp 10780 89
all 10781
imp 10782 89
+ 2885 127
= 17 10784
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
imp 10783 10789
imp 10790 89
imp 10791 89
imp 2877 10792
imp 10793 89
imp 10794 89
imp 350 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 502
imp 10804 89
imp 10805 89
imp 10334 10806
imp 10807 89
imp 10808 89
imp 10779 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10747 10823
imp 10824 89
imp 10777 10825
imp 10826 89
imp 10827 10388
imp 10828 89
imp 10829 89
imp 10772 10830
imp 10831 89
imp 10832 89
imp 10757 10833
imp 10834 89
imp 10835 89
all 10836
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
s 1800
+ 10848 1
= 10849 3952
imp 10850 89
all 10851
imp 10852 89
+ 3957 1800
= 17 10854
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 10853 10859
imp 10860 89
imp 10861 10702
imp 10862 89
imp 10863 89
imp 246 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 10847 10872
imp 10743 10873
= 7 461
imp 10875 89
all 10876
imp 10877 89
= 286 2870
imp 10879 89
all 10880
imp 10881 89
= 293 335
imp 10882 10883
+ 2870 1
= 10885 285
imp 10886 89
all 10887
imp 10888 89
imp 10889 302
imp 10890 89
imp 10884 10891
imp 10892 89
imp 4307 331
= 334 1085
= 169 4320
imp 10896 89
all 10897
imp 10898 89
imp 10899 390
all 10900
all 10901
* 4045 5
s 10903
= 395 10904
imp 10905 89
all 10906
imp 10907 89
* 1 10904
+ 10909 265
= 17 10910
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10908 10915
imp 10916 89
imp 10917 89
imp 10902 10918
imp 10919 89
imp 10920 89
imp 350 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 505
imp 10930 89
imp 10931 89
imp 10895 10932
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
imp 10882 10946
imp 10947 89
imp 10894 10948
imp 10949 89
imp 10950 9636
imp 10951 89
imp 10952 89
imp 4036 10953
imp 10954 89
imp 10955 89
imp 10893 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 600
imp 10971 89
imp 10972 89
imp 284 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10878 10981
all 10982
imp 10983 89
imp 1314 10984
imp 10985 89
imp 10986 89
imp 246 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
= 3173 294
imp 10996 89
all 10997
imp 10998 89
+ 461 112
= 11000 333
imp 10999 11001
= 1053 762
imp 11003 89
all 11004
imp 11005 89
imp 11006 302
imp 11007 89
imp 11002 11008
imp 11009 89
* 763 287
s 11011
= 248 11012
imp 11013 89
all 11014
imp 11015 89
* 1 11012
+ 11017 112
= 308 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
imp 11016 11023
imp 11024 89
= 1078 762
imp 11026 89
all 11027
imp 11028 89
imp 11029 331
+ 287 112
= 11031 315
= 432 3213
imp 11033 89
all 11034
imp 11035 89
+ 3218 127
= 17 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11036 11042
imp 11043 89
imp 11044 89
imp 3210 11045
imp 11046 89
imp 11047 89
imp 350 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 502
imp 11057 89
imp 11058 89
imp 1121 11059
imp 11060 89
imp 11061 89
imp 11032 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 10999 11076
imp 11077 89
imp 11030 11078
imp 11079 89
imp 11080 1175
imp 11081 89
imp 11082 89
imp 11025 11083
imp 11084 89
imp 11085 89
imp 11010 11086
imp 11087 89
imp 11088 89
all 11089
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
= 3314 3994
imp 11101 89
all 11102
imp 11103 89
+ 3999 1264
= 17 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11104 11110
imp 11111 89
imp 4011 10981
all 11113
imp 11114 89
imp 11112 11115
imp 11116 89
imp 11117 89
imp 246 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11100 11126
imp 10995 11127
all 11128
= 286 1093
imp 11130 89
all 11131
imp 11132 89
= 293 2870
imp 11133 11134
+ 1093 1
= 11136 285
imp 11137 89
all 11138
imp 11139 89
imp 11140 302
imp 11141 89
imp 11135 11142
imp 11143 89
+ 1094 1
= 11145 285
imp 11146 89
all 11147
imp 11148 89
imp 11149 331
= 334 351
= 169 5523
imp 11152 89
all 11153
imp 11154 89
imp 11155 390
all 11156
all 11157
* 3596 5
s 11159
= 395 11160
imp 11161 89
all 11162
imp 11163 89
* 1 11160
+ 11165 265
= 17 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11164 11171
imp 11172 89
imp 11173 89
imp 11158 11174
imp 11175 89
imp 11176 89
imp 350 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 505
imp 11186 89
imp 11187 89
imp 11151 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11133 11202
imp 11203 89
imp 11150 11204
imp 11205 89
imp 11206 5428
imp 11207 89
imp 11208 89
imp 3586 11209
imp 11210 89
imp 11211 89
imp 11144 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 600
imp 11227 89
imp 11228 89
imp 284 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 2994 11237
all 11238
imp 11239 89
imp 2132 11240
imp 11241 89
imp 11242 89
imp 246 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 3333 11237
all 11252
imp 11253 89
imp 3329 11254
imp 11255 89
imp 11256 89
imp 246 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 10068 11265
imp 11251 11266
all 11267
all 11268
= 286 396
imp 11270 89
all 11271
imp 11272 89
= 293 1093
imp 11273 11274
+ 396 1
= 11276 285
imp 11277 89
all 11278
imp 11279 89
imp 11280 302
imp 11281 89
imp 11275 11282
imp 11283 89
imp 5310 331
= 334 3394
= 169 5338
imp 11287 89
all 11288
imp 11289 89
imp 11290 390
all 11291
all 11292
* 4321 5
s 11294
= 395 11295
imp 11296 89
all 11297
imp 11298 89
* 1 11295
+ 11300 265
= 17 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
imp 11299 11306
imp 11307 89
imp 11308 89
imp 11293 11309
imp 11310 89
imp 11311 89
imp 350 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 505
imp 11321 89
imp 11322 89
imp 11286 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11273 11337
imp 11338 89
imp 11285 11339
imp 11340 89
imp 11341 3121
imp 11342 89
imp 11343 89
imp 4725 11344
imp 11345 89
imp 11346 89
imp 11284 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 600
imp 11362 89
imp 11363 89
imp 284 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 2994 11372
all 11373
imp 11374 89
imp 2132 11375
imp 11376 89
imp 11377 89
imp 246 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 3450 3292
imp 11387 89
imp 11388 89
imp 3386 11389
imp 11390 89
imp 11391 89
imp 3371 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 3333 11372
all 11407
imp 11408 89
imp 3329 11409
imp 11410 89
imp 11411 89
imp 246 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11406 11420
imp 11386 11421
all 11422
all 11423
all 11424
imp 4785 3124
imp 11426 89
imp 11427 89
imp 3009 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 11442 600
imp 11443 89
imp 11444 89
imp 284 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 2994 11453
all 11454
imp 11455 89
imp 2132 11456
imp 11457 89
imp 11458 89
imp 246 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 3024 3295
imp 11468 89
imp 11469 89
imp 3181 11470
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
imp 3333 11453
all 11485
imp 11486 89
imp 3329 11487
imp 11488 89
imp 11489 89
imp 246 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11484 11498
imp 11467 11499
all 11500
all 11501
all 11502
all 11503
= 3032 3017
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
imp 3015 11509
imp 11510 89
imp 11511 3124
imp 11512 89
imp 11513 89
imp 3009 11514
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
imp 11525 89
all 11526
imp 11527 89
imp 11528 600
imp 11529 89
imp 11530 89
imp 284 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 2994 11539
all 11540
imp 11541 89
imp 2132 11542
imp 11543 89
imp 11544 89
imp 246 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
= 1093 3189
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 3187 11558
imp 11559 89
imp 11560 3295
imp 11561 89
imp 11562 89
imp 3181 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 3333 11539
all 11578
imp 11579 89
imp 3329 11580
imp 11581 89
imp 11582 89
imp 246 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11577 11591
imp 11553 11592
all 11593
all 11594
all 11595
all 11596
all 11597
spec 3355 292 4526
spec 11598 265 11599
spec 11504 127 11600
spec 11425 112 11601
spec 11269 17 11602
spec 11129 5 11603
spec 10874 1 11604
mp 3166 11605 4526
mp 3312 11606 4526
mp 3347 10717 11607
intro 11608
mp 10716 4526 11609
intro 11610
gen 11611
mp 10272 10563 11612
intro 11613
dne 11614
mp 10270 4526 11615
intro 11616
gen 11617
mp 3530 4526 11618
intro 11619
dne 11620
intro 11621
gen 11622
mp 10015 10244 11623
gen 11624
gen 11625
gen 11626
gen 11627
mp 3536 9996 11628
intro 11629
s 2377
+ 11631 1
= 11632 3952
imp 11633 89
all 11634
imp 11635 89
+ 3957 2377
= 17 11637
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 11636 11642
imp 11643 89
imp 11644 10702
imp 11645 89
imp 11646 89
imp 246 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
+ 292 265
s 11656
+ 11657 1
= 11658 3994
imp 11659 89
all 11660
imp 11661 89
+ 3999 11656
= 17 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11662 11668
imp 11669 89
imp 11670 11115
imp 11671 89
imp 11672 89
imp 246 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
= 169 763
imp 11682 89
all 11683
imp 11684 89
= 7 1475
imp 11686 89
all 11687
imp 11688 89
* 1 1475
+ 11690 5
= 292 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11689 11696
imp 11697 89
imp 11698 370
imp 11685 11699
all 11700
all 11701
imp 11702 89
imp 11670 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
= 169 846
imp 11711 89
all 11712
imp 11713 89
imp 1605 370
imp 11714 11715
all 11716
all 11717
imp 11718 89
imp 4241 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
= 762 1679
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 1677 11732
imp 11733 89
imp 11734 370
imp 1671 11735
all 11736
all 11737
imp 11738 89
imp 264 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
all 11747
all 11748
spec 1702 5 4526
spec 11749 1 11750
spec 1700 249 11751
spec 11727 6343 11752
+ 285 292
s 11754
+ 11755 1
= 11756 3539
imp 11757 89
all 11758
imp 11759 89
+ 3544 11754
= 17 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 11760 11766
imp 11767 89
imp 3556 11237
all 11769
imp 11770 89
imp 11768 11771
imp 11772 89
imp 11773 89
imp 246 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
+ 461 285
s 11783
+ 11784 1
= 11785 2613
imp 11786 89
all 11787
imp 11788 89
+ 2618 11783
= 17 11790
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
imp 11789 11795
imp 11796 89
= 7 846
imp 11798 89
all 11799
imp 11800 89
imp 11341 5606
imp 11802 89
imp 11803 89
imp 4725 11804
imp 11805 89
imp 11806 89
imp 11284 11807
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
imp 11818 89
all 11819
imp 11820 89
imp 11821 600
imp 11822 89
imp 11823 89
imp 284 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11801 11832
all 11833
imp 11834 89
imp 11797 11835
imp 11836 89
imp 11837 89
imp 246 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
= 112 239
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
imp 237 11851
imp 11852 89
= 112 11761
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 11760 11858
imp 11859 89
= 292 277
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 275 11865
imp 11866 89
= 292 592
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 590 11872
imp 11873 89
imp 11874 89
imp 11226 11875
imp 11876 89
imp 11877 89
imp 11867 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 3556 11886
all 11887
imp 11888 89
imp 11860 11889
imp 11890 89
imp 11891 89
imp 11853 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
spec 11844 5 4526
spec 11895 1 4526
s 4587
= 231 11900
imp 11901 89
all 11902
imp 11903 89
* 1 11900
+ 11905 0
= 127 11906
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 11904 11911
imp 11912 89
= 231 307
imp 11914 89
all 11915
imp 11916 89
= 231 978
imp 11918 89
all 11919
imp 11920 89
s 4590
= 7 11922
imp 11923 89
all 11924
imp 11925 89
* 1 11922
+ 11927 5
= 265 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 11926 11933
imp 11934 89
* 51 17
s 11936
= 7 11937
imp 11938 89
all 11939
imp 11940 89
* 1 11937
+ 11942 5
= 112 11943
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11941 11948
imp 11949 89
imp 11935 11950
imp 11921 11951
spec 11701 0 4526
spec 11952 0 11953
spec 1045 292 4526
mp 11917 11954 11955
mp 11913 11956 4526
mp 246 4526 11957
mp 11670 4526 4526
= 1 285
imp 11960 89
* 247 292
s 11962
= 169 11963
imp 11964 89
all 11965
imp 11966 89
* 1 11963
+ 11968 17
= 285 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
* 584 292
s 11977
= 583 11978
imp 11979 89
all 11980
imp 11981 89
* 1 11978
+ 11983 18
= 285 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11982 11989
imp 11990 89
imp 11991 89
imp 10970 11992
imp 11993 89
imp 11994 89
imp 11976 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
* 247 285
s 12003
= 169 12004
imp 12005 89
all 12006
imp 12007 89
* 1 12004
+ 12009 17
= 461 12010
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 12008 12015
imp 12016 89
* 584 285
s 12018
= 583 12019
imp 12020 89
all 12021
imp 12022 89
* 1 12019
+ 12024 18
= 461 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12023 12030
imp 12031 89
imp 12032 89
imp 11226 12033
imp 12034 89
imp 12035 89
imp 12017 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 4904 12044
spec 12045 1 4526
mp 10878 12046 4526
* 249 265
s 12048
= 169 12049
imp 12050 89
all 12051
imp 12052 89
* 1 12049
+ 12054 17
= 292 12055
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 12053 12060
imp 12061 89
= 2839 1093
imp 12063 89
all 12064
imp 12065 89
= 2173 2870
imp 12066 12067
= 11136 461
imp 12069 89
all 12070
imp 12071 89
imp 12072 302
imp 12073 89
imp 12068 12074
imp 12075 89
* 978 396
s 12077
= 248 12078
imp 12079 89
all 12080
imp 12081 89
* 1 12078
+ 12083 112
= 1085 12084
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 12082 12089
imp 12090 89
= 11145 461
imp 12092 89
all 12093
imp 12094 89
imp 12095 331
= 10778 351
imp 11185 10806
imp 12098 89
imp 12099 89
imp 12097 12100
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
imp 12066 12114
imp 12115 89
imp 12096 12116
imp 12117 89
imp 12118 5428
imp 12119 89
imp 12120 89
imp 12091 12121
imp 12122 89
imp 12123 89
imp 12076 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
* 819 265
s 12139
= 583 12140
imp 12141 89
all 12142
imp 12143 89
* 1 12140
+ 12145 18
= 292 12146
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 12144 12151
imp 12152 89
imp 12153 89
imp 12138 12154
imp 12155 89
imp 12156 89
imp 12062 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
* 394 292
s 12166
= 169 12167
imp 12168 89
all 12169
imp 12170 89
* 1 12167
+ 12172 17
= 285 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12171 12178
imp 12179 89
= 3173 396
imp 12181 89
all 12182
imp 12183 89
= 11000 1093
imp 12184 12185
= 11276 762
imp 12187 89
all 12188
imp 12189 89
imp 12190 302
imp 12191 89
imp 12186 12192
imp 12193 89
* 763 1085
s 12195
= 248 12196
imp 12197 89
all 12198
imp 12199 89
* 1 12196
+ 12201 112
= 351 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12200 12207
imp 12208 89
= 5306 762
imp 12210 89
all 12211
imp 12212 89
imp 12213 331
= 11031 3394
imp 11320 11059
imp 12216 89
imp 12217 89
imp 12215 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12184 12232
imp 12233 89
imp 12214 12234
imp 12235 89
imp 12236 5606
imp 12237 89
imp 12238 89
imp 12209 12239
imp 12240 89
imp 12241 89
imp 12194 12242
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
* 2334 292
s 12257
= 583 12258
imp 12259 89
all 12260
imp 12261 89
* 1 12258
+ 12263 18
= 285 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12262 12269
imp 12270 89
imp 12271 89
imp 12256 12272
imp 12273 89
imp 12274 89
imp 12180 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
= 248 12049
imp 12284 89
all 12285
imp 12286 89
+ 12054 112
= 292 12288
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
imp 12287 12293
imp 12294 89
s 135
+ 12296 1
= 12297 12140
imp 12298 89
all 12299
imp 12300 89
+ 12145 135
= 292 12302
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
imp 12301 12307
imp 12308 89
imp 12309 89
imp 12138 12310
imp 12311 89
imp 12312 89
imp 12295 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
spec 12281 5 4526
spec 12316 1 4526
= 248 846
imp 12321 89
all 12322
imp 12323 89
= 432 1077
imp 12325 89
all 12326
imp 12327 89
* 249 285
s 12329
= 7 12330
imp 12331 89
all 12332
imp 12333 89
* 1 12330
+ 12335 5
= 461 12336
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
imp 12334 12341
imp 12342 89
= 7 12049
imp 12344 89
all 12345
imp 12346 89
+ 12054 5
= 292 12348
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
imp 12347 12353
imp 12354 89
imp 12343 12355
imp 12328 12356
imp 2274 1719
all 12358
spec 12359 17 4526
spec 12357 5 12360
mp 12324 12361 4526
mp 11976 12362 4526
mp 284 4526 12363
mp 10970 4526 4526
+ 584 1
= 12366 846
imp 12367 89
all 12368
imp 12369 89
= 2663 1077
imp 12371 89
all 12372
imp 12373 89
* 819 285
s 12375
= 7 12376
imp 12377 89
all 12378
imp 12379 89
* 1 12376
+ 12381 5
= 461 12382
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 12380 12387
imp 12388 89
= 7 12140
imp 12390 89
all 12391
imp 12392 89
+ 12145 5
= 292 12394
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 12393 12399
imp 12400 89
imp 12389 12401
imp 12374 12402
spec 12359 168 4526
spec 12403 8 12404
= 248 333
imp 12406 89
all 12407
imp 12408 89
= 432 5
imp 12410 89
all 12411
imp 12412 89
= 2663 6
imp 12414 89
all 12415
imp 12416 89
imp 12413 12417
spec 175 168 4526
spec 12418 762 12419
mp 12409 12420 4526
mp 12370 12405 12421
mp 11991 12422 4526
mp 599 12365 12423
intro 12424
mp 10972 12364 12425
intro 12426
mp 10975 12320 12427
intro 12428
mp 12318 12319 12429
intro 12430
intro 12431
mp 11991 4526 4526
intro 12433
intro 12434
mp 11993 4526 12435
intro 12436
dne 12437
mp 11991 12432 12438
intro 12439
intro 12365
intro 12441
mp 11993 4526 12442
intro 12443
dne 12444
mp 10970 12440 12445
intro 12446
mp 11994 4526 4526
intro 12448
intro 12449
mp 11996 4526 12450
intro 12451
dne 12452
mp 11994 12447 12453
intro 12454
mp 11976 4526 4526
intro 12456
intro 12457
mp 11996 4526 12458
intro 12459
dne 12460
mp 11976 12455 12461
intro 12462
mp 11997 12463 4526
mp 12283 4526 12464
intro 12465
gen 12466
mp 11999 4526 12467
intro 12468
dne 12469
mp 12165 4526 12470
intro 12471
gen 12472
mp 12002 12047 12473
intro 12474
dne 12475
intro 12476
= 8 461
imp 12478 89
all 12479
imp 12480 89
spec 210 1 4526
spec 209 285 12482
spec 1409 1 4526
spec 1408 285 12484
mp 4011 12485 4526
mp 12481 12483 12486
mp 11961 12487 4526
mp 10878 12477 12488
mp 10981 4526 12489
intro 12490
= 169 1478
imp 12492 89
all 12493
imp 12494 89
* 1 1478
+ 12496 17
= 292 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12495 12502
imp 12503 89
* 584 265
s 12505
= 583 12506
imp 12507 89
all 12508
imp 12509 89
* 1 12506
+ 12511 18
= 292 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12510 12517
imp 12518 89
imp 12519 89
imp 11226 12520
imp 12521 89
imp 12522 89
imp 12504 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
subst 4541 1 285 4526 4561
* 763 112
s 12533
= 2863 12534
imp 12535 89
all 12536
imp 12537 89
* 1 12534
+ 12539 461
= 127 12540
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
imp 12538 12545
imp 12546 89
= 3363 335
imp 12548 89
all 12549
imp 12550 89
imp 12551 11032
= 10570 308
imp 12553 89
all 12554
imp 12555 89
imp 12556 302
imp 12557 89
imp 12552 12558
imp 12559 89
* 433 2870
s 12561
= 248 12562
imp 12563 89
all 12564
imp 12565 89
* 1 12562
+ 12567 112
= 1093 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 12566 12573
imp 12574 89
= 3563 308
imp 12576 89
all 12577
imp 12578 89
imp 12579 331
+ 2870 112
= 12581 396
= 432 3404
imp 12583 89
all 12584
imp 12585 89
+ 3409 127
= 17 12587
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 12586 12592
imp 12593 89
imp 12594 89
imp 3401 12595
imp 12596 89
imp 12597 89
imp 350 12598
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 12606 502
imp 12607 89
imp 12608 89
imp 10614 12609
imp 12610 89
imp 12611 89
imp 12582 12612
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
imp 12551 12626
imp 12627 89
imp 12580 12628
imp 12629 89
imp 12630 10668
imp 12631 89
imp 12632 89
imp 12575 12633
imp 12634 89
imp 12635 89
imp 12560 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
+ 461 5
s 12651
+ 12652 1
* 2611 112
s 12654
= 12653 12655
imp 12656 89
all 12657
imp 12658 89
* 1 12655
+ 12660 12651
= 127 12661
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 12659 12666
imp 12667 89
imp 12668 89
imp 12650 12669
imp 12670 89
imp 12671 89
imp 12547 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
* 846 127
s 12678
= 169 12679
imp 12680 89
all 12681
imp 12682 89
* 1 12679
+ 12684 17
= 265 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
imp 12683 12690
imp 12691 89
= 3001 2870
imp 12693 89
all 12694
imp 12695 89
+ 308 112
= 12697 335
imp 12696 12698
= 10885 315
imp 12700 89
all 12701
imp 12702 89
imp 12703 302
imp 12704 89
imp 12699 12705
imp 12706 89
* 2878 1093
s 12708
= 248 12709
imp 12710 89
all 12711
imp 12712 89
* 1 12709
+ 12714 112
= 396 12715
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
imp 12713 12720
imp 12721 89
= 4303 315
imp 12723 89
all 12724
imp 12725 89
imp 12726 331
+ 1093 112
= 12728 1085
= 432 3042
imp 12730 89
all 12731
imp 12732 89
+ 3047 127
= 17 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 12733 12739
imp 12740 89
imp 12741 89
imp 3039 12742
imp 12743 89
imp 12744 89
imp 350 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 502
imp 12754 89
imp 12755 89
imp 10929 12756
imp 12757 89
imp 12758 89
imp 12729 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12696 12773
imp 12774 89
imp 12727 12775
imp 12776 89
imp 12777 9636
imp 12778 89
imp 12779 89
imp 12722 12780
imp 12781 89
imp 12782 89
imp 12707 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
* 2278 127
s 12798
= 583 12799
imp 12800 89
all 12801
imp 12802 89
* 1 12799
+ 12804 18
= 265 12805
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
imp 12803 12810
imp 12811 89
imp 12812 89
imp 12797 12813
imp 12814 89
imp 12815 89
imp 12692 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
spec 12822 292 4526
* 978 17
s 12824
= 1855 12825
imp 12826 89
all 12827
imp 12828 89
* 1 12825
+ 12830 285
= 112 12831
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 12829 12836
imp 12837 89
= 297 315
imp 12839 89
all 12840
imp 12841 89
imp 12842 10779
= 3001 287
imp 12844 89
all 12845
imp 12846 89
imp 12847 302
imp 12848 89
imp 12843 12849
imp 12850 89
* 325 335
s 12852
= 248 12853
imp 12854 89
all 12855
imp 12856 89
* 1 12853
+ 12858 112
= 2870 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12857 12864
imp 12865 89
= 3025 287
imp 12867 89
all 12868
imp 12869 89
imp 12870 331
+ 335 112
= 12872 1093
= 432 399
imp 12874 89
all 12875
imp 12876 89
+ 404 127
= 17 12878
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 12877 12883
imp 12884 89
imp 12885 89
imp 393 12886
imp 12887 89
imp 12888 89
imp 350 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12897 502
imp 12898 89
imp 12899 89
imp 3067 12900
imp 12901 89
imp 12902 89
imp 12873 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12842 12917
imp 12918 89
imp 12871 12919
imp 12920 89
= 762 82
imp 12922 89
imp 3118 12923
imp 12924 89
imp 12925 89
imp 12921 12926
imp 12927 89
imp 12928 89
imp 12866 12929
imp 12930 89
imp 12931 89
imp 12851 12932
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
* 3537 17
s 12947
= 11756 12948
imp 12949 89
all 12950
imp 12951 89
* 1 12948
+ 12953 11754
= 112 12954
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
imp 12952 12959
imp 12960 89
imp 12961 89
imp 12946 12962
imp 12963 89
imp 12964 89
imp 12838 12965
imp 12966 89
spec 12675 265 4526
* 978 127
s 12969
= 1855 12970
imp 12971 89
all 12972
imp 12973 89
* 1 12970
+ 12975 285
= 265 12976
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
imp 12974 12981
imp 12982 89
= 2863 978
imp 12984 89
all 12985
imp 12986 89
= 3197 763
imp 12988 89
all 12989
imp 12990 89
* 763 265
s 12992
= 7 12993
imp 12994 89
all 12995
imp 12996 89
* 1 12993
+ 12998 5
= 292 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12997 13004
imp 13005 89
= 7 12534
imp 13007 89
all 13008
imp 13009 89
+ 12539 5
= 127 13011
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
imp 13010 13016
imp 13017 89
imp 13006 13018
imp 12991 13019
imp 1605 1733
imp 11714 13021
all 13022
spec 13023 285 4526
spec 13020 292 13024
spec 92 307 4526
mp 12987 13025 13026
mp 12983 13027 4526
mp 12838 4526 13028
mp 12946 4526 4526
mp 12961 13030 4526
intro 13031
mp 12964 13029 13032
intro 13033
mp 12967 12968 13034
intro 13035
mp 12677 12823 13036
intro 13037
subst 12531 285 1 12532 13038
mp 10981 4526 13039
intro 13040
mp 11961 12491 13041
intro 13042
dne 13043
intro 13044
gen 13045
mp 11114 11959 13046
intro 13047
mp 11672 11958 13048
intro 13049
mp 11675 11899 13050
intro 13051
mp 11897 11898 13052
intro 13053
intro 13054
mp 11702 4526 4526
intro 13056
intro 13057
mp 11704 4526 13058
intro 13059
dne 13060
mp 11702 13055 13061
intro 13062
intro 11959
intro 13064
mp 11704 4526 13065
intro 13066
dne 13067
mp 11670 13063 13068
intro 13069
mp 11705 13070 4526
mp 11846 4526 13071
intro 13072
gen 13073
mp 11707 4526 13074
intro 13075
dne 13076
mp 11782 4526 13077
intro 13078
gen 13079
mp 11710 11753 13080
intro 13081
dne 13082
intro 13083
mp 3154 4526 4526
intro 13085
intro 13086
mp 3156 4526 13087
intro 13088
dne 13089
mp 3154 13084 13090
intro 13091
mp 2132 4526 4526
intro 13093
intro 13094
mp 3156 4526 13095
intro 13096
dne 13097
mp 2132 13092 13098
intro 13099
mp 3157 4526 4526
intro 13101
intro 13102
mp 3159 4526 13103
intro 13104
dne 13105
mp 3157 13100 13106
intro 13107
mp 246 4526 4526
intro 13109
intro 13110
mp 3159 4526 13111
intro 13112
dne 13113
mp 246 13108 13114
intro 13115
mp 3160 13116 4526
mp 11681 4526 13117
intro 13118
gen 13119
mp 3162 4526 13120
intro 13121
dne 13122
mp 11655 4526 13123
intro 13124
gen 13125
mp 3165 4526 13126
intro 13127
dne 13128
intro 13129
intro 13130
gen 13131
gen 13132
gen 13133
gen 13134
gen 13135
gen 13136
gen 13137
mp 3356 11630 13138
intro 13139
= 25 127
imp 13141 89
all 13142
imp 13143 89
imp 13144 1418
= 128 17
imp 13146 89
all 13147
imp 13148 89
imp 13149 191
imp 13150 89
imp 13145 13151
imp 13152 89
imp 13153 89
all 13154
= 25 265
imp 13156 89
all 13157
imp 13158 89
imp 13159 1463
= 4628 17
imp 13161 89
all 13162
imp 13163 89
imp 13164 191
imp 13165 89
imp 13160 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
spec 1237 17 4526
spec 13171 1 13172
imp 10272 89
= 7 11963
imp 13175 89
all 13176
imp 13177 89
+ 11968 5
= 285 13179
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 13178 13184
imp 13185 89
imp 13186 89
all 13187
imp 1686 89
all 13189
imp 13190 89
= 762 363
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 361 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
all 13201
spec 1260 265 4526
spec 13202 127 13203
spec 13191 5 13204
imp 10847 89
all 13206
imp 13207 89
= 7127 127
imp 13209 89
all 13210
imp 13211 89
imp 13212 191
= 128 292
imp 13214 89
all 13215
imp 13216 89
imp 1895 7899
imp 13218 89
imp 13219 89
imp 350 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
imp 2235 2309
imp 13229 89
imp 13230 89
imp 13228 13231
imp 13232 89
imp 13233 89
imp 10748 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13217 13248
imp 13249 89
imp 13213 13250
imp 13251 89
imp 13252 89
all 13253
= 1855 17
imp 13255 89
all 13256
imp 13257 89
imp 13258 191
= 25 285
imp 13260 89
all 13261
imp 13262 89
imp 1892 2426
imp 13264 89
imp 13265 89
imp 10416 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13263 13280
imp 13281 89
imp 13259 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
spec 2731 127 4526
spec 13287 17 13288
imp 11100 89
all 13290
imp 13291 89
* 5 333
s 13293
+ 13294 1
= 13295 376
imp 13296 89
all 13297
imp 13298 89
+ 381 13293
= 127 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13299 13305
imp 13306 89
imp 370 13307
imp 465 13308
all 13309
all 13310
imp 13311 485
imp 13312 89
imp 13313 89
imp 350 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 1671 2945
all 13325
all 13326
imp 13327 1747
imp 13328 89
imp 13329 89
imp 350 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
spec 2831 127 4526
spec 13341 17 13342
= 6884 287
imp 13344 89
all 13345
imp 13346 89
imp 13347 2869
= 297 333
imp 13349 89
all 13350
imp 13351 89
imp 13352 302
imp 13353 89
imp 13348 13354
imp 13355 89
* 846 308
s 13357
= 248 13358
imp 13359 89
all 13360
imp 13361 89
* 1 13358
+ 13363 112
= 315 13364
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 13362 13369
imp 13370 89
= 326 333
imp 13372 89
all 13373
imp 13374 89
imp 13375 331
= 432 5073
imp 13377 89
all 13378
imp 13379 89
+ 5078 127
= 17 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13380 13386
imp 13387 89
imp 13388 89
imp 10310 13389
imp 13390 89
imp 13391 89
imp 350 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 502
imp 13401 89
imp 13402 89
imp 424 13403
imp 13404 89
imp 13405 89
imp 12698 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13347 13420
imp 13421 89
imp 13376 13422
imp 13423 89
imp 13424 10048
imp 13425 89
imp 13426 89
imp 13371 13427
imp 13428 89
imp 13429 89
imp 13356 13430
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
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
* 292 265
* 13448 127
= 13449 82
imp 13450 89
imp 1172 13451
imp 13452 89
imp 13453 89
imp 11080 13454
imp 13455 89
imp 13456 89
imp 11025 13457
imp 13458 89
imp 13459 89
imp 11010 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
spec 13445 82 4526
= 11754 762
imp 10747 13476
= 292 0
imp 10753 13478
imp 13479 89
imp 13477 13480
imp 13481 89
imp 742 10371
all 13483
all 13484
imp 13485 779
imp 13486 89
imp 13487 89
imp 350 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
* 4591 112
= 13497 82
imp 13498 89
imp 13496 13499
imp 13500 89
imp 13501 89
imp 10827 13502
imp 13503 89
imp 13504 89
imp 10772 13505
imp 13506 89
imp 13507 89
imp 13482 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
spec 13472 112 4526
= 11656 461
imp 3170 13521
= 265 0
imp 3177 13523
imp 13524 89
imp 13522 13525
imp 13526 89
= 395 3183
imp 13528 89
all 13529
imp 13530 89
+ 3188 265
= 294 13532
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 13531 13537
imp 13538 89
imp 1269 3275
all 13540
all 13541
= 248 1274
imp 13543 89
all 13544
imp 13545 89
+ 1279 112
= 17 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13546 13552
imp 13553 89
imp 13554 89
imp 13542 13555
imp 13556 89
imp 13557 89
imp 350 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
* 4588 17
= 13567 6734
imp 13568 89
imp 13566 13569
imp 13570 89
imp 13571 89
imp 3259 13572
imp 13573 89
imp 13574 89
imp 13539 13575
imp 13576 89
imp 13577 89
imp 13527 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
spec 13517 17 4526
= 2377 285
imp 2836 13588
imp 2843 1860
imp 13590 89
imp 13589 13591
imp 13592 89
= 432 2849
imp 13594 89
all 13595
imp 13596 89
+ 2854 127
= 333 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 13597 13603
imp 13604 89
= 17 0
imp 2867 13606
* 59 292
= 13608 17
imp 13609 89
imp 496 13610
imp 13611 89
imp 13612 89
imp 1919 13613
imp 13614 89
imp 13615 89
imp 2905 13616
imp 13617 89
imp 13618 89
imp 2869 13619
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
imp 2836 13633
imp 13634 89
imp 13607 13635
imp 13636 89
imp 977 2945
all 13638
all 13639
imp 13640 1013
imp 13641 89
imp 13642 89
imp 350 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
* 1451 5
* 1451 1
= 13652 13653
imp 13654 89
imp 13651 13655
imp 13656 89
imp 13657 89
imp 13637 13658
imp 13659 89
imp 13660 89
imp 13605 13661
imp 13662 89
imp 13663 89
imp 13593 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
spec 13584 5 4526
= 4628 285
imp 13671 89
all 13672
imp 13673 89
= 1264 292
imp 13674 13675
= 286 265
imp 13677 89
all 13678
imp 13679 89
imp 13680 302
imp 13681 89
imp 13676 13682
imp 13683 89
* 394 461
s 13685
= 248 13686
imp 13687 89
all 13688
imp 13689 89
* 1 13686
+ 13691 112
= 762 13692
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 13690 13697
imp 13698 89
= 1855 265
imp 13700 89
all 13701
imp 13702 89
imp 13703 331
= 432 2183
imp 13705 89
all 13706
imp 13707 89
+ 2188 127
= 17 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13708 13714
imp 13715 89
imp 13716 89
imp 2181 13717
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
imp 13728 502
imp 13729 89
imp 13730 89
imp 1892 13731
imp 13732 89
imp 13733 89
imp 11001 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13674 13748
imp 13749 89
imp 13704 13750
imp 13751 89
= 82 82
imp 13753 89
imp 13322 13754
imp 13755 89
imp 13756 89
imp 13752 13757
imp 13758 89
imp 13759 89
imp 13699 13760
imp 13761 89
imp 13762 89
imp 13684 13763
imp 13764 89
spec 13667 1 4526
mp 13684 4526 4526
mp 13699 4526 4526
mp 13752 4526 4526
mp 13322 4526 4526
refl 82
law 13771
mp 13753 13770 13772
intro 13773
mp 13756 13769 13774
intro 13775
mp 13759 13768 13776
intro 13777
mp 13762 13767 13778
intro 13779
mp 13765 13766 13780
intro 13781
mp 13669 13670 13782
intro 13783
mp 13586 13587 13784
intro 13785
mp 13519 13520 13786
intro 13787
mp 13474 13475 13788
intro 13789
mp 13447 4526 13790
intro 13791
gen 13792
mp 13324 13343 13793
intro 13794
dne 13795
mp 13292 4526 13796
intro 13797
gen 13798
mp 13254 13289 13799
intro 13800
dne 13801
mp 13208 4526 13802
intro 13803
gen 13804
mp 13188 13205 13805
intro 13806
dne 13807
mp 13174 4526 13808
intro 13809
gen 13810
mp 13155 13173 13811
intro 13812
dne 13813
gen 13814
gen 13815
gen 13816
gen 13817
gen 13818
mp 2990 13140 13819
intro 13820
imp 2796 2064
imp 13822 89
imp 13823 89
imp 350 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 2830 13835
all 13836
* 5 292
s 13838
+ 13839 1
= 13840 376
imp 13841 89
all 13842
imp 13843 89
+ 381 13838
= 127 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13844 13850
imp 13851 89
imp 370 13852
imp 1363 13853
all 13854
all 13855
imp 13856 2049
imp 13857 89
imp 13858 89
imp 350 13859
imp 13860 89
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
ind 2830
spec 13868 51 4526
spec 2762 1 4526
mp 2762 13872 13873
intro 13874
mp 13870 13871 13875
= 169 307
imp 13877 89
all 13878
imp 13879 89
* 5 461
s 13881
+ 13882 1
= 13883 376
imp 13884 89
all 13885
imp 13886 89
+ 381 13881
= 127 13888
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 13887 13893
imp 13894 89
imp 370 13895
imp 13880 13896
all 13897
all 13898
imp 10256 89
imp 13899 13900
imp 13901 89
imp 13902 89
imp 350 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
* 1 17
spec 13912 13915 4526
imp 2079 13896
all 13917
all 13918
imp 13919 2098
imp 13920 89
imp 13921 89
imp 350 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
* 112 292
s 13931
+ 13932 1
= 13933 3316
imp 13934 89
all 13935
imp 13936 89
+ 3321 13931
= 17 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 13937 13943
imp 13944 89
imp 13945 89
imp 13899 13946
imp 13947 89
imp 13948 89
imp 350 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 13930 13957
* 5 762
s 13959
+ 13960 1
= 13961 376
imp 13962 89
all 13963
imp 13964 89
+ 381 13959
= 127 13966
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 13965 13971
imp 13972 89
imp 370 13973
imp 1671 13974
all 13975
all 13976
imp 13977 1747
imp 13978 89
imp 13979 89
imp 350 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 1762 13974
all 13989
all 13990
* 112 285
s 13992
+ 13993 1
= 13994 821
imp 13995 89
all 13996
imp 13997 89
+ 826 13992
= 17 13999
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
imp 13998 14004
imp 14005 89
imp 14006 89
imp 13991 14007
imp 14008 89
imp 14009 89
imp 350 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 13988 14018
all 14019
spec 2826 17 4526
spec 14020 5 14021
spec 13958 1 14022
mp 2793 14023 4526
mp 2823 13916 14024
intro 14025
mp 13914 4526 14026
intro 14027
gen 14028
mp 2829 4526 14029
intro 14030
dne 14031
intro 14032
gen 14033
mp 13837 13876 14034
gen 14035
mp 2832 13821 14036
intro 14037
* 127 292
s 14039
+ 14040 1
= 14041 3316
imp 14042 89
all 14043
imp 14044 89
+ 3321 14039
= 17 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 14045 14051
imp 14052 89
imp 14053 89
imp 13899 14054
imp 14055 89
imp 14056 89
imp 350 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
= 169 978
imp 14066 89
all 14067
imp 14068 89
imp 14069 13974
all 14070
all 14071
* 265 285
s 14073
+ 14074 1
= 14075 3952
imp 14076 89
all 14077
imp 14078 89
+ 3957 14073
= 17 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14079 14085
imp 14086 89
imp 14087 89
imp 14072 14088
imp 14089 89
imp 14090 89
imp 350 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14069 11699
all 14100
all 14101
imp 14102 89
imp 14087 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
all 14109
imp 11685 11715
all 14111
all 14112
imp 14113 89
imp 5008 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
* 17 127
spec 1700 247 11751
spec 14122 14123 14124
imp 11685 13308
all 14126
all 14127
* 292 461
s 14129
+ 14130 1
= 14131 3994
imp 14132 89
all 14133
imp 14134 89
+ 3999 14129
= 17 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14135 14141
imp 14142 89
imp 14143 89
imp 14128 14144
imp 14145 89
imp 14146 89
imp 350 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 11714 2945
all 14156
all 14157
* 285 762
s 14159
+ 14160 1
= 14161 3539
imp 14162 89
all 14163
imp 14164 89
+ 3544 14159
= 17 14166
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 14165 14171
imp 14172 89
imp 14173 89
imp 14158 14174
imp 14175 89
imp 14176 89
imp 350 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
= 112 343
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
imp 342 14190
imp 14191 89
= 265 363
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 361 14197
imp 14198 89
= 265 13300
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 13299 14204
imp 14205 89
imp 14199 14206
imp 11685 14207
all 14208
all 14209
= 112 14136
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 14135 14215
imp 14216 89
imp 14217 89
imp 14210 14218
imp 14219 89
imp 14220 89
imp 14192 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
spec 14183 5 4526
spec 14224 1 4526
= 338 11900
imp 14229 89
all 14230
imp 14231 89
+ 11905 51
= 127 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
= 231 469
imp 14241 89
all 14242
imp 14243 89
imp 11917 11951
spec 14101 0 4526
spec 14245 51 14246
spec 1045 265 4526
mp 14244 14247 14248
mp 14240 14249 4526
mp 350 4526 14250
= 5 285
imp 14252 89
* 374 265
s 14254
= 13961 14255
imp 14256 89
all 14257
imp 14258 89
* 1 14255
+ 14260 13959
= 292 14261
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 14259 14266
imp 14267 89
+ 374 1
= 14269 978
imp 14270 89
all 14271
imp 14272 89
= 12366 763
imp 14274 89
all 14275
imp 14276 89
= 7 11978
imp 14278 89
all 14279
imp 14280 89
+ 11983 5
= 285 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 14281 14287
imp 14288 89
= 7 586
imp 14290 89
all 14291
imp 14292 89
+ 591 5
= 265 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
imp 14293 14299
imp 14300 89
imp 14289 14301
imp 14277 14302
* 1 461
imp 1686 11698
imp 11714 14305
all 14306
spec 14307 6 4526
spec 14303 14304 14308
= 248 5
imp 14310 89
all 14311
imp 14312 89
= 12366 6
imp 14314 89
all 14315
imp 14316 89
imp 14313 14317
spec 175 6 4526
spec 14318 285 14319
mp 465 14320 4526
mp 14273 14309 14321
= 248 762
imp 14323 89
all 14324
imp 14325 89
= 13295 11978
imp 14327 89
all 14328
imp 14329 89
+ 11983 13293
= 285 14331
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 14330 14336
imp 14337 89
imp 13186 14338
imp 14326 14339
* 374 285
s 14341
= 2932 14342
imp 14343 89
all 14344
imp 14345 89
* 1 14342
+ 14347 2930
= 461 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14346 14353
imp 14354 89
imp 1686 14355
imp 1269 14356
all 14357
spec 14358 5 4526
spec 14340 1 14359
mp 465 14360 4526
all 14307
imp 2607 1719
all 14363
all 14364
= 248 763
imp 14366 89
all 14367
imp 14368 89
imp 715 13186
imp 14369 14370
imp 14365 14371
* 168 762
s 14373
= 7 14374
imp 14375 89
all 14376
imp 14377 89
* 1 14374
+ 14379 5
= 333 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14378 14385
imp 14386 89
imp 14387 1686
imp 2274 14388
all 14389
all 14390
imp 11698 1686
imp 11714 14392
imp 14391 14393
all 14394
* 168 333
s 14396
= 7 14397
imp 14398 89
all 14399
imp 14400 89
* 1 14397
+ 14402 5
= 294 14403
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 14401 14408
imp 14409 89
imp 14410 1718
imp 1590 14411
all 14412
all 14413
imp 1605 1718
imp 1726 14415
imp 14414 14416
all 14417
all 14418
* 168 294
s 14420
= 7 14421
imp 14422 89
all 14423
imp 14424 89
* 1 14421
+ 14426 5
= 287 14427
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 14425 14432
imp 14433 89
= 333 1598
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 1596 14439
imp 14440 89
imp 14434 14441
imp 1590 14442
all 14443
all 14444
= 461 1646
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
imp 1644 14450
imp 14451 89
imp 14452 14387
imp 1726 14453
imp 14445 14454
all 14455
all 14456
all 14457
* 168 287
s 14459
= 7 14460
imp 14461 89
all 14462
imp 14463 89
* 1 14460
+ 14465 5
= 308 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14464 14471
imp 14472 89
imp 14473 1605
imp 1590 14474
all 14475
all 14476
imp 1733 14410
imp 1726 14478
imp 14477 14479
all 14480
all 14481
all 14482
all 14483
= 315 1711
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 1709 14489
imp 14490 89
imp 14491 1605
imp 1590 14492
all 14493
all 14494
= 287 1598
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
imp 1596 14500
imp 14501 89
imp 1733 14502
imp 1726 14503
imp 14495 14504
all 14505
all 14506
all 14507
all 14508
all 14509
spec 1742 265 4526
spec 14510 127 14511
spec 14484 112 14512
spec 14458 17 14513
spec 14419 307 14514
spec 14395 5 14515
spec 14372 1 14516
mp 14362 14517 4526
mp 14069 14518 4526
mp 370 14519 4526
mp 11698 14361 14520
mp 14268 14322 14521
intro 14522
= 25 461
imp 14524 89
all 14525
imp 14526 89
= 17 1
imp 14528 89
imp 14529 14313
imp 121 14530
spec 210 5 4526
spec 14531 285 14532
= 248 6
imp 14534 89
all 14535
imp 14536 89
imp 14537 121
spec 1409 5 4526
spec 14538 285 14539
mp 14069 14540 4526
mp 14527 14533 14541
mp 14253 14542 4526
mp 465 14523 14543
mp 13973 4526 14544
intro 14545
* 17 333
s 14547
+ 14548 1
s 6
* 14550 127
s 14551
= 14549 14552
imp 14553 89
all 14554
imp 14555 89
* 1 14552
+ 14557 14547
= 265 14558
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
imp 14556 14563
imp 14564 89
subst 4229 5 285 4526 4537
* 2611 127
s 14567
= 13295 14568
imp 14569 89
all 14570
imp 14571 89
* 1 14568
+ 14573 13293
= 265 14574
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 14572 14579
imp 14580 89
* 978 112
s 14582
= 7 14583
imp 14584 89
all 14585
imp 14586 89
* 1 14583
+ 14588 5
= 127 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 14587 14594
imp 14595 89
= 1855 14583
imp 14597 89
all 14598
imp 14599 89
+ 14588 285
= 127 14601
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14600 14606
imp 14607 89
* 763 127
s 14609
= 2863 14610
imp 14611 89
all 14612
imp 14613 89
* 1 14610
+ 14615 461
= 265 14616
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 14614 14621
imp 14622 89
= 7 14610
imp 14624 89
all 14625
imp 14626 89
+ 14615 5
= 265 14628
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 14627 14633
imp 14634 89
= 285 1
imp 14635 14636
imp 14623 14637
* 846 265
s 14639
= 169 14640
imp 14641 89
all 14642
imp 14643 89
* 1 14640
+ 14645 17
= 292 14646
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 14644 14651
imp 14652 89
= 7 14640
imp 14654 89
all 14655
imp 14656 89
+ 14645 5
= 292 14658
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 14657 14663
imp 14664 89
imp 14665 104
imp 14653 14666
all 14667
imp 13186 104
imp 11976 14669
all 14670
all 14671
= 461 277
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 275 14677
imp 14678 89
= 461 708
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 707 14684
imp 14685 89
imp 14686 104
imp 14679 14687
all 14688
all 14689
all 14690
spec 721 112 4526
spec 14691 17 14692
spec 14672 285 14693
spec 14668 292 14694
spec 14638 1 14695
* 978 265
s 14697
= 1855 14698
imp 14699 89
all 14700
imp 14701 89
* 1 14698
+ 14703 285
= 292 14704
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 14702 14709
imp 14710 89
* 763 292
s 14712
= 7 14713
imp 14714 89
all 14715
imp 14716 89
* 1 14713
+ 14718 5
= 285 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14717 14724
imp 14725 89
imp 14726 14635
imp 12991 14727
spec 14307 285 4526
spec 14728 292 14729
mp 12987 14730 13026
mp 14711 14731 4526
mp 14608 14696 14732
= 169 1519
imp 14734 89
all 14735
imp 14736 89
* 1 1519
+ 14738 17
= 265 14739
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 14737 14744
imp 14745 89
subst 14746 5 285 4526 4526
mp 14596 14733 14747
subst 14581 292 1 14748 4526
subst 14565 285 5 14566 14749
mp 13973 4526 14750
intro 14751
mp 14253 14546 14752
intro 14753
dne 14754
intro 14755
intro 14756
gen 14757
gen 14758
mp 14072 4526 14759
mp 14087 14760 4526
intro 14761
mp 14090 14251 14762
intro 14763
mp 14093 14228 14764
intro 14765
mp 14226 14227 14766
intro 14767
intro 14768
mp 14102 4526 4526
intro 14770
intro 14771
mp 14104 4526 14772
intro 14773
dne 14774
mp 14102 14769 14775
intro 14776
mp 14087 4526 4526
intro 14778
intro 14779
mp 14104 4526 14780
intro 14781
dne 14782
mp 14087 14777 14783
intro 14784
mp 14105 14785 4526
mp 14185 4526 14786
intro 14787
gen 14788
mp 14107 4526 14789
intro 14790
dne 14791
mp 14155 4526 14792
intro 14793
gen 14794
mp 14110 14125 14795
intro 14796
dne 14797
intro 14798
mp 264 4526 4526
intro 14800
intro 14801
mp 2783 4526 14802
intro 14803
dne 14804
mp 264 14799 14805
intro 14806
mp 2782 4526 4526
intro 14808
intro 14809
mp 2783 4526 14810
intro 14811
dne 14812
mp 2782 14807 14813
intro 14814
mp 2784 4526 4526
intro 14816
intro 14817
mp 2786 4526 14818
intro 14819
dne 14820
mp 2784 14815 14821
intro 14822
mp 350 4526 4526
intro 14824
intro 14825
mp 2786 4526 14826
intro 14827
dne 14828
mp 350 14823 14829
intro 14830
mp 2787 14831 4526
mp 14099 4526 14832
intro 14833
gen 14834
mp 2789 4526 14835
intro 14836
dne 14837
mp 14065 4526 14838
intro 14839
gen 14840
mp 2792 4526 14841
intro 14842
dne 14843
intro 14844
gen 14845
gen 14846
gen 14847
mp 2827 14038 14848
intro 14849
= 51 343
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 342 14855
imp 14856 89
= 51 363
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 361 14862
imp 14863 89
* 5 127
s 14865
+ 14866 1
= 14867 376
imp 14868 89
all 14869
imp 14870 89
+ 381 14865
= 51 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14871 14877
imp 14878 89
imp 14864 14879
imp 1363 14880
all 14881
all 14882
imp 14857 89
imp 14883 14884
imp 14885 89
imp 14886 89
imp 14857 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
spec 2760 51 4526
* 51 51
s 14894
= 338 14895
imp 14896 89
all 14897
imp 14898 89
* 1 14895
+ 14900 51
= 51 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14899 14906
imp 14907 89
* 168 51
s 14909
= 7 14910
imp 14911 89
all 14912
imp 14913 89
* 1 14910
+ 14915 5
= 51 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14914 14921
imp 14922 89
* 5 112
s 14924
+ 14925 1
* 374 51
s 14927
= 14926 14928
imp 14929 89
all 14930
imp 14931 89
* 1 14928
+ 14933 14924
= 51 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14932 14939
imp 14940 89
imp 14923 14941
imp 1363 14942
all 14943
all 14944
imp 14908 89
imp 14945 14946
imp 14947 89
imp 14948 89
imp 14908 14949
imp 14950 89
spec 14890 51 4526
+ 337 0
= 14953 14895
spec 14897 0 4526
= 14953 1
+ 51 51
= 1 14895
= 14895 1
= 1 14957
= 14957 1
+ 51 0
s 14962
= 14963 193
add0 51
law 14965
refl 14963
law 14967
subst 14964 14962 51 14966 14968
addS 51 0
law 14970
subst 14961 14963 337 14969 14971
refl 14957
law 14973
subst 14960 14957 337 14972 14974
= 14895 193
spec 56 51 4526
refl 14895
law 14978
subst 14976 14894 51 14977 14979
subst 14959 337 14957 14975 14980
subst 14958 14895 14957 14981 14979
+ 14957 0
add0 14957
law 14984
+ 1 0
= 14953 14986
refl 14953
law 14988
subst 14987 337 14957 14975 14989
subst 14956 14983 14957 14985 14990
subst 14956 14957 14895 14982 14991
mp 14954 14955 14992
intro 14993
mp 14899 4526 14994
* 0 14895
+ 14996 51
= 51 14997
spec 14903 0 4526
= 1 14997
= 14997 1
+ 0 51
spec 3 51 4526
+ 1 51
= 14997 15004
= 14996 1
* 0 14957
spec 49 14957 4526
= 14996 48
refl 14996
law 15010
subst 15009 14895 14957 14981 15011
subst 15006 15007 0 15008 15012
refl 14997
law 15014
subst 15005 14996 0 15013 15015
subst 15001 15002 51 15003 15016
subst 15000 14997 51 15017 15015
mp 14998 14999 15018
intro 15019
mp 14905 14995 15020
intro 15021
mp 14908 4526 15022
= 169 17
imp 15024 89
all 15025
imp 15026 89
spec 181 5 4526
= 2 17
imp 15029 89
all 15030
imp 15031 89
= 248 0
imp 15033 89
all 15034
imp 15035 89
imp 97 14313
imp 15036 15037
= 432 17
imp 15039 89
all 15040
imp 15041 89
imp 108 12413
imp 15042 15043
all 15044
spec 125 6 4526
spec 15045 0 15046
spec 15038 5 15047
mp 1363 15048 4526
spec 97 5 4526
mp 15032 15049 15050
mp 15027 15028 15051
intro 15052
dne 15053
intro 15054
intro 15055
gen 15056
gen 15057
mp 14945 4526 15058
mp 14908 15059 15022
intro 15060
mp 14948 15023 15061
intro 15062
mp 14951 14952 15063
intro 15064
mp 14892 14893 15065
intro 15066
gen 15067
mp 2763 14850 15068
intro 15069
= 12366 17
imp 15071 89
all 15072
imp 15073 89
imp 15074 191
= 25 247
imp 15076 89
all 15077
imp 15078 89
= 1800 469
= 395 2613
imp 15081 89
all 15082
imp 15083 89
+ 2618 265
= 17 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 15084 15090
imp 15091 89
imp 15092 89
imp 2610 15093
imp 15094 89
imp 15095 89
imp 350 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 2426
imp 15105 89
imp 15106 89
imp 15080 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 15079 15121
imp 15122 89
imp 15075 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
all 15128
imp 2731 15129
all 15130
imp 1382 191
= 25 0
imp 15133 89
all 15134
imp 15135 89
= 1800 0
= 395 233
imp 15138 89
all 15139
imp 15140 89
+ 238 265
= 17 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 15141 15147
imp 15148 89
imp 15149 89
imp 1366 15150
imp 15151 89
imp 15152 89
imp 350 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 15161 2426
imp 15162 89
imp 15163 89
imp 15137 15164
imp 15165 89
imp 15166 89
all 15167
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
imp 15136 15178
imp 15179 89
imp 15132 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
all 15185
ind 2731
imp 1386 1262
imp 216 89
all 15189
imp 15190 89
= 1264 0
imp 15161 1335
imp 15193 89
imp 15194 89
imp 15192 15195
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
imp 15206 89
all 15207
imp 15208 89
imp 15191 15209
imp 15210 89
imp 15188 15211
imp 15212 89
spec 15183 0 4526
imp 1386 15213
spec 1358 0 4526
spec 15215 1 15216
= 0 1
imp 15218 89
imp 15219 1386
imp 97 15220
spec 210 0 4526
spec 15221 1 15222
spec 97 1 4526
mp 97 15223 15224
refl 0
law 15226
subst 191 0 1 4526 15227
mp 191 4526 15228
intro 15229
mp 15219 15225 15230
mp 1386 15217 15231
mp 15213 15214 15232
intro 15233
mp 15185 4526 15234
intro 15235
imp 1386 1962
imp 15161 2570
imp 15238 89
imp 15239 89
imp 15192 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
imp 15191 15254
imp 15255 89
imp 15237 15256
imp 15257 89
spec 15183 51 4526
subst 4541 1 0 4526 4561
spec 2043 0 4526
subst 15258 0 1 15260 15261
mp 15258 15259 15262
intro 15263
mp 15185 4526 15264
intro 15265
mp 192 15236 15266
intro 15267
dne 15268
gen 15269
mp 15186 15187 15270
spec 198 1 4526
mp 192 15272 4526
= 2663 112
imp 15274 89
all 15275
imp 15276 89
imp 15277 191
= 113 249
imp 15279 89
all 15280
imp 15281 89
= 293 307
imp 2697 2538
imp 15284 89
imp 15285 89
imp 15283 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 15282 15300
imp 15301 89
imp 15278 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
imp 15042 191
imp 2486 2426
imp 15309 89
imp 15310 89
imp 2837 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 13144 15325
imp 15326 89
imp 15308 15327
imp 15328 89
imp 15329 89
all 15330
= 395 17
imp 15332 89
all 15333
imp 15334 89
imp 15335 191
= 1800 461
imp 2208 2426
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
imp 13159 15354
imp 15355 89
imp 15336 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
spec 15361 1 4526
= 2335 127
imp 15363 89
all 15364
imp 15365 89
imp 15366 191
= 128 394
imp 15368 89
all 15369
imp 15370 89
= 2173 978
imp 2376 13231
imp 15373 89
imp 15374 89
imp 15372 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 15371 15389
imp 15390 89
imp 15367 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
= 395 247
imp 15397 89
all 15398
imp 15399 89
imp 15400 191
= 248 265
imp 15402 89
all 15403
imp 15404 89
= 2602 461
imp 2208 2641
imp 15407 89
imp 15408 89
imp 15406 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 15405 15423
imp 15424 89
imp 15401 15425
imp 15426 89
imp 15427 89
all 15428
= 7127 17
imp 15430 89
all 15431
imp 15432 89
imp 15433 191
= 25 292
imp 15435 89
all 15436
imp 15437 89
imp 13228 2426
imp 15439 89
imp 15440 89
imp 10277 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15438 15455
imp 15456 89
imp 15434 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
spec 15462 6 4526
+ 3950 1
= 15464 265
imp 15465 89
all 15466
imp 15467 89
imp 15468 191
= 4628 469
imp 15470 89
all 15471
imp 15472 89
= 11000 763
= 169 2878
imp 15475 89
all 15476
imp 15477 89
imp 15478 390
all 15479
all 15480
= 395 5927
imp 15482 89
all 15483
imp 15484 89
+ 5932 265
= 17 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
imp 15485 15491
imp 15492 89
imp 15493 89
imp 15481 15494
imp 15495 89
imp 15496 89
imp 350 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 13728 2309
imp 15506 89
imp 15507 89
imp 15505 15508
imp 15509 89
imp 15510 89
imp 15474 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15473 15525
imp 15526 89
imp 15469 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 15366 216
imp 2235 2383
imp 15534 89
imp 15535 89
imp 2376 15536
imp 15537 89
imp 15538 89
imp 15372 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15371 15553
imp 15554 89
imp 15533 15555
imp 15556 89
spec 15530 8 4526
= 15464 5
imp 15559 89
all 15560
imp 15561 89
= 18 0
imp 15562 15563
= 1264 763
* 59 11656
= 15566 17
imp 15567 89
imp 496 15568
imp 15569 89
imp 15570 89
imp 1326 15571
imp 15572 89
imp 15573 89
imp 15505 15574
imp 15575 89
imp 15576 89
imp 15565 15577
imp 15578 89
imp 15579 89
all 15580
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
imp 4295 15591
imp 15592 89
imp 15564 15593
imp 15594 89
= 1 127
refl 112
law 15597
subst 15596 112 168 4526 15598
= 395 112
imp 15600 89
all 15601
imp 15602 89
imp 15603 331
= 113 265
imp 15605 89
all 15606
imp 15607 89
imp 2208 2513
imp 15609 89
imp 15610 89
imp 3171 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 15608 15625
imp 15626 89
imp 15604 15627
imp 15628 89
imp 13212 13606
imp 2235 13613
imp 15631 89
imp 15632 89
imp 13228 15633
imp 15634 89
imp 15635 89
imp 10748 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
imp 13217 15650
imp 15651 89
imp 15630 15652
imp 15653 89
= 7127 249
imp 15655 89
all 15656
imp 15657 89
imp 15658 191
= 432 292
imp 15660 89
all 15661
imp 15662 89
= 2269 762
imp 13228 2312
imp 15665 89
imp 15666 89
imp 15664 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15663 15681
imp 15682 89
imp 15659 15683
imp 15684 89
= 15464 249
imp 15686 89
all 15687
imp 15688 89
imp 15689 15133
= 432 469
imp 15691 89
all 15692
imp 15693 89
= 2269 763
+ 292 127
* 59 15696
= 15697 17
imp 15698 89
imp 496 15699
imp 15700 89
imp 15701 89
imp 2305 15702
imp 15703 89
imp 15704 89
imp 15505 15705
imp 15706 89
imp 15707 89
imp 15695 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15694 15722
imp 15723 89
imp 15690 15724
imp 15725 89
imp 15685 15726
imp 15654 15727
= 1855 394
imp 15729 89
all 15730
imp 15731 89
imp 15732 191
= 395 285
imp 15734 89
all 15735
imp 15736 89
+ 978 112
= 15738 333
= 432 2351
imp 15740 89
all 15741
imp 15742 89
+ 2356 127
= 17 15744
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 15743 15749
imp 15750 89
imp 15751 89
imp 2348 15752
imp 15753 89
imp 15754 89
imp 350 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 15763 2309
imp 15764 89
imp 15765 89
imp 1892 15766
imp 15767 89
imp 15768 89
imp 15739 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
imp 15737 15783
imp 15784 89
imp 15733 15785
imp 15786 89
+ 3992 1
= 15788 394
imp 15789 89
all 15790
imp 15791 89
imp 15792 216
= 395 307
imp 15794 89
all 15795
imp 15796 89
= 15738 846
= 169 3211
imp 15799 89
all 15800
imp 15801 89
imp 15802 390
all 15803
all 15804
imp 7199 89
imp 15805 15806
imp 15807 89
imp 15808 89
imp 350 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15763 2383
imp 15818 89
imp 15819 89
imp 15817 15820
imp 15821 89
imp 15822 89
imp 15798 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15797 15837
imp 15838 89
imp 15793 15839
imp 15840 89
imp 15787 15841
imp 13752 15842
all 15843
= 2863 112
imp 15845 89
all 15846
imp 15847 89
imp 15848 331
= 113 461
imp 15850 89
all 15851
imp 15852 89
imp 2905 2513
imp 15854 89
imp 15855 89
imp 295 15856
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
imp 15867 89
all 15868
imp 15869 89
imp 15853 15870
imp 15871 89
imp 15849 15872
imp 15873 89
= 2863 247
imp 15875 89
all 15876
imp 15877 89
imp 15878 191
= 248 461
imp 15880 89
all 15881
imp 15882 89
= 2602 294
imp 2905 2641
imp 15885 89
imp 15886 89
imp 15884 15887
imp 15888 89
imp 15889 89
all 15890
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
imp 15883 15901
imp 15902 89
imp 15879 15903
imp 15904 89
+ 3537 1
= 15906 247
imp 15907 89
all 15908
imp 15909 89
imp 15910 216
= 248 978
imp 15912 89
all 15913
imp 15914 89
= 2602 1077
= 169 4296
imp 15917 89
all 15918
imp 15919 89
imp 15920 390
all 15921
all 15922
imp 8248 89
imp 15923 15924
imp 15925 89
imp 15926 89
imp 350 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
imp 15932 89
all 15933
imp 15934 89
imp 15935 2700
imp 15936 89
imp 15937 89
imp 15916 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 15915 15952
imp 15953 89
imp 15911 15954
imp 15955 89
imp 15905 15956
imp 15874 15957
all 15958
all 15959
spec 2726 127 4526
spec 15960 17 15961
spec 15844 5 15962
spec 15728 1 15963
mp 15629 15964 4526
mp 15427 15965 4526
subst 15595 168 112 15599 15966
mp 15557 15558 15967
intro 15968
mp 15532 4526 15969
intro 15970
gen 15971
mp 15429 15463 15972
intro 15973
dne 15974
mp 15396 4526 15975
intro 15976
gen 15977
mp 15331 15362 15978
intro 15979
dne 15980
mp 15307 4526 15981
intro 15982
gen 15983
mp 196 15273 15984
intro 15985
dne 15986
mp 15128 4526 15987
intro 15988
= 14269 5
imp 15990 89
all 15991
imp 15992 89
imp 15993 1962
= 8 168
imp 15995 89
all 15996
imp 15997 89
= 1264 394
imp 11714 390
all 16000
all 16001
imp 3552 89
imp 16002 16003
imp 16004 89
imp 16005 89
imp 350 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 2570
imp 16015 89
imp 16016 89
imp 15999 16017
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
imp 15998 16031
imp 16032 89
imp 15994 16033
imp 16034 89
spec 15126 51 4526
= 12366 5
imp 16037 89
all 16038
imp 16039 89
imp 16040 1962
= 8 247
imp 16042 89
all 16043
imp 16044 89
= 1264 469
imp 15104 2570
imp 16047 89
imp 16048 89
imp 16046 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
imp 16045 16063
imp 16064 89
imp 16041 16065
imp 16066 89
spec 2043 6 4526
subst 16067 0 1 15260 16068
mp 16035 16036 16069
intro 16070
mp 15128 4526 16071
intro 16072
mp 192 15989 16073
intro 16074
dne 16075
gen 16076
intro 16077
gen 16078
mp 15131 15271 16079
mp 2732 15070 16080
intro 16081
imp 2456 89
= 112 17
imp 16084 89
= 17 112
imp 16086 89
imp 4225 89
imp 16088 12413
imp 1638 16089
spec 210 17 4526
spec 16090 112 16091
= 395 5
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
= 8 265
imp 16098 89
all 16099
imp 16100 89
imp 16097 16101
spec 2047 112 4526
spec 16102 17 16103
mp 16083 16104 4526
mp 2461 16092 16105
= 1 112
refl 17
law 16108
subst 16107 17 112 4526 16109
mp 16084 4526 16110
intro 16111
mp 16087 16106 16112
imp 2339 15563
imp 2305 15571
imp 16115 89
imp 16116 89
imp 2376 16117
imp 16118 89
imp 16119 89
imp 2341 16120
imp 16121 89
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 644 16134
imp 16135 89
imp 16114 16136
imp 16137 89
imp 2263 331
imp 2305 502
imp 16140 89
imp 16141 89
imp 2208 16142
imp 16143 89
imp 16144 89
imp 2270 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
imp 2268 16159
imp 16160 89
imp 16139 16161
imp 16162 89
imp 2167 13606
imp 2208 15633
imp 16165 89
imp 16166 89
imp 2174 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 2172 16181
imp 16182 89
imp 16164 16183
imp 16184 89
+ 249 5
= 16186 265
= 7127 265
imp 16188 89
all 16189
imp 16190 89
imp 16191 302
= 4628 292
imp 16193 89
all 16194
imp 16195 89
= 11000 762
* 59 285
= 16198 17
imp 16199 89
imp 496 16200
imp 16201 89
imp 16202 89
imp 13728 16203
imp 16204 89
imp 16205 89
imp 13228 16206
imp 16207 89
imp 16208 89
imp 16197 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16196 16223
imp 16224 89
imp 16192 16225
imp 16226 89
= 7127 394
imp 16228 89
all 16229
imp 16230 89
imp 16231 191
= 395 292
imp 16233 89
all 16234
imp 16235 89
= 15738 762
imp 13228 15766
imp 16238 89
imp 16239 89
imp 16237 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16236 16254
imp 16255 89
imp 16232 16256
imp 16257 89
= 15464 394
imp 16259 89
all 16260
imp 16261 89
= 113 0
imp 16262 16263
= 395 469
imp 16265 89
all 16266
imp 16267 89
= 15738 763
+ 285 127
* 59 16270
= 16271 17
imp 16272 89
imp 496 16273
imp 16274 89
imp 16275 89
imp 15763 16276
imp 16277 89
imp 16278 89
imp 15505 16279
imp 16280 89
imp 16281 89
imp 16269 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 16268 16296
imp 16297 89
imp 16264 16298
imp 16299 89
imp 16258 16300
imp 16227 16301
imp 16187 16302
+ 394 17
= 16304 292
imp 1859 331
imp 1892 2908
imp 16307 89
imp 16308 89
imp 1868 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 1866 16323
imp 16324 89
imp 16306 16325
imp 16326 89
= 1855 469
imp 16328 89
all 16329
imp 16330 89
imp 16331 191
= 7127 285
imp 16333 89
all 16334
imp 16335 89
+ 763 112
= 16337 333
imp 7169 89
imp 15481 16339
imp 16340 89
imp 16341 89
imp 350 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 16350 2309
imp 16351 89
imp 16352 89
imp 1892 16353
imp 16354 89
imp 16355 89
imp 16338 16356
imp 16357 89
imp 16358 89
all 16359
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
imp 16336 16370
imp 16371 89
imp 16332 16372
imp 16373 89
= 15788 469
imp 16375 89
all 16376
imp 16377 89
imp 16378 216
= 7127 307
imp 16380 89
all 16381
imp 16382 89
= 16337 846
imp 16350 2383
imp 16385 89
imp 16386 89
imp 15817 16387
imp 16388 89
imp 16389 89
imp 16384 16390
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
all 16402
imp 16403 89
imp 16383 16404
imp 16405 89
imp 16379 16406
imp 16407 89
imp 16374 16408
imp 16327 16409
imp 16305 16410
all 16411
+ 469 17
= 16413 285
= 2863 285
imp 16415 89
all 16416
imp 16417 89
imp 16418 331
= 286 461
imp 16420 89
all 16421
imp 16422 89
= 334 294
imp 2905 505
imp 16425 89
imp 16426 89
imp 16424 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16423 16441
imp 16442 89
imp 16419 16443
imp 16444 89
= 2863 307
imp 16446 89
all 16447
imp 16448 89
imp 16449 191
= 1855 461
imp 16451 89
all 16452
imp 16453 89
+ 846 112
= 16455 294
imp 7257 89
imp 15805 16457
imp 16458 89
imp 16459 89
imp 350 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 2309
imp 16469 89
imp 16470 89
imp 2905 16471
imp 16472 89
imp 16473 89
imp 16456 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16454 16488
imp 16489 89
imp 16450 16490
imp 16491 89
= 15906 307
imp 16493 89
all 16494
imp 16495 89
imp 16496 216
= 1855 978
imp 16498 89
all 16499
imp 16500 89
= 16455 1077
imp 16468 2383
imp 16503 89
imp 16504 89
imp 15935 16505
imp 16506 89
imp 16507 89
imp 16502 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 16501 16522
imp 16523 89
imp 16497 16524
imp 16525 89
imp 16492 16526
imp 16445 16527
imp 16414 16528
all 16529
all 16530
= 2162 461
= 3197 127
imp 16533 89
all 16534
imp 16535 89
imp 16536 331
= 128 762
imp 16538 89
all 16539
imp 16540 89
= 2173 287
imp 3238 2238
imp 16543 89
imp 16544 89
imp 16542 16545
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
imp 16541 16559
imp 16560 89
imp 16537 16561
imp 16562 89
= 3197 249
imp 16564 89
all 16565
imp 16566 89
imp 16567 191
= 432 762
imp 16569 89
all 16570
imp 16571 89
= 2269 287
imp 3238 2312
imp 16574 89
imp 16575 89
imp 16573 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16572 16590
imp 16591 89
imp 16568 16592
imp 16593 89
+ 2611 1
= 16595 249
imp 16596 89
all 16597
imp 16598 89
imp 16599 216
= 432 763
imp 16601 89
all 16602
imp 16603 89
= 2269 325
= 169 1094
imp 16606 89
all 16607
imp 16608 89
imp 16609 390
all 16610
all 16611
imp 7562 89
imp 16612 16613
imp 16614 89
imp 16615 89
imp 350 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16624 2386
imp 16625 89
imp 16626 89
imp 16605 16627
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
imp 16604 16641
imp 16642 89
imp 16600 16643
imp 16644 89
imp 16594 16645
imp 16563 16646
imp 16532 16647
all 16648
all 16649
all 16650
spec 2414 127 4526
spec 16651 112 16652
spec 16531 1 16653
spec 16412 17 16654
spec 16303 5 16655
mp 2598 16656 4526
mp 16185 16657 4526
mp 16163 16658 4526
mp 16138 4526 16659
intro 16660
gen 16661
mp 2600 16113 16662
intro 16663
dne 16664
mp 2721 4526 16665
intro 16666
imp 2339 191
imp 2376 2312
imp 16669 89
imp 16670 89
imp 2341 16671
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
imp 644 16685
imp 16686 89
imp 16668 16687
imp 16688 89
= 1 18
= 13 51
= 248 112
imp 16692 89
all 16693
imp 16694 89
imp 16695 1962
= 113 112
imp 16697 89
all 16698
imp 16699 89
= 293 292
imp 2510 2019
imp 16702 89
imp 16703 89
imp 1828 16704
imp 16705 89
imp 16706 89
imp 16701 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16700 16721
imp 16722 89
imp 16696 16723
imp 16724 89
imp 16695 331
imp 1828 2513
imp 16727 89
imp 16728 89
imp 16701 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16700 16743
imp 16744 89
imp 16726 16745
imp 16746 89
= 432 127
imp 16748 89
all 16749
imp 16750 89
imp 16751 13606
= 128 127
imp 16753 89
all 16754
imp 16755 89
= 2173 285
imp 2486 15633
imp 16758 89
imp 16759 89
imp 16757 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16756 16774
imp 16775 89
imp 16752 16776
imp 16777 89
imp 16751 191
imp 2486 13231
imp 16780 89
imp 16781 89
imp 16757 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16756 16796
imp 16797 89
imp 16779 16798
imp 16799 89
imp 16800 14528
imp 16778 16801
= 395 265
imp 16803 89
all 16804
imp 16805 89
imp 16806 331
= 4628 265
imp 16808 89
all 16809
imp 16810 89
= 11000 461
imp 2208 13731
imp 16813 89
imp 16814 89
imp 16812 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
imp 16811 16829
imp 16830 89
imp 16807 16831
imp 16832 89
imp 16806 191
imp 2208 15508
imp 16835 89
imp 16836 89
imp 16812 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 16811 16851
imp 16852 89
imp 16834 16853
imp 16854 89
imp 16855 104
imp 16833 16856
all 16857
= 7127 112
imp 16859 89
all 16860
imp 16861 89
imp 16862 331
= 113 292
imp 16864 89
all 16865
imp 16866 89
= 293 762
imp 13228 2513
imp 16869 89
imp 16870 89
imp 16868 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 16867 16885
imp 16886 89
imp 16863 16887
imp 16888 89
imp 16862 191
imp 13228 2538
imp 16891 89
imp 16892 89
imp 16868 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16867 16907
imp 16908 89
imp 16890 16909
imp 16910 89
imp 16911 104
imp 16889 16912
all 16913
all 16914
spec 2564 17 4526
spec 16915 17 16916
spec 16858 5 16917
spec 16802 51 16918
= 7 127
imp 16920 89
all 16921
imp 16922 89
imp 16923 13606
= 2173 127
imp 1989 15633
imp 16926 89
imp 16927 89
imp 16925 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 1638 16942
imp 16943 89
imp 16924 16944
imp 16945 89
subst 16946 112 17 4526 4526
mp 16747 16919 16947
spec 2591 17 4526
mp 16725 16948 16949
subst 4229 5 51 16950 4537
= 231 51
imp 2333 191
imp 2263 16953
imp 15459 191
imp 15433 16955
all 16956
spec 2451 112 4526
spec 16957 168 16958
spec 16954 1 16959
= 7 249
imp 16961 89
all 16962
imp 16963 89
subst 15596 112 17 4526 15598
spec 92 168 4526
subst 16964 17 112 16965 16966
mp 2596 16960 16967
mp 2662 16968 4526
subst 4541 1 0 16969 4561
subst 16952 0 1 16970 14966
subst 16691 51 5 16951 16971
refl 8
law 16973
subst 16690 8 51 16972 16974
imp 16964 1962
= 2269 127
imp 2305 2019
imp 16978 89
imp 16979 89
imp 1989 16980
imp 16981 89
imp 16982 89
imp 16977 16983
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
imp 16994 89
all 16995
imp 16996 89
imp 12413 16997
imp 16998 89
imp 16976 16999
imp 17000 89
= 247 193
refl 168
law 17003
subst 17002 17 112 16965 17004
spec 2591 168 4526
subst 17001 168 247 17005 17006
subst 16689 51 8 16975 17007
mp 2721 4526 17008
intro 17009
mp 16085 16667 17010
intro 17011
dne 17012
mp 2721 4526 17013
intro 17014
= 13 0
imp 2167 191
imp 2208 13231
imp 17018 89
imp 17019 89
imp 2174 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 2172 17034
imp 17035 89
imp 17017 17036
imp 17037 89
imp 17038 191
imp 2167 17039
spec 16957 17 16958
spec 17040 5 17041
mp 2456 17042 4526
mp 2534 17043 4526
subst 4229 5 0 17044 4537
= 2 0
= 113 247
imp 17047 89
all 17048
imp 17049 89
imp 1638 16096
imp 2167 17051
= 7127 5
imp 17053 89
all 17054
imp 17055 89
imp 108 17056
imp 15433 17057
all 17058
spec 125 247 4526
spec 17059 17 17060
spec 17052 168 17061
mp 2456 17062 4526
spec 102 17 4526
mp 17050 17063 17064
mp 2596 16960 17065
mp 2662 17066 4526
subst 4541 1 0 17067 4561
subst 17046 0 1 17068 4571
subst 17016 0 5 17045 17069
subst 16690 8 0 17070 16974
= 2335 5
imp 17072 89
all 17073
imp 17074 89
imp 17075 1262
= 8 394
imp 17077 89
all 17078
imp 17079 89
= 1264 978
imp 2376 1335
imp 17082 89
imp 17083 89
imp 17081 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 17080 17098
imp 17099 89
imp 17076 17100
imp 17101 89
imp 17075 17102
spec 1358 247 4526
spec 17103 168 17104
= 2335 6
imp 17106 89
all 17107
imp 17108 89
imp 16096 17109
spec 175 247 4526
spec 17110 17 17111
mp 2456 17112 4526
mp 2667 17105 17113
subst 16689 0 8 17071 17114
mp 2721 4526 17115
intro 17116
mp 16083 17015 17117
intro 17118
dne 17119
intro 17120
intro 17121
gen 17122
gen 17123
gen 17124
gen 17125
mp 2727 16082 17126
intro 17127
spec 1798 1 4526
imp 15027 1962
= 25 17
imp 17131 89
all 17132
imp 17133 89
= 1800 265
imp 1852 2019
imp 17136 89
imp 17137 89
imp 1299 17138
imp 17139 89
imp 17140 89
imp 17135 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 17134 17155
imp 17156 89
imp 17130 17157
imp 17158 89
* 52 51
= 17160 1
+ 5 0
= 17162 5
+ 17 0
= 17164 17
= 2014 5
imp 17166 16725
imp 2060 17167
imp 2144 17168
imp 2144 17169
imp 17165 17170
+ 112 0
= 17172 112
imp 10729 89
imp 468 17174
imp 17175 89
imp 17176 89
imp 350 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 910 89
imp 468 17186
imp 17187 89
imp 17188 89
imp 350 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 16751 1962
imp 2235 2019
imp 17199 89
imp 17200 89
imp 2486 17201
imp 17202 89
imp 17203 89
imp 16757 17204
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
imp 16756 17218
imp 17219 89
imp 17198 17220
imp 17221 89
imp 2015 17222
imp 2060 17223
imp 17197 17224
imp 17185 17225
imp 17173 17226
all 17227
= 4636 127
imp 16806 1962
imp 13728 2019
imp 17231 89
imp 17232 89
imp 2208 17233
imp 17234 89
imp 17235 89
imp 16812 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 16811 17250
imp 17251 89
imp 17230 17252
imp 17253 89
imp 2015 17254
imp 2060 17255
imp 1326 17256
imp 1989 17257
imp 17229 17258
all 17259
all 17260
= 7127 292
imp 17262 89
all 17263
imp 17264 89
imp 17265 1962
= 1862 292
imp 17267 89
all 17268
imp 17269 89
= 1867 762
imp 1919 2019
imp 17272 89
imp 17273 89
imp 13228 17274
imp 17275 89
imp 17276 89
imp 17271 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17270 17291
imp 17292 89
imp 17266 17293
imp 17294 89
imp 2015 17295
imp 496 17296
imp 1852 17297
imp 1299 17298
imp 17135 17299
all 17300
all 17301
all 17302
= 1855 285
imp 17304 89
all 17305
imp 17306 89
imp 17307 1860
= 286 285
imp 17309 89
all 17310
imp 17311 89
= 334 333
imp 460 1925
imp 17314 89
imp 17315 89
imp 1892 17316
imp 17317 89
imp 17318 89
imp 17313 17319
imp 17320 89
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 17312 17333
imp 17334 89
imp 17308 17335
imp 17336 89
imp 1854 17337
imp 496 17338
imp 2510 17339
imp 1828 17340
imp 16701 17341
all 17342
all 17343
all 17344
all 17345
imp 2867 1860
imp 2905 1928
imp 17348 89
imp 17349 89
imp 2869 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 2836 17364
imp 17365 89
imp 17347 17366
imp 17367 89
imp 1854 17368
imp 496 17369
imp 1852 17370
imp 2486 17371
imp 2837 17372
all 17373
all 17374
all 17375
all 17376
all 17377
spec 1960 5 4526
spec 17378 5 17379
spec 17346 51 17380
spec 17303 0 17381
spec 17261 1 17382
spec 17228 1 17383
spec 17171 51 17384
add0 5
law 17386
mp 17163 17385 17387
mp 1758 17388 4526
mp 1758 17389 4526
mp 1378 17390 4526
* 5 51
* 17392 51
= 17393 1
spec 53 1 4526
= 17393 52
refl 17160
law 17397
subst 17396 52 1 17395 17398
subst 17394 52 1 17395 17399
mp 17161 17391 17400
mp 17159 4526 17401
intro 17402
gen 17403
mp 1797 17129 17404
intro 17405
dne 17406
gen 17407
mp 2592 17128 17408
intro 17409
imp 1272 13555
imp 17411 89
imp 17412 89
imp 350 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
all 17422
spec 1798 127 4526
= 127 112
imp 496 89
all 17426
spec 1798 17 4526
= 265 127
= 69 193
imp 17430 89
all 17431
= 59 0
imp 17433 89
spec 198 59 4526
= 0 59
imp 1386 15219
spec 189 0 4526
spec 17437 59 17438
= 231 148
imp 17440 89
all 17441
imp 17442 89
imp 1386 17443
imp 1572 17444
spec 1393 5 4526
spec 17445 1 17446
imp 2211 862
imp 17448 89
imp 17449 89
imp 350 17450
imp 17451 89
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 1386
spec 2417 292 4526
spec 17459 5 17460
mp 2510 17461 4526
mp 1382 17447 17462
imp 1302 1013
imp 17464 89
imp 17465 89
imp 350 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 17474 1386
spec 2417 112 4526
spec 17475 1 17476
mp 496 17477 4526
mp 1386 17463 17478
mp 1390 17439 17479
= 1 69
refl 59
law 17482
subst 17481 59 0 4526 17483
mp 17436 17480 17484
intro 17485
mp 17434 17435 17486
= 292 265
* 292 193
* 265 193
= 17489 17490
* 285 193
= 17492 17489
= 285 292
imp 17493 17494
* 461 193
= 17496 221
imp 17497 6320
all 17498
spec 229 292 4526
spec 17499 265 17500
spec 17495 1 17501
* 285 1
* 292 1
= 17503 17504
* 285 1451
= 17506 1
* 69 292
* 265 69
* 1451 285
= 17510 1
= 127 1
* 69 265
* 1451 292
= 17514 1
* 17 265
* 5 17516
* 292 1451
= 1 17518
= 17518 1
* 5 17
* 265 17521
* 17 112
* 292 17523
= 17524 1
* 265 17
* 5 17526
* 292 112
* 17 17528
= 17529 70
* 1 292
= 17504 17531
spec 66 265 4526
spec 17532 17 17533
refl 17527
law 17535
subst 17530 17526 17516 17534 17536
* 2733 17
* 17 292
* 17539 1
* 17 17504
= 17540 17541
* 148 1
* 112 59
= 17543 17544
all 17545
spec 86 5 4526
spec 17546 265 17547
spec 17542 17 17548
* 6662 17
* 292 17
* 17551 112
= 17552 7055
spec 17532 5 17533
refl 17550
law 17555
subst 17553 6662 2733 17554 17556
= 1 17552
* 17551 1
* 292 70
= 17559 17560
* 285 5
* 17562 1
* 285 59
= 17563 17564
all 17565
spec 86 265 4526
spec 17566 5 17567
spec 17561 17 17568
subst 17558 17550 17522 17569 17556
subst 17525 17550 17538 17557 17570
subst 17525 17538 17527 17549 17571
subst 17525 17527 17517 17537 17572
= 17518 17504
= 1395 7055
spec 66 17 4526
spec 17575 5 17576
refl 17509
law 17578
subst 17574 69 17521 17577 17579
subst 17520 17522 17517 17573 17580
subst 17519 17509 17517 17581 17579
* 17521 265
* 17523 1
* 17 1395
= 17584 17585
spec 17546 17 17547
spec 17586 265 17587
= 17514 17531
refl 17513
law 17590
subst 17589 69 17521 17577 17591
subst 17515 17583 17517 17588 17592
subst 17515 17517 17509 17582 17593
= 1 17514
= 7127 2183
imp 17596 89
all 17597
imp 17598 89
+ 2188 292
= 17 17600
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 17599 17605
imp 17606 89
imp 17607 89
imp 2181 17608
imp 17609 89
imp 17610 89
imp 350 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
= 16270 461
= 3197 461
imp 17621 89
all 17622
imp 17623 89
imp 17624 13523
= 2839 762
imp 17626 89
all 17627
imp 17628 89
= 10778 287
* 59 762
= 17631 17
imp 17632 89
imp 496 17633
imp 17634 89
imp 17635 89
imp 10803 17636
imp 17637 89
imp 17638 89
imp 3238 17639
imp 17640 89
imp 17641 89
imp 17630 17642
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
imp 17629 17656
imp 17657 89
imp 17625 17658
imp 17659 89
= 8055 762
imp 17661 89
all 17662
imp 17663 89
imp 17664 13478
= 3173 333
imp 17666 89
all 17667
imp 17668 89
= 11031 308
* 59 333
= 17671 17
imp 17672 89
imp 496 17673
imp 17674 89
imp 17675 89
imp 11056 17676
imp 17677 89
imp 17678 89
imp 10334 17679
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
+ 461 265
= 17701 762
= 1855 923
imp 17703 89
all 17704
imp 17705 89
+ 928 285
= 17 17707
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
imp 17706 17712
imp 17713 89
imp 17714 89
imp 1895 17715
imp 17716 89
imp 17717 89
imp 350 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
* 1395 292
= 17727 127
imp 17421 17728
imp 17619 17729
imp 17726 17730
imp 17702 17731
imp 17700 17732
= 1078 333
imp 17734 89
all 17735
imp 17736 89
= 285 0
imp 17737 17738
= 6884 294
imp 17740 89
all 17741
imp 17742 89
= 12697 315
* 59 294
= 17745 17
imp 17746 89
imp 496 17747
imp 17748 89
imp 17749 89
imp 13400 17750
imp 17751 89
imp 17752 89
imp 1121 17753
imp 17754 89
imp 17755 89
imp 17744 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 17743 17770
imp 17771 89
imp 17739 17772
imp 17773 89
+ 762 292
= 17775 333
= 2863 435
imp 17777 89
all 17778
imp 17779 89
+ 440 461
= 17 17781
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
imp 17780 17786
imp 17787 89
imp 17788 89
imp 431 17789
imp 17790 89
imp 17791 89
imp 350 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 1804 779
imp 17801 89
imp 17802 89
imp 350 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
= 16198 265
imp 17811 17812
imp 1919 17813
imp 17800 17814
imp 17776 17815
imp 17774 17816
all 17817
= 326 294
imp 17819 89
all 17820
imp 17821 89
= 461 0
imp 17822 17823
= 1053 287
imp 17825 89
all 17826
imp 17827 89
+ 315 112
= 17829 335
= 432 1096
imp 17831 89
all 17832
imp 17833 89
+ 1101 127
= 17 17835
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
imp 17834 17840
imp 17841 89
imp 17842 89
imp 1092 17843
imp 17844 89
imp 17845 89
imp 350 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
* 59 287
= 17855 17
imp 17856 89
imp 496 17857
imp 17858 89
imp 17859 89
imp 17854 17860
imp 17861 89
imp 17862 89
imp 424 17863
imp 17864 89
imp 17865 89
imp 17830 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
imp 17828 17880
imp 17881 89
imp 17824 17882
imp 17883 89
+ 333 285
= 17885 294
imp 17458 1921
imp 460 17887
imp 2905 17888
imp 17886 17889
imp 17884 17890
all 17891
all 17892
= 3387 287
imp 17894 89
all 17895
imp 17896 89
= 762 0
imp 17897 17898
= 297 308
imp 17900 89
all 17901
imp 17902 89
= 12872 2870
* 59 308
= 17905 17
imp 17906 89
imp 496 17907
imp 17908 89
imp 17909 89
imp 12897 17910
imp 17911 89
imp 17912 89
imp 3429 17913
imp 17914 89
imp 17915 89
imp 17904 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 17903 17930
imp 17931 89
imp 17899 17932
imp 17933 89
imp 496 17632
imp 10803 17935
imp 3238 17936
imp 17630 17937
imp 17934 17938
all 17939
all 17940
all 17941
= 3025 308
imp 17943 89
all 17944
imp 17945 89
imp 17946 1860
= 3363 315
imp 17948 89
all 17949
imp 17950 89
= 12581 1093
imp 12606 1925
imp 17953 89
imp 17954 89
imp 3067 17955
imp 17956 89
imp 17957 89
imp 17952 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17951 17972
imp 17973 89
imp 17947 17974
imp 17975 89
imp 11056 2150
imp 10334 17977
imp 17670 17978
imp 17976 17979
all 17980
all 17981
all 17982
all 17983
= 3563 292
imp 17985 89
all 17986
imp 17987 89
imp 17988 1860
= 1862 335
imp 17990 89
all 17991
imp 17992 89
= 1867 396
imp 10614 1928
imp 17995 89
imp 17996 89
imp 17994 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 17993 18011
imp 18012 89
imp 17989 18013
imp 18014 89
= 1800 315
imp 1121 2151
imp 18016 18017
imp 18015 18018
all 18019
all 18020
all 18021
all 18022
all 18023
spec 2160 461 4526
spec 18024 285 18025
spec 17984 265 18026
spec 17942 127 18027
spec 17893 112 18028
spec 17818 17 18029
spec 17733 5 18030
mp 17660 18031 4526
mp 17620 18032 4526
mp 17619 18033 4526
mp 2486 18034 4526
mp 1326 18035 4526
subst 17595 17513 112 18036 17591
subst 17512 17513 17509 17594 18037
imp 17624 13478
imp 10803 17676
imp 18040 89
imp 18041 89
imp 3238 18042
imp 18043 89
imp 18044 89
imp 17630 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 17629 18059
imp 18060 89
imp 18039 18061
imp 18062 89
imp 17664 17738
imp 11056 17750
imp 18065 89
imp 18066 89
imp 10334 18067
imp 18068 89
imp 18069 89
imp 17670 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
imp 17669 18084
imp 18085 89
imp 18064 18086
imp 18087 89
* 1395 285
= 18089 127
imp 17421 18090
imp 17619 18091
imp 17726 18092
imp 17702 18093
imp 18088 18094
imp 17737 17823
imp 13400 17860
imp 18097 89
imp 18098 89
imp 1121 18099
imp 18100 89
imp 18101 89
imp 17744 18102
imp 18103 89
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
imp 17743 18116
imp 18117 89
imp 18096 18118
imp 18119 89
= 1920 265
imp 17811 18121
imp 1919 18122
imp 17800 18123
imp 17776 18124
imp 18120 18125
all 18126
imp 17822 17898
imp 17854 17910
imp 18129 89
imp 18130 89
imp 424 18131
imp 18132 89
imp 18133 89
imp 17830 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 17828 18148
imp 18149 89
imp 18128 18150
imp 18151 89
imp 17458 17632
imp 460 18153
imp 2905 18154
imp 17886 18155
imp 18152 18156
all 18157
all 18158
= 333 0
imp 17897 18160
* 59 315
= 18162 17
imp 18163 89
imp 496 18164
imp 18165 89
imp 18166 89
imp 12897 18167
imp 18168 89
imp 18169 89
imp 3429 18170
imp 18171 89
imp 18172 89
imp 17904 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
all 18185
imp 18186 89
imp 17903 18187
imp 18188 89
imp 18161 18189
imp 18190 89
imp 496 17672
imp 10803 18192
imp 3238 18193
imp 17630 18194
imp 18191 18195
all 18196
all 18197
all 18198
spec 17984 292 18026
spec 18199 127 18200
spec 18159 112 18201
spec 18127 17 18202
spec 18095 5 18203
mp 18063 18204 4526
mp 17620 18205 4526
mp 17619 18206 4526
mp 2486 18207 4526
mp 1326 18208 4526
subst 17511 112 17509 18038 18209
* 5 17539
= 1 17510
* 17521 292
spec 17586 292 17587
* 1 285
= 17510 18215
refl 17508
law 18217
subst 18216 69 17521 17577 18218
subst 17511 18213 18211 18214 18219
subst 18212 17508 18211 18220 18218
* 292 17521
* 285 17523
= 18223 1
* 5 17551
* 285 112
* 17 18226
= 18227 70
= 17503 18215
spec 66 292 4526
spec 18229 17 18230
refl 18225
law 18232
subst 18228 17551 17539 18231 18233
* 13838 17
* 17 285
* 18236 1
* 17 17503
= 18237 18238
spec 17546 292 17547
spec 18239 17 18240
* 292 5
* 18242 17
* 285 17
* 18244 112
= 18245 7055
spec 18229 5 18230
refl 18243
law 18248
subst 18246 18242 13838 18247 18249
= 1 18245
* 18244 1
* 285 70
= 18252 18253
* 461 5
* 18255 1
* 461 59
= 18256 18257
all 18258
spec 86 292 4526
spec 18259 5 18260
spec 18254 17 18261
subst 18251 18243 18222 18262 18249
subst 18224 18243 18235 18250 18263
subst 18224 18235 18225 18241 18264
subst 18224 18225 18211 18234 18265
= 17506 17503
* 292 69
refl 18268
law 18269
subst 18267 69 17521 17577 18270
subst 17507 18222 18211 18266 18271
subst 17507 18211 17508 18221 18272
subst 17507 17508 17509 18210 18273
subst 17505 69 193 4526 18274
mp 17491 17502 18275
mp 17488 4526 18276
intro 18277
gen 18278
mp 17432 17487 18279
intro 18280
dne 18281
mp 17429 4526 18282
intro 18283
gen 18284
mp 17427 17428 18285
intro 18286
dne 18287
mp 17425 4526 18288
intro 18289
gen 18290
mp 17423 17424 18291
intro 18292
dne 18293
mp 16084 4526 18294
intro 18295
gen 18296
mp 17423 17424 18297
intro 18298
dne 18299
mp 37 4526 18300
intro 18301
gen 18302
mp 2460 16105 18303
intro 18304
dne 18305
mp 104 4526 18306
intro 18307
spec 17040 1 17041
mp 2456 18309 4526
mp 2559 18310 4526
subst 4541 1 0 18311 4561
subst 14528 0 1 18312 17044
mp 104 4526 18313
intro 18314
mp 16083 18308 18315
intro 18316
dne 18317
intro 18318
intro 18319
gen 18320
gen 18321
gen 18322
gen 18323
mp 2565 17410 18324
intro 18325
mp 2423 4526 4526
intro 18327
intro 18328
mp 2446 4526 18329
intro 18330
dne 18331
mp 2422 18332 4526
intro 18333
intro 18334
gen 18335
gen 18336
gen 18337
mp 2452 18326 18338
intro 18339
imp 2075 1386
all 18341
imp 2417 18342
all 18343
imp 2060 1386
all 18345
ind 2417
spec 2062 1 4526
mp 2060 18348 4526
subst 4541 1 51 18349 4561
spec 1045 0 4526
subst 1386 51 1 18350 18351
intro 18352
gen 18353
mp 18346 18347 18354
imp 13880 390
all 18356
all 18357
imp 18358 13900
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
= 5 663
imp 18370 89
imp 496 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
imp 18369 18376
spec 2119 5 4526
spec 18377 1 18378
mp 2075 18379 4526
subst 4229 5 2110 4526 4537
= 231 247
imp 18382 89
all 18383
imp 18384 89
= 231 249
imp 18386 89
all 18387
imp 18388 89
= 231 250
imp 18390 89
all 18391
imp 18392 89
imp 1386 18393
imp 18389 18394
spec 1393 168 4526
spec 18395 1 18396
spec 1045 17 4526
mp 18385 18397 18398
imp 496 1386
spec 18400 1 4526
mp 2109 18401 4526
mp 1386 18399 18402
subst 1386 2110 5 18381 18403
intro 18404
mp 2111 4526 4526
intro 18406
intro 18407
mp 2113 4526 18408
intro 18409
dne 18410
mp 2111 18405 18411
intro 18412
mp 2109 4526 4526
intro 18414
intro 18415
mp 2113 4526 18416
intro 18417
dne 18418
mp 2109 18413 18419
intro 18420
mp 2114 18421 4526
mp 1382 4526 18422
intro 18423
gen 18424
mp 2116 18380 18425
intro 18426
dne 18427
intro 18428
gen 18429
intro 18430
gen 18431
mp 18344 18355 18432
mp 2418 18340 18433
intro 18434
imp 16262 15563
imp 15763 15571
imp 18437 89
imp 18438 89
imp 15505 18439
imp 18440 89
imp 18441 89
imp 16269 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 16268 18456
imp 18457 89
imp 18436 18458
imp 18459 89
= 6343 0
imp 16378 18461
* 59 11754
= 18463 17
imp 18464 89
imp 496 18465
imp 18466 89
imp 18467 89
imp 16350 18468
imp 18469 89
imp 18470 89
imp 15817 18471
imp 18472 89
imp 18473 89
imp 16384 18474
imp 18475 89
imp 18476 89
all 18477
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
imp 16383 18488
imp 18489 89
imp 18462 18490
imp 18491 89
imp 16496 15192
* 59 11783
= 18494 17
imp 18495 89
imp 496 18496
imp 18497 89
imp 18498 89
imp 16468 18499
imp 18500 89
imp 18501 89
imp 15935 18502
imp 18503 89
imp 18504 89
imp 16502 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 16501 18519
imp 18520 89
imp 18493 18521
imp 18522 89
* 394 1
* 470 18524
* 18525 1264
* 307 17
= 18526 18527
+ 14583 1
= 18529 3539
imp 18530 89
all 18531
imp 18532 89
+ 3544 14582
= 17 18534
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
imp 18533 18539
imp 18540 89
imp 18541 89
imp 16002 18542
imp 18543 89
imp 18544 89
imp 350 18545
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
+ 14610 1
= 18554 2613
imp 18555 89
all 18556
imp 18557 89
+ 2618 14609
= 17 18559
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
imp 18558 18564
imp 18565 89
imp 18566 89
imp 2610 18567
imp 18568 89
imp 18569 89
imp 350 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
+ 14640 1
= 18579 2280
imp 18580 89
all 18581
imp 18582 89
+ 2285 14639
= 17 18584
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 18583 18589
imp 18590 89
imp 18591 89
imp 2277 18592
imp 18593 89
imp 18594 89
imp 350 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
+ 469 394
= 18604 307
+ 307 469
= 18606 978
* 1077 292
s 18608
+ 18609 1
= 18610 2351
imp 18611 89
all 18612
imp 18613 89
+ 2356 18608
= 17 18615
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
imp 18614 18620
imp 18621 89
imp 18622 89
imp 2348 18623
imp 18624 89
imp 18625 89
imp 350 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
= 248 2613
imp 18635 89
all 18636
imp 18637 89
+ 2618 112
= 17 18639
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 18638 18644
imp 18645 89
imp 18646 89
imp 2610 18647
imp 18648 89
imp 18649 89
imp 350 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
imp 18655 89
all 18656
imp 18657 89
* 18527 1
* 18659 2377
= 18660 14582
= 16595 978
imp 18662 89
all 18663
imp 18664 89
= 2377 0
imp 18665 18666
= 2863 763
imp 18668 89
all 18669
imp 18670 89
+ 1077 112
= 18672 325
imp 7441 89
imp 15923 18674
imp 18675 89
imp 18676 89
imp 350 18677
imp 18678 89
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
all 18683
imp 18684 89
+ 762 461
* 59 18686
= 18687 17
imp 18688 89
imp 496 18689
imp 18690 89
imp 18691 89
imp 18685 18692
imp 18693 89
imp 18694 89
imp 16624 18695
imp 18696 89
imp 18697 89
imp 18673 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18671 18712
imp 18713 89
imp 18667 18714
imp 18715 89
imp 18661 18716
imp 18658 18717
imp 18603 18718
imp 18634 18719
imp 18607 18720
+ 978 307
= 18722 763
* 325 285
s 18724
+ 18725 1
= 18726 5927
imp 18727 89
all 18728
imp 18729 89
+ 5932 18724
= 17 18731
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 18730 18736
imp 18737 89
imp 18738 89
imp 15481 18739
imp 18740 89
imp 18741 89
imp 350 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
imp 18747 89
all 18748
imp 18749 89
= 248 2280
imp 18751 89
all 18752
imp 18753 89
+ 2285 112
= 17 18755
imp 18756 89
all 18757
imp 18758 89
imp 18759 89
imp 18754 18760
imp 18761 89
imp 18762 89
imp 2277 18763
imp 18764 89
imp 18765 89
imp 350 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
= 15566 14609
+ 2278 1
= 18776 763
imp 18777 89
all 18778
imp 18779 89
= 11656 0
imp 18780 18781
= 3197 846
imp 18783 89
all 18784
imp 18785 89
+ 325 112
= 18787 433
= 169 397
imp 18789 89
all 18790
imp 18791 89
imp 18792 390
all 18793
all 18794
imp 8896 89
imp 18795 18796
imp 18797 89
imp 18798 89
imp 350 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 7751 89
imp 16612 18808
imp 18809 89
imp 18810 89
imp 350 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
all 18817
imp 18818 89
+ 333 762
* 59 18820
= 18821 17
imp 18822 89
imp 496 18823
imp 18824 89
imp 18825 89
imp 18819 18826
imp 18827 89
imp 18828 89
imp 18807 18829
imp 18830 89
imp 18831 89
imp 18788 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
imp 18786 18846
imp 18847 89
imp 18782 18848
imp 18849 89
imp 18775 18850
imp 18774 18851
imp 15763 18852
imp 18750 18853
imp 18723 18854
all 18855
+ 763 978
= 18857 846
imp 5295 89
imp 2348 18859
imp 18860 89
imp 18861 89
imp 350 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
+ 2349 1
= 18871 846
imp 18872 89
all 18873
imp 18874 89
= 11754 0
imp 18875 18876
= 8055 1077
imp 18878 89
all 18879
imp 18880 89
+ 433 112
= 18882 2878
= 169 3402
imp 18884 89
all 18885
imp 18886 89
imp 18887 390
all 18888
all 18889
imp 9330 89
imp 18890 18891
imp 18892 89
imp 18893 89
imp 350 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 8986 89
imp 18795 18903
imp 18904 89
imp 18905 89
imp 350 18906
imp 18907 89
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
+ 294 333
* 59 18915
= 18916 17
imp 18917 89
imp 496 18918
imp 18919 89
imp 18920 89
imp 18914 18921
imp 18922 89
imp 18923 89
imp 18902 18924
imp 18925 89
imp 18926 89
imp 18883 18927
imp 18928 89
imp 18929 89
all 18930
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
imp 18881 18941
imp 18942 89
imp 18877 18943
imp 18944 89
imp 18464 18945
imp 18870 18946
imp 16350 18947
imp 15817 18948
imp 18858 18949
all 18950
all 18951
+ 5925 1
= 18953 1077
imp 18954 89
all 18955
imp 18956 89
= 11783 0
imp 18957 18958
= 1078 325
imp 18960 89
all 18961
imp 18962 89
+ 2878 112
= 18964 3211
= 169 3040
imp 18966 89
all 18967
imp 18968 89
imp 18969 390
all 18970
all 18971
imp 9747 89
imp 18972 18973
imp 18974 89
imp 18975 89
imp 350 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 9420 89
imp 18890 18985
imp 18986 89
imp 18987 89
imp 350 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
+ 287 294
* 59 18997
= 18998 17
imp 18999 89
imp 496 19000
imp 19001 89
imp 19002 89
imp 18996 19003
imp 19004 89
imp 19005 89
imp 18984 19006
imp 19007 89
imp 19008 89
imp 18965 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
all 19021
imp 19022 89
imp 18963 19023
imp 19024 89
imp 18959 19025
imp 19026 89
imp 18495 19027
imp 496 19028
imp 16468 19029
imp 15935 19030
imp 16502 19031
all 19032
all 19033
all 19034
+ 7184 1
= 19036 325
imp 19037 89
all 19038
imp 19039 89
imp 19040 1860
= 326 433
imp 19042 89
all 19043
imp 19044 89
+ 3211 112
= 19046 4296
= 169 3604
imp 19048 89
all 19049
imp 19050 89
imp 19051 390
all 19052
all 19053
* 5506 5
s 19055
= 395 19056
imp 19057 89
all 19058
imp 19059 89
* 1 19056
+ 19061 265
= 17 19062
imp 19063 89
all 19064
imp 19065 89
imp 19066 89
imp 19060 19067
imp 19068 89
imp 19069 89
imp 19054 19070
imp 19071 89
imp 19072 89
imp 350 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 9837 89
imp 18972 19082
imp 19083 89
imp 19084 89
imp 350 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 1925
imp 19094 89
imp 19095 89
imp 19081 19096
imp 19097 89
imp 19098 89
imp 19047 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
all 19111
imp 19112 89
imp 19045 19113
imp 19114 89
imp 19041 19115
imp 19116 89
imp 1854 19117
imp 496 19118
imp 18685 19119
imp 16624 19120
imp 18673 19121
all 19122
all 19123
all 19124
all 19125
= 1800 433
= 4038 292
imp 19128 89
all 19129
imp 19130 89
imp 19131 1860
= 1862 2878
imp 19133 89
all 19134
imp 19135 89
= 1867 1094
imp 4080 1928
imp 19138 89
imp 19139 89
imp 19137 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
all 19152
imp 19153 89
imp 19136 19154
imp 19155 89
imp 19132 19156
imp 19157 89
imp 1854 19158
imp 496 19159
imp 1852 19160
imp 18807 19161
imp 19127 19162
all 19163
all 19164
all 19165
all 19166
all 19167
spec 1960 307 4526
spec 19168 469 19169
spec 19126 1264 19170
spec 19035 394 19171
spec 18952 18527 19172
spec 18856 470 19173
spec 18721 18524 19174
= 18606 1
+ 469 265
s 19177
+ 307 292
s 19179
= 19180 193
refl 19178
law 19182
subst 19181 19177 285 4526 19183
+ 265 292
+ 51 19185
+ 51 19186
= 1 19180
= 19180 1
+ 19186 51
+ 292 285
+ 51 19191
+ 19192 51
= 19193 1
+ 19185 51
+ 51 19195
+ 19191 51
+ 51 19197
= 19198 231
= 19197 1
+ 51 292
+ 265 19201
+ 292 231
+ 51 1862
= 19203 19204
spec 6574 51 6575
spec 19205 292 19206
+ 292 51
+ 265 19208
+ 285 51
+ 292 19210
= 19211 1862
+ 1 285
= 286 19213
spec 15 292 4526
spec 19214 51 19215
refl 19209
law 19217
subst 19212 19208 19201 19216 19218
+ 19191 1
+ 292 286
= 19220 19221
+ 6326 1
= 19223 6571
all 19224
spec 23 265 4526
spec 19225 292 19226
spec 19222 51 19227
subst 19200 19209 19202 19219 19228
subst 19200 19202 19186 19207 19229
refl 19196
law 19231
subst 19199 19195 19186 19230 19232
+ 19192 1
+ 51 19220
= 19234 19235
+ 4615 1
+ 51 8
= 19237 19238
all 19239
spec 23 51 4526
spec 19240 19185 19241
spec 19236 51 19242
subst 19194 19196 19187 19233 19243
s 19186
= 1 19193
+ 19186 0
s 19247
+ 19192 0
s 19249
= 19250 193
add0 19186
law 19252
refl 19248
law 19254
subst 19251 19247 19186 19253 19255
addS 19186 0
law 19257
subst 19194 19248 19245 19256 19258
refl 19190
law 19260
subst 19246 19190 19245 19259 19261
= 19179 1
+ 19201 265
+ 51 285
+ 19265 292
= 19266 1
+ 51 11656
+ 51 11754
= 19269 231
spec 19214 265 19215
refl 19268
law 19272
subst 19270 11656 19185 19271 19273
+ 19265 1
+ 51 286
= 19275 19276
spec 19240 292 19241
spec 19277 265 19278
subst 19267 19268 19186 19274 19279
= 19179 6472
= 307 1
= 1 19210
= 19210 1
+ 292 0
s 19285
+ 285 0
s 19287
= 19288 193
add0 292
law 19290
refl 19286
law 19292
subst 19289 19285 292 19291 19293
addS 292 0
law 19295
subst 19284 19286 469 19294 19296
refl 19208
law 19298
subst 19283 19208 469 19297 19299
subst 19282 19208 19201 19216 19300
refl 19177
law 19302
subst 19281 469 19201 19301 19303
subst 19263 19264 19186 19280 19304
subst 19181 19177 19186 19305 19183
subst 19189 19245 19190 19262 19306
subst 19189 19190 19187 19244 19307
subst 19188 19178 19187 19308 19183
+ 19201 4584
+ 19265 19201
= 19311 1
+ 292 4584
+ 51 19313
+ 285 19201
+ 51 19315
= 19316 231
= 19315 1
+ 285 231
= 19319 19276
+ 461 8
+ 5 2839
= 19321 19322
all 19323
spec 34 292 4526
spec 19324 51 19325
spec 19320 265 19326
subst 19318 19268 19186 19274 19327
refl 19314
law 19329
subst 19317 19313 19186 19328 19330
spec 19277 4584 19278
subst 19312 19314 19187 19331 19332
+ 19201 394
+ 19265 469
= 19335 19275
= 469 1
spec 6473 51 6474
= 1 19208
= 19208 1
= 19286 193
add0 265
law 19342
refl 4639
law 19344
subst 19341 4638 265 19343 19345
addS 265 0
law 19347
subst 19340 4639 394 19346 19348
refl 4633
law 19350
subst 19339 4633 394 19349 19351
subst 19337 4633 4584 19338 19352
refl 19334
law 19354
subst 19336 394 4584 19353 19355
+ 1 469
= 18606 19357
refl 18604
law 19359
subst 19358 469 19201 19301 19360
subst 19176 19334 19310 19356 19361
subst 19176 19310 19187 19333 19362
subst 19176 19187 19178 19309 19363
subst 19176 19178 307 19184 19364
mp 18605 19175 19365
imp 2181 5155
imp 19367 89
imp 19368 89
imp 350 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
imp 19374 89
all 19375
imp 19376 89
* 1077 112
s 19378
+ 19379 1
= 19380 2351
imp 19381 89
all 19382
imp 19383 89
+ 2356 19378
= 17 19385
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
imp 19384 19390
imp 19391 89
imp 19392 89
imp 2348 19393
imp 19394 89
imp 19395 89
imp 350 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
imp 19377 19404
spec 1794 285 4526
spec 19405 17 19406
mp 2486 19407 4526
mp 18603 19366 19408
* 846 112
s 19410
+ 19411 1
= 19412 2280
imp 19413 89
all 19414
imp 19415 89
+ 2285 19410
= 17 19417
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
imp 19416 19422
imp 19423 89
imp 19424 89
imp 2277 19425
imp 19426 89
imp 19427 89
imp 350 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 17458 19436
spec 1794 292 4526
spec 19437 5 19438
mp 2510 19439 4526
mp 18578 19409 19440
+ 12534 1
= 19442 2613
imp 19443 89
all 19444
imp 19445 89
+ 2618 12533
= 17 19447
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
imp 19446 19452
imp 19453 89
imp 19454 89
imp 2610 19455
imp 19456 89
imp 19457 89
imp 350 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
imp 19463 89
all 19464
imp 19465 89
imp 17811 19466
spec 1794 265 4526
spec 19467 1 19468
mp 17421 19469 4526
mp 18553 19441 19470
* 18527 470
* 19472 2377
= 19473 1
* 5 18524
* 19475 127
* 469 19476
* 470 1
* 19478 112
* 394 19479
+ 19477 19480
* 17 470
* 19482 265
* 307 19483
* 18527 5
* 19485 127
* 469 19486
+ 19484 19487
= 19488 1
* 469 17
* 394 17
+ 19490 19491
* 307 112
* 469 112
+ 19493 19494
* 193 112
= 19495 19496
= 1 461
= 1 19179
subst 19499 19177 285 4526 19303
refl 285
law 19501
subst 19498 285 19177 19500 19502
= 19495 1
+ 17516 17539
+ 17 19505
+ 17 19506
* 19178 17
* 19180 112
= 1 19509
= 19509 1
* 19187 17
+ 51 19192
* 19513 112
= 19514 1
* 19186 17
+ 11936 19516
* 19192 112
+ 4587 19518
= 19519 1
+ 17 19516
+ 112 19518
= 19522 113
= 19518 1
* 19185 17
+ 11936 19525
* 19191 112
+ 4587 19527
= 19528 1
+ 17 19525
+ 112 19527
= 19531 113
= 19527 1
+ 17526 17551
+ 17528 18226
= 19535 1
+ 17516 17551
+ 13931 18226
+ 13931 1
= 19538 19539
refl 19537
law 19541
subst 19540 17551 17539 18231 19542
+ 1 18226
= 19535 19544
refl 19534
law 19546
subst 19545 17526 17516 17534 19547
subst 19536 19537 19505 19543 19548
* 19191 1
+ 17504 17503
= 19550 19551
* 6326 1
+ 17503 59
= 19553 19554
all 19555
spec 80 265 4526
spec 19556 292 19557
spec 19552 17 19558
subst 19533 19534 19505 19549 19559
refl 19530
law 19561
subst 19532 19525 19505 19560 19562
+ 1 19527
= 19528 19564
spec 56 17 4526
refl 19526
law 19567
subst 19565 11936 17 19566 19568
subst 19529 19530 19506 19563 19569
* 19192 1
+ 55 19550
= 19571 19572
spec 4619 19185 4620
spec 19573 17 19574
subst 19524 19526 19506 19570 19575
refl 19521
law 19577
subst 19523 19516 19506 19576 19578
+ 1 19518
= 19519 19580
refl 19517
law 19582
subst 19581 11936 17 19566 19583
subst 19520 19521 19507 19579 19584
* 19513 1
+ 55 19571
= 19586 19587
spec 4619 19186 4620
spec 19588 17 19589
subst 19515 19517 19507 19585 19590
= 19509 7055
refl 19508
law 19593
subst 19592 19178 19187 19308 19594
subst 19511 19512 19507 19591 19595
subst 19510 19508 19507 19596 19594
+ 17 17539
+ 17 17516
+ 19598 19599
+ 112 13992
+ 112 13931
+ 19601 19602
= 19603 1
+ 17539 19599
+ 17 19605
+ 13992 19602
+ 112 19607
= 19608 113
= 19607 1
+ 17539 17516
+ 17 19611
+ 13992 13931
+ 112 19613
= 19614 113
+ 13992 1
+ 1 13992
= 19616 19617
spec 15 17539 4526
spec 19618 17516 19619
refl 19612
law 19621
subst 19615 19611 19505 19620 19622
+ 13992 113
+ 112 19616
= 19624 19625
* 127 461
+ 19627 8
+ 19627 1
+ 5 19629
= 19628 19630
all 19631
spec 34 17539 4526
spec 19632 17 19633
spec 19626 17516 19634
subst 19610 19612 19506 19623 19635
refl 19606
law 19637
subst 19609 19605 19506 19636 19638
+ 19601 1
= 19640 19625
+ 127 5
+ 19642 1
+ 127 8
= 19643 19644
all 19645
spec 23 17 4526
spec 19646 17539 19647
spec 19641 19599 19648
subst 19604 19606 19507 19639 19649
+ 19598 19491
+ 19601 19494
= 19652 19640
= 19494 1
* 4584 17
* 19201 112
= 19656 1
+ 11936 17526
+ 4587 17528
= 19659 1
+ 17 17526
+ 112 17528
= 19662 113
refl 19661
law 19664
subst 19663 17526 17516 17534 19665
+ 1 17528
= 19659 19667
refl 19658
law 19669
subst 19668 11936 17 19566 19670
subst 19660 19661 19599 19666 19671
* 19201 1
+ 55 17504
= 19673 19674
spec 4619 265 4620
spec 19675 17 19676
subst 19657 19658 19599 19672 19677
= 19494 7055
refl 19491
law 19680
subst 19679 394 4584 19353 19681
subst 19654 19655 19599 19678 19682
refl 19651
law 19684
subst 19653 19491 19599 19683 19685
+ 1 19494
= 19495 19687
= 19493 1
* 19201 17
* 19265 112
= 19691 1
+ 11936 17551
+ 4587 18226
= 19694 1
+ 17 17551
+ 112 18226
= 19697 113
refl 19696
law 19699
subst 19698 17551 17539 18231 19700
= 19694 19544
refl 19693
law 19703
subst 19702 11936 17 19566 19704
subst 19695 19696 19598 19701 19705
* 19265 1
+ 55 17503
= 19707 19708
spec 4619 292 4620
spec 19709 17 19710
subst 19692 19693 19598 19706 19711
= 19493 7055
refl 19490
law 19714
subst 19713 469 19201 19301 19715
subst 19689 19690 19598 19712 19716
refl 19492
law 19718
subst 19688 19490 19598 19717 19719
subst 19504 19651 19600 19686 19720
subst 19504 19600 19507 19650 19721
subst 19504 19507 19508 19597 19722
subst 19497 19177 285 19503 19723
* 307 1
+ 19725 19487
= 19726 19495
= 1 19483
+ 292 394
= 19729 285
imp 16418 1860
imp 2905 17316
imp 19732 89
imp 19733 89
imp 16424 19734
imp 19735 89
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
imp 16423 19748
imp 19749 89
imp 19731 19750
imp 19751 89
+ 285 469
= 19753 461
* 70 265
= 19755 112
imp 18658 19756
imp 2486 19757
imp 17619 19758
imp 19754 19759
imp 17660 19760
+ 461 307
= 19762 762
= 13608 127
imp 18774 19764
imp 13728 19765
imp 17726 19766
imp 19763 19767
imp 17700 19768
all 19769
+ 762 978
= 19771 333
imp 18870 16199
imp 1919 19773
imp 1892 19774
imp 19772 19775
imp 17774 19776
all 19777
all 19778
imp 496 1921
imp 460 19780
imp 2905 19781
imp 16424 19782
imp 17884 19783
all 19784
all 19785
all 19786
imp 17897 1860
imp 12897 1925
imp 19789 89
imp 19790 89
imp 3429 19791
imp 19792 89
imp 19793 89
imp 17904 19794
imp 19795 89
imp 19796 89
all 19797
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
all 19806
imp 19807 89
imp 17903 19808
imp 19809 89
imp 19788 19810
imp 19811 89
imp 10803 2150
imp 3238 19813
imp 17630 19814
imp 19812 19815
all 19816
all 19817
all 19818
all 19819
= 3025 292
imp 19821 89
all 19822
imp 19823 89
imp 19824 1860
= 1862 315
imp 19826 89
all 19827
imp 19828 89
= 1867 1093
imp 3067 1928
imp 19831 89
imp 19832 89
imp 19830 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19829 19847
imp 19848 89
imp 19825 19849
imp 19850 89
= 1800 308
imp 10334 2151
imp 19852 19853
imp 19851 19854
all 19855
all 19856
all 19857
all 19858
all 19859
spec 2160 285 4526
spec 19860 292 19861
spec 19820 127 19862
spec 19787 394 19863
spec 19779 17 19864
spec 19770 5 19865
spec 19761 18524 19866
mp 19752 19867 4526
= 19753 1
subst 19499 19177 19186 19305 19303
= 19753 286
refl 19729
law 19872
subst 19871 394 4584 19353 19873
subst 19869 19313 19186 19328 19874
subst 19869 19186 19177 19870 19875
subst 19869 19177 285 4526 19876
mp 19730 19868 19877
mp 2486 19878 4526
mp 2510 19879 4526
mp 18553 19880 19470
refl 19476
law 19882
subst 19728 19476 17 19881 19883
* 469 1
+ 19493 19885
= 19886 19495
= 1 19486
= 19177 285
imp 16449 302
imp 16468 16203
imp 19891 89
imp 19892 89
imp 2905 19893
imp 19894 89
imp 19895 89
imp 16456 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
all 19902
imp 19903 89
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
imp 16454 19910
imp 19911 89
imp 19890 19912
imp 19913 89
= 3197 978
imp 19915 89
all 19916
imp 19917 89
imp 19918 1860
= 2863 762
imp 19920 89
all 19921
imp 19922 89
= 18672 287
imp 18685 1925
imp 19925 89
imp 19926 89
imp 3238 19927
imp 19928 89
imp 19929 89
imp 19924 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
imp 19923 19944
imp 19945 89
imp 19919 19946
imp 19947 89
= 19179 461
* 18659 127
= 19950 112
imp 17811 19951
imp 18603 19952
imp 17619 19953
imp 19949 19954
imp 19948 19955
= 8055 763
imp 19957 89
all 19958
imp 19959 89
imp 19960 13523
= 3197 333
imp 19962 89
all 19963
imp 19964 89
= 18787 308
imp 18819 17636
imp 19967 89
imp 19968 89
imp 10334 19969
imp 19970 89
imp 19971 89
imp 19966 19972
imp 19973 89
imp 19974 89
all 19975
imp 19976 89
imp 19977 89
all 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
imp 19965 19986
imp 19987 89
imp 19961 19988
imp 19989 89
+ 978 285
= 19991 762
= 497 127
imp 17458 19993
imp 15763 19994
imp 17726 19995
imp 19992 19996
imp 19990 19997
all 19998
= 1078 846
imp 20000 89
all 20001
imp 20002 89
imp 20003 13478
= 8055 294
imp 20005 89
all 20006
imp 20007 89
= 18882 315
imp 18914 17676
imp 20010 89
imp 20011 89
imp 1121 20012
imp 20013 89
imp 20014 89
imp 20009 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 20008 20029
imp 20030 89
imp 20004 20031
imp 20032 89
+ 763 461
= 20034 333
imp 19377 13609
imp 16350 20036
imp 1892 20037
imp 20035 20038
imp 20033 20039
all 20040
all 20041
= 326 1077
imp 20043 89
all 20044
imp 20045 89
imp 20046 17738
= 1078 287
imp 20048 89
all 20049
imp 20050 89
= 18964 335
imp 18996 17750
imp 20053 89
imp 20054 89
imp 424 20055
imp 20056 89
imp 20057 89
imp 20052 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 20051 20072
imp 20073 89
imp 20047 20074
imp 20075 89
imp 496 16199
imp 16468 20077
imp 2905 20078
imp 16456 20079
imp 20076 20080
all 20081
all 20082
all 20083
= 3387 325
imp 20085 89
all 20086
imp 20087 89
imp 20088 1860
= 326 308
imp 20090 89
all 20091
imp 20092 89
= 19046 2870
imp 3429 19096
imp 20095 89
imp 20096 89
imp 20094 20097
imp 20098 89
imp 20099 89
all 20100
imp 20101 89
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 20093 20111
imp 20112 89
imp 20089 20113
imp 20114 89
imp 18685 2150
imp 3238 20116
imp 19924 20117
imp 20115 20118
all 20119
all 20120
all 20121
all 20122
spec 19860 469 19861
spec 20123 112 20124
spec 20084 265 20125
spec 20042 17 20126
spec 19999 470 20127
spec 19956 1 20128
mp 19914 20129 4526
mp 19889 20130 4526
mp 2486 20131 4526
mp 18578 20132 19440
mp 17421 20133 4526
refl 19479
law 20135
subst 19888 19479 17 20134 20136
subst 19887 17 19479 20137 19719
subst 19727 17 19476 19884 20138
subst 19489 19492 18527 19724 20139
* 1 14924
* 5 2797
* 1 20142
* 265 292
* 112 20144
* 5 20145
* 1 20146
* 5 13931
* 1 20148
* 1 14865
* 127 265
* 5 20151
* 1 20152
* 127 20144
* 5 20154
* 1 20155
* 5 14039
* 1 20157
+ 20156 20158
+ 20153 20159
+ 20150 20160
+ 20149 20161
+ 20147 20162
+ 20143 20163
+ 20141 20164
= 1 19488
+ 20147 20149
+ 20143 20167
+ 20141 20168
+ 20161 20169
* 17 20144
* 5 20171
* 292 285
* 265 20173
* 17 20174
* 5 20175
* 17 14073
* 5 20177
+ 20176 20178
+ 20172 20179
+ 17517 20180
* 5 14123
* 17 14039
* 5 20183
* 127 20173
* 17 20185
* 5 20186
* 127 285
* 17 20188
* 5 20189
+ 20187 20190
+ 20184 20191
+ 20182 20192
+ 20181 20193
= 20194 1
+ 20149 20160
+ 20147 20196
+ 20143 20197
+ 20141 20198
+ 20150 20199
+ 20190 20180
+ 20187 20201
+ 20184 20202
+ 20182 20203
+ 17517 20204
= 20205 1
+ 20150 20198
+ 20141 20207
+ 17517 20203
+ 20182 20209
+ 20182 1
= 20210 20211
= 20209 1
+ 20150 20197
+ 20143 20214
+ 17517 20202
+ 20184 20216
+ 20184 1
= 20217 20218
= 20216 1
+ 20150 20196
+ 20147 20221
+ 17517 20201
+ 20187 20223
+ 20187 1
= 20224 20225
+ 20190 1
+ 17517 20227
+ 17517 1
+ 20190 20229
= 20228 20230
* 17 13931
+ 20232 8
+ 20232 1
+ 5 20234
= 20233 20235
all 20236
spec 34 20150 4526
spec 20237 20149 20238
spec 20231 20160 20239
refl 20222
law 20241
subst 20226 20221 20162 20240 20242
+ 17517 20225
+ 20187 20229
= 20244 20245
spec 20237 20147 20238
spec 20246 20196 20247
subst 20220 20222 20163 20243 20248
refl 20215
law 20250
subst 20219 20214 20163 20249 20251
+ 17517 20218
+ 20184 20229
= 20253 20254
spec 20237 20143 20238
spec 20255 20197 20256
subst 20213 20215 20164 20252 20257
refl 20208
law 20259
subst 20212 20207 20164 20258 20260
+ 17517 20211
+ 20182 20229
= 20262 20263
spec 20237 20141 20238
spec 20264 20198 20265
subst 20206 20208 20165 20261 20266
+ 20160 20169
+ 20150 20268
+ 20180 20193
+ 17517 20270
= 20271 20229
= 20270 1
+ 20149 20159
+ 20147 20274
+ 20143 20275
+ 20141 20276
+ 20153 20277
+ 20190 20179
+ 20187 20279
+ 20184 20280
+ 20182 20281
+ 20172 20282
= 20283 1
+ 20153 20276
+ 20141 20285
+ 20172 20281
+ 20182 20287
= 20288 20211
= 20287 1
+ 20153 20275
+ 20143 20291
+ 20172 20280
+ 20184 20293
= 20294 20218
= 20293 1
+ 20153 20274
+ 20147 20297
+ 20172 20279
+ 20187 20299
= 20300 20225
+ 20172 20227
+ 20172 1
+ 20190 20303
= 20302 20304
* 112 20173
* 17 20306
+ 20307 8
+ 20307 1
+ 5 20309
= 20308 20310
all 20311
spec 34 20153 4526
spec 20312 20149 20313
spec 20305 20159 20314
refl 20298
law 20316
subst 20301 20297 20196 20315 20317
+ 20172 20225
+ 20187 20303
= 20319 20320
spec 20312 20147 20313
spec 20321 20274 20322
subst 20296 20298 20197 20318 20323
refl 20292
law 20325
subst 20295 20291 20197 20324 20326
+ 20172 20218
+ 20184 20303
= 20328 20329
spec 20312 20143 20313
spec 20330 20275 20331
subst 20290 20292 20198 20327 20332
refl 20286
law 20334
subst 20289 20285 20198 20333 20335
+ 20172 20211
+ 20182 20303
= 20337 20338
spec 20312 20141 20313
spec 20339 20276 20340
subst 20284 20286 20199 20336 20341
+ 20159 20169
+ 20153 20343
+ 20179 20193
+ 20172 20345
= 20346 20303
= 20345 1
+ 20149 20158
+ 20147 20349
+ 20143 20350
+ 20141 20351
+ 20156 20352
+ 20190 20178
+ 20187 20354
+ 20184 20355
+ 20182 20356
+ 20176 20357
= 20358 1
+ 20156 20351
+ 20141 20360
+ 20176 20356
+ 20182 20362
= 20363 20211
= 20362 1
+ 20156 20350
+ 20143 20366
+ 20176 20355
+ 20184 20368
= 20369 20218
= 20368 1
+ 20156 20349
+ 20147 20372
+ 20176 20354
+ 20187 20374
= 20375 20225
+ 20176 20227
+ 20176 1
+ 20190 20378
= 20377 20379
* 285 461
* 292 20381
* 112 20382
* 17 20383
+ 20384 8
+ 20384 1
+ 5 20386
= 20385 20387
all 20388
spec 34 20156 4526
spec 20389 20149 20390
spec 20380 20158 20391
refl 20373
law 20393
subst 20376 20372 20274 20392 20394
+ 20176 20225
+ 20187 20378
= 20396 20397
spec 20389 20147 20390
spec 20398 20349 20399
subst 20371 20373 20275 20395 20400
refl 20367
law 20402
subst 20370 20366 20275 20401 20403
+ 20176 20218
+ 20184 20378
= 20405 20406
spec 20389 20143 20390
spec 20407 20350 20408
subst 20365 20367 20276 20404 20409
refl 20361
law 20411
subst 20364 20360 20276 20410 20412
+ 20176 20211
+ 20182 20378
= 20414 20415
spec 20389 20141 20390
spec 20416 20351 20417
subst 20359 20361 20277 20413 20418
+ 20158 20169
+ 20156 20420
+ 20178 20193
+ 20176 20422
= 20423 20378
= 20422 1
+ 20158 20168
+ 20141 20426
+ 20178 20192
+ 20182 20428
= 20429 20211
= 20428 1
+ 20158 20167
+ 20143 20432
+ 20178 20191
+ 20184 20434
= 20435 20218
= 20434 1
+ 20158 20149
+ 20147 20438
+ 20178 20190
+ 20187 20440
= 20441 20225
+ 20178 1
+ 1 20178
= 20443 20444
spec 15 20158 4526
spec 20445 20149 20446
refl 20439
law 20448
subst 20442 20438 20349 20447 20449
+ 20178 20225
+ 20187 20443
= 20451 20452
* 112 14129
* 17 20454
+ 20455 8
+ 20455 1
+ 5 20457
= 20456 20458
all 20459
spec 34 20158 4526
spec 20460 20147 20461
spec 20453 20149 20462
subst 20437 20439 20350 20450 20463
refl 20433
law 20465
subst 20436 20432 20350 20464 20466
+ 20178 20218
+ 20184 20443
= 20468 20469
spec 20460 20143 20461
spec 20470 20167 20471
subst 20431 20433 20351 20467 20472
refl 20427
law 20474
subst 20430 20426 20351 20473 20475
+ 20178 20211
+ 20182 20443
= 20477 20478
spec 20460 20141 20461
spec 20479 20168 20480
subst 20425 20427 20352 20476 20481
refl 20421
law 20483
subst 20424 20420 20352 20482 20484
+ 20179 1
+ 20176 20443
= 20486 20487
+ 20384 5
+ 20489 1
= 20490 20385
all 20491
spec 23 20156 4526
spec 20492 20158 20493
spec 20488 20169 20494
subst 20348 20421 20353 20485 20495
subst 20348 20353 20277 20419 20496
refl 20344
law 20498
subst 20347 20343 20277 20497 20499
+ 20180 1
+ 20172 20486
= 20501 20502
+ 20307 5
+ 20504 1
= 20505 20308
all 20506
spec 23 20153 4526
spec 20507 20159 20508
spec 20503 20169 20509
subst 20273 20344 20278 20500 20510
subst 20273 20278 20199 20342 20511
refl 20269
law 20513
subst 20272 20268 20199 20512 20514
+ 20181 1
+ 17517 20501
= 20516 20517
+ 20232 5
+ 20519 1
= 20520 20233
all 20521
spec 23 20150 4526
spec 20522 20160 20523
spec 20518 20169 20524
subst 20195 20269 20200 20515 20525
subst 20195 20200 20165 20267 20526
+ 20161 19480
+ 20181 19487
= 20529 20516
= 19487 1
+ 20141 20149
* 4584 20532
+ 20182 20190
* 19201 20534
= 20535 1
+ 20143 20147
+ 20532 20537
+ 20184 20187
+ 20534 20539
= 20540 1
+ 20149 20537
+ 20141 20542
+ 20190 20539
+ 20182 20544
= 20545 20211
= 20544 1
+ 20149 20147
+ 20143 20548
+ 20190 20187
+ 20184 20550
= 20551 20218
+ 1 20190
= 20227 20553
spec 15 20149 4526
spec 20554 20147 20555
refl 20549
law 20557
subst 20552 20548 20167 20556 20558
+ 20190 20218
+ 20184 20227
= 20560 20561
* 265 461
* 112 20563
* 17 20564
+ 20565 8
+ 20565 1
+ 5 20567
= 20566 20568
all 20569
spec 34 20149 4526
spec 20570 20143 20571
spec 20562 20147 20572
subst 20547 20549 20168 20559 20573
refl 20543
law 20575
subst 20546 20542 20168 20574 20576
+ 20534 1
+ 20182 20227
= 20578 20579
* 17 2797
+ 20581 5
+ 20582 1
+ 20581 8
= 20583 20584
all 20585
spec 23 20141 4526
spec 20586 20149 20587
spec 20580 20537 20588
subst 20541 20543 20169 20577 20589
* 51 20532
* 265 20532
+ 20591 20592
* 51 20534
* 292 20534
+ 20594 20595
= 20596 1
+ 20532 20592
+ 20534 20595
= 20599 20578
= 20595 1
* 265 20141
* 265 20149
+ 20602 20603
* 292 20182
* 292 20190
+ 20605 20606
= 20607 1
+ 20143 20603
+ 20184 20606
= 20610 20218
= 20606 1
* 265 20148
* 1 20613
* 292 20189
* 5 20615
= 20616 59
= 20615 1
* 265 13931
* 5 20619
* 292 20188
* 17 20621
= 20622 70
= 20621 1
* 2797 292
* 14039 1
* 127 17504
= 20626 20627
spec 6666 265 6667
spec 20628 292 20629
* 265 112
* 20631 292
* 292 127
* 20633 285
= 20634 18215
spec 17532 112 17533
refl 20632
law 20637
subst 20635 20631 2797 20636 20638
= 1 20634
* 20633 1
* 292 6685
= 20641 20642
spec 17566 112 17567
spec 20643 292 20644
subst 20640 20632 20619 20645 20638
subst 20624 20632 20625 20639 20646
subst 20624 20625 20145 20630 20647
refl 20620
law 20649
subst 20623 20619 20145 20648 20650
* 2733 13931
spec 17542 13931 17548
* 6662 13931
* 17551 20188
* 1 20188
= 20655 20656
refl 20654
law 20658
subst 20657 6662 2733 17554 20659
= 1 20655
spec 17561 13931 17568
subst 20661 20654 20613 20662 20659
subst 20618 20654 20652 20660 20663
subst 20618 20652 20620 20653 20664
subst 20618 20620 20146 20651 20665
refl 20614
law 20667
subst 20617 20613 20146 20666 20668
* 4598 20148
* 13838 1
* 5 17504
= 20671 20672
spec 86 1 4526
spec 85 265 20674
spec 20673 20148 20675
* 4597 20148
* 18242 20189
* 1 20189
= 20678 20679
spec 17532 1 17533
refl 20677
law 20682
subst 20680 4597 4598 20681 20683
= 1 20678
* 18242 1
* 292 59
= 20686 20687
spec 17566 1 17567
spec 20688 20148 20689
subst 20685 20677 20603 20690 20683
subst 20612 20677 20670 20684 20691
subst 20612 20670 20614 20676 20692
subst 20612 20614 20147 20669 20693
refl 20609
law 20695
subst 20611 20603 20147 20694 20696
+ 1 20606
= 20607 20698
= 20605 1
* 265 14924
* 1 20701
* 292 14123
* 5 20703
= 20704 59
= 20703 1
* 5 20631
* 17 20633
= 20708 70
refl 20707
law 20710
subst 20709 20631 2797 20636 20711
* 2733 112
spec 17542 112 17548
* 6662 112
* 17551 127
= 20716 4624
refl 20715
law 20718
subst 20717 6662 2733 17554 20719
= 1 20716
spec 17561 112 17568
subst 20721 20715 20701 20722 20719
subst 20706 20715 20713 20720 20723
subst 20706 20713 20707 20714 20724
subst 20706 20707 20142 20712 20725
refl 20702
law 20727
subst 20705 20701 20142 20726 20728
* 4598 14924
spec 20673 14924 20675
* 4597 14924
* 18242 14123
* 1 14123
= 20733 20734
refl 20732
law 20736
subst 20735 4597 4598 20681 20737
= 1 20733
spec 20688 14924 20689
subst 20739 20732 20602 20740 20737
subst 20700 20732 20730 20738 20741
subst 20700 20730 20702 20731 20742
subst 20700 20702 20143 20729 20743
refl 20604
law 20745
subst 20699 20602 20143 20744 20746
subst 20608 20609 20537 20697 20747
* 292 20211
+ 20605 17504
= 20749 20750
* 285 8
+ 17562 17503
= 20752 20753
all 20754
spec 74 265 4526
spec 20755 20141 20756
spec 20751 20149 20757
subst 20601 20604 20537 20748 20758
refl 20598
law 20760
subst 20600 20592 20537 20759 20761
+ 1 20595
= 20596 20763
= 20594 1
* 51 20141
* 51 20149
+ 20766 20767
* 51 20182
* 51 20190
+ 20769 20770
= 20771 1
+ 20141 20767
+ 20182 20770
= 20774 20211
spec 56 20149 4526
refl 20773
law 20777
subst 20775 20767 20149 20776 20778
+ 1 20770
= 20771 20780
spec 56 20141 4526
refl 20768
law 20783
subst 20781 20766 20141 20782 20784
subst 20772 20773 20532 20779 20785
* 51 20211
+ 20769 55
= 20787 20788
* 51 8
+ 232 55
= 20790 20791
all 20792
spec 74 51 4526
spec 20793 20141 20794
spec 20789 20149 20795
subst 20765 20768 20532 20786 20796
refl 20593
law 20798
subst 20764 20591 20532 20797 20799
subst 20597 20598 20538 20762 20800
spec 19675 20532 19676
subst 20536 20593 20538 20801 20802
subst 20536 20538 20169 20590 20803
* 4584 19479
* 19201 19486
= 20806 19673
= 19486 1
* 1 13838
+ 64 20809
* 20810 112
* 5 18236
+ 17521 20812
* 20813 127
= 20814 1
* 64 112
* 20809 112
+ 20816 20817
* 17521 127
* 20812 127
+ 20819 20820
= 20821 1
+ 20141 20817
+ 20182 20820
= 20824 20211
= 20820 1
* 13838 112
* 1 20827
* 18236 127
* 5 20829
= 20830 59
= 20829 1
* 5 17528
* 285 127
* 17 20834
= 20835 70
spec 18229 112 18230
refl 20833
law 20838
subst 20836 17528 13931 20837 20839
spec 18239 112 18240
subst 20832 20833 20148 20840 20841
refl 20828
law 20843
subst 20831 20827 20148 20842 20844
* 20812 1
* 5 18237
= 20846 20847
spec 85 13838 20674
spec 20848 112 20849
subst 20826 20828 20149 20845 20850
refl 20823
law 20852
subst 20825 20817 20149 20851 20853
+ 1 20820
= 20821 20855
* 17521 1
* 5 70
= 20857 20858
spec 85 5 20674
spec 20859 112 20860
refl 20818
law 20862
subst 20856 20816 20141 20861 20863
subst 20822 20823 20532 20854 20864
* 20813 1
+ 20857 20846
= 20866 20867
+ 17523 5
* 20869 1
+ 17584 59
= 20870 20871
all 20872
spec 80 64 4526
spec 20873 20809 20874
spec 20868 112 20875
subst 20815 20818 20532 20865 20876
= 19486 4624
= 19485 1
+ 5 13838
* 20880 1
+ 17 18236
* 20882 5
= 20883 1
+ 59 20671
* 18236 5
+ 69 20886
= 20887 1
+ 64 20671
+ 17521 20886
+ 17521 1
= 20890 20891
= 20886 1
* 5 17531
* 17 2764
= 20895 1
* 64 292
spec 20859 292 20860
* 69 285
= 20899 18215
= 70 13915
spec 66 5 4526
spec 20901 1 20902
refl 13608
law 20904
subst 20900 59 64 20903 20905
= 1 20899
spec 17546 1 17547
spec 84 292 20908
subst 20907 13608 20894 20909 20905
subst 20896 13608 20897 20906 20910
subst 20896 20897 20809 20898 20911
* 17 17562
= 20913 70
spec 18229 1 18230
refl 20672
law 20916
subst 20914 17504 17531 20915 20917
spec 18239 1 18240
subst 20893 20672 20894 20918 20919
subst 20893 20894 20809 20912 20920
refl 20889
law 20922
subst 20892 20671 20809 20921 20923
+ 1 20886
= 20887 20925
refl 20885
law 20927
subst 20926 59 64 20903 20928
subst 20888 20889 20810 20924 20929
* 20882 1
+ 70 18237
= 20931 20932
* 135 1
+ 1395 59
= 20934 20935
all 20936
spec 80 5 4526
spec 20937 13838 20938
spec 20933 1 20939
subst 20884 20885 20810 20930 20940
= 19485 64
= 18527 1
* 19201 5
* 19265 17
= 20945 1
+ 232 18242
+ 11936 18244
= 20948 1
+ 5 18242
+ 17 18244
= 20951 25
refl 20950
law 20953
subst 20952 18242 13838 18247 20954
+ 1 18244
= 20948 20956
spec 56 5 4526
refl 20947
law 20959
subst 20957 232 5 20958 20960
subst 20949 20950 20880 20955 20961
spec 19709 5 19710
subst 20946 20947 20880 20962 20963
= 18527 13915
refl 470
law 20966
subst 20965 469 19201 19301 20967
subst 20943 20944 20880 20964 20968
refl 19478
law 20970
subst 20942 470 20880 20969 20971
subst 20879 20881 20810 20941 20972
subst 20878 19478 20810 20973 20136
subst 20808 20811 20532 20877 20974
refl 20805
law 20976
subst 20807 19479 20532 20975 20977
* 1 19486
= 19487 20979
refl 19480
law 20981
subst 20980 394 4584 19353 20982
subst 20531 20805 20533 20978 20983
subst 20531 20533 20169 20804 20984
refl 20528
law 20986
subst 20530 19480 20169 20985 20987
+ 1 19487
= 19488 20989
= 19484 1
+ 20150 20153
* 19201 20992
+ 17517 20172
* 19265 20994
= 20995 1
+ 20992 20159
+ 20994 1
+ 17517 20303
= 20998 20999
spec 20522 20153 20523
spec 21000 20159 21001
* 51 20992
* 292 20992
+ 21003 21004
* 51 20994
* 285 20994
+ 21006 21007
= 21008 1
+ 20992 21004
+ 20994 21007
= 21011 20998
= 21007 1
+ 20158 20156
spec 20445 20156 20446
* 292 20150
* 292 20153
+ 21016 21017
* 285 17517
* 285 20172
+ 21019 21020
= 21021 1
+ 20158 21017
+ 20178 21020
= 21024 20443
= 21020 1
* 292 20152
* 1 21027
* 285 20171
* 5 21029
= 21030 59
= 21029 1
* 292 20151
* 5 21033
* 285 20144
* 17 21035
= 21036 70
= 21035 1
* 127 13448
* 285 292
* 265 21040
= 21041 4597
spec 18229 265 18230
refl 21039
law 21044
subst 21042 13448 20144 21043 21045
* 14039 265
* 14073 1
* 265 17503
= 21048 21049
all 20688
spec 86 127 4526
spec 21051 292 21052
spec 21050 265 21053
* 20633 265
* 285 265
* 21056 292
= 21057 17531
spec 18229 127 18230
refl 21055
law 21060
subst 21058 20633 14039 21059 21061
= 1 21057
* 21056 1
* 285 4597
= 21064 21065
spec 18259 127 18260
spec 21066 265 21067
subst 21063 21055 21033 21068 21061
subst 21038 21055 21047 21062 21069
subst 21038 21047 21039 21054 21070
subst 21038 21039 20154 21046 21071
refl 21034
law 21073
subst 21037 21033 20154 21072 21074
* 13838 20151
spec 18239 20151 18240
* 18242 20151
* 18244 20144
* 1 20144
= 21079 21080
refl 21078
law 21082
subst 21081 18242 13838 18247 21083
= 1 21079
spec 18254 20151 18261
subst 21085 21078 21027 21086 21083
subst 21032 21078 21076 21084 21087
subst 21032 21076 21034 21077 21088
subst 21032 21034 20155 21075 21089
refl 21028
law 21091
subst 21031 21027 20155 21090 21092
* 17531 20152
* 2764 1
* 5 17503
= 21095 21096
spec 85 292 20674
spec 21097 20152 21098
* 17504 20152
* 17562 20171
* 1 20171
= 21101 21102
refl 21100
law 21104
subst 21103 17504 17531 20915 21105
= 1 21101
spec 18259 1 18260
spec 17565 20152 21108
subst 21107 21100 21017 21109 21105
subst 21026 21100 21094 21106 21110
subst 21026 21094 21028 21099 21111
subst 21026 21028 20156 21093 21112
refl 21023
law 21114
subst 21025 21017 20156 21113 21115
+ 1 21020
= 21021 21117
= 21019 1
* 292 14865
* 1 21120
* 285 17516
* 5 21122
= 21123 59
= 21122 1
* 5 20633
* 17 21056
= 21127 70
refl 21126
law 21129
subst 21128 20633 14039 21059 21130
* 13838 127
spec 18239 127 18240
* 18242 127
* 18244 265
= 21135 4598
refl 21134
law 21137
subst 21136 18242 13838 18247 21138
= 1 21135
spec 18254 127 18261
subst 21140 21134 21120 21141 21138
subst 21125 21134 21132 21139 21142
subst 21125 21132 21126 21133 21143
subst 21125 21126 20157 21131 21144
refl 21121
law 21146
subst 21124 21120 20157 21145 21147
* 17531 14865
spec 21097 14865 21098
* 17504 14865
* 17562 17516
* 1 17516
= 21152 21153
refl 21151
law 21155
subst 21154 17504 17531 20915 21156
= 1 21152
spec 17565 14865 21108
subst 21158 21151 21016 21159 21156
subst 21119 21151 21149 21157 21160
subst 21119 21149 21121 21150 21161
subst 21119 21121 20158 21148 21162
refl 21018
law 21164
subst 21118 21016 20158 21163 21165
subst 21022 21023 21014 21116 21166
* 285 20229
+ 21019 17503
= 21168 21169
* 461 8
* 461 1
+ 18255 21172
= 21171 21173
all 21174
spec 74 292 4526
spec 21175 20150 21176
spec 21170 20153 21177
subst 21013 21018 21014 21167 21178
subst 21013 21014 20159 21015 21179
refl 21010
law 21181
subst 21012 21004 20159 21180 21182
+ 1 21007
= 21008 21184
= 21006 1
* 51 20150
* 51 20153
+ 21187 21188
* 51 17517
* 51 20172
+ 21190 21191
= 21192 1
+ 20150 21188
+ 17517 21191
= 21195 20229
spec 56 20153 4526
refl 21194
law 21198
subst 21196 21188 20153 21197 21199
+ 1 21191
= 21192 21201
spec 56 20150 4526
refl 21189
law 21204
subst 21202 21187 20150 21203 21205
subst 21193 21194 20992 21200 21206
* 51 20229
+ 21190 55
= 21208 21209
spec 20793 20150 20794
spec 21210 20153 21211
subst 21186 21189 20992 21207 21212
refl 21005
law 21214
subst 21185 21003 20992 21213 21215
subst 21009 21010 20997 21183 21216
spec 19709 20992 19710
subst 20996 21005 20997 21217 21218
subst 20996 20997 20161 21002 21219
* 19201 19476
* 19265 19483
= 21222 19707
= 19483 1
* 1 2733
+ 64 21225
* 21226 127
+ 17521 18211
* 21228 265
= 21229 1
* 64 127
* 21225 127
+ 21231 21232
* 18211 265
+ 17583 21234
= 21235 1
+ 20150 21232
+ 17517 21234
= 21238 20229
= 21234 1
* 2733 127
* 1 21241
* 17539 265
* 5 21243
= 21244 59
= 21243 1
* 5 4591
* 17 13448
= 21248 70
spec 17532 127 17533
refl 21247
law 21251
subst 21249 4591 20151 21250 21252
spec 17542 127 17548
subst 21246 21247 20152 21253 21254
refl 21242
law 21256
subst 21245 21241 20152 21255 21257
* 18211 1
* 5 17540
= 21259 21260
spec 85 2733 20674
spec 21261 127 21262
subst 21240 21242 20153 21258 21263
refl 21237
law 21265
subst 21239 21232 20153 21264 21266
+ 1 21234
= 21235 21268
spec 20859 127 20860
refl 21233
law 21271
subst 21269 21231 20150 21270 21272
subst 21236 21237 20992 21267 21273
* 21228 1
+ 20857 21259
= 21275 21276
spec 20873 21225 20874
spec 21277 127 21278
subst 21230 21233 20992 21274 21279
= 19483 4598
= 19482 1
+ 1 4598
* 5 21283
* 17 20880
= 21285 1
* 5 4598
+ 59 21287
* 17 13838
+ 69 21289
= 21290 1
+ 64 21287
+ 17521 21289
= 21293 20891
= 21289 1
* 64 265
spec 20859 265 20860
= 17508 17531
refl 497
law 21299
subst 21298 59 64 20903 21300
= 1 17508
spec 84 265 20908
subst 21302 497 21287 21303 21300
subst 21295 497 21296 21301 21304
subst 21295 21296 21225 21297 21305
refl 21292
law 21307
subst 21294 21287 21225 21306 21308
+ 1 21289
= 21290 21310
refl 21288
law 21312
subst 21311 59 64 20903 21313
subst 21291 21292 21226 21309 21314
* 112 8
+ 148 1395
= 21316 21317
all 21318
spec 74 5 4526
spec 21319 1 21320
spec 72 4598 21321
subst 21286 21288 21226 21315 21322
= 19482 70
= 470 1
= 20944 1
= 20947 1
+ 1 4597
= 20950 8
refl 21328
law 21330
subst 21329 4597 4598 20681 21331
+ 1 18242
= 20947 21333
spec 56 1 4526
refl 4613
law 21336
subst 21334 55 1 21335 21337
subst 21327 21328 21283 21332 21338
spec 19675 1 19676
subst 21326 4613 21283 21339 21340
= 470 64
refl 18524
law 21343
subst 21342 394 4584 19353 21344
subst 21325 4612 21283 21341 21345
refl 19475
law 21347
subst 21324 18524 21283 21346 21348
subst 21282 21284 21226 21323 21349
subst 21281 19475 21226 21350 19883
subst 21224 21227 20992 21280 21351
refl 21221
law 21353
subst 21223 19476 20992 21352 21354
* 1 19483
= 19484 21356
refl 19477
law 21358
subst 21357 469 19201 19301 21359
subst 20991 21221 20993 21355 21360
subst 20991 20993 20161 21220 21361
refl 19481
law 21363
subst 20990 19477 20161 21362 21364
subst 19489 20528 20170 20988 21365
subst 19489 20170 20165 20527 21366
subst 20166 19481 20165 21367 21364
* 5 20144
* 1 21369
+ 21370 20809
+ 21225 21371
+ 64 21372
* 21373 6603
* 17 20173
* 5 21375
+ 21376 20812
+ 18211 21377
+ 17521 21378
+ 127 265
* 21379 21380
= 21381 1
+ 20141 20150
+ 21383 20198
+ 20182 17517
+ 21385 20203
= 21386 1
+ 21385 1
= 21388 20263
spec 20586 20150 20587
spec 21389 20198 21390
subst 21387 20208 20165 20261 21391
* 64 6603
* 21372 6603
+ 21393 21394
* 17521 21380
* 21378 21380
+ 21396 21397
= 21398 1
+ 21383 21394
+ 21385 21397
= 21401 21388
= 21397 1
+ 20143 20153
+ 21404 20275
+ 20184 20172
+ 21406 20280
= 21407 1
+ 21406 1
= 21409 20329
* 112 14073
* 17 21411
+ 21412 5
+ 21413 1
+ 21412 8
= 21414 21415
all 21416
spec 23 20143 4526
spec 21417 20153 21418
spec 21410 20275 21419
subst 21408 20292 20198 20327 21420
* 21225 6603
* 21371 6603
+ 21422 21423
* 18211 21380
* 21377 21380
+ 21425 21426
= 21427 1
+ 21404 21423
+ 21406 21426
= 21430 21409
= 21426 1
+ 20147 20156
+ 21433 20349
+ 20187 20176
+ 21435 20354
= 21436 1
+ 21435 1
= 21438 20397
* 265 20381
* 112 21440
* 17 21441
+ 21442 5
+ 21443 1
+ 21442 8
= 21444 21445
all 21446
spec 23 20147 4526
spec 21447 20156 21448
spec 21439 20349 21449
subst 21437 20373 20275 20395 21450
* 21370 6603
* 20809 6603
+ 21452 21453
* 21376 21380
* 20812 21380
+ 21455 21456
= 21457 1
+ 21433 21453
+ 21435 21456
= 21460 21438
= 21456 1
* 20809 127
+ 20817 21463
* 20812 265
+ 20820 21465
= 21466 1
+ 20149 21463
+ 20190 21465
= 21469 20227
= 21465 1
* 1 21132
* 18236 265
* 5 21473
= 21474 59
= 21473 1
subst 21476 21126 20157 21131 21133
refl 21472
law 21478
subst 21475 21132 20157 21477 21479
spec 20848 127 20849
subst 21471 21472 20158 21480 21481
refl 21468
law 21483
subst 21470 21463 20158 21482 21484
+ 1 21465
= 21466 21486
refl 21464
law 21488
subst 21487 20817 20149 20851 21489
subst 21467 21468 20349 21485 21490
* 20812 128
+ 20820 20846
= 21492 21493
* 17 6366
* 21495 8
* 21495 5
* 21495 1
+ 21497 21498
= 21496 21499
all 21500
spec 74 20809 4526
spec 21501 112 21502
spec 21494 127 21503
subst 21462 21464 20349 21491 21504
refl 21459
law 21506
subst 21461 21453 20349 21505 21507
+ 1 21456
= 21457 21509
= 21455 1
* 21370 112
* 21370 127
+ 21512 21513
* 21376 127
* 21376 265
+ 21515 21516
= 21517 1
+ 20147 21513
+ 20187 21516
= 21520 20225
= 21516 1
* 21369 127
* 1 21523
* 21375 265
* 5 21525
= 21526 59
= 21525 1
* 20144 127
* 5 21529
* 20173 265
* 17 21531
= 21532 70
= 21531 1
* 265 14039
* 292 14073
= 21536 1
* 20151 292
* 20144 1
* 265 17504
= 21539 21540
spec 21051 265 21052
spec 21541 292 21542
* 4591 292
* 13448 285
= 21545 18215
refl 21544
law 21547
subst 21546 4591 20151 21250 21548
= 1 21545
* 13448 1
* 292 4597
= 21551 21552
spec 17566 127 17567
spec 21553 292 21554
subst 21550 21544 21535 21555 21548
subst 21537 21544 21538 21549 21556
subst 21537 21538 20154 21543 21557
* 265 20633
* 292 21056
= 21560 17504
refl 21559
law 21562
subst 21561 20633 14039 21059 21563
* 20173 1
* 292 17503
= 21565 21566
spec 17566 292 17567
spec 21567 127 21568
subst 21534 21559 21535 21564 21569
subst 21534 21535 20154 21558 21570
refl 21530
law 21572
subst 21533 21529 20154 21571 21573
* 21375 1
* 17 21565
= 21575 21576
spec 17546 20144 17547
spec 21577 127 21578
subst 21528 21530 20155 21574 21579
refl 21524
law 21581
subst 21527 21523 20155 21580 21582
* 21376 1
* 5 21575
= 21584 21585
spec 85 21369 20674
spec 21586 127 21587
subst 21522 21524 20156 21583 21588
refl 21519
law 21590
subst 21521 21513 20156 21589 21591
+ 1 21516
= 21517 21593
= 21515 1
* 21369 112
* 1 21596
* 21375 127
* 5 21598
= 21599 59
= 21598 1
* 20144 112
* 5 21602
* 20173 127
* 17 21604
= 21605 70
= 21604 1
* 265 17528
* 292 20834
= 21609 17504
refl 21608
law 21611
subst 21610 17528 13931 20837 21612
spec 21567 112 21568
subst 21607 21608 20619 21613 21614
subst 21607 20619 20145 20648 21615
refl 21603
law 21617
subst 21606 21602 20145 21616 21618
spec 21577 112 21578
subst 21601 21603 20146 21619 21620
refl 21597
law 21622
subst 21600 21596 20146 21621 21623
spec 21586 112 21587
subst 21595 21597 20147 21624 21625
refl 21514
law 21627
subst 21594 21512 20147 21626 21628
subst 21518 21519 21433 21592 21629
* 21376 128
+ 21515 21584
= 21631 21632
* 112 20381
* 17 21634
* 21635 8
* 21635 5
* 21635 1
+ 21637 21638
= 21636 21639
all 21640
spec 74 21370 4526
spec 21641 112 21642
spec 21633 127 21643
subst 21511 21514 21433 21630 21644
refl 21454
law 21646
subst 21510 21452 21433 21645 21647
subst 21458 21459 21434 21508 21648
* 21377 1
+ 21584 20846
= 21650 21651
+ 21635 5
* 21653 1
+ 21638 59
= 21654 21655
all 21656
spec 80 21370 4526
spec 21657 20809 21658
spec 21652 6603 21659
subst 21432 21454 21434 21649 21660
subst 21432 21434 20275 21451 21661
refl 21429
law 21663
subst 21431 21423 20275 21662 21664
+ 1 21426
= 21427 21666
= 21425 1
* 21225 112
+ 21669 21232
* 18211 127
+ 21671 21234
= 21672 1
+ 20143 21232
+ 20184 21234
= 21675 20218
refl 21674
law 21677
subst 21676 21232 20153 21264 21678
= 21672 21268
= 21671 1
* 1 20713
* 17539 127
* 5 21683
= 21684 59
= 21683 1
subst 21686 20707 20142 20712 20714
refl 21682
law 21688
subst 21685 20713 20142 21687 21689
spec 21261 112 21262
subst 21681 21682 20143 21690 21691
refl 21670
law 21693
subst 21680 21669 20143 21692 21694
subst 21673 21674 21404 21679 21695
* 18211 128
+ 21671 21259
= 21697 21698
* 17 13992
* 21700 8
* 21700 5
* 21700 1
+ 21702 21703
= 21701 21704
all 21705
spec 74 21225 4526
spec 21706 112 21707
spec 21699 127 21708
subst 21668 21670 21404 21696 21709
refl 21424
law 21711
subst 21667 21422 21404 21710 21712
subst 21428 21429 21405 21665 21713
* 21378 1
+ 21259 21650
= 21715 21716
+ 21700 5
* 21718 1
+ 21703 59
= 21719 21720
all 21721
spec 80 21225 4526
spec 21722 21371 21723
spec 21717 6603 21724
subst 21403 21424 21405 21714 21725
subst 21403 21405 20198 21421 21726
refl 21400
law 21728
subst 21402 21394 20198 21727 21729
+ 1 21397
= 21398 21731
= 21396 1
+ 20816 21231
+ 20819 17583
= 21735 1
+ 20141 21231
+ 20182 17583
= 21738 20211
refl 21737
law 21740
subst 21739 21231 20150 21270 21741
+ 1 17583
= 21735 21743
refl 21734
law 21745
subst 21744 20816 20141 20861 21746
subst 21736 21737 21383 21742 21747
* 17521 128
+ 20819 20857
= 21749 21750
* 17523 8
* 17523 5
+ 21753 17584
= 21752 21754
all 21755
spec 74 64 4526
spec 21756 112 21757
spec 21751 127 21758
subst 21733 21734 21383 21748 21759
refl 21395
law 21761
subst 21732 21393 21383 21760 21762
subst 21399 21400 21384 21730 21763
* 21379 1
+ 20857 21715
= 21765 21766
spec 20873 21372 20874
spec 21767 6603 21768
subst 21382 21395 21384 21764 21769
subst 21382 21384 20165 21392 21770
* 21373 1264
* 21379 2377
= 21773 21765
spec 4630 112 4631
refl 21772
law 21776
subst 21774 1264 6603 21775 21777
* 1 2377
= 19473 21779
= 19472 1
* 20880 21283
* 20882 20880
= 21783 1
+ 21226 21371
+ 21228 1
+ 18211 1
+ 17521 21787
= 21786 21788
+ 20869 1
+ 17523 8
= 21790 21791
all 21792
spec 23 64 4526
spec 21793 21225 21794
spec 21789 21371 21795
* 13838 21283
+ 21284 21797
* 18236 20880
+ 21285 21799
= 21800 1
+ 21226 21797
+ 21228 21799
= 21803 21786
= 21799 1
+ 20809 21370
+ 20812 1
+ 1 20812
= 21807 21808
spec 15 20809 4526
spec 21809 21370 21810
* 13838 4598
+ 20671 21812
* 18236 13838
+ 20886 21814
= 21815 1
+ 20809 21812
+ 20812 21814
= 21818 21807
= 21814 1
* 5 21080
* 5 20173
* 17 21822
= 21823 1
* 64 20144
spec 20859 20144 20860
* 59 20144
* 69 20173
* 1 20173
= 21828 21829
refl 21827
law 21831
subst 21830 59 64 20903 21832
= 1 21828
spec 84 20144 20908
subst 21834 21827 21821 21835 21832
subst 21824 21827 21825 21833 21836
subst 21824 21825 21370 21826 21837
* 292 4598
* 5 21839
* 285 13838
* 17 21841
= 21842 70
= 21841 1
* 1 13448
* 5 21040
= 21846 59
refl 21845
law 21848
subst 21847 13448 20144 21043 21849
* 17531 265
spec 21097 265 21098
* 17504 265
* 17562 292
= 21854 17531
refl 21853
law 21856
subst 21855 17504 17531 20915 21857
= 1 21854
spec 17565 265 21108
subst 21859 21853 21839 21860 21857
subst 21844 21853 21851 21858 21861
subst 21844 21851 21845 21852 21862
subst 21844 21845 21080 21850 21863
refl 21840
law 21865
subst 21843 21839 21080 21864 21866
spec 18239 4598 18240
subst 21820 21840 21821 21867 21868
subst 21820 21821 21370 21838 21869
refl 21817
law 21871
subst 21819 21812 21370 21870 21872
+ 1 21814
= 21815 21874
refl 21813
law 21876
subst 21875 20671 20809 20921 21877
subst 21816 21817 21806 21873 21878
* 18236 8
+ 20886 18237
= 21880 21881
* 6366 8
* 6366 5
* 6366 1
+ 21884 21885
= 21883 21886
all 21887
spec 74 13838 4526
spec 21888 1 21889
spec 21882 4598 21890
subst 21805 21813 21806 21879 21891
subst 21805 21806 21371 21811 21892
refl 21802
law 21894
subst 21804 21797 21371 21893 21895
+ 1 21799
= 21800 21897
refl 21798
law 21899
subst 21898 21284 21226 21323 21900
subst 21801 21802 21785 21896 21901
spec 20933 21283 20939
subst 21784 21798 21785 21902 21903
subst 21784 21785 21373 21796 21904
* 20880 18524
* 20882 470
= 21907 20931
refl 21906
law 21909
subst 21908 18524 21283 21346 21910
* 1 470
= 19472 21912
refl 18525
law 21914
subst 21913 470 20880 20969 21915
subst 21781 21906 21782 21911 21916
subst 21781 21782 21373 21905 21917
refl 18526
law 21919
subst 21780 18525 21373 21918 21920
subst 19474 21772 21374 21778 21921
subst 19474 21374 20165 21771 21922
subst 19474 20165 19481 21368 21923
subst 19474 19481 18527 20140 21924
mp 18528 19471 21925
mp 18523 4526 21926
intro 21927
gen 21928
mp 17423 17424 21929
intro 21930
dne 21931
mp 18492 4526 21932
intro 21933
gen 21934
mp 17423 17424 21935
intro 21936
dne 21937
mp 18460 4526 21938
intro 21939
gen 21940
mp 17423 17424 21941
intro 21942
dne 21943
intro 21944
intro 21945
intro 21946
gen 21947
gen 21948
gen 21949
gen 21950
gen 21951
mp 2415 18435 21952
intro 21953
mp 1946 4526 4526
intro 21955
intro 21956
mp 1948 4526 21957
intro 21958
dne 21959
spec 1864 112 4526
mp 1801 21961 4526
intro 21962
mp 1866 21960 21963
= 17513 112
= 17514 127
* 4588 285
= 21967 265
* 4591 461
= 21969 292
* 13448 762
= 21971 1
= 3197 435
imp 21973 89
all 21974
imp 21975 89
+ 440 762
= 17 21977
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
imp 21976 21982
imp 21983 89
imp 21984 89
imp 431 21985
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
= 8055 2880
imp 21997 89
all 21998
imp 21999 89
+ 2885 333
= 17 22001
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
imp 22000 22006
imp 22007 89
imp 22008 89
imp 2877 22009
imp 22010 89
imp 22011 89
imp 350 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 22017 89
all 22018
imp 22019 89
imp 2877 5024
imp 22021 89
imp 22022 89
imp 350 22023
imp 22024 89
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
imp 22031 14636
imp 22020 22032
imp 3210 4920
imp 22034 89
imp 22035 89
imp 350 22036
imp 22037 89
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
all 22042
imp 22043 89
imp 22044 104
imp 11056 22045
all 22046
spec 2148 333 4526
spec 22047 292 22048
spec 22033 17 22049
mp 21996 22050 4526
mp 1892 22051 4526
refl 292
law 22053
subst 11960 292 17 22052 22054
* 4598 762
= 22056 112
= 1 292
= 2863 923
imp 22059 89
all 22060
imp 22061 89
+ 928 461
= 17 22063
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
imp 22062 22068
imp 22069 89
imp 22070 89
imp 1895 22071
imp 22072 89
imp 22073 89
imp 350 22074
imp 22075 89
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
all 22080
imp 22081 89
imp 431 3783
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
= 292 1
imp 22093 22094
imp 21996 22095
imp 22031 104
imp 10803 22097
all 22098
spec 2148 762 4526
spec 22099 265 22100
spec 22096 5 22101
mp 22082 22102 4526
mp 1919 22103 4526
refl 265
law 22105
subst 22058 265 5 22104 22106
* 70 762
= 22108 112
= 1855 848
imp 22110 89
all 22111
imp 22112 89
+ 853 285
= 17 22114
imp 22115 89
all 22116
imp 22117 89
imp 22118 89
imp 22113 22119
imp 22120 89
imp 22121 89
imp 2211 22122
imp 22123 89
imp 22124 89
imp 350 22125
imp 22126 89
imp 22127 89
all 22128
imp 22129 89
imp 22130 89
all 22131
imp 22132 89
= 2863 2183
imp 22134 89
all 22135
imp 22136 89
+ 2188 461
= 17 22138
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 22137 22143
imp 22144 89
imp 22145 89
imp 2181 22146
imp 22147 89
imp 22148 89
imp 350 22149
imp 22150 89
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
all 22155
imp 22156 89
= 265 1
imp 19377 22158
imp 22157 22159
imp 1895 937
imp 22161 89
imp 22162 89
imp 350 22163
imp 22164 89
imp 22165 89
all 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 22171 104
imp 1919 22172
all 22173
spec 2148 285 4526
spec 22174 127 22175
spec 22160 1 22176
mp 22133 22177 4526
imp 1590 390
all 22179
all 22180
* 247 5
s 22182
= 432 22183
imp 22184 89
all 22185
imp 22186 89
* 1 22183
+ 22188 127
= 17 22189
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
imp 22187 22194
imp 22195 89
imp 22196 89
imp 22181 22197
imp 22198 89
imp 22199 89
imp 350 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
+ 762 285
= 1867 22209
+ 1 461
= 6839 22211
= 127 461
imp 22212 22213
= 4629 13
= 265 5
imp 22215 22216
all 22217
spec 46 112 4526
spec 22218 285 22219
spec 22214 762 22220
+ 333 127
= 22222 1
+ 333 461
= 1 22224
refl 22209
law 22226
subst 22225 22209 333 4526 22227
subst 22223 333 22209 22228 4526
mp 22210 22221 22229
subst 22208 112 285 22230 4526
mp 17458 22178 22231
subst 6353 127 1 22232 6355
subst 22109 1 127 22233 4526
subst 22057 5 265 22107 22234
subst 21972 17 292 22055 22235
intro 22236
mp 1921 4526 4526
intro 22238
intro 22239
mp 1923 4526 22240
intro 22241
dne 22242
mp 1921 22237 22243
intro 22244
mp 496 4526 4526
intro 22246
intro 22247
mp 1923 4526 22248
intro 22249
dne 22250
mp 496 22245 22251
intro 22252
mp 1924 4526 4526
intro 22254
intro 22255
mp 1926 4526 22256
intro 22257
dne 22258
mp 1924 22253 22259
intro 22260
mp 1919 4526 4526
intro 22262
intro 22263
mp 1926 4526 22264
intro 22265
dne 22266
mp 1919 22261 22267
intro 22268
mp 1927 4526 4526
intro 22270
intro 22271
mp 1929 4526 22272
intro 22273
dne 22274
mp 1927 22269 22275
intro 22276
mp 1892 4526 4526
intro 22278
intro 22279
mp 1929 4526 22280
intro 22281
dne 22282
mp 1892 22277 22283
intro 22284
mp 1930 4526 4526
intro 22286
intro 22287
mp 1932 4526 22288
intro 22289
dne 22290
mp 1930 22285 22291
intro 22292
mp 1868 4526 4526
intro 22294
intro 22295
mp 1932 4526 22296
intro 22297
dne 22298
mp 1868 22293 22299
intro 22300
mp 1933 22301 4526
mp 21970 4526 22302
intro 22303
gen 22304
mp 1935 4526 22305
intro 22306
dne 22307
mp 21968 4526 22308
intro 22309
gen 22310
mp 1938 4526 22311
intro 22312
dne 22313
mp 21966 4526 22314
intro 22315
gen 22316
mp 1941 4526 22317
intro 22318
dne 22319
mp 21965 4526 22320
intro 22321
gen 22322
mp 1944 21964 22323
intro 22324
dne 22325
intro 22326
intro 22327
intro 22328
intro 22329
intro 22330
gen 22331
gen 22332
gen 22333
gen 22334
gen 22335
gen 22336
gen 22337
mp 2161 21954 22338
intro 22339
= 432 3316
imp 22341 89
all 22342
imp 22343 89
+ 3321 127
= 17 22345
imp 22346 89
all 22347
imp 22348 89
imp 22349 89
imp 22344 22350
imp 22351 89
imp 22352 89
imp 18358 22353
imp 22354 89
imp 22355 89
imp 350 22356
imp 22357 89
imp 22358 89
all 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 18369 104
imp 22364 22365
all 22366
all 22367
imp 2148 22368
all 22369
imp 2060 104
imp 2013 22371
all 22372
all 22373
ind 2148
spec 2062 5 4526
mp 2013 22376 4526
subst 14528 51 1 18350 22377
intro 22378
intro 22379
gen 22380
gen 22381
mp 22374 22375 22382
= 17 663
imp 22384 89
imp 496 22385
imp 22386 89
imp 22387 89
all 22388
imp 14069 390
all 22390
all 22391
imp 3965 89
imp 22392 22393
imp 22394 89
imp 22395 89
imp 350 22396
imp 22397 89
imp 22398 89
all 22399
imp 22400 89
imp 22401 89
all 22402
imp 22403 89
= 5 647
imp 22405 89
imp 17474 22406
imp 22407 89
imp 22408 89
all 22409
imp 22410 89
imp 22404 22411
spec 2119 17 4526
spec 22412 5 22413
mp 22364 22414 4526
= 17 647
imp 22416 89
imp 17474 22417
imp 22418 89
imp 22419 89
all 22420
= 432 3952
imp 22422 89
all 22423
imp 22424 89
+ 3957 127
= 17 22426
imp 22427 89
all 22428
imp 22429 89
imp 22430 89
imp 22425 22431
imp 22432 89
imp 22433 89
imp 22392 22434
imp 22435 89
imp 22436 89
imp 350 22437
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
all 22443
imp 22444 89
imp 11685 390
all 22446
all 22447
imp 5008 89
imp 22448 22449
imp 22450 89
imp 22451 89
imp 350 22452
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
all 22458
imp 22459 89
= 5 18524
imp 22461 89
imp 17421 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 22460 22467
spec 2119 112 4526
spec 22468 5 22469
mp 22445 22470 4526
= 19491 1
mp 22416 4526 4526
intro 22473
intro 22474
mp 22418 4526 22475
intro 22476
dne 22477
subst 16107 17 647 22478 16109
= 19491 18524
imp 17421 14528
imp 1299 22481
imp 17811 104
imp 2510 22483
all 22484
spec 22485 5 4526
spec 22482 1 22486
= 112 250
imp 22488 89
imp 1326 22489
mp 1326 4526 4526
intro 22491
intro 22492
mp 22490 4526 22493
intro 22494
dne 22495
mp 1326 22487 22496
mp 17474 4526 4526
intro 22498
intro 22499
mp 22418 4526 22500
intro 22501
dne 22502
mp 17474 22497 22503
refl 250
law 22505
subst 22480 5 1 22504 22506
subst 22472 647 17 22479 22507
mp 22488 4526 4526
intro 22509
intro 22510
mp 22490 4526 22511
intro 22512
dne 22513
subst 17512 250 17 22508 22514
mp 16084 4526 22515
intro 22516
gen 22517
mp 22421 22471 22518
intro 22519
dne 22520
mp 37 4526 22521
intro 22522
gen 22523
mp 22389 22415 22524
intro 22525
dne 22526
intro 22527
intro 22528
gen 22529
gen 22530
intro 22531
gen 22532
mp 22370 22383 22533
mp 2149 22340 22534
intro 22535
imp 22389 89
= 112 647
imp 22538 89
imp 17474 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
s 19491
= 7 22545
imp 22546 89
all 22547
imp 22548 89
* 1 22545
+ 22550 5
= 112 22551
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
imp 22549 22556
imp 22557 89
imp 22558 89
all 22559
imp 14199 89
all 22561
imp 22562 89
all 22563
spec 1260 5 4526
spec 22564 1 22565
spec 1258 112 22566
= 127 18524
imp 22568 89
imp 17421 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
spec 22572 1 4526
= 127 343
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
imp 342 22580
imp 22581 89
= 292 363
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
imp 361 22587
imp 22588 89
= 292 382
imp 22590 89
all 22591
imp 22592 89
imp 22593 89
imp 380 22594
imp 22595 89
imp 22589 22596
imp 465 22597
all 22598
all 22599
= 169 471
imp 22601 89
all 22602
imp 22603 89
+ 476 17
= 127 22605
imp 22606 89
all 22607
imp 22608 89
imp 22609 89
imp 22604 22610
imp 22611 89
imp 22612 89
imp 22600 22613
imp 22614 89
imp 22615 89
imp 22582 22616
imp 22617 89
imp 22618 89
all 22619
imp 22620 89
spec 17472 17 4526
= 338 11937
imp 22623 89
all 22624
imp 22625 89
+ 11942 51
= 112 22627
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
imp 22626 22632
imp 22633 89
* 374 127
s 22635
= 373 22636
imp 22637 89
all 22638
imp 22639 89
* 1 22636
+ 22641 371
= 265 22642
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
imp 22640 22647
imp 22648 89
imp 1733 22649
imp 2079 22650
all 22651
all 22652
imp 22653 22559
imp 22654 89
imp 22655 89
imp 22634 22656
imp 22657 89
spec 22619 5 4526
mp 22634 4526 4526
= 7 1478
imp 22661 89
all 22662
imp 22663 89
+ 12496 5
= 292 22665
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
imp 22664 22670
imp 22671 89
+ 22183 1
= 22673 12506
imp 22674 89
all 22675
imp 22676 89
+ 12511 22182
= 292 22678
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
imp 22677 22683
imp 22684 89
imp 22672 22685
imp 15915 22686
* 374 292
s 22688
= 373 22689
imp 22690 89
all 22691
imp 22692 89
* 1 22689
+ 22694 371
= 285 22695
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
imp 22693 22700
imp 22701 89
imp 1605 22702
imp 11685 22703
all 22704
spec 22705 5 4526
spec 22687 1 22706
= 286 307
imp 22708 89
all 22709
imp 22710 89
= 2839 5
imp 22712 89
all 22713
imp 22714 89
imp 22715 14313
imp 15883 22716
spec 15045 292 15046
spec 22717 469 22718
mp 2079 22719 4526
spec 102 292 4526
mp 22711 22720 22721
mp 13880 22707 22722
mp 1733 22723 4526
intro 22724
intro 22725
gen 22726
gen 22727
mp 22653 4526 22728
mp 22558 22729 4526
intro 22730
mp 22655 22660 22731
intro 22732
mp 22658 22659 22733
intro 22734
mp 22621 22622 22735
intro 22736
mp 17474 4526 22737
+ 2084 1
* 2334 17
s 22740
= 22739 22741
imp 22742 89
all 22743
imp 22744 89
* 1 22741
+ 22746 2083
= 112 22747
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
imp 22745 22752
imp 22753 89
= 432 22741
imp 22755 89
all 22756
imp 22757 89
+ 22746 127
= 112 22759
imp 22760 89
all 22761
imp 22762 89
imp 22763 89
imp 22758 22764
imp 22765 89
* 3950 112
s 22767
= 395 22768
imp 22769 89
all 22770
imp 22771 89
* 1 22768
+ 22773 265
= 127 22774
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
imp 22772 22779
imp 22780 89
= 7 22768
imp 22782 89
all 22783
imp 22784 89
+ 22773 5
= 127 22786
imp 22787 89
all 22788
imp 22789 89
imp 22790 89
imp 22785 22791
imp 22792 89
imp 22793 17512
imp 22781 22794
* 3992 127
s 22796
= 169 22797
imp 22798 89
all 22799
imp 22800 89
* 1 22797
+ 22802 17
= 265 22803
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
imp 22801 22808
imp 22809 89
= 7 22797
imp 22811 89
all 22812
imp 22813 89
+ 22802 5
= 265 22815
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
imp 22814 22820
imp 22821 89
imp 22822 104
imp 22810 22823
all 22824
imp 22672 104
imp 12504 22826
all 22827
all 22828
= 285 277
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
imp 275 22834
imp 22835 89
= 285 708
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
imp 707 22841
imp 22842 89
imp 22843 104
imp 22836 22844
all 22845
all 22846
all 22847
spec 721 17 4526
spec 22848 5 22849
spec 22829 249 22850
spec 22825 112 22851
spec 22795 647 22852
mp 22766 22853 4526
= 7127 469
imp 22855 89
all 22856
imp 22857 89
s 19494
= 7 22859
imp 22860 89
all 22861
imp 22862 89
* 1 22859
+ 22864 5
= 127 22865
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
imp 22863 22870
imp 22871 89
+ 471 1
= 22873 22768
imp 22874 89
all 22875
imp 22876 89
+ 22773 470
= 127 22878
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
imp 22877 22883
imp 22884 89
imp 22872 22885
imp 22858 22886
imp 13880 22650
all 22888
spec 22889 127 4526
spec 22887 1 22890
mp 4291 22891 4532
mp 22558 22892 4526
mp 22754 22854 22893
mp 22538 22738 22894
intro 22895
mp 22541 22575 22896
intro 22897
mp 22574 4526 22898
intro 22899
gen 22900
mp 22560 22567 22901
intro 22902
dne 22903
intro 22904
mp 834 4526 4526
intro 22906
intro 22907
mp 2065 4526 22908
intro 22909
dne 22910
mp 834 22905 22911
intro 22912
mp 1765 4526 4526
intro 22914
intro 22915
mp 2065 4526 22916
intro 22917
dne 22918
mp 1765 22913 22919
intro 22920
mp 2066 4526 4526
intro 22922
intro 22923
mp 2068 4526 22924
intro 22925
dne 22926
mp 2066 22921 22927
intro 22928
mp 2068 4526 14826
intro 22930
dne 22931
mp 350 22929 22932
intro 22933
mp 2069 22934 4526
mp 22544 4526 22935
intro 22936
gen 22937
mp 2071 4526 22938
intro 22939
dne 22940
mp 22537 4526 22941
intro 22942
gen 22943
mp 2074 4526 22944
intro 22945
dne 22946
intro 22947
gen 22948
gen 22949
mp 2120 22536 22950
intro 22951
= 5 51
= 17 51
= 432 11937
imp 22955 89
all 22956
imp 22957 89
+ 11942 127
= 112 22959
imp 22960 89
all 22961
imp 22962 89
imp 22963 89
imp 22958 22964
imp 22965 89
imp 11950 4225
imp 22966 22967
= 169 11900
imp 22969 89
all 22970
imp 22971 89
+ 11905 17
= 127 22973
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
imp 22972 22978
imp 22979 89
= 7 11900
imp 22981 89
all 22982
imp 22983 89
+ 11905 5
= 127 22985
imp 22986 89
all 22987
imp 22988 89
imp 22989 89
imp 22984 22990
imp 22991 89
imp 22992 104
imp 22980 22993
all 22994
= 292 708
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
imp 707 23000
imp 23001 89
imp 23002 104
imp 11867 23003
all 23004
all 23005
all 23006
spec 721 5 4526
spec 23007 1 23008
spec 719 0 23009
spec 22995 17 23010
spec 22968 51 23011
mp 734 23012 4526
mp 350 23013 4526
intro 23014
mp 734 4526 4526
intro 23016
intro 23017
mp 2050 4526 23018
intro 23019
dne 23020
mp 734 23015 23021
intro 23022
mp 1366 4526 4526
intro 23024
intro 23025
mp 2050 4526 23026
intro 23027
dne 23028
mp 1366 23023 23029
intro 23030
mp 2051 4526 4526
intro 23032
intro 23033
mp 2053 4526 23034
intro 23035
dne 23036
mp 2051 23031 23037
intro 23038
mp 2053 4526 14826
intro 23040
dne 23041
mp 350 23039 23042
intro 23043
mp 2054 23044 4526
mp 22954 4526 23045
intro 23046
gen 23047
mp 2056 4526 23048
intro 23049
dne 23050
mp 22953 4526 23051
intro 23052
gen 23053
mp 2059 4526 23054
intro 23055
dne 23056
intro 23057
gen 23058
mp 2063 22952 23059
intro 23060
imp 204 89
spec 639 1 4526
spec 638 5 23063
mp 23062 23064 4526
mp 186 4526 23065
intro 23066
dne 23067
intro 23068
gen 23069
gen 23070
mp 2048 23061 23071
intro 23072
imp 1363 1962
= 1964 265
imp 1299 2022
imp 23076 89
imp 23077 89
imp 23075 23078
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
imp 23089 89
all 23090
imp 23091 89
imp 15032 23092
imp 23093 89
imp 23074 23094
imp 23095 89
* 55 51
= 23097 1
+ 0 5
= 23099 5
+ 0 17
= 23101 17
= 23097 5
imp 15036 1962
= 2 112
imp 23105 89
all 23106
imp 23107 89
= 1964 292
imp 1828 2022
imp 23110 89
imp 23111 89
imp 23109 23112
imp 23113 89
imp 23114 89
all 23115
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
imp 23108 23126
imp 23127 89
imp 23104 23128
imp 23129 89
imp 23103 23130
imp 2109 23131
imp 1378 23132
imp 2144 23133
imp 23102 23134
= 1964 112
= 432 0
imp 23137 89
all 23138
imp 23139 89
imp 23140 1962
= 2 127
imp 23142 89
all 23143
imp 23144 89
= 1964 285
imp 2486 2022
imp 23147 89
imp 23148 89
imp 23146 23149
imp 23150 89
imp 23151 89
all 23152
imp 23153 89
imp 23154 89
all 23155
imp 23156 89
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
all 23161
imp 23162 89
imp 23145 23163
imp 23164 89
imp 23141 23165
imp 23166 89
imp 2015 23167
imp 496 23168
imp 2013 23169
imp 17185 23170
imp 23136 23171
all 23172
+ 0 127
= 23174 127
= 395 0
imp 23176 89
all 23177
imp 23178 89
imp 23179 1962
= 2 265
imp 23181 89
all 23182
imp 23183 89
= 1964 461
imp 2208 2022
imp 23186 89
imp 23187 89
imp 23185 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
all 23194
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
imp 23184 23202
imp 23203 89
imp 23180 23204
imp 23205 89
imp 2015 23206
imp 17474 23207
imp 2013 23208
imp 1989 23209
imp 23175 23210
all 23211
all 23212
= 7127 0
imp 23214 89
all 23215
imp 23216 89
imp 23217 1962
= 2 292
imp 23219 89
all 23220
imp 23221 89
= 1964 762
imp 13228 2022
imp 23224 89
imp 23225 89
imp 23223 23226
imp 23227 89
imp 23228 89
all 23229
imp 23230 89
imp 23231 89
all 23232
imp 23233 89
imp 23234 89
all 23235
imp 23236 89
imp 23237 89
all 23238
imp 23239 89
imp 23222 23240
imp 23241 89
imp 23218 23242
imp 23243 89
imp 2015 23244
imp 496 23245
imp 2013 23246
imp 1299 23247
imp 23075 23248
all 23249
all 23250
all 23251
= 1855 0
imp 23253 89
all 23254
imp 23255 89
imp 23256 1860
= 2 285
imp 23258 89
all 23259
imp 23260 89
= 1964 333
imp 2013 1925
imp 23263 89
imp 23264 89
imp 1892 23265
imp 23266 89
imp 23267 89
imp 23262 23268
imp 23269 89
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
all 23280
imp 23281 89
imp 23261 23282
imp 23283 89
imp 23257 23284
imp 23285 89
imp 1854 23286
imp 496 23287
imp 2013 23288
imp 1828 23289
imp 23109 23290
all 23291
all 23292
all 23293
all 23294
spec 17378 0 17379
spec 23295 51 23296
spec 23252 5 23297
spec 23213 1 23298
spec 23173 51 23299
spec 23135 1 23300
spec 3 5 4526
mp 23100 23301 23302
mp 1758 23303 4526
mp 1378 23304 4526
mp 1758 23305 4526
* 232 51
= 23307 1
= 23307 52
refl 23097
law 23310
subst 23309 55 1 21335 23311
subst 23308 52 1 17395 23312
mp 23098 23306 23313
mp 23096 4526 23314
intro 23315
gen 23316
mp 1797 17129 23317
intro 23318
dne 23319
gen 23320
mp 2044 23073 23321
intro 23322
spec 181 292 4526
= 286 5
imp 23325 89
all 23326
imp 23327 89
= 2863 5
imp 23329 89
all 23330
imp 23331 89
imp 23328 23332
imp 16418 23333
= 3197 17
imp 23335 89
all 23336
imp 23337 89
= 3197 5
imp 23339 89
all 23340
imp 23341 89
imp 108 23342
imp 23338 23343
all 23344
spec 125 469 4526
spec 23345 265 23346
spec 23334 292 23347
mp 1859 23348 4526
mp 1866 23349 21963
mp 17307 23324 23350
intro 23351
dne 23352
intro 23353
mp 1861 4526 23354
+ 461 292
= 23356 762
imp 17811 16200
imp 23358 89
imp 23359 89
imp 13728 23360
imp 23361 89
imp 23362 89
imp 13228 23363
imp 23364 89
imp 23365 89
imp 23357 23366
imp 23367 89
imp 23368 89
all 23369
imp 23370 89
imp 23371 89
all 23372
imp 23373 89
imp 23374 89
all 23375
imp 23376 89
spec 1943 112 4526
+ 285 265
= 23379 461
= 1855 2183
imp 23381 89
all 23382
imp 23383 89
+ 2188 285
= 17 23385
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
imp 23384 23390
imp 23391 89
imp 23392 89
imp 2181 23393
imp 23394 89
imp 23395 89
imp 350 23396
imp 23397 89
imp 23398 89
all 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 19764 89
imp 17421 23405
imp 23406 89
imp 23407 89
imp 2235 23408
imp 23409 89
imp 23410 89
imp 23404 23411
imp 23412 89
imp 23413 89
imp 23380 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
spec 23375 17 4526
= 15696 285
imp 7139 89
imp 2211 23425
imp 23426 89
imp 23427 89
imp 350 23428
imp 23429 89
imp 23430 89
all 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
imp 19756 89
imp 17474 23437
imp 23438 89
imp 23439 89
imp 1828 23440
imp 23441 89
imp 23442 89
imp 23436 23443
imp 23444 89
imp 23445 89
imp 23424 23446
imp 23447 89
imp 23448 89
all 23449
imp 23450 89
spec 23420 5 4526
spec 23449 1 4526
mp 1801 4526 4526
mp 1828 4526 4526
mp 1852 4526 4526
mp 1854 22246 4526
intro 23457
mp 2308 23456 23458
intro 23459
mp 2425 23455 23460
intro 23461
mp 2428 23454 23462
intro 23463
mp 2431 23453 23464
intro 23465
mp 23451 23452 23466
intro 23467
mp 23422 23423 23468
intro 23469
mp 23377 23378 23470
intro 23471
intro 23472
mp 1946 23355 23473
intro 23474
intro 23475
intro 23476
intro 23477
intro 23478
intro 23479
gen 23480
gen 23481
gen 23482
gen 23483
gen 23484
gen 23485
gen 23486
mp 1961 23323 23487
intro 23488
imp 2075 89
all 23490
imp 23491 89
imp 1798 23492
all 23493
imp 2060 89
all 23495
imp 23496 89
ind 1798
spec 23495 51 4526
mp 1378 23499 4526
intro 23500
mp 23497 23498 23501
imp 18369 89
all 23503
imp 23504 89
spec 23503 58 4526
* 394 112
s 23507
+ 23508 1
= 23509 3316
imp 23510 89
all 23511
imp 23512 89
+ 3321 23507
= 17 23514
imp 23515 89
all 23516
imp 23517 89
imp 23518 89
imp 23513 23519
imp 23520 89
imp 23521 89
imp 18358 23522
imp 23523 89
imp 23524 89
imp 350 23525
imp 23526 89
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
all 23531
imp 23532 89
imp 2109 23533
spec 1794 5 4526
spec 23534 1 23535
mp 1758 23536 4526
mp 1792 23506 23537
intro 23538
mp 23505 4526 23539
intro 23540
gen 23541
mp 1797 4526 23542
intro 23543
dne 23544
intro 23545
gen 23546
mp 23494 23502 23547
mp 1799 23489 23548
intro 23549
s 3820
+ 23551 1
= 23552 3316
imp 23553 89
all 23554
imp 23555 89
+ 3321 3820
= 17 23557
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
imp 23556 23562
imp 23563 89
imp 23564 89
imp 18358 23565
imp 23566 89
imp 23567 89
imp 350 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
s 5276
+ 23577 1
= 23578 3952
imp 23579 89
all 23580
imp 23581 89
+ 3957 5276
= 17 23583
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
imp 23582 23588
imp 23589 89
imp 23590 89
imp 22392 23591
imp 23592 89
imp 23593 89
imp 350 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
imp 23590 14103
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
all 23608
* 247 17
spec 14122 23610 14124
s 5280
+ 23612 1
= 23613 3994
imp 23614 89
all 23615
imp 23616 89
+ 3999 5280
= 17 23618
imp 23619 89
all 23620
imp 23621 89
imp 23622 89
imp 23617 23623
imp 23624 89
imp 23625 89
imp 22448 23626
imp 23627 89
imp 23628 89
imp 350 23629
imp 23630 89
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
all 23635
imp 23636 89
s 5921
+ 23638 1
= 23639 3539
imp 23640 89
all 23641
imp 23642 89
+ 3544 5921
= 17 23644
imp 23645 89
all 23646
imp 23647 89
imp 23648 89
imp 23643 23649
imp 23650 89
imp 23651 89
imp 16002 23652
imp 23653 89
imp 23654 89
imp 350 23655
imp 23656 89
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
all 23661
imp 23662 89
= 265 382
imp 23664 89
all 23665
imp 23666 89
imp 23667 89
imp 380 23668
imp 23669 89
imp 14199 23670
imp 11685 23671
all 23672
all 23673
= 112 23618
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
imp 23617 23679
imp 23680 89
imp 23681 89
imp 23674 23682
imp 23683 89
imp 23684 89
imp 14192 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
spec 23661 5 4526
spec 23688 1 4526
= 373 14255
imp 23693 89
all 23694
imp 23695 89
+ 14260 371
= 292 23697
imp 23698 89
all 23699
imp 23700 89
imp 23701 89
imp 23696 23702
imp 23703 89
spec 14303 58 14308
mp 14273 23705 14321
= 22673 11978
imp 23707 89
all 23708
imp 23709 89
+ 11983 22182
= 285 23711
imp 23712 89
all 23713
imp 23714 89
imp 23715 89
imp 23710 23716
imp 23717 89
imp 13186 23718
imp 14326 23719
= 373 14342
imp 23721 89
all 23722
imp 23723 89
+ 14347 371
= 461 23725
imp 23726 89
all 23727
imp 23728 89
imp 23729 89
imp 23724 23730
imp 23731 89
imp 1686 23732
imp 1269 23733
all 23734
spec 23735 5 4526
spec 23720 1 23736
mp 465 23737 4526
mp 11698 23738 14520
mp 23704 23706 23739
intro 23740
mp 465 23741 14543
mp 389 4526 23742
intro 23743
* 6 17
s 23745
+ 23746 1
= 23747 14552
imp 23748 89
all 23749
imp 23750 89
+ 14557 23745
= 265 23752
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
imp 23751 23757
imp 23758 89
+ 765 1
= 23760 14568
imp 23761 89
all 23762
imp 23763 89
+ 14573 764
= 265 23765
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
imp 23764 23770
imp 23771 89
subst 23772 292 1 14748 4526
subst 23759 285 5 14566 23773
mp 389 4526 23774
intro 23775
mp 14253 23744 23776
intro 23777
dne 23778
intro 23779
intro 23780
gen 23781
gen 23782
mp 22392 4526 23783
mp 23590 23784 4526
intro 23785
mp 23593 14251 23786
intro 23787
mp 23596 23692 23788
intro 23789
mp 23690 23691 23790
intro 23791
intro 23792
mp 23603 4526 14772
intro 23794
dne 23795
mp 14102 23793 23796
intro 23797
mp 23590 4526 4526
intro 23799
intro 23800
mp 23603 4526 23801
intro 23802
dne 23803
mp 23590 23798 23804
intro 23805
mp 23604 23806 4526
mp 23663 4526 23807
intro 23808
gen 23809
mp 23606 4526 23810
intro 23811
dne 23812
mp 23637 4526 23813
intro 23814
gen 23815
mp 23609 23611 23816
intro 23817
dne 23818
intro 23819
mp 1748 4526 14802
intro 23821
dne 23822
mp 264 23820 23823
intro 23824
mp 1746 4526 4526
intro 23826
intro 23827
mp 1748 4526 23828
intro 23829
dne 23830
mp 1746 23825 23831
intro 23832
mp 1749 4526 4526
intro 23834
intro 23835
mp 1751 4526 23836
intro 23837
dne 23838
mp 1749 23833 23839
intro 23840
mp 1751 4526 14826
intro 23842
dne 23843
mp 350 23841 23844
intro 23845
mp 1752 23846 4526
mp 23602 4526 23847
intro 23848
gen 23849
mp 1754 4526 23850
intro 23851
dne 23852
mp 23576 4526 23853
intro 23854
gen 23855
mp 1757 4526 23856
intro 23857
dne 23858
intro 23859
gen 23860
gen 23861
mp 1795 23550 23862
intro 23863
= 7 12004
imp 23865 89
all 23866
imp 23867 89
+ 12009 5
= 461 23869
imp 23870 89
all 23871
imp 23872 89
imp 23873 89
imp 23868 23874
imp 23875 89
imp 23876 89
all 23877
imp 1718 89
all 23879
imp 23880 89
= 333 363
imp 23882 89
all 23883
imp 23884 89
imp 23885 89
imp 361 23886
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
all 23891
spec 1260 292 4526
spec 23892 265 23893
spec 23881 5 23894
* 249 461
s 23896
= 7 23897
imp 23898 89
all 23899
imp 23900 89
* 1 23897
+ 23902 5
= 762 23903
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
imp 23901 23908
imp 23909 89
* 249 292
s 23911
= 169 23912
imp 23913 89
all 23914
imp 23915 89
* 1 23912
+ 23917 17
= 285 23918
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
imp 23916 23923
imp 23924 89
= 7 23912
imp 23926 89
all 23927
imp 23928 89
+ 23917 5
= 285 23930
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
imp 23929 23935
imp 23936 89
imp 23937 104
imp 23925 23938
* 394 285
s 23940
= 169 23941
imp 23942 89
all 23943
imp 23944 89
* 1 23941
+ 23946 17
= 461 23947
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
imp 23945 23952
imp 23953 89
= 7 23941
imp 23955 89
all 23956
imp 23957 89
+ 23946 5
= 461 23959
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 23958 23964
imp 23965 89
imp 23966 104
imp 23954 23967
all 23968
* 247 461
s 23970
= 169 23971
imp 23972 89
all 23973
imp 23974 89
* 1 23971
+ 23976 17
= 762 23977
imp 23978 89
all 23979
imp 23980 89
imp 23981 89
imp 23975 23982
imp 23983 89
= 7 23971
imp 23985 89
all 23986
imp 23987 89
+ 23976 5
= 762 23989
imp 23990 89
all 23991
imp 23992 89
imp 23993 89
imp 23988 23994
imp 23995 89
imp 23996 104
imp 23984 23997
all 23998
all 23999
= 333 277
imp 24001 89
all 24002
imp 24003 89
imp 24004 89
imp 275 24005
imp 24006 89
= 333 708
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
imp 707 24012
imp 24013 89
imp 24014 104
imp 24007 24015
all 24016
all 24017
all 24018
spec 721 265 4526
spec 24019 127 24020
spec 24000 17 24021
spec 23969 1 24022
spec 23939 5 24023
imp 23910 23937
imp 2268 24025
imp 1671 14388
all 24027
spec 24028 17 4526
spec 24026 1 24029
mp 2601 24030 4526
mp 23876 24031 4526
mp 22672 24024 24032
mp 12504 24033 4526
subst 23910 1 5 24034 4526
mp 12017 4526 24035
intro 24036
gen 24037
mp 23878 23895 24038
intro 24039
dne 24040
intro 24041
intro 24042
intro 24043
gen 24044
gen 24045
gen 24046
gen 24047
gen 24048
gen 24049
gen 24050
mp 1743 23864 24051
intro 24052
imp 1466 1425
imp 1386 24054
all 24055
+ 265 17
+ 24057 1
= 24058 5
imp 24059 89
all 24060
imp 24061 89
imp 24062 89
imp 24056 24063
imp 24064 89
imp 24065 89
imp 1386 24066
imp 24067 89
imp 24068 89
all 24069
+ 293 1
= 24071 5
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
imp 1428 24076
imp 24077 89
imp 24078 89
imp 1386 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
spec 1438 113 4526
spec 24084 5 24085
imp 1718 370
imp 2079 24087
all 24088
all 24089
imp 24090 89
imp 2132 24091
imp 24092 89
imp 24093 89
all 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 1686 1653
imp 1671 24100
all 24101
all 24102
imp 24103 89
all 24104
= 4628 5
imp 24106 89
all 24107
imp 24108 89
imp 16101 1425
imp 1386 24110
all 24111
= 1862 5
imp 24113 89
all 24114
imp 24115 89
imp 1718 1653
imp 2079 24117
all 24118
all 24119
imp 24120 89
all 24121
imp 24122 89
imp 24116 24123
imp 24112 24124
imp 1386 24125
imp 14387 1653
imp 1590 24127
all 24128
all 24129
imp 24130 89
all 24131
imp 24132 89
imp 23328 24133
imp 1428 24134
imp 1386 24135
all 24136
= 294 1598
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
imp 1596 24142
imp 24143 89
imp 24144 1653
imp 1590 24145
all 24146
all 24147
imp 24148 89
all 24149
imp 24150 89
imp 22715 24151
imp 1428 24152
imp 1386 24153
all 24154
all 24155
spec 1666 127 4526
spec 24156 112 24157
spec 24137 17 24158
spec 24126 1 24159
mp 1386 24160 4526
mp 24056 24161 4526
= 4628 24057
imp 24163 89
all 24164
imp 24165 89
= 1862 293
imp 24167 89
all 24168
imp 24169 89
imp 24075 24116
imp 24170 24171
= 286 17
imp 24173 89
all 24174
imp 24175 89
imp 108 23328
imp 24176 24177
all 24178
spec 125 127 4526
spec 24179 19642 24180
spec 24172 1 24181
= 19642 19642
spec 24164 5 4526
refl 19642
law 24185
mp 24183 24184 24186
intro 24187
mp 24166 24182 24188
mp 24062 24189 4526
mp 24109 24162 24190
imp 14387 370
imp 465 24192
all 24193
all 24194
imp 24195 89
imp 10729 24196
imp 24197 89
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
all 24202
imp 24203 89
= 432 23508
imp 24205 89
all 24206
imp 24207 89
* 1 23508
+ 24209 127
= 5 24210
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
imp 24208 24215
imp 24216 89
= 127 11691
imp 24218 89
all 24219
imp 24220 89
imp 24221 89
imp 11689 24222
imp 24223 89
= 112 11691
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
imp 11689 24229
imp 24230 89
imp 24224 24231
imp 2079 24232
all 24233
all 24234
imp 24235 89
imp 24217 24236
imp 24237 89
imp 24238 89
all 24239
imp 16101 1510
imp 1386 24241
all 24242
= 8 292
imp 24244 89
all 24245
imp 24246 89
imp 24247 1576
imp 1386 24248
all 24249
* 469 127
s 24251
= 169 24252
imp 24253 89
all 24254
imp 24255 89
* 1 24252
+ 24257 17
= 5 24258
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
imp 24256 24263
imp 24264 89
= 265 1598
imp 24266 89
all 24267
imp 24268 89
imp 24269 89
imp 1596 24270
imp 24271 89
imp 24272 1612
imp 465 24273
all 24274
all 24275
imp 24276 89
imp 24265 24277
imp 24278 89
imp 24279 89
all 24280
imp 24281 89
imp 1421 24282
imp 24250 24283
imp 1572 24284
imp 1421 1470
imp 1386 24286
all 24287
= 5 12497
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
imp 12495 24293
imp 24294 89
= 292 1679
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 1677 24300
imp 24301 89
= 112 1679
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
imp 1677 24307
imp 24308 89
imp 24302 24309
imp 1590 24310
all 24311
all 24312
imp 24313 89
imp 24295 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 1466 24319
imp 24288 24320
imp 1462 24321
all 24322
spec 1628 1 4526
spec 1627 5 24324
spec 24323 112 24325
spec 24285 17 24326
mp 1382 24327 4526
mp 24243 24328 4526
= 24071 17
imp 24330 89
all 24331
imp 24332 89
= 113 293
imp 24334 89
all 24335
imp 24336 89
= 128 16270
imp 24338 89
all 24339
imp 24340 89
+ 16270 1
= 24342 5
imp 24343 89
all 24344
imp 24345 89
imp 24346 1638
imp 24341 24347
imp 108 24109
imp 13164 24349
all 24350
spec 125 17 4526
spec 24351 24057 24352
spec 24348 5 24353
+ 17 265
= 24355 24057
spec 24335 265 4526
+ 1 112
= 113 24358
spec 15 17 4526
spec 24359 265 24360
mp 24356 24357 24361
intro 24362
mp 24337 24354 24363
mp 24333 24364 4526
mp 117 24329 24365
= 7127 999
imp 24367 89
all 24368
imp 24369 89
+ 1004 292
= 17 24371
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
imp 24370 24376
imp 24377 89
imp 14410 370
imp 977 24379
all 24380
all 24381
imp 24382 89
imp 24378 24383
imp 24384 89
imp 24385 89
all 24386
imp 24387 89
imp 24388 89
all 24389
imp 24390 89
spec 24389 1 4526
imp 1718 24231
imp 2079 24393
all 24394
all 24395
imp 24396 89
imp 24217 24397
imp 24398 89
spec 24199 17 4526
mp 24217 4526 4526
= 265 13179
imp 24402 89
all 24403
imp 24404 89
imp 24405 89
imp 13178 24406
imp 24407 89
= 127 13179
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
imp 13178 24413
imp 24414 89
imp 24408 24415
imp 15883 24416
= 265 1679
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
imp 1677 24422
imp 24423 89
imp 24302 24424
imp 977 24425
all 24426
spec 24427 5 4526
spec 24417 1 24428
mp 2079 24429 4526
* 247 762
s 24431
= 7 24432
imp 24433 89
all 24434
imp 24435 89
* 1 24432
+ 24437 5
= 333 24438
imp 24439 89
all 24440
imp 24441 89
imp 24442 89
imp 24436 24443
imp 24444 89
imp 24445 24408
imp 15883 24446
imp 14410 24302
imp 977 24448
all 24449
spec 24450 5 4526
spec 24447 1 24451
mp 2079 24452 4526
mp 1718 24453 4526
mp 24224 24430 24454
intro 24455
intro 24456
gen 24457
gen 24458
mp 24396 24401 24459
intro 24460
mp 24399 24400 24461
intro 24462
mp 24201 24392 24463
intro 24464
intro 24465
mp 24235 4526 4526
intro 24467
intro 24468
mp 24237 4526 24469
intro 24470
dne 24471
mp 24235 24466 24472
intro 24473
intro 24401
intro 24475
mp 24237 4526 24476
intro 24477
dne 24478
mp 24217 24474 24479
intro 24480
mp 24238 24481 4526
mp 24391 4526 24482
intro 24483
gen 24484
mp 24240 24366 24485
intro 24486
dne 24487
mp 24204 4526 24488
intro 24489
gen 24490
mp 24105 24191 24491
intro 24492
dne 24493
intro 24494
mp 24062 4526 4526
intro 24496
intro 24497
mp 24064 4526 24498
intro 24499
dne 24500
mp 24062 24495 24501
intro 24502
mp 24056 4526 4526
intro 24504
intro 24505
mp 24064 4526 24506
intro 24507
dne 24508
mp 24056 24503 24509
intro 24510
mp 24065 4526 4526
intro 24512
intro 24513
mp 24067 4526 24514
intro 24515
dne 24516
mp 24065 24511 24517
intro 24518
mp 1386 4526 4526
intro 24520
intro 24521
mp 24067 4526 24522
intro 24523
dne 24524
mp 1386 24519 24525
intro 24526
mp 24068 24527 4526
mp 24099 4526 24528
intro 24529
gen 24530
mp 24070 24086 24531
intro 24532
dne 24533
gen 24534
gen 24535
gen 24536
gen 24537
mp 1703 24053 24538
intro 24539
= 169 127
imp 24541 89
all 24542
imp 24543 89
imp 1686 24231
imp 24544 24545
all 24546
all 24547
imp 24548 89
all 24549
imp 24550 89
imp 1421 24551
all 24552
spec 24552 5 4526
spec 92 5 4526
mp 17134 24554 24555
intro 24556
= 169 249
imp 24558 89
all 24559
imp 24560 89
imp 24561 24545
all 24562
all 24563
imp 24564 89
all 24565
imp 24566 89
imp 1517 24567
imp 24552 24568
all 24569
imp 1363 1654
all 24571
all 24572
imp 24573 89
all 24574
imp 24575 89
imp 15032 24576
ind 24552
= 0 363
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
imp 361 24583
imp 24584 89
imp 11698 24585
imp 1363 24586
all 24587
all 24588
spec 24574 0 4526
mp 24589 24590 15058
intro 24591
intro 24592
mp 24577 24578 24593
mp 1421 4526 4526
= 169 394
imp 24596 89
all 24597
imp 24598 89
imp 1718 1612
imp 24599 24600
all 24601
all 24602
imp 24603 89
all 24604
imp 24605 89
imp 14387 24309
imp 1762 24607
all 24608
all 24609
imp 24610 89
all 24611
imp 24612 89
= 5 12055
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
imp 12053 24618
imp 24619 89
imp 24424 24309
imp 1671 24621
all 24622
all 24623
imp 24624 89
imp 24620 24625
imp 24626 89
imp 24627 89
all 24628
= 231 265
imp 24630 89
all 24631
imp 24632 89
= 59 292
imp 24634 89
all 24635
imp 24636 89
imp 16101 24637
imp 1386 24638
all 24639
= 5 12173
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
imp 12171 24645
imp 24646 89
= 292 1711
imp 24648 89
all 24649
imp 24650 89
imp 24651 89
imp 1709 24652
imp 24653 89
= 112 1711
imp 24655 89
all 24656
imp 24657 89
imp 24658 89
imp 1709 24659
imp 24660 89
imp 24654 24661
imp 2079 24662
all 24663
all 24664
imp 24665 89
imp 24647 24666
imp 24667 89
imp 24668 89
all 24669
imp 24670 89
imp 16101 24671
imp 24640 24672
imp 24633 24673
= 231 292
imp 24675 89
all 24676
imp 24677 89
= 59 285
imp 24679 89
all 24680
imp 24681 89
imp 1421 24682
imp 1386 24683
all 24684
= 5 12010
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
imp 12008 24690
imp 24691 89
= 285 14380
imp 24693 89
all 24694
imp 24695 89
imp 24696 89
imp 14378 24697
imp 24698 89
= 112 14380
imp 24700 89
all 24701
imp 24702 89
imp 24703 89
imp 14378 24704
imp 24705 89
imp 24699 24706
imp 1590 24707
all 24708
all 24709
imp 24710 89
imp 24692 24711
imp 24712 89
imp 24713 89
all 24714
imp 24715 89
imp 24247 24716
imp 24685 24717
imp 24678 24718
all 24719
= 461 1598
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
imp 1596 24725
imp 24726 89
imp 24727 1612
imp 1590 24728
all 24729
all 24730
imp 24731 89
imp 1586 24732
imp 24733 89
imp 24734 89
all 24735
imp 24736 89
imp 1421 24737
imp 1579 24738
imp 1572 24739
all 24740
all 24741
spec 1628 5 4526
spec 24742 112 24743
spec 24720 17 24744
spec 24674 1 24745
mp 1462 24746 4526
= 8 285
imp 24748 89
all 24749
imp 24750 89
imp 24751 24637
imp 1386 24752
spec 24753 1 4526
mp 1386 24754 4526
imp 24109 108
imp 13159 24756
spec 125 1 4526
spec 124 112 24758
spec 24757 265 24759
mp 1466 24760 4526
mp 13217 24761 4526
mp 24247 24755 24762
intro 24763
intro 24764
gen 24765
mp 1473 24747 24766
= 286 127
imp 24768 89
all 24769
imp 24770 89
imp 22715 108
imp 14527 24772
spec 124 292 24758
spec 24773 112 24774
imp 12343 12481
= 8 762
imp 24777 89
all 24778
imp 24779 89
imp 1718 24780
all 24781
= 8 333
imp 24783 89
all 24784
imp 24785 89
imp 23888 24786
all 24787
all 24788
spec 1633 292 4526
spec 24789 265 24790
spec 24782 17 24791
spec 24776 1 24792
mp 13186 24793 4526
mp 24751 24775 24794
mp 24771 24795 4526
mp 1466 24767 24796
imp 14410 24661
imp 13880 24798
all 24799
all 24800
imp 24801 89
all 24802
imp 24803 89
spec 24802 1 4526
= 5 265
imp 24806 89
= 248 285
imp 24808 89
all 24809
imp 24810 89
= 292 23989
imp 24812 89
all 24813
imp 24814 89
imp 24815 89
imp 23988 24816
imp 24817 89
= 127 23989
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
imp 23988 24823
imp 24824 89
imp 24818 24825
imp 24811 24826
= 265 14380
imp 24828 89
all 24829
imp 24830 89
imp 24831 89
imp 14378 24832
imp 24833 89
imp 24699 24834
imp 465 24835
all 24836
spec 24837 5 4526
spec 24827 1 24838
mp 1671 24839 4526
* 247 333
s 24841
= 7 24842
imp 24843 89
all 24844
imp 24845 89
* 1 24842
+ 24847 5
= 294 24848
imp 24849 89
all 24850
imp 24851 89
imp 24852 89
imp 24846 24853
imp 24854 89
imp 24855 24818
imp 24811 24856
imp 14434 24699
imp 465 24858
all 24859
spec 24860 5 4526
spec 24857 1 24861
mp 1671 24862 4526
mp 14387 24863 4526
mp 24424 24840 24864
intro 24865
spec 14531 265 14532
spec 14538 265 14539
mp 1762 24868 4526
mp 15438 24867 24869
mp 24807 24870 4526
mp 1671 24866 24871
mp 24309 4526 24872
intro 24873
* 6 461
s 24875
= 169 24876
imp 24877 89
all 24878
imp 24879 89
* 1 24876
+ 24881 17
= 127 24882
imp 24883 89
all 24884
imp 24885 89
imp 24886 89
imp 24880 24887
imp 24888 89
subst 4229 5 265 4526 4537
= 7 2849
imp 24891 89
all 24892
imp 24893 89
+ 2854 5
= 333 24895
imp 24896 89
all 24897
imp 24898 89
imp 24899 89
imp 24894 24900
imp 24901 89
* 307 461
s 24903
= 7 24904
imp 24905 89
all 24906
imp 24907 89
* 1 24904
+ 24909 5
= 127 24910
imp 24911 89
all 24912
imp 24913 89
imp 24914 89
imp 24908 24915
imp 24916 89
= 7 3183
imp 24918 89
all 24919
imp 24920 89
+ 3188 5
= 294 24922
imp 24923 89
all 24924
imp 24925 89
imp 24926 89
imp 24921 24927
imp 24928 89
imp 24929 17512
imp 13539 24930
= 169 10759
imp 24932 89
all 24933
imp 24934 89
+ 10764 17
= 287 24936
imp 24937 89
all 24938
imp 24939 89
imp 24940 89
imp 24935 24941
imp 24942 89
= 7 10759
imp 24944 89
all 24945
imp 24946 89
+ 10764 5
= 287 24948
imp 24949 89
all 24950
imp 24951 89
imp 24952 89
imp 24947 24953
imp 24954 89
imp 24955 104
imp 24943 24956
all 24957
* 247 287
s 24959
= 169 24960
imp 24961 89
all 24962
imp 24963 89
* 1 24960
+ 24965 17
= 308 24966
imp 24967 89
all 24968
imp 24969 89
imp 24970 89
imp 24964 24971
imp 24972 89
= 7 24960
imp 24974 89
all 24975
imp 24976 89
+ 24965 5
= 308 24978
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
imp 24977 24983
imp 24984 89
imp 24985 104
imp 24973 24986
all 24987
all 24988
= 315 277
imp 24990 89
all 24991
imp 24992 89
imp 24993 89
imp 275 24994
imp 24995 89
= 315 708
imp 24997 89
all 24998
imp 24999 89
imp 25000 89
imp 707 25001
imp 25002 89
imp 25003 104
imp 24996 25004
all 25005
all 25006
all 25007
spec 721 762 4526
spec 25008 461 25009
spec 24989 265 25010
spec 24958 112 25011
spec 24931 1 25012
mp 13605 25013 4526
mp 24902 25014 4526
subst 24917 112 1 25015 4526
intro 25016
* 6 333
s 25018
= 169 25019
imp 25020 89
all 25021
imp 25022 89
* 1 25019
+ 25024 17
= 294 25025
imp 25026 89
all 25027
imp 25028 89
imp 25029 89
imp 25023 25030
imp 25031 89
subst 22058 265 5 24890 22106
subst 25032 5 265 25033 4526
mp 24902 25017 25034
subst 24889 265 5 24890 25035
mp 24309 4526 25036
intro 25037
mp 24807 24874 25038
intro 25039
dne 25040
intro 25041
intro 25042
gen 25043
gen 25044
mp 24610 24805 25045
intro 25046
intro 25047
mp 24624 4526 4526
intro 25049
intro 25050
mp 24626 4526 25051
intro 25052
dne 25053
mp 24624 25048 25054
intro 25055
mp 24620 4526 4526
intro 25057
intro 25058
mp 24626 4526 25059
intro 25060
dne 25061
mp 24620 25056 25062
intro 25063
mp 24627 25064 4526
mp 24804 4526 25065
intro 25066
gen 25067
mp 24629 24797 25068
intro 25069
dne 25070
mp 24613 4526 25071
intro 25072
gen 25073
mp 13188 13205 25074
intro 25075
dne 25076
mp 24606 4526 25077
intro 25078
gen 25079
mp 24550 24595 25080
intro 25081
dne 25082
intro 25083
= 25 168
imp 25085 89
all 25086
imp 25087 89
imp 186 108
imp 25088 25089
spec 124 193 24758
spec 25090 17 25091
spec 102 1 4526
mp 102 25092 25093
mp 1517 25094 4526
mp 1421 25084 25095
intro 25096
intro 25097
gen 25098
mp 24570 24594 25099
mp 24553 24557 25100
intro 25101
intro 25102
intro 25103
gen 25104
gen 25105
gen 25106
gen 25107
mp 1667 24540 25108
intro 25109
mp 367 4526 4526
intro 25111
intro 25112
mp 369 4526 25113
intro 25114
dne 25115
+ 5 362
= 25117 127
spec 13157 362 4526
* 5 271
+ 17 25120
= 25121 1
subst 6353 127 363 4526 6355
= 25 42
spec 15 5 4526
spec 25124 362 25125
subst 25122 363 127 25123 25126
mp 25118 25119 25127
intro 25128
mp 13159 4526 25129
intro 25130
gen 25131
mp 366 25116 25132
intro 25133
dne 25134
intro 25135
gen 25136
gen 25137
gen 25138
gen 25139
mp 1634 25110 25140
intro 25141
* 6 265
s 25143
* 25144 1
* 12049 17
s 25146
= 25145 25147
imp 25148 89
all 25149
imp 25150 89
imp 16923 25151
all 25152
imp 25153 89
all 25154
imp 204 1470
imp 1386 25156
all 25157
* 6 292
s 25159
* 25160 1
* 11963 17
s 25162
= 25161 25163
imp 25164 89
all 25165
imp 25166 89
imp 1517 25167
all 25168
imp 25169 89
all 25170
imp 25171 89
imp 25158 25172
imp 1462 25173
spec 1534 17 4526
spec 25174 5 25175
mp 1572 25176 4526
mp 1579 25177 4526
= 5 12288
imp 25179 89
all 25180
imp 25181 89
imp 25182 89
imp 12287 25183
imp 25184 89
imp 1686 24309
imp 1671 25186
all 25187
all 25188
imp 25189 89
imp 25185 25190
imp 25191 89
imp 25192 89
all 25193
imp 25194 89
* 271 5
s 25196
* 270 265
+ 25198 17
* 25197 25199
+ 265 25200
= 25201 277
imp 25202 89
all 25203
imp 25204 89
imp 25205 89
imp 275 25206
imp 25207 89
* 12167 112
s 25209
* 12166 285
+ 25211 127
* 25210 25212
+ 285 25213
= 25214 1598
imp 25215 89
all 25216
imp 25217 89
imp 25218 89
imp 1596 25219
imp 25220 89
imp 1605 25221
imp 1590 25222
all 25223
all 25224
imp 25225 89
imp 25208 25226
imp 25227 89
s 690
* 356 127
+ 25230 5
* 25229 25231
+ 127 25232
spec 25193 25233 4526
= 25 270
imp 25235 89
all 25236
imp 25237 89
imp 121 14537
spec 175 5 4526
spec 25239 356 25240
= 128 270
imp 25242 89
all 25243
imp 25244 89
imp 24109 121
imp 15608 25246
imp 108 1638
imp 13149 25248
all 25249
spec 125 5 4526
spec 25250 112 25251
spec 25247 356 25252
mp 13144 25253 4526
+ 4590 1
= 25255 270
imp 25256 89
all 25257
imp 25258 89
= 128 4590
imp 25260 89
all 25261
imp 25262 89
* 51 265
= 4628 25264
imp 25265 89
all 25266
imp 25267 89
+ 25264 1
= 25269 5
imp 25270 89
all 25271
imp 25272 89
imp 25273 24109
imp 25268 25274
= 1862 17
imp 25276 89
all 25277
imp 25278 89
imp 108 24116
imp 25279 25280
all 25281
spec 125 112 4526
spec 25282 4587 25283
spec 25275 356 25284
= 112 4587
imp 17512 24109
spec 110 112 4526
spec 25287 4587 25288
= 1 4590
refl 4587
law 25291
subst 25290 4587 112 4607 25292
mp 25286 25289 25293
mp 25263 25285 25294
= 25269 250
imp 25296 89
all 25297
imp 25298 89
imp 24109 25299
imp 18389 25300
= 231 394
imp 25302 89
all 25303
imp 25304 89
+ 11936 1
= 25306 2083
imp 25307 89
all 25308
imp 25309 89
imp 108 25310
imp 25305 25311
all 25312
= 25306 148
imp 25314 89
all 25315
imp 25316 89
imp 108 25317
imp 1572 25318
all 25319
all 25320
spec 157 51 4526
spec 25321 168 25322
spec 25313 112 25323
spec 25301 112 25324
mp 18385 25325 18398
spec 92 112 4526
mp 16756 25326 25327
mp 25259 25295 25328
mp 25245 25254 25329
mp 25238 25241 25330
mp 275 4526 25331
* 1 25231
+ 25333 127
* 25334 357
+ 25335 5
= 25233 25336
spec 25203 25334 4526
s 1549
* 25339 25199
+ 265 25340
* 1 25199
+ 25342 265
* 25343 271
+ 25344 17
= 25341 25345
* 12049 1
s 25347
* 12048 292
+ 25349 5
* 25348 25350
+ 292 25351
* 1 25350
+ 25353 292
* 25354 12049
+ 25355 5
= 25352 25356
all 25357
* 12167 1
s 25359
* 12166 17
+ 25361 5
* 25360 25362
+ 17 25363
* 1 25362
+ 25365 17
* 25366 12167
+ 25367 5
= 25364 25368
all 25369
all 25370
spec 1547 356 4526
spec 25371 127 25372
spec 25358 5 25373
spec 25346 1 25374
mp 25337 25338 25375
intro 25376
mp 25205 25332 25377
intro 25378
mp 25208 4526 25379
* 1592 1
= 25381 25213
imp 25382 89
all 25383
imp 25384 89
* 12004 1
= 25386 5
imp 25387 89
all 25388
imp 25389 89
= 12651 12010
imp 25391 89
all 25392
imp 25393 89
imp 25394 89
imp 12008 25395
imp 25396 89
imp 25390 25397
imp 12017 25398
+ 25349 112
* 25147 25400
= 169 23897
imp 25402 89
all 25403
imp 25404 89
+ 23902 17
= 762 25406
imp 25407 89
all 25408
imp 25409 89
imp 25410 89
imp 25405 25411
imp 25412 89
* 23897 1
= 25414 5
imp 25415 89
all 25416
imp 25417 89
+ 762 5
= 25419 25406
imp 25420 89
all 25421
imp 25422 89
imp 25423 89
imp 25405 25424
imp 25425 89
imp 25418 25426
imp 25413 25427
all 25428
= 169 24432
imp 25430 89
all 25431
imp 25432 89
+ 24437 17
= 333 25434
imp 25435 89
all 25436
imp 25437 89
imp 25438 89
imp 25433 25439
imp 25440 89
* 24432 1
= 25442 5
imp 25443 89
all 25444
imp 25445 89
= 6826 25434
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 25433 25451
imp 25452 89
imp 25446 25453
imp 25441 25454
all 25455
all 25456
= 294 277
imp 25458 89
all 25459
imp 25460 89
imp 25461 89
imp 275 25462
imp 25463 89
+ 294 5
= 25465 277
imp 25466 89
all 25467
imp 25468 89
imp 25469 89
imp 275 25470
imp 25471 89
imp 1553 25472
imp 25464 25473
all 25474
all 25475
all 25476
spec 1567 292 4526
spec 25477 265 25478
spec 25457 5 25479
spec 25429 1 25480
spec 25399 25401 25481
mp 1605 25482 4526
= 25381 25210
imp 25484 89
all 25485
imp 25486 89
* 469 285
s 25488
* 25489 127
s 25490
= 25386 25491
imp 25492 89
all 25493
imp 25494 89
* 25491 5
= 25386 25496
imp 25497 89
all 25498
imp 25499 89
imp 25495 25500
= 25414 17
imp 25502 89
all 25503
imp 25504 89
= 25414 69
imp 25506 89
all 25507
imp 25508 89
imp 25505 25509
all 25510
spec 1406 25144 4526
spec 25511 25147 25512
spec 25501 25400 25513
* 6 285
s 25515
* 25516 1
= 25517 25491
imp 25518 89
all 25519
imp 25520 89
imp 2994 25521
spec 25522 5 4526
mp 1590 25523 4526
mp 25487 25514 25524
mp 25385 25483 25525
intro 25526
intro 25527
gen 25528
gen 25529
mp 25225 25380 25530
intro 25531
mp 25228 25234 25532
intro 25533
mp 25195 4526 25534
intro 25535
gen 25536
mp 25155 25178 25537
intro 25538
dne 25539
intro 25540
intro 25541
intro 25542
gen 25543
gen 25544
gen 25545
gen 25546
mp 1629 25142 25547
intro 25548
mp 275 4526 4526
intro 25550
intro 25551
mp 283 4526 25552
intro 25553
dne 25554
mp 275 4526 25555
mp 281 4526 4526
intro 25557
intro 25558
mp 283 4526 25559
intro 25560
dne 25561
= 6330 12288
imp 25563 89
all 25564
imp 25565 89
= 25347 17
imp 25567 89
all 25568
+ 12172 127
= 2173 25570
imp 25571 89
all 25572
imp 25573 89
* 8 12049
+ 25575 112
= 6330 25576
spec 25572 8 4526
* 18 12167
+ 25579 127
= 24358 25580
* 5 12049
+ 25582 112
subst 11960 292 25583 4526 22054
* 17 12167
+ 25585 127
+ 25586 1
= 25587 25580
* 12167 5
= 1 25589
refl 25347
law 25591
subst 25590 25347 17 4526 25592
subst 16107 17 25347 25593 16109
+ 25586 25589
= 25595 1
* 1 20151
+ 2733 112
+ 20152 25598
+ 5 25599
+ 4598 25600
+ 25597 25601
+ 1 25602
= 1 25580
= 25580 1
+ 20152 2733
+ 5 25606
+ 4598 25607
+ 25597 25608
+ 1 25609
+ 25610 112
+ 20171 17539
+ 17 25612
+ 13838 25613
+ 21369 25614
+ 5 25615
+ 25616 127
= 25617 1
+ 25609 112
+ 1 25619
+ 25615 127
+ 5 25621
= 25622 8
= 25621 1
+ 25608 112
+ 25597 25625
+ 25614 127
+ 21369 25627
+ 21369 1
= 25628 25629
= 25627 1
+ 25607 112
+ 4598 25632
+ 25613 127
+ 13838 25634
+ 13838 1
= 25635 25636
= 25634 1
+ 25606 112
+ 5 25639
+ 25612 127
+ 17 25641
= 25642 25
+ 25612 1
+ 17539 1
+ 20171 25645
= 25644 25646
+ 20306 5
+ 25648 1
+ 20306 8
= 25649 25650
all 25651
spec 23 20152 4526
spec 25652 2733 25653
spec 25647 112 25654
refl 25640
law 25656
subst 25643 25639 25599 25655 25657
+ 25613 1
+ 17 25644
= 25659 25660
+ 112 8
= 159 25662
all 25663
spec 23 5 4526
spec 25664 25606 25665
spec 25661 112 25666
subst 25638 25640 25600 25658 25667
refl 25633
law 25669
subst 25637 25632 25600 25668 25670
+ 25614 1
+ 13838 25659
= 25672 25673
+ 18236 5
+ 25675 1
+ 18236 8
= 25676 25677
all 25678
spec 23 4598 4526
spec 25679 25607 25680
spec 25674 112 25681
subst 25631 25633 25601 25671 25682
refl 25626
law 25684
subst 25630 25625 25601 25683 25685
+ 25615 1
+ 21369 25672
= 25687 25688
+ 21375 5
+ 25690 1
+ 21375 8
= 25691 25692
all 25693
spec 23 25597 4526
spec 25694 25608 25695
spec 25689 112 25696
subst 25624 25626 25602 25686 25697
refl 25620
law 25699
subst 25623 25619 25602 25698 25700
+ 25616 1
+ 5 25687
= 25702 25703
spec 22 25609 7027
spec 25704 112 25705
subst 25618 25620 25603 25701 25706
= 25580 6839
= 25579 1
+ 20151 265
+ 51 25710
* 13 25711
+ 5 17
+ 20144 292
+ 51 25714
* 25713 25715
= 25716 1
+ 25597 4598
+ 1 25718
+ 25719 25607
+ 21369 13838
+ 5 25721
+ 25722 25613
= 25723 1
+ 25718 25607
+ 1 25725
+ 25721 25613
+ 5 25727
= 25728 8
+ 25721 1
+ 21369 25636
= 25730 25731
spec 25694 4598 25695
spec 25732 25607 25733
refl 25726
law 25735
subst 25729 25725 25609 25734 25736
+ 25722 1
+ 5 25730
= 25738 25739
spec 22 25718 7027
spec 25740 25607 25741
subst 25724 25726 25610 25737 25742
* 1 25711
* 5 25711
+ 25744 25745
* 5 25715
* 17 25715
+ 25747 25748
= 25749 1
+ 25719 25745
+ 25722 25748
= 25752 25738
= 25748 1
* 5 25710
+ 17392 25755
* 17 51
* 17 25714
+ 25757 25758
= 25759 1
+ 5 25755
+ 17 25758
= 25762 25
+ 20144 1
* 17 25764
+ 20171 70
= 25765 25766
spec 21319 20151 21320
spec 25767 265 25768
refl 25761
law 25770
subst 25763 25755 25606 25769 25771
+ 1 25758
= 25759 25773
spec 53 5 4526
refl 25756
law 25776
subst 25774 17392 5 25775 25777
subst 25760 25761 25607 25772 25778
* 17 231
+ 25757 70
= 25780 25781
spec 21319 51 21320
spec 25782 25710 25783
subst 25754 25756 25607 25779 25784
refl 25751
law 25786
subst 25753 25745 25607 25785 25787
+ 1 25748
= 25749 25789
= 25747 1
* 1 25710
+ 52 25792
* 5 25714
+ 17392 25794
= 25795 1
+ 1 25792
+ 5 25794
= 25798 8
* 5 25764
+ 21369 59
= 25800 25801
spec 74 1 4526
spec 73 20151 25803
spec 25802 265 25804
refl 25797
law 25806
subst 25799 25792 25718 25805 25807
+ 1 25794
= 25795 25809
refl 25793
law 25811
subst 25810 52 1 17395 25812
subst 25796 25797 25719 25808 25813
* 5 231
+ 17392 59
= 25815 25816
spec 73 51 25803
spec 25817 25710 25818
subst 25791 25793 25719 25814 25819
refl 25746
law 25821
subst 25790 25744 25719 25820 25822
subst 25750 25751 25720 25788 25823
* 25713 1
+ 59 70
= 25825 25826
spec 80 1 4526
spec 79 5 25828
spec 25827 25711 25829
subst 25717 25746 25720 25824 25830
subst 25717 25720 25610 25743 25831
* 13 12049
* 25713 12167
= 25834 25825
= 12167 1
+ 25710 51
+ 25714 51
= 25838 1
+ 20151 4584
+ 20144 231
+ 51 25764
= 25841 25842
+ 20173 8
+ 20173 1
+ 5 25845
= 25844 25846
all 25847
spec 34 20151 4526
spec 25848 51 25849
spec 25843 265 25850
+ 20151 4633
+ 20144 19208
= 25853 25764
refl 25852
law 25855
subst 25854 4633 4584 19338 25856
+ 25714 1
+ 20144 1862
= 25858 25859
+ 20173 5
+ 25861 1
= 25862 25844
all 25863
spec 23 20151 4526
spec 25864 265 25865
spec 25860 51 25866
subst 25839 25852 25840 25857 25867
subst 25839 25840 25711 25851 25868
s 25710
= 1 25838
+ 25710 0
s 25872
+ 25714 0
s 25874
= 25875 193
add0 25710
law 25877
refl 25873
law 25879
subst 25876 25872 25710 25878 25880
addS 25710 0
law 25882
subst 25839 25873 25870 25881 25883
refl 25837
law 25885
subst 25871 25837 25870 25884 25886
= 12167 193
= 12166 1
* 4582 265
* 4584 292
= 25891 1
+ 265 20151
spec 6473 20151 6474
+ 25264 20151
* 51 292
+ 25896 20144
+ 1 20144
= 25897 25898
spec 56 265 4526
refl 25895
law 25901
subst 25899 25264 265 25900 25902
spec 4614 265 4621
subst 25892 25895 25893 25903 25904
subst 25892 25893 25710 25894 25905
= 12166 17531
refl 12048
law 25908
subst 25907 249 4582 4652 25909
subst 25889 25890 25710 25906 25910
refl 12049
law 25912
subst 25888 12048 25710 25911 25913
subst 25836 25870 25837 25887 25914
subst 25836 25837 25711 25869 25915
refl 25833
law 25917
subst 25835 12049 25711 25916 25918
= 25579 12172
spec 25124 1 25125
refl 25575
law 25922
subst 25920 8 13 25921 25923
subst 25709 25833 25712 25919 25924
subst 25709 25712 25610 25832 25925
refl 25576
law 25927
subst 25708 25575 25610 25926 25928
subst 25605 25611 25603 25707 25929
subst 25604 25576 25603 25930 25928
+ 25600 25719
+ 17539 127
+ 20171 25933
+ 17 25934
+ 25935 25722
= 25936 1
+ 4598 25599
+ 25597 25938
+ 1 25939
+ 5 25940
+ 13838 25934
+ 21369 25942
+ 5 25943
+ 17 25944
= 25945 1
+ 5 25939
+ 1 25947
+ 17 25943
+ 5 25949
= 25950 8
= 25949 1
+ 5 25938
+ 25597 25953
+ 17 25942
+ 21369 25955
= 25956 25629
+ 17 25636
+ 13838 25
= 25958 25959
+ 5 113
= 25662 25961
all 25962
spec 34 5 4526
spec 25963 4598 25964
spec 25960 25599 25965
refl 25954
law 25967
subst 25957 25953 25601 25966 25968
+ 17 25629
+ 21369 25
= 25970 25971
spec 25963 25597 25964
spec 25972 25938 25973
subst 25952 25954 25602 25969 25974
refl 25948
law 25976
subst 25951 25947 25602 25975 25977
spec 25963 1 25964
spec 32 25939 25979
subst 25946 25948 25603 25978 25980
+ 25599 25719
+ 5 25982
+ 25934 25722
+ 17 25984
= 25985 25
= 25984 1
+ 4598 25598
+ 25597 25988
+ 1 25989
+ 20152 25990
+ 13838 25933
+ 21369 25992
+ 5 25993
+ 20171 25994
= 25995 1
+ 20152 25989
+ 1 25997
+ 20171 25993
+ 5 25999
= 26000 8
= 25999 1
+ 20152 25988
+ 25597 26003
+ 20171 25992
+ 21369 26005
= 26006 25629
+ 20171 25636
+ 20171 1
+ 13838 26009
= 26008 26010
+ 20306 1
+ 5 26012
= 25650 26013
all 26014
spec 34 20152 4526
spec 26015 4598 26016
spec 26011 25598 26017
refl 26004
law 26019
subst 26007 26003 25938 26018 26020
+ 20171 25629
+ 21369 26009
= 26022 26023
spec 26015 25597 26016
spec 26024 25988 26025
subst 26002 26004 25939 26021 26026
refl 25998
law 26028
subst 26001 25997 25939 26027 26029
+ 20171 8
+ 5 26009
= 26031 26032
spec 26015 1 26016
spec 26033 25989 26034
subst 25996 25998 25940 26030 26035
+ 25598 25719
+ 20152 26037
+ 25933 25722
+ 20171 26039
= 26040 26009
= 26039 1
+ 4598 112
+ 25597 26043
+ 1 26044
+ 2733 26045
+ 13838 127
+ 21369 26047
+ 5 26048
+ 17539 26049
= 26050 1
+ 2733 26044
+ 1 26052
+ 17539 26048
+ 5 26054
= 26055 8
= 26054 1
+ 2733 26043
+ 25597 26058
+ 17539 26047
+ 21369 26060
= 26061 25629
+ 17539 25636
+ 13838 25645
= 26063 26064
+ 13992 8
+ 5 19616
= 26066 26067
all 26068
spec 34 2733 4526
spec 26069 4598 26070
spec 26065 112 26071
refl 26059
law 26073
subst 26062 26058 25988 26072 26074
+ 17539 25629
+ 21369 25645
= 26076 26077
spec 26069 25597 26070
spec 26078 26043 26079
subst 26057 26059 25989 26075 26080
refl 26053
law 26082
subst 26056 26052 25989 26081 26083
+ 17539 8
+ 5 25645
= 26085 26086
spec 26069 1 26070
spec 26087 26044 26088
subst 26051 26053 25990 26084 26089
+ 112 25719
+ 2733 26091
+ 127 25722
+ 17539 26093
= 26094 25645
= 26093 1
+ 112 25718
+ 1 26097
+ 127 25721
+ 5 26099
= 26100 8
= 26099 1
+ 112 4598
+ 25597 26103
+ 127 13838
+ 21369 26105
= 26106 25629
spec 6840 4598 6841
refl 26104
law 26109
subst 26107 26103 26043 26108 26110
+ 127 25629
+ 21369 128
= 26112 26113
+ 265 8
+ 5 4628
= 26115 26116
all 26117
spec 34 112 4526
spec 26118 25597 26119
spec 26114 4598 26120
subst 26102 26104 26044 26111 26121
refl 26098
law 26123
subst 26101 26097 26044 26122 26124
+ 5 128
= 19644 26126
spec 26118 1 26119
spec 26127 25718 26128
subst 26096 26098 26045 26125 26129
refl 26092
law 26131
subst 26095 26091 26045 26130 26132
+ 25933 1
+ 17539 128
= 26134 26135
+ 13992 5
+ 26137 1
= 26138 26066
all 26139
spec 23 2733 4526
spec 26140 112 26141
spec 26136 25719 26142
subst 26042 26092 26046 26133 26143
subst 26042 26046 25990 26090 26144
refl 26038
law 26146
subst 26041 26037 25990 26145 26147
+ 25934 1
+ 20171 26134
= 26149 26150
spec 25652 25598 25653
spec 26151 25719 26152
subst 25987 26038 25991 26148 26153
subst 25987 25991 25940 26036 26154
refl 25983
law 26156
subst 25986 25982 25940 26155 26157
+ 25935 1
+ 17 26149
= 26159 26160
spec 25664 25599 25665
spec 26161 25719 26162
subst 25937 25983 25941 26158 26163
subst 25937 25941 25603 25981 26164
+ 25600 25347
+ 25935 25589
= 26167 26159
= 25589 1
* 25711 1
* 25715 5
= 26171 1
* 25710 1
+ 55 26173
* 25714 5
+ 232 26175
= 26176 1
+ 1 26173
+ 5 26175
= 26179 8
= 26175 1
* 20151 1
+ 26182 4597
* 20144 5
+ 26184 18242
= 26185 1
+ 25597 4597
+ 21369 18242
= 26188 25629
refl 26187
law 26190
subst 26189 4597 4598 20681 26191
= 26185 21333
= 26184 1
* 127 4598
* 265 13838
= 26196 1
* 4624 265
* 2733 1
* 5 4597
= 26199 26200
spec 85 127 20674
spec 26201 265 26202
* 6685 265
* 6662 292
= 26205 17531
spec 4599 1 4600
refl 26204
law 26208
subst 26206 6685 4624 26207 26209
= 1 26205
spec 21051 1 21052
spec 6665 265 26212
subst 26211 26204 26195 26213 26209
subst 26197 26204 26198 26210 26214
subst 26197 26198 25597 26203 26215
* 127 4597
* 265 18242
= 26218 4597
refl 26217
law 26220
subst 26219 4597 4598 20681 26221
spec 21541 1 21542
subst 26194 26217 26195 26222 26223
subst 26194 26195 25597 26216 26224
refl 26183
law 26226
subst 26193 26182 25597 26225 26227
subst 26186 26187 25718 26192 26228
* 25714 1
+ 21539 17504
= 26230 26231
* 25861 1
+ 21565 59
= 26233 26234
all 26235
spec 80 20151 4526
spec 26236 265 26237
spec 26232 1 26238
subst 26181 26183 25718 26229 26239
refl 26178
law 26241
subst 26180 26173 25718 26240 26242
+ 1 26175
= 26176 26244
refl 26174
law 26246
subst 26245 55 1 21335 26247
subst 26177 26178 25719 26243 26248
* 25715 1
+ 55 26230
= 26250 26251
spec 4619 25710 4620
spec 26252 1 26253
subst 26172 26174 25719 26249 26254
= 25589 64
subst 26256 12049 25711 25916 25592
subst 26169 26170 25719 26255 26257
refl 26166
law 26259
subst 26168 25347 25719 26258 26260
+ 1 25589
= 25595 26262
= 25586 1
= 25586 6839
= 25585 1
= 25585 70
refl 25582
law 26268
subst 26267 12049 25711 25916 26269
subst 26266 25745 25607 25785 26270
refl 25583
law 26272
subst 26265 25582 25607 26271 26273
subst 26264 25632 25600 25668 26274
+ 25583 25347
refl 26276
law 26277
subst 26263 25583 25600 26275 26278
subst 25596 26166 25932 26261 26279
subst 25596 25932 25603 26165 26280
subst 25596 25603 25576 25931 26281
subst 25588 25347 17 25594 26282
subst 25581 25583 292 25584 26283
mp 25577 25578 26284
intro 26285
mp 25574 4526 26286
intro 26287
gen 26288
mp 25569 4526 26289
intro 26290
dne 26291
mp 25566 4526 26292
intro 26293
gen 26294
mp 280 25562 26295
intro 26296
dne 26297
mp 1558 25556 26298
intro 26299
intro 26300
intro 26301
gen 26302
gen 26303
gen 26304
gen 26305
gen 26306
mp 1568 25549 26307
intro 26308
+ 4588 17
* 251 26310
+ 112 26311
= 26312 1
* 1 17523
* 112 112
* 17 26315
* 1 26316
+ 17 17523
+ 5 26318
+ 26317 26319
+ 26314 26320
+ 20141 26321
+ 64 26322
* 5 26310
+ 26324 112
* 26325 249
+ 26326 17
= 1 26327
= 26327 1
+ 26317 26318
+ 26314 26330
+ 20141 26331
+ 64 26332
+ 26333 5
* 5 4574
* 127 127
* 112 26336
* 5 26337
+ 26338 4575
+ 26335 26339
+ 20182 26340
+ 17521 26341
+ 26342 17
= 26343 1
+ 26332 5
+ 64 26345
+ 26341 17
+ 17521 26347
= 26348 20891
= 26347 1
+ 26331 5
+ 20141 26351
+ 26340 17
+ 20182 26353
= 26354 20211
= 26353 1
+ 26330 5
+ 26314 26357
+ 26339 17
+ 26335 26359
+ 26335 1
= 26360 26361
= 26359 1
+ 26318 5
+ 26317 26364
+ 4575 17
+ 26338 26366
+ 26338 1
= 26367 26368
= 26366 1
+ 5 17523
+ 17 26371
+ 112 25
+ 17 113
= 26373 26374
all 26127
spec 34 17 4526
spec 26376 5 26377
spec 26375 17523 26378
+ 17 20869
+ 4574 17
+ 112 26381
= 26382 113
+ 4574 1
+ 1 4574
= 26384 26385
spec 15 17523 4526
spec 26386 5 26387
refl 26380
law 26389
subst 26383 20869 26371 26388 26390
+ 4575 1
+ 112 26384
= 26392 26393
spec 19646 17523 19647
spec 26394 5 26395
subst 26370 26380 26372 26391 26396
subst 26370 26372 26319 26379 26397
refl 26365
law 26399
subst 26369 26364 26319 26398 26400
+ 26339 1
+ 26338 26392
= 26402 26403
* 265 265
* 127 26405
* 17 26406
+ 26407 5
+ 26408 1
+ 26407 8
= 26409 26410
all 26411
spec 23 26317 4526
spec 26412 26318 26413
spec 26404 5 26414
subst 26363 26365 26320 26401 26415
refl 26358
law 26417
subst 26362 26357 26320 26416 26418
+ 26340 1
+ 26335 26402
= 26420 26421
* 17 20151
+ 26423 5
+ 26424 1
+ 26423 8
= 26425 26426
all 26427
spec 23 26314 4526
spec 26428 26330 26429
spec 26422 5 26430
subst 26356 26358 26321 26419 26431
refl 26352
law 26433
subst 26355 26351 26321 26432 26434
+ 26341 1
+ 20182 26420
= 26436 26437
spec 20586 26331 20587
spec 26438 5 26439
subst 26350 26352 26322 26435 26440
refl 26346
law 26442
subst 26349 26345 26322 26441 26443
+ 26342 1
+ 17521 26436
= 26445 26446
spec 21793 26332 21794
spec 26447 5 26448
subst 26344 26346 26323 26444 26449
= 26327 42
= 26326 1
+ 26314 17
+ 64 26453
+ 51 112
* 26454 26455
+ 26335 112
+ 17521 26457
* 26458 4582
= 26459 1
+ 64 20141
+ 26461 26331
+ 17521 20182
+ 26463 1
+ 17521 20211
= 26464 26465
spec 21793 20141 21794
spec 26466 26331 26467
* 64 26455
* 26453 26455
+ 26469 26470
* 17521 4582
* 26457 4582
+ 26472 26473
= 26474 1
+ 26461 26470
+ 26463 26473
= 26477 26464
= 26473 1
+ 26314 26317
+ 26480 26318
+ 26335 26338
+ 26482 1
+ 26335 26368
= 26483 26484
spec 26428 26317 26429
spec 26485 26318 26486
* 26314 26455
* 17 26455
+ 26488 26489
* 26335 4582
* 112 4582
+ 26491 26492
= 26493 1
+ 26480 26489
+ 26482 26492
= 26496 26483
= 26492 1
+ 25757 17523
* 112 51
+ 26500 4574
= 26501 26385
spec 53 17 4526
refl 26499
law 26504
subst 26502 25757 17 26503 26505
* 112 231
+ 26500 1395
= 26507 26508
* 127 8
+ 6733 6685
= 26510 26511
all 26512
spec 74 17 4526
spec 26513 51 26514
spec 26509 112 26515
subst 26498 26499 26318 26506 26516
refl 26495
law 26518
subst 26497 26489 26318 26517 26519
+ 1 26492
= 26493 26521
= 26491 1
* 26314 51
* 26314 112
+ 26524 26525
* 26335 51
* 26335 127
+ 26527 26528
= 26529 1
+ 26314 26525
+ 26335 26528
= 26532 26361
= 26528 1
* 17523 112
* 1 26535
* 4574 127
* 5 26537
= 26538 59
* 4574 1
* 112 6685
= 26540 26541
spec 6737 112 6738
spec 26542 112 26543
refl 26536
law 26545
subst 26539 26535 26316 26544 26546
* 26335 1
* 5 26540
= 26548 26549
spec 85 17523 20674
spec 26550 112 26551
subst 26534 26536 26317 26547 26552
refl 26531
law 26554
subst 26533 26525 26317 26553 26555
+ 1 26528
= 26529 26557
spec 53 26314 4526
refl 26526
law 26560
subst 26558 26524 26314 26559 26561
subst 26530 26531 26480 26556 26562
* 26335 231
+ 26527 26548
= 26564 26565
* 26423 8
* 26423 5
* 26423 1
+ 26568 26569
= 26567 26570
all 26571
spec 74 26314 4526
spec 26572 51 26573
spec 26566 112 26574
subst 26523 26526 26480 26563 26575
refl 26490
law 26577
subst 26522 26488 26480 26576 26578
subst 26494 26495 26481 26520 26579
* 26457 1
+ 26548 1395
= 26581 26582
* 26424 1
+ 26569 59
= 26584 26585
all 26586
spec 80 26314 4526
spec 26587 17 26588
spec 26583 26455 26589
subst 26479 26490 26481 26580 26590
subst 26479 26481 26331 26487 26591
refl 26476
law 26593
subst 26478 26470 26331 26592 26594
+ 1 26473
= 26474 26596
= 26472 1
* 64 51
+ 26599 20816
* 17521 51
+ 26601 20819
= 26602 1
+ 64 20816
+ 17521 20819
= 26605 20891
refl 26604
law 26607
subst 26606 20816 20141 20861 26608
+ 1 20819
= 26602 26610
spec 53 64 4526
refl 26600
law 26613
subst 26611 26599 64 26612 26614
subst 26603 26604 26461 26609 26615
* 17521 231
+ 26601 20857
= 26617 26618
spec 21756 51 21757
spec 26619 112 26620
subst 26598 26600 26461 26616 26621
refl 26471
law 26623
subst 26597 26469 26461 26622 26624
subst 26475 26476 26462 26595 26625
* 26458 1
+ 20857 26581
= 26627 26628
spec 20873 26453 20874
spec 26629 26455 26630
subst 26460 26471 26462 26626 26631
subst 26460 26462 26333 26468 26632
* 26454 247
* 26458 249
= 26635 26627
= 249 1
+ 112 51
spec 6840 51 6841
= 1 4627
= 4627 1
s 17172
= 4637 193
add0 112
law 26644
refl 26642
law 26646
subst 26643 17172 112 26645 26647
addS 112 0
law 26649
subst 26641 26642 247 26648 26650
refl 26638
law 26652
subst 26640 26638 247 26651 26653
subst 26637 26638 26455 26639 26654
refl 26634
law 26656
subst 26636 247 26455 26655 26657
* 1 249
= 26326 26659
= 26325 1
+ 64 26314
+ 26662 17
+ 17521 26335
+ 26664 1
+ 17521 26361
= 26665 26666
spec 21793 26314 21794
spec 26667 17 26668
= 26325 24358
= 26324 1
* 1 26371
* 5 25
+ 17521 59
= 26673 26674
spec 73 5 25803
spec 26675 17523 26676
= 26324 59
= 26310 1
= 26310 42
= 6685 4624
spec 66 112 4526
spec 26681 17 26682
refl 1537
law 26684
subst 26680 1451 17523 26683 26685
subst 26679 20869 26371 26388 26686
refl 1540
law 26688
subst 26678 1537 26371 26687 26689
subst 26671 26672 26662 26677 26690
refl 1541
law 26692
subst 26670 1540 26662 26691 26693
subst 26661 26663 26454 26669 26694
refl 1542
law 26696
subst 26660 1541 26454 26695 26697
subst 26452 26634 26456 26658 26698
subst 26452 26456 26333 26633 26699
refl 1543
law 26701
subst 26451 1542 26333 26700 26702
subst 26329 26334 26323 26450 26703
subst 26328 1543 26323 26704 26702
+ 26317 26371
+ 26314 26706
+ 20141 26707
+ 64 26708
+ 17 26709
+ 17 4574
+ 26338 26711
+ 26335 26712
+ 20182 26713
+ 17521 26714
+ 112 26715
= 26716 1
+ 17 26708
+ 64 26718
+ 112 26714
+ 17521 26720
= 26721 20891
= 26720 1
+ 17 26707
+ 20141 26724
+ 112 26713
+ 20182 26726
= 26727 20211
= 26726 1
+ 17 26706
+ 26314 26730
+ 112 26712
+ 26335 26732
= 26733 26361
= 26732 1
+ 26317 26372
+ 112 26711
+ 26338 26737
= 26738 26368
refl 26736
law 26740
subst 26739 26372 26319 26379 26741
+ 112 26368
+ 26338 113
= 26743 26744
spec 26376 26317 26377
spec 26745 26371 26746
subst 26735 26736 26320 26742 26747
refl 26731
law 26749
subst 26734 26730 26320 26748 26750
+ 112 26361
+ 26335 113
= 26752 26753
spec 26376 26314 26377
spec 26754 26706 26755
subst 26729 26731 26321 26751 26756
refl 26725
law 26758
subst 26728 26724 26321 26757 26759
+ 112 20211
+ 20182 113
= 26761 26762
spec 26376 20141 26377
spec 26763 26707 26764
subst 26723 26725 26322 26760 26765
refl 26719
law 26767
subst 26722 26718 26322 26766 26768
+ 112 20891
+ 17521 113
= 26770 26771
spec 26376 64 26377
spec 26772 26708 26773
subst 26717 26719 26323 26769 26774
= 26312 113
= 26311 1
+ 1 7055
+ 51 26778
* 26779 26371
+ 5 14865
+ 51 26781
* 26782 26711
= 26783 1
+ 20141 26480
+ 64 26785
+ 26371 26786
+ 20182 26482
+ 17521 26788
+ 26711 26789
= 26790 1
+ 26317 17523
+ 26314 26792
+ 20141 26793
+ 64 26794
+ 5 26795
+ 26338 4574
+ 26335 26797
+ 20182 26798
+ 17521 26799
+ 17 26800
= 26801 1
+ 5 26794
+ 64 26803
+ 17 26799
+ 17521 26805
= 26806 20891
= 26805 1
+ 5 26793
+ 20141 26809
+ 17 26798
+ 20182 26811
= 26812 20211
= 26811 1
+ 5 26792
+ 26314 26815
+ 17 26797
+ 26335 26817
= 26818 26361
+ 17 26368
+ 26338 25
= 26820 26821
spec 25963 26317 25964
spec 26822 17523 26823
refl 26816
law 26825
subst 26819 26815 26706 26824 26826
+ 17 26361
+ 26335 25
= 26828 26829
spec 25963 26314 25964
spec 26830 26792 26831
subst 26814 26816 26707 26827 26832
refl 26810
law 26834
subst 26813 26809 26707 26833 26835
+ 17 20211
+ 20182 25
= 26837 26838
spec 25963 20141 25964
spec 26839 26793 26840
subst 26808 26810 26708 26836 26841
refl 26804
law 26843
subst 26807 26803 26708 26842 26844
+ 17 20891
+ 17521 25
= 26846 26847
spec 25963 64 25964
spec 26848 26794 26849
subst 26802 26804 26709 26845 26850
+ 17523 26786
+ 5 26852
+ 4574 26789
+ 17 26854
= 26855 25
= 26854 1
+ 17523 26785
+ 64 26858
+ 4574 26788
+ 17521 26860
= 26861 20891
= 26860 1
+ 17523 26480
+ 20141 26864
+ 4574 26482
+ 20182 26866
= 26867 20211
= 26866 1
+ 17523 26317
+ 26314 26870
+ 4574 26338
+ 26335 26872
= 26873 26361
spec 26386 26317 26387
refl 26871
law 26876
subst 26874 26870 26792 26875 26877
+ 4574 26361
+ 26335 26384
= 26879 26880
+ 20151 8
+ 20151 1
+ 5 26883
= 26882 26884
all 26885
spec 34 17523 4526
spec 26886 26314 26887
spec 26881 26317 26888
subst 26869 26871 26793 26878 26889
refl 26865
law 26891
subst 26868 26864 26793 26890 26892
+ 4574 20211
+ 20182 26384
= 26894 26895
spec 26886 20141 26887
spec 26896 26480 26897
subst 26863 26865 26794 26893 26898
refl 26859
law 26900
subst 26862 26858 26794 26899 26901
+ 4574 20891
+ 17521 26384
= 26903 26904
spec 26886 64 26887
spec 26905 26785 26906
subst 26857 26859 26795 26902 26907
refl 26853
law 26909
subst 26856 26852 26795 26908 26910
+ 26711 1
+ 17 26384
= 26912 26913
spec 25664 17523 25665
spec 26914 26786 26915
subst 26791 26853 26796 26911 26916
subst 26791 26796 26709 26851 26917
* 51 26371
* 26778 26371
+ 26919 26920
* 51 26711
* 26781 26711
+ 26922 26923
= 26924 1
+ 26371 26920
+ 26711 26923
= 26927 26912
= 26923 1
+ 20141 26317
+ 26662 26930
+ 20182 26338
+ 26664 26932
= 26933 1
+ 26314 26930
+ 64 26935
+ 26335 26932
+ 17521 26937
= 26938 20891
+ 26335 20211
+ 20182 26361
= 26940 26941
+ 26423 1
+ 5 26943
= 26426 26944
all 26945
spec 34 26314 4526
spec 26946 20141 26947
spec 26942 26317 26948
refl 26936
law 26950
subst 26939 26935 26785 26949 26951
spec 26667 26930 26668
subst 26934 26936 26786 26952 26953
* 7055 26371
+ 26672 26955
* 5 26711
* 14865 26711
+ 26957 26958
= 26959 1
+ 26662 26955
+ 26664 26958
= 26962 26665
= 26958 1
* 7055 5
* 7055 17523
+ 26965 26966
* 14865 17
* 14865 4574
+ 26968 26969
= 26970 1
+ 20141 26966
+ 20182 26969
= 26973 20211
= 26969 1
* 112 17523
* 1 26976
* 127 4574
* 5 26978
= 26979 59
= 26978 1
* 1451 112
* 4588 127
= 26983 4624
refl 26982
law 26985
subst 26984 1451 17523 26683 26986
= 1 26983
* 4588 1
* 127 1395
= 26989 26990
spec 6666 17 6667
spec 26991 112 26992
subst 26988 26982 26976 26993 26986
subst 26981 26982 26535 26987 26994
subst 26981 26535 26316 26544 26995
refl 26977
law 26997
subst 26980 26976 26316 26996 26998
* 14865 1
* 5 6685
= 27000 27001
spec 85 112 20674
spec 27002 17523 27003
subst 26975 26977 26317 26999 27004
refl 26972
law 27006
subst 26974 26966 26317 27005 27007
+ 1 26969
= 26970 27009
= 26968 1
* 1 148
* 5 146
= 27013 59
spec 26681 5 26682
refl 27012
law 27016
subst 27014 148 14924 27015 27017
spec 27002 5 27003
subst 27011 27012 20141 27018 27019
refl 26967
law 27021
subst 27010 26965 20141 27020 27022
subst 26971 26972 26930 27008 27023
* 14865 25
+ 26968 27000
= 27025 27026
* 17516 8
* 17516 5
* 17516 1
+ 27029 27030
= 27028 27031
all 27032
spec 74 7055 4526
spec 27033 5 27034
spec 27027 17523 27035
subst 26964 26967 26930 27024 27036
refl 26961
law 27038
subst 26963 26955 26930 27037 27039
+ 1 26958
= 26959 27041
refl 26956
law 27043
subst 27042 26672 26662 26677 27044
subst 26960 26961 26931 27040 27045
* 26781 1
+ 59 27000
= 27047 27048
spec 79 7055 25828
spec 27049 26371 27050
subst 26929 26956 26931 27046 27051
subst 26929 26931 26786 26954 27052
refl 26926
law 27054
subst 26928 26920 26786 27053 27055
+ 1 26923
= 26924 27057
= 26922 1
* 51 17523
+ 232 27060
* 51 4574
+ 11936 27062
= 27063 1
+ 5 27060
+ 17 27062
= 27066 25
spec 56 17523 4526
refl 27065
law 27069
subst 27067 27060 17523 27068 27070
+ 1 27062
= 27063 27072
refl 27061
law 27074
subst 27073 232 5 20958 27075
subst 27064 27065 26371 27071 27076
* 51 25
+ 11936 55
= 27078 27079
spec 20793 5 20794
spec 27080 17523 27081
subst 27059 27061 26371 27077 27082
refl 26921
law 27084
subst 27058 26919 26371 27083 27085
subst 26925 26926 26787 27056 27086
* 26782 1
+ 55 27047
= 27088 27089
spec 4619 26778 4620
spec 27090 26371 27091
subst 26784 26921 26787 27087 27092
subst 26784 26787 26709 26918 27093
* 26779 1537
* 26782 26310
= 27096 27088
refl 27095
law 27098
subst 27097 1537 26371 26687 27099
* 1 26310
= 26311 27101
= 251 1
+ 26778 51
+ 26781 51
= 27105 1
+ 51 7055
+ 1 27107
+ 5 231
= 27109 19238
spec 34 1 4526
spec 33 51 27111
spec 27110 7055 27112
+ 7055 51
+ 1 27114
+ 14865 51
+ 5 27116
= 27117 8
+ 14865 1
+ 1 14865
= 27119 27120
spec 15 7055 4526
spec 27121 51 27122
refl 27115
law 27124
subst 27118 27114 27107 27123 27125
+ 26781 1
+ 5 27119
= 27127 27128
spec 22 7055 7027
spec 27129 51 27130
subst 27106 27115 27108 27126 27131
subst 27106 27108 26779 27113 27132
s 26778
= 1 27105
+ 26778 0
s 27136
+ 26781 0
s 27138
= 27139 193
add0 26778
law 27141
refl 27137
law 27143
subst 27140 27136 26778 27142 27144
addS 26778 0
law 27146
subst 27106 27137 27134 27145 27147
refl 27104
law 27149
subst 27135 27104 27134 27148 27150
= 251 193
= 250 1
* 26455 1
* 4582 5
= 27155 1
+ 55 1395
+ 232 6733
= 27158 1
+ 1 1395
+ 5 6733
= 27161 8
spec 26681 1 26682
refl 27160
law 27164
subst 27162 1395 7055 27163 27165
+ 1 6733
= 27158 27167
refl 27157
law 27169
subst 27168 55 1 21335 27170
subst 27159 27160 26778 27166 27171
* 4582 1
+ 55 6685
= 27173 27174
spec 4619 112 4620
spec 27175 1 27176
subst 27156 27157 26778 27172 27177
= 250 64
refl 663
law 27180
subst 27179 247 26455 26655 27181
subst 27153 27154 26778 27178 27182
refl 1536
law 27184
subst 27152 663 26778 27183 27185
subst 27103 27134 27104 27151 27186
subst 27103 27104 26779 27133 27187
refl 1538
law 27189
subst 27102 1536 26779 27188 27190
subst 26777 27095 26780 27100 27191
subst 26777 26780 26709 27094 27192
refl 1539
law 27194
subst 26776 1538 26709 27193 27195
subst 26313 26710 26323 26775 27196
subst 26313 26323 1543 26705 27197
gen 27198
gen 27199
gen 27200
gen 27201
mp 1548 26309 27202
intro 27203
imp 1517 25151
all 27205
imp 27206 89
all 27207
imp 27208 89
imp 204 27209
all 27210
spec 27210 1 4526
spec 92 1 4526
mp 92 27212 27213
intro 27214
imp 675 25151
all 27216
imp 27217 89
all 27218
imp 27219 89
imp 637 27220
imp 27210 27221
all 27222
imp 738 1526
all 27224
imp 27225 89
all 27226
imp 27227 89
imp 97 27228
ind 27210
* 6 112
s 27231
* 27232 1
* 357 0
s 27234
= 27233 27235
imp 27236 89
all 27237
imp 27238 89
imp 738 27239
all 27240
spec 27226 0 4526
spec 181 1 4526
imp 97 186
imp 1363 27244
imp 108 14313
imp 2422 27246
all 27247
spec 125 193 4526
spec 27248 0 27249
spec 27245 1 27250
mp 738 27251 4526
mp 97 27252 15224
mp 180 27243 27253
intro 27254
dne 27255
intro 27256
gen 27257
mp 27241 27242 27258
intro 27259
intro 27260
mp 27229 27230 27261
spec 25090 5 25091
mp 102 27263 25093
mp 637 27264 4526
mp 204 4526 27265
* 12167 17
s 27267
= 25161 27268
imp 27269 89
all 27270
imp 27271 89
imp 16964 27272
all 27273
imp 27274 89
all 27275
imp 27276 89
* 1478 5
= 27278 25348
imp 27279 89
all 27280
imp 27281 89
imp 27282 89
all 27283
* 1592 5
= 27285 25360
imp 27286 89
all 27287
imp 27288 89
imp 27289 89
all 27290
imp 27291 89
imp 16923 27292
imp 16756 27293
imp 24640 27294
imp 24633 27295
imp 24247 24682
imp 1386 27297
all 27298
* 1673 5
s 25386
= 27300 27301
imp 27302 89
all 27303
imp 27304 89
imp 27305 89
all 27306
imp 27307 89
imp 637 27308
imp 13159 27309
imp 27299 27310
imp 24678 27311
all 27312
= 231 285
imp 27314 89
all 27315
imp 27316 89
= 59 461
imp 27318 89
all 27319
imp 27320 89
imp 1466 27321
imp 1386 27322
all 27323
* 1705 5
* 23971 1
s 27326
= 27325 27327
imp 27328 89
all 27329
imp 27330 89
imp 27331 89
all 27332
imp 27333 89
imp 637 27334
imp 1228 27335
imp 27324 27336
imp 27317 27337
all 27338
all 27339
spec 1494 112 4526
spec 27340 17 27341
spec 27313 17 27342
spec 27296 5 27343
mp 1462 27344 4526
mp 1473 27345 4526
spec 92 17 4526
mp 16700 27346 27347
mp 1726 27348 4526
* 25489 17
s 27350
= 25517 27351
imp 27352 89
all 27353
imp 27354 89
imp 838 27355
all 27356
imp 27357 89
all 27358
imp 27359 89
* 24876 1
* 24904 17
s 27362
= 27361 27363
imp 27364 89
all 27365
imp 27366 89
imp 3333 27367
all 27368
imp 27369 89
all 27370
imp 27371 89
* 127 27351
+ 27373 17
* 25489 27374
s 27375
= 25517 27376
imp 27377 89
all 27378
imp 27379 89
imp 838 27380
all 27381
* 17 25348
+ 27383 1
spec 27370 27384 4526
* 1705 1
= 27386 5
imp 27387 89
all 27388
imp 27389 89
s 25589
* 25210 27391
* 112 27391
+ 27393 5
* 12167 27394
s 27395
= 1 27376
* 25489 1
s 27398
* 127 27399
+ 27400 1
* 25489 27401
s 27402
* 25491 27399
= 27403 27404
* 24904 1
s 27406
* 5 27407
+ 27408 1
* 24904 27409
s 27410
* 24904 5
s 27412
* 27413 27407
= 27411 27414
all 27415
spec 1505 12167 4526
spec 27416 112 27417
spec 27405 5 27418
refl 27396
law 27420
subst 27397 27396 27392 27419 27421
imp 15596 89
* 25491 27351
= 25517 27424
imp 27425 89
all 27426
imp 27427 89
* 24904 265
s 27429
= 27386 27430
imp 27431 89
all 27432
imp 27433 89
* 27430 5
= 27386 27435
imp 27436 89
all 27437
imp 27438 89
imp 27434 27439
= 25442 17
imp 27441 89
all 27442
imp 27443 89
= 25442 69
imp 27445 89
all 27446
imp 27447 89
imp 27444 27448
all 27449
* 193 292
s 27451
spec 1406 27452 4526
spec 27450 25210 27453
spec 27440 27391 27454
= 27361 27430
imp 27456 89
all 27457
imp 27458 89
imp 2994 27459
spec 27460 1 4526
spec 209 127 12482
spec 1408 127 12484
mp 838 27463 4526
mp 16101 27462 27464
mp 27423 27465 4526
mp 269 27461 27466
mp 25521 27455 27467
mp 27428 4526 27468
intro 27469
* 24904 112
s 27471
* 27430 27472
= 27361 27473
imp 27474 89
all 27475
imp 27476 89
subst 4541 1 127 4526 4561
* 469 461
s 27479
* 27480 1
= 27481 5
imp 27482 89
all 27483
imp 27484 89
* 27391 25210
= 1 27424
* 25491 1
* 1 25491
= 27488 27489
spec 66 25210 4526
spec 27490 27391 27491
refl 27392
law 27493
subst 27487 27392 27486 27492 27494
* 23941 1
= 27496 27351
imp 27497 89
all 27498
imp 27499 89
= 27481 27472
imp 27501 89
all 27502
imp 27503 89
* 27472 5
= 27481 27505
imp 27506 89
all 27507
imp 27508 89
imp 27504 27509
* 307 762
s 27511
* 27512 1
= 27513 17
imp 27514 89
all 27515
imp 27516 89
= 27513 69
imp 27518 89
all 27519
imp 27520 89
imp 27517 27521
all 27522
spec 1406 23912 4526
spec 27523 27391 27524
spec 27510 25210 27525
* 23912 17
= 27527 27391
spec 27498 17 4526
mp 27528 27529 4526
intro 27530
mp 27500 27526 27531
subst 27485 27486 27392 27495 27532
subst 27477 127 1 27478 27533
mp 27428 4526 27534
intro 27535
mp 27423 27470 27536
intro 27537
dne 27538
subst 27390 27392 27396 27422 27539
intro 27540
gen 27541
mp 27382 27385 27542
intro 27543
mp 27372 4526 27544
intro 27545
gen 27546
mp 27281 4526 27547
intro 27548
dne 27549
mp 27360 4526 27550
intro 27551
gen 27552
mp 27284 27349 27553
intro 27554
dne 27555
mp 27277 4526 27556
intro 27557
gen 27558
mp 27208 27266 27559
intro 27560
dne 27561
intro 27562
intro 27563
gen 27564
mp 27223 27262 27565
mp 27211 27215 27566
intro 27567
intro 27568
gen 27569
gen 27570
mp 1535 27204 27571
intro 27572
s 148
* 17 27574
+ 27575 5
* 112 27576
s 27577
= 27578 1
* 17 17
* 5 27580
* 1 27581
+ 13915 17521
+ 27582 27583
+ 51 27584
s 1451
* 27586 27574
= 1 27587
= 27587 1
+ 51 17521
+ 51 13915
* 27590 27591
+ 51 17523
+ 51 14924
* 27593 27594
= 27595 1
+ 27582 17521
+ 27591 27597
* 5 26316
+ 27599 17523
+ 27594 27600
= 27601 1
+ 13915 27597
+ 51 27603
+ 14924 27600
+ 51 27605
= 27606 231
+ 27599 1
+ 14924 27608
+ 14924 1
+ 27599 27610
= 27609 27611
+ 14123 8
+ 14123 1
+ 5 27614
= 27613 27615
all 27616
spec 34 13915 4526
spec 27617 27582 27618
spec 27612 17521 27619
refl 27604
law 27621
subst 27607 27603 27584 27620 27622
+ 27594 1
+ 51 27610
= 27624 27625
spec 19240 13915 19241
spec 27626 27597 27627
subst 27602 27604 27585 27623 27628
* 51 27591
* 17521 27591
+ 27630 27631
* 51 27594
* 17523 27594
+ 27633 27634
= 27635 1
+ 27591 27631
+ 27594 27634
= 27638 27624
= 27634 1
+ 17521 27582
+ 17523 1
+ 1 17523
= 27642 27643
spec 15 17521 4526
spec 27644 27582 27645
* 17521 13915
+ 26601 27647
* 17523 51
* 17523 14924
+ 27649 27650
= 27651 1
+ 17521 27647
+ 17523 27650
= 27654 27642
= 27650 1
* 1 27580
* 5 27657
* 5 26315
* 17 27659
= 27660 1
* 64 27580
spec 20859 27580 20860
* 59 27580
* 69 26315
* 1 26315
= 27665 27666
refl 27664
law 27668
subst 27667 59 64 20903 27669
= 1 27665
spec 84 27580 20908
subst 27671 27664 27658 27672 27669
subst 27661 27664 27662 27670 27673
subst 27661 27662 27582 27663 27674
* 17 13915
* 5 27676
* 112 14924
* 17 27678
= 27679 70
= 27678 1
* 13915 17
* 14924 1
* 5 1395
= 27683 27684
spec 85 17 20674
spec 27685 17 27686
* 70 17
* 148 112
= 27689 7055
spec 17575 1 17576
refl 27688
law 27692
subst 27690 70 13915 27691 27693
= 1 27689
spec 6737 1 6738
spec 17545 17 27696
subst 27695 27688 27676 27697 27693
subst 27681 27688 27682 27694 27698
subst 27681 27682 27657 27687 27699
refl 27677
law 27701
subst 27680 27676 27657 27700 27702
spec 17586 13915 17587
subst 27656 27677 27658 27703 27704
subst 27656 27658 27582 27675 27705
refl 27653
law 27707
subst 27655 27647 27582 27706 27708
+ 1 27650
= 27651 27710
spec 53 17521 4526
refl 27648
law 27713
subst 27711 26601 17521 27712 27714
subst 27652 27653 27641 27709 27715
* 17523 231
+ 27649 17584
= 27717 27718
* 4574 8
* 4574 5
+ 27721 26540
= 27720 27722
all 27723
spec 74 17521 4526
spec 27724 51 27725
spec 27719 13915 27726
subst 27640 27648 27641 27716 27727
subst 27640 27641 27597 27646 27728
refl 27637
law 27730
subst 27639 27631 27597 27729 27731
+ 1 27634
= 27635 27733
= 27633 1
* 51 13915
+ 14894 27736
* 51 14924
+ 14894 27738
= 27739 1
+ 51 27736
+ 51 27738
= 27742 231
spec 56 13915 4526
refl 27741
law 27745
subst 27743 27736 13915 27744 27746
+ 1 27738
= 27739 27748
refl 27737
law 27750
subst 27749 14894 51 14977 27751
subst 27740 27741 27591 27747 27752
* 51 231
+ 14894 55
= 27754 27755
spec 20793 51 20794
spec 27756 13915 27757
subst 27735 27737 27591 27753 27758
refl 27632
law 27760
subst 27734 27630 27591 27759 27761
subst 27636 27637 27598 27732 27762
* 27593 1
+ 55 17584
= 27764 27765
spec 4619 17521 4620
spec 27766 27591 27767
subst 27596 27632 27598 27763 27768
subst 27596 27598 27585 27629 27769
* 27590 1496
* 27593 27574
= 27772 27764
= 27574 1
+ 13915 51
+ 1 14924
= 27610 27776
spec 15 13915 4526
spec 27777 51 27778
s 13915
+ 14924 51
= 1 27781
= 27781 1
+ 13915 0
s 27784
+ 14924 0
s 27786
= 27787 193
add0 13915
law 27789
refl 27785
law 27791
subst 27788 27784 13915 27790 27792
addS 13915 0
law 27794
subst 27783 27785 27780 27793 27795
refl 27775
law 27797
subst 27782 27775 27780 27796 27798
= 27574 193
refl 1496
law 27801
subst 27800 70 13915 27691 27802
subst 27774 27780 27775 27799 27803
subst 27774 27775 27591 27779 27804
refl 27771
law 27806
subst 27773 1496 27591 27805 27807
* 1 27574
= 27587 27809
= 27586 1
+ 17521 51
spec 27644 51 27645
s 17521
+ 17523 51
= 1 27815
= 27815 1
+ 17521 0
s 27818
+ 17523 0
s 27820
= 27821 193
add0 17521
law 27823
refl 27819
law 27825
subst 27822 27818 17521 27824 27826
addS 17521 0
law 27828
subst 27817 27819 27814 27827 27829
refl 27812
law 27831
subst 27816 27812 27814 27830 27832
= 27586 193
refl 1501
law 27835
subst 27834 69 17521 17577 27836
subst 27811 27814 27812 27833 27837
subst 27811 27812 27590 27813 27838
refl 1502
law 27840
subst 27810 1501 27590 27839 27841
subst 27589 27771 27592 27808 27842
subst 27589 27592 27585 27770 27843
subst 27588 1502 27585 27844 27841
+ 27584 51
+ 14924 17523
+ 27599 27847
+ 27848 51
= 27849 1
+ 51 27583
+ 27582 27851
+ 27599 231
+ 51 27608
= 27853 27854
* 17 26337
+ 27856 8
+ 27856 1
+ 5 27858
= 27857 27859
all 27860
spec 34 27582 4526
spec 27861 51 27862
spec 27855 27583 27863
+ 27583 51
+ 27582 27865
+ 27847 51
+ 27599 27867
= 27868 27608
= 27867 1
+ 13915 27590
+ 14924 231
= 27872 27625
spec 27617 51 27618
spec 27873 17521 27874
+ 13915 27812
+ 14924 27815
= 27877 27610
refl 27876
law 27879
subst 27878 27812 27590 27813 27880
+ 27847 1
+ 14924 27642
= 27882 27883
+ 14123 5
+ 27885 1
= 27886 27613
all 27887
spec 23 13915 4526
spec 27888 17521 27889
spec 27884 51 27890
subst 27870 27876 27871 27881 27891
subst 27870 27871 27851 27875 27892
refl 27866
law 27894
subst 27869 27865 27851 27893 27895
+ 27848 1
+ 27599 27882
= 27897 27898
+ 27856 5
+ 27900 1
= 27901 27857
all 27902
spec 23 27582 4526
spec 27903 27583 27904
spec 27899 51 27905
subst 27850 27866 27852 27896 27906
subst 27850 27852 27585 27864 27907
s 27584
= 1 27849
+ 27584 0
s 27911
+ 27848 0
s 27913
= 27914 193
add0 27584
law 27916
refl 27912
law 27918
subst 27915 27911 27584 27917 27919
addS 27584 0
law 27921
subst 27850 27912 27909 27920 27922
refl 27846
law 27924
subst 27910 27846 27909 27923 27925
= 27578 193
= 27577 1
* 1 17521
+ 27929 5
+ 1 27930
* 17 27931
* 5 17523
+ 27933 17
+ 5 27934
* 112 27935
= 27936 1
* 17 27930
+ 70 27938
* 112 27934
+ 148 27940
= 27941 1
+ 13915 27938
+ 14924 27940
= 27944 27610
= 27940 1
* 17 27929
+ 27947 69
* 112 27933
+ 27949 1451
= 27950 1
+ 27582 69
+ 27599 1451
= 27953 27608
refl 27952
law 27955
subst 27954 69 17521 17577 27956
+ 1 1451
= 27950 27958
= 27949 1
* 17 17521
* 1 27961
* 5 26976
= 27963 59
= 26976 1
* 17521 17
spec 17586 17 17587
* 69 17
= 26982 7055
refl 27968
law 27970
subst 27969 69 17521 17577 27971
= 1 26982
* 112 70
= 13653 27974
spec 6737 5 6738
spec 27975 17 27976
subst 27973 27968 27961 27977 27971
subst 27965 27968 27966 27972 27978
subst 27965 27966 27581 27967 27979
refl 27962
law 27981
subst 27964 27961 27581 27980 27982
* 13915 17521
spec 27685 17521 27686
* 70 17521
* 148 17523
= 27987 26314
refl 27986
law 27989
subst 27988 70 13915 27691 27990
= 1 27987
spec 17545 17521 27696
subst 27992 27986 27947 27993 27990
subst 27960 27986 27984 27991 27994
subst 27960 27984 27962 27985 27995
subst 27960 27962 27582 27983 27996
refl 27948
law 27998
subst 27959 27947 27582 27997 27999
subst 27951 27952 27597 27957 28000
+ 27933 1
* 112 28002
+ 27949 1395
= 28003 28004
spec 26513 27929 26514
spec 28005 5 28006
subst 27946 27948 27597 28001 28007
refl 27943
law 28009
subst 27945 27938 27597 28008 28010
+ 1 27940
= 27941 28012
refl 27939
law 28014
subst 28013 70 13915 27691 28015
subst 27942 27943 27603 28011 28016
spec 26513 1 26514
spec 21318 27930 28018
subst 27937 27939 27603 28017 28019
subst 27937 27603 27584 27620 28020
= 27577 1395
= 27576 1
+ 27930 1
+ 27934 5
= 28025 1
+ 27929 13
+ 27933 8
+ 5 28002
= 28028 28029
* 17 4574
+ 28031 8
+ 28031 1
+ 5 28033
= 28032 28034
all 28035
spec 34 27929 4526
spec 28036 1 28037
spec 28030 5 28038
+ 27929 8
+ 27933 18
= 28041 28002
refl 28040
law 28043
subst 28042 8 13 25921 28044
+ 27934 1
+ 27933 25
= 28046 28047
+ 28031 5
+ 28049 1
= 28050 28032
all 28051
spec 23 27929 4526
spec 28052 5 28053
spec 28048 1 28054
subst 28026 28040 28027 28045 28055
subst 28026 28027 27931 28039 28056
= 27576 13
= 27575 1
* 5 27591
* 17 27594
= 28061 1
+ 5 27929
spec 25124 27929 25125
* 5 13915
+ 17392 28065
* 17 14924
+ 25757 28067
= 28068 1
+ 5 28065
+ 17 28067
= 28071 25
= 28067 1
* 64 17
spec 20859 17 20860
* 59 17
* 69 112
= 28077 7055
refl 28076
law 28079
subst 28078 59 64 20903 28080
= 1 28077
spec 84 17 20908
subst 28082 28076 28065 28083 28080
subst 28073 28076 28074 28081 28084
subst 28073 28074 27929 28075 28085
refl 28070
law 28087
subst 28072 28065 27929 28086 28088
+ 1 28067
= 28068 28090
refl 28066
law 28092
subst 28091 17392 5 25775 28093
subst 28069 28070 28063 28089 28094
spec 25782 13915 25783
subst 28062 28066 28063 28095 28096
subst 28062 28063 27930 28064 28097
= 27575 70
refl 1497
law 28100
subst 28099 1496 27591 27805 28101
subst 28059 28060 27930 28098 28102
refl 1498
law 28104
subst 28058 1497 27930 28103 28105
subst 28023 28024 27931 28057 28106
refl 1499
law 28108
subst 28022 1498 27931 28107 28109
subst 27928 27932 27584 28021 28110
refl 1500
law 28112
subst 27927 1499 27584 28111 28113
subst 27579 27909 27846 27926 28114
subst 27579 27846 27585 27908 28115
subst 27579 27585 1502 27845 28116
gen 28117
gen 28118
gen 28119
mp 1506 27573 28120
intro 28121
* 11963 5
* 23912 1
s 28124
= 28123 28125
imp 28126 89
all 28127
imp 28128 89
imp 28129 89
all 28130
imp 28131 89
= 58 265
imp 28133 89
all 28134
spec 24639 193 4526
spec 1045 1 4526
mp 1045 28136 28137
imp 1638 186
imp 24544 28139
spec 27248 17 27249
spec 28140 112 28141
+ 193 5
= 28143 17
spec 1515 5 4526
+ 6 17
= 28146 1
+ 51 13
+ 168 5
= 1 28149
= 28149 1
+ 51 17
+ 28152 5
= 28153 1
+ 51 18
= 28155 231
refl 19238
law 28157
subst 28156 8 13 25921 28158
+ 28152 1
+ 51 25
= 28160 28161
spec 19240 5 19241
spec 28162 1 28163
subst 28154 19238 28148 28159 28164
= 28149 13
= 168 1
+ 5 51
spec 25124 51 25125
+ 17 51
= 1 28170
= 28170 1
s 17162
s 17164
= 28174 193
refl 28173
law 28176
subst 28175 17162 5 17387 28177
addS 5 0
law 28179
subst 28172 28173 6 28178 28180
refl 28168
law 28182
subst 28171 28168 6 28181 28183
subst 28167 28168 4615 28169 28184
refl 7
law 28186
subst 28166 6 4615 28185 28187
subst 28151 19237 28148 28165 28188
subst 28150 7 28148 28189 28187
+ 231 5
spec 19240 1 19241
spec 19239 5 28192
= 28146 42
= 6 1
spec 15 1 4526
spec 14 51 28196
= 1 28168
= 28168 1
s 14986
= 28173 193
add0 1
law 28202
refl 28200
law 28204
subst 28201 14986 1 28203 28205
addS 1 0
law 28207
subst 28199 28200 193 28206 28208
refl 15004
law 28210
subst 28198 15004 193 28209 28211
subst 28195 15004 231 28197 28212
refl 28143
law 28214
subst 28194 193 231 28213 28215
subst 28147 28191 28148 28193 28216
subst 28147 28148 7 28190 28217
subst 28147 7 17 4526 28218
mp 28144 28145 28219
intro 28220
mp 1517 28142 28221
mp 2461 28222 4526
mp 16923 28138 28223
* 12330 5
s 27496
= 28225 28226
imp 28227 89
all 28228
imp 28229 89
imp 28230 89
all 28231
imp 28232 89
* 11963 1
* 11962 11962
* 11962 28235
s 28236
= 28234 28237
imp 28238 89
all 28239
= 231 11962
imp 28241 89
all 28242
imp 28243 89
spec 1449 1474 4526
spec 18395 265 18396
mp 18385 28246 18398
mp 24678 28247 4526
mp 28244 28245 28248
* 13686 5
s 27481
= 28250 28251
imp 28252 89
all 28253
imp 28254 89
imp 28255 89
all 28256
imp 28257 89
* 249 17
* 249 12329
* 28259 28260
+ 28261 5
* 12330 28262
= 28263 28226
imp 28264 89
all 28265
imp 28266 89
* 247 11962
* 22182 28268
+ 28269 1
spec 28256 28270 4526
* 11963 28270
* 23912 28269
s 28273
= 28272 28274
spec 28265 28269 4526
= 28263 1
* 11963 28269
+ 28278 28234
* 12330 28261
+ 28280 28225
= 28281 1
+ 28278 28237
* 12329 12329
* 12329 28284
s 28285
+ 28280 28286
= 28287 1
* 1591 28269
s 28289
+ 28278 28290
* 12003 28261
s 28292
+ 28280 28293
= 28294 1
+ 11963 1591
* 28296 28269
s 28297
+ 12330 12003
* 28299 28261
s 28300
* 1 28261
s 28302
= 28301 28303
= 1 23941
= 23941 1
+ 247 168
* 28307 292
s 28308
+ 249 247
* 28310 285
s 28311
= 28312 1
+ 11962 1591
s 28314
= 1 28299
+ 12330 1
+ 12329 1
s 28318
= 28317 28319
spec 11 11962 4526
spec 28320 1591 28321
refl 28296
law 28323
subst 28316 28296 28315 28322 28324
= 28312 193
* 28310 1
+ 647 663
= 28327 28328
+ 394 5
* 28330 1
+ 18524 59
= 28331 28332
all 28333
spec 80 247 4526
spec 28334 168 28335
spec 28329 292 28336
refl 28309
law 28338
subst 28326 28308 28314 28337 28339
subst 28313 28315 28296 28325 28340
s 18215
= 23941 28342
s 2162
= 1 28310
addS 247 17
law 28346
refl 28307
law 28348
subst 28345 28307 28344 28347 28349
= 394 193
+ 249 112
= 1 28352
refl 2162
law 28354
subst 28353 2162 127 4526 28355
refl 249
law 28357
subst 28351 127 2162 28356 28358
subst 4626 28344 28307 28350 28359
refl 23912
law 28361
subst 28343 249 28307 28360 28362
subst 28306 28309 28296 28341 28363
subst 28305 23912 28296 28364 28362
refl 28298
law 28366
subst 28304 28296 23912 28365 28367
+ 28278 28289
s 28369
+ 28280 28292
s 28371
= 28372 193
= 1 28300
* 28299 1
* 12330 1
* 12003 1
+ 28376 28377
= 28375 28378
+ 13686 5
* 28380 1
* 13686 1
+ 28382 59
= 28381 28383
all 28384
spec 80 11963 4526
spec 28385 1591 28386
spec 28379 28269 28387
refl 28297
law 28389
subst 28374 28297 28369 28388 28390
refl 28370
law 28392
subst 28373 28369 28297 28391 28393
addS 28278 28289
law 28395
subst 28295 28370 28298 28394 28396
subst 28295 28298 28274 28368 28397
+ 28280 193
= 28287 28399
= 1 28292
= 28292 1
* 168 22182
* 292 28268
* 28403 28404
* 285 28260
* 1 28406
= 28407 28285
* 247 28259
= 1 28409
= 28409 1
* 247 371
* 249 23610
= 28413 647
refl 28412
law 28415
subst 28414 371 292 4526 28416
+ 27933 14924
+ 17521 28418
+ 5 28419
= 1 28413
= 28413 1
+ 5 17521
* 26455 28423
* 4582 26318
= 28425 1
+ 28423 28418
+ 26318 1
+ 17 27642
= 28428 28429
spec 25664 17521 25665
spec 28430 28418 28431
* 51 28423
* 112 28423
+ 28433 28434
* 51 26318
* 127 26318
+ 28436 28437
= 28438 1
+ 28423 28434
+ 26318 28437
= 28441 28428
= 28437 1
+ 14924 27933
+ 1 14123
= 27614 28445
spec 15 14924 4526
spec 28446 27933 28447
* 112 17521
+ 148 28449
* 127 17523
+ 146 28451
= 28452 1
+ 14924 28449
+ 14123 28451
= 28455 27614
= 28451 1
* 5 1451
* 17 4588
= 28459 70
refl 28458
law 28461
subst 28460 1451 17523 26683 28462
* 14924 17
* 14123 1
* 17 6685
= 28465 28466
spec 17546 112 17547
spec 28467 17 28468
* 148 17
* 146 112
= 28471 7055
refl 28470
law 28473
subst 28472 148 14924 27015 28474
= 1 28471
* 146 1
* 127 70
= 28477 28478
spec 6666 5 6667
spec 28479 17 28480
subst 28476 28470 28449 28481 28474
subst 28457 28470 28464 28475 28482
subst 28457 28464 28458 28469 28483
subst 28457 28458 27933 28463 28484
refl 28454
law 28486
subst 28456 28449 27933 28485 28487
+ 1 28451
= 28452 28489
refl 28450
law 28491
subst 28490 148 14924 27015 28492
subst 28453 28454 28444 28488 28493
* 127 25
+ 146 6685
= 28495 28496
* 265 8
+ 6662 4597
= 28498 28499
all 28500
spec 74 112 4526
spec 28501 5 28502
spec 28497 17521 28503
subst 28443 28450 28444 28494 28504
subst 28443 28444 28418 28448 28505
refl 28440
law 28507
subst 28442 28434 28418 28506 28508
+ 1 28437
= 28438 28510
= 28436 1
* 51 17521
+ 232 28513
+ 11936 27060
= 28515 1
+ 5 28513
+ 17 27060
= 28518 25
spec 56 17521 4526
refl 28517
law 28521
subst 28519 28513 17521 28520 28522
+ 1 27060
= 28515 28524
refl 28514
law 28526
subst 28525 232 5 20958 28527
subst 28516 28517 28423 28523 28528
spec 27080 17521 27081
subst 28512 28514 28423 28529 28530
refl 28435
law 28532
subst 28511 28433 28423 28531 28533
subst 28439 28440 28427 28509 28534
spec 27175 28423 27176
subst 28426 28435 28427 28535 28536
subst 28426 28427 28420 28432 28537
* 26455 371
* 4582 23610
= 28540 27173
= 23610 1
* 28152 5
* 26455 17
= 28544 1
+ 232 69
+ 11936 1451
= 28547 1
+ 5 69
+ 17 1451
= 28550 25
refl 28549
law 28552
subst 28551 69 17521 17577 28553
= 28547 27958
refl 28546
law 28556
subst 28555 232 5 20958 28557
subst 28548 28549 28423 28554 28558
= 27154 27157
spec 4619 17 4620
spec 28560 5 28561
subst 28545 28546 28423 28559 28562
= 23610 13915
= 247 1
spec 24359 51 24360
= 1 26638
= 26638 1
= 26642 193
add0 17
law 28570
refl 28174
law 28572
subst 28569 17164 17 28571 28573
addS 17 0
law 28575
subst 28568 28174 168 28574 28576
refl 28170
law 28578
subst 28567 28170 168 28577 28579
subst 28565 28170 28152 28566 28580
refl 371
law 28582
subst 28564 168 28152 28581 28583
subst 28542 28543 28423 28563 28584
refl 28539
law 28586
subst 28541 371 28423 28585 28587
* 1 23610
= 28413 28589
subst 28590 247 26455 26655 28416
subst 28422 28539 28424 28588 28591
subst 28422 28424 28420 28538 28592
subst 28421 28412 28420 28593 28416
+ 5 14924
* 28152 28595
+ 17 14123
* 26455 28597
= 28598 1
+ 17521 27933
+ 28595 28600
+ 17523 28031
+ 28597 28602
= 28603 1
+ 14924 28600
+ 5 28605
+ 14123 28602
+ 17 28607
= 28608 25
= 28607 1
+ 17521 28444
+ 14123 28031
+ 17523 28612
= 28613 27642
refl 28611
law 28615
subst 28614 28444 28418 28448 28616
+ 14123 27642
+ 17523 27614
= 28618 28619
+ 2797 8
+ 2797 1
+ 5 28622
= 28621 28623
all 28624
spec 34 14924 4526
spec 28625 17521 28626
spec 28620 27933 28627
subst 28610 28611 28419 28617 28628
refl 28606
law 28630
subst 28609 28605 28419 28629 28631
+ 28597 1
+ 17 27614
= 28633 28634
spec 25664 14924 25665
spec 28635 28600 28636
subst 28604 28606 28420 28632 28637
* 51 28595
* 17 28595
+ 28639 28640
* 51 28597
* 112 28597
+ 28642 28643
= 28644 1
+ 28595 28640
+ 28597 28643
= 28647 28633
= 28643 1
+ 69 28067
* 112 14123
+ 1451 28651
= 28652 1
+ 17521 28067
+ 17523 28651
= 28655 27642
= 28651 1
* 17521 112
spec 17586 112 17587
* 1451 127
= 28660 4624
refl 28077
law 28662
subst 28661 69 17521 17577 28663
= 1 28660
spec 27975 112 27976
subst 28665 28077 28067 28666 28663
subst 28657 28077 28658 28664 28667
subst 28657 28658 27933 28659 28668
refl 28654
law 28670
subst 28656 28067 27933 28669 28671
+ 1 28651
= 28652 28673
refl 28650
law 28675
subst 28674 69 17521 17577 28676
subst 28653 28654 28600 28672 28677
* 112 25
+ 1451 1395
= 28679 28680
spec 26513 5 26514
spec 28681 14924 28682
subst 28649 28650 28600 28678 28683
refl 28646
law 28685
subst 28648 28640 28600 28684 28686
+ 1 28643
= 28644 28688
= 28642 1
+ 232 27738
* 51 14123
+ 11936 28692
= 28693 1
+ 5 27738
+ 17 28692
= 28696 25
spec 56 14924 4526
refl 28695
law 28699
subst 28697 27738 14924 28698 28700
+ 1 28692
= 28693 28702
refl 28691
law 28704
subst 28703 232 5 20958 28705
subst 28694 28695 28595 28701 28706
spec 27080 14924 27081
subst 28690 28691 28595 28707 28708
refl 28641
law 28710
subst 28689 28639 28595 28709 28711
subst 28645 28646 28601 28687 28712
spec 28560 28595 28561
subst 28599 28641 28601 28713 28714
subst 28599 28601 28420 28638 28715
* 28152 22182
* 26455 28259
= 28718 27154
= 28259 1
* 26455 5
* 4582 17
= 28722 1
+ 232 148
+ 11936 146
= 28725 1
+ 5 148
+ 17 146
= 28728 25
refl 28727
law 28730
subst 28729 148 14924 27015 28731
+ 1 146
= 28725 28733
refl 28724
law 28735
subst 28734 232 5 20958 28736
subst 28726 28727 28595 28732 28737
spec 27175 5 27176
subst 28723 28724 28595 28738 28739
= 28259 13915
refl 22182
law 28742
subst 28741 247 26455 26655 28743
subst 28720 28721 28595 28740 28744
refl 28717
law 28746
subst 28719 22182 28595 28745 28747
* 1 28259
= 28409 28749
refl 28403
law 28751
subst 28750 168 28152 28581 28752
subst 28411 28717 28596 28748 28753
subst 28411 28596 28420 28716 28754
subst 28411 28420 28412 28594 28755
subst 28411 28412 11962 28417 28756
subst 28410 28403 11962 28757 28752
* 12329 1
= 28759 28285
= 1 28406
= 28406 1
* 292 247
* 28763 11962
* 285 249
* 28765 12329
* 1 12329
= 28766 28767
spec 18229 247 18230
refl 28764
law 28770
subst 28768 28763 11962 28769 28771
= 1 28766
* 28765 1
* 285 647
= 28774 28775
spec 18259 247 18260
spec 28776 11962 28777
subst 28773 28764 28404 28778 28771
subst 28762 28764 28235 28772 28779
refl 28404
law 28781
subst 28761 28404 28235 28780 28782
refl 28236
law 28784
subst 28760 28235 28404 28783 28785
subst 28408 11962 28403 28758 28786
* 28259 1
* 12003 28788
* 28409 17503
= 28789 28790
* 23896 59
* 250 21172
= 28792 28793
all 28794
* 19491 59
* 2083 70
= 28796 28797
all 28798
all 28799
spec 1457 168 4526
spec 28800 292 28801
spec 28795 22182 28802
spec 28791 28268 28803
subst 28402 28405 28236 28787 28804
refl 28289
law 28806
subst 28401 28289 28236 28805 28807
refl 28283
law 28809
subst 28400 28236 28289 28808 28810
subst 28288 28291 28274 28398 28811
+ 28280 1
= 28281 28813
refl 28279
law 28815
subst 28814 28234 28237 4526 28816
subst 28282 28283 28274 28812 28817
+ 28261 1
* 12330 28819
+ 28280 28376
= 28820 28821
* 13686 8
+ 28250 28382
= 28823 28824
all 28825
spec 74 11963 4526
spec 28826 28269 28827
spec 28822 1 28828
subst 28277 28279 28274 28818 28829
mp 28275 28276 28830
intro 28831
mp 28267 28271 28832
intro 28833
mp 28258 4526 28834
intro 28835
gen 28836
mp 28240 28249 28837
intro 28838
dne 28839
mp 28233 4526 28840
intro 28841
gen 28842
mp 28135 28224 28843
intro 28844
dne 28845
mp 28132 4526 28846
intro 28847
gen 28848
mp 636 4526 28849
intro 28850
dne 28851
intro 28852
intro 28853
intro 28854
intro 28855
gen 28856
gen 28857
gen 28858
gen 28859
mp 1495 28122 28860
intro 28861
* 4588 69
= 28863 1
* 112 83
* 112 69
* 127 28866
= 28867 1
* 112 20858
* 146 148
= 1 28870
spec 28479 70 28480
refl 1453
law 28873
subst 28871 1453 28869 28872 28874
= 28867 6685
= 28866 1
* 17 148
= 1 28878
= 28878 1
= 28878 70
refl 20858
law 28882
subst 28881 70 13915 27691 28883
subst 28880 28065 27929 28086 28884
subst 28879 20858 27929 28885 28883
* 17 64
= 28449 1
* 1 69
= 28458 59
refl 28889
law 28891
subst 28890 69 17521 17577 28892
* 13915 5
spec 27685 5 27686
* 70 5
= 28470 13915
refl 28896
law 28898
subst 28897 70 13915 27691 28899
= 1 28470
spec 17545 5 27696
subst 28901 28896 28887 28902 28899
subst 28888 28896 28894 28900 28903
subst 28888 28894 28889 28895 28904
subst 28888 28889 27929 28893 28905
= 28866 1395
refl 83
law 28908
subst 28907 59 64 20903 28909
subst 28877 28887 27929 28906 28910
subst 28877 27929 20858 28886 28911
refl 28865
law 28913
subst 28876 83 20858 28912 28914
subst 28868 28869 1453 28875 28915
spec 26991 59 26992
subst 28864 28865 1453 28916 28917
gen 28918
gen 28919
gen 28920
gen 28921
mp 1458 28862 28922
intro 28923
spec 1440 1 4526
mp 1386 28925 4526
* 17 27580
s 28927
= 2110 28928
imp 28929 89
all 28930
imp 28931 89
s 59
* 6 28933
= 28934 1444
spec 28930 28933 4526
s 64
* 193 28937
* 1 1
* 1 28939
s 28940
= 28938 28941
subst 4229 5 193 4526 4537
* 6 5
s 28944
* 14550 28945
= 28946 1
+ 28939 28940
+ 28939 28948
+ 28939 28949
+ 1 28950
+ 1 28951
+ 1 28952
+ 51 28953
+ 51 28954
* 193 193
* 193 28956
s 28957
* 6 6
* 6 28959
s 28960
= 1 28961
= 28961 1
+ 28954 51
+ 1442 1443
+ 1442 28965
+ 1442 28966
+ 5 28967
+ 5 28968
+ 5 28969
+ 51 28970
+ 28971 51
= 28972 1
+ 28953 51
+ 51 28974
+ 28970 51
+ 51 28976
= 28977 231
= 28976 1
+ 51 28952
+ 1 28980
spec 27110 28952 27112
+ 28952 51
+ 1 28983
+ 28969 51
+ 5 28985
= 28986 8
= 28985 1
+ 51 28951
+ 1 28989
spec 27110 28951 27112
+ 28951 51
+ 1 28992
+ 28968 51
+ 5 28994
= 28995 8
= 28994 1
+ 51 28950
+ 1 28998
spec 27110 28950 27112
+ 28950 51
+ 1 29001
+ 28967 51
+ 5 29003
= 29004 8
= 29003 1
+ 51 28949
+ 28939 29007
+ 1442 231
+ 1442 1
+ 51 29010
= 29009 29011
+ 27580 8
+ 27580 1
+ 5 29014
= 29013 29015
all 29016
spec 34 28939 4526
spec 29017 51 29018
spec 29012 28949 29019
+ 28949 51
+ 28939 29021
+ 28966 51
+ 1442 29023
= 29024 29010
= 29023 1
+ 51 28948
+ 28939 29027
spec 29012 28948 29019
+ 28948 51
+ 28939 29030
+ 28965 51
+ 1442 29032
= 29033 29010
= 29032 1
+ 51 28940
+ 28939 29036
spec 29012 28940 29019
+ 28940 51
+ 28939 29039
+ 1443 51
+ 1442 29041
= 29042 29010
+ 1443 1
+ 1 1443
= 29044 29045
spec 15 28940 4526
spec 29046 51 29047
refl 29040
law 29049
subst 29043 29039 29036 29048 29050
+ 28965 1
+ 1442 29044
= 29052 29053
+ 27580 5
+ 29055 1
= 29056 29013
all 29057
spec 23 28939 4526
spec 29058 28940 29059
spec 29054 51 29060
subst 29035 29040 29037 29051 29061
subst 29035 29037 29027 29038 29062
refl 29031
law 29064
subst 29034 29030 29027 29063 29065
+ 28966 1
+ 1442 29052
= 29067 29068
spec 29058 28948 29059
spec 29069 51 29070
subst 29026 29031 29028 29066 29071
subst 29026 29028 29007 29029 29072
refl 29022
law 29074
subst 29025 29021 29007 29073 29075
+ 28967 1
+ 1442 29067
= 29077 29078
spec 29058 28949 29059
spec 29079 51 29080
subst 29006 29022 29008 29076 29081
subst 29006 29008 28998 29020 29082
refl 29002
law 29084
subst 29005 29001 28998 29083 29085
+ 28968 1
+ 5 29077
= 29087 29088
spec 22 28950 7027
spec 29089 51 29090
subst 28997 29002 28999 29086 29091
subst 28997 28999 28989 29000 29092
refl 28993
law 29094
subst 28996 28992 28989 29093 29095
+ 28969 1
+ 5 29087
= 29097 29098
spec 22 28951 7027
spec 29099 51 29100
subst 28988 28993 28990 29096 29101
subst 28988 28990 28980 28991 29102
refl 28984
law 29104
subst 28987 28983 28980 29103 29105
+ 28970 1
+ 5 29097
= 29107 29108
spec 22 28952 7027
spec 29109 51 29110
subst 28979 28984 28981 29106 29111
subst 28979 28981 28954 28982 29112
refl 28975
law 29114
subst 28978 28974 28954 29113 29115
+ 28971 1
+ 51 29107
= 29117 29118
spec 19240 28953 19241
spec 29119 51 29120
subst 28973 28975 28955 29116 29121
s 28954
= 1 28972
+ 28954 0
s 29125
+ 28971 0
s 29127
= 29128 193
add0 28954
law 29130
refl 29126
law 29132
subst 29129 29125 28954 29131 29133
addS 28954 0
law 29135
subst 28973 29126 29123 29134 29136
refl 28964
law 29138
subst 29124 28964 29123 29137 29139
= 28961 193
= 28960 1
+ 1 28939
+ 1 29143
+ 51 29144
* 231 29145
+ 5 1442
+ 5 29147
+ 51 29148
* 4615 29149
= 29150 1
+ 1 28949
+ 29145 29152
+ 5 28966
+ 29149 29154
= 29155 1
+ 29144 29152
+ 51 29157
+ 29148 29154
+ 51 29159
= 29160 231
= 29159 1
+ 29143 29152
+ 1 29163
+ 29147 29154
+ 5 29165
= 29166 8
= 29165 1
+ 28939 29152
+ 1 29169
+ 1442 29154
+ 5 29171
= 29172 8
+ 1442 8
+ 5 29010
= 29174 29175
spec 29017 1 29018
spec 29176 28949 29177
refl 29170
law 29179
subst 29173 29169 28951 29178 29180
+ 29147 1
= 29182 29175
spec 22 28939 7027
spec 29183 29152 29184
subst 29168 29170 28952 29181 29185
refl 29164
law 29187
subst 29167 29163 28952 29186 29188
+ 29148 1
+ 5 29182
= 29190 29191
spec 22 29143 7027
spec 29192 29152 29193
subst 29162 29164 28953 29189 29194
refl 29158
law 29196
subst 29161 29157 28953 29195 29197
+ 29149 1
+ 51 29190
= 29199 29200
spec 19240 29144 19241
spec 29201 29152 29202
subst 29156 29158 28954 29198 29203
* 51 29145
* 1 29145
+ 29205 29206
* 51 29149
* 5 29149
+ 29208 29209
= 29210 1
+ 29145 29206
+ 29149 29209
= 29213 29199
= 29209 1
* 1 29144
+ 52 29216
* 5 29148
+ 17392 29218
= 29219 1
+ 1 29216
+ 5 29218
= 29222 8
= 29218 1
* 1 29143
+ 28939 29225
* 5 29147
+ 1442 29227
= 29228 29010
* 5 8
+ 1442 59
= 29230 29231
spec 73 1 25803
spec 29232 28939 29233
refl 29226
law 29235
subst 29229 29225 28948 29234 29236
spec 29232 29143 29233
subst 29224 29226 28949 29237 29238
refl 29221
law 29240
subst 29223 29216 28949 29239 29241
+ 1 29218
= 29219 29243
refl 29217
law 29245
subst 29244 52 1 17395 29246
subst 29220 29221 29152 29242 29247
spec 25817 29144 25818
subst 29215 29217 29152 29248 29249
refl 29212
law 29251
subst 29214 29206 29152 29250 29252
+ 1 29209
= 29210 29254
= 29208 1
* 51 29144
+ 14894 29257
* 51 29148
+ 14894 29259
= 29260 1
+ 51 29257
+ 51 29259
= 29263 231
= 29259 1
* 51 29143
+ 55 29266
* 51 29147
+ 232 29268
= 29269 1
+ 1 29266
+ 5 29268
= 29272 8
= 29268 1
* 51 28939
+ 55 29275
* 51 1442
+ 232 29277
= 29278 1
+ 1 29275
+ 5 29277
= 29281 8
spec 56 28939 4526
refl 29280
law 29284
subst 29282 29275 28939 29283 29285
+ 1 29277
= 29278 29287
refl 29276
law 29289
subst 29288 55 1 21335 29290
subst 29279 29280 29143 29286 29291
spec 20793 1 20794
spec 20792 28939 29293
subst 29274 29276 29143 29292 29294
refl 29271
law 29296
subst 29273 29266 29143 29295 29297
+ 1 29268
= 29269 29299
refl 29267
law 29301
subst 29300 55 1 21335 29302
subst 29270 29271 29144 29298 29303
spec 20792 29143 29293
subst 29265 29267 29144 29304 29305
refl 29262
law 29307
subst 29264 29257 29144 29306 29308
+ 1 29259
= 29260 29310
refl 29258
law 29312
subst 29311 14894 51 14977 29313
subst 29261 29262 29145 29309 29314
spec 27756 29144 27757
subst 29256 29258 29145 29315 29316
refl 29207
law 29318
subst 29255 29205 29145 29317 29319
subst 29211 29212 29153 29253 29320
spec 4619 1 4620
spec 4618 29145 29322
subst 29151 29207 29153 29321 29323
subst 29151 29153 28954 29204 29324
* 231 28956
* 4615 28959
= 29327 4616
= 28959 1
* 231 231
* 4615 4615
= 29331 1
+ 231 29143
spec 19239 29143 28192
* 1 231
+ 27754 29335
* 51 4615
* 5 4615
+ 29337 29338
= 29339 1
+ 231 29335
+ 4615 29338
= 29342 19237
= 29338 1
+ 52 28939
+ 17392 1442
+ 1 1442
= 29346 29347
refl 29345
law 29349
subst 29348 52 1 17395 29350
spec 25817 1 25818
subst 29344 29345 29143 29351 29352
refl 29341
law 29354
subst 29343 29335 29143 29353 29355
+ 1 29338
= 29339 29357
= 29337 1
+ 14894 232
= 29360 1
+ 51 55
+ 51 232
= 29363 231
refl 29362
law 29365
subst 29364 55 1 21335 29366
+ 1 232
= 29360 29368
refl 27755
law 29370
subst 29369 14894 51 14977 29371
subst 29361 29362 231 29367 29372
spec 27756 1 27757
subst 29359 27755 231 29373 29374
refl 29336
law 29376
subst 29358 27754 231 29375 29377
subst 29340 29341 29333 29356 29378
spec 4618 231 29322
subst 29332 29336 29333 29379 29380
subst 29332 29333 29145 29334 29381
* 231 193
* 4615 6
= 29384 4616
refl 29383
law 29386
subst 29385 193 231 28213 29387
* 1 6
= 28959 29389
refl 28956
law 29391
subst 29390 193 231 28213 29392
subst 29329 29383 29330 29388 29393
subst 29329 29330 29145 29382 29394
refl 29326
law 29396
subst 29328 28956 29145 29395 29397
* 1 28959
= 28960 29399
refl 28957
law 29401
subst 29400 193 231 28213 29402
subst 29142 29326 29146 29398 29403
subst 29142 29146 28954 29325 29404
refl 28958
law 29406
subst 29141 28957 28954 29405 29407
subst 28963 29123 28964 29140 29408
subst 28963 28964 28955 29122 29409
subst 28962 28958 28955 29410 29407
+ 51 231
+ 51 29143
* 29412 29413
+ 51 4615
+ 51 29147
* 29415 29416
= 29417 1
+ 1 29152
+ 51 29419
+ 29413 29420
+ 5 29154
+ 51 29422
+ 29416 29423
= 29424 1
+ 29143 29420
+ 51 29426
+ 29147 29423
+ 51 29428
= 29429 231
= 29428 1
+ 28939 29420
+ 1 29432
+ 1442 29423
+ 5 29434
= 29435 8
= 29434 1
+ 28939 29419
+ 51 29438
+ 1442 29422
+ 51 29440
= 29441 231
= 29440 1
spec 29176 29152 29177
subst 29443 29170 28952 29181 29444
refl 29439
law 29446
subst 29442 29438 28952 29445 29447
spec 29012 29419 29019
subst 29437 29439 28980 29448 29449
refl 29433
law 29451
subst 29436 29432 28980 29450 29452
spec 29183 29420 29184
subst 29431 29433 28981 29453 29454
subst 29431 28981 28954 28982 29455
refl 29427
law 29457
subst 29430 29426 28954 29456 29458
+ 29416 1
+ 51 29182
= 29460 29461
spec 19240 29143 19241
spec 29462 29420 29463
subst 29425 29427 28955 29459 29464
* 51 29413
* 231 29413
+ 29466 29467
* 51 29416
* 4615 29416
+ 29469 29470
= 29471 1
+ 29413 29467
+ 29416 29470
= 29474 29460
= 29470 1
+ 1 28948
+ 29413 29477
+ 5 28965
+ 29416 29479
= 29480 1
+ 29143 29477
+ 51 29482
+ 29147 29479
+ 51 29484
= 29485 231
= 29484 1
+ 28939 29477
+ 1 29488
+ 1442 29479
+ 5 29490
= 29491 8
spec 29176 28948 29177
refl 29489
law 29494
subst 29492 29488 29152 29493 29495
spec 29183 29477 29184
subst 29487 29489 29419 29496 29497
refl 29483
law 29499
subst 29486 29482 29419 29498 29500
spec 29462 29477 29463
subst 29481 29483 29420 29501 29502
* 1 29413
+ 29466 29504
* 5 29416
+ 29469 29506
= 29507 1
+ 29413 29504
+ 29416 29506
= 29510 29460
= 29506 1
+ 52 29225
+ 17392 29227
= 29514 1
+ 1 29225
+ 5 29227
= 29517 8
refl 29516
law 29519
subst 29518 29225 28948 29234 29520
+ 1 29227
= 29514 29522
refl 29513
law 29524
subst 29523 52 1 17395 29525
subst 29515 29516 29477 29521 29526
spec 25817 29143 25818
subst 29512 29513 29477 29527 29528
refl 29509
law 29530
subst 29511 29504 29477 29529 29531
+ 1 29506
= 29507 29533
= 29469 1
+ 14894 29266
+ 14894 29268
= 29537 1
+ 51 29266
+ 51 29268
= 29540 231
refl 29539
law 29542
subst 29541 29266 29143 29295 29543
= 29537 29299
refl 29536
law 29546
subst 29545 14894 51 14977 29547
subst 29538 29539 29413 29544 29548
spec 27756 29143 27757
subst 29535 29536 29413 29549 29550
refl 29505
law 29552
subst 29534 29466 29413 29551 29553
subst 29508 29509 29478 29532 29554
spec 4618 29413 29322
subst 29476 29505 29478 29555 29556
subst 29476 29478 29420 29503 29557
refl 29473
law 29559
subst 29475 29467 29420 29558 29560
+ 1 29470
= 29471 29562
refl 29468
law 29564
subst 29563 29466 29413 29551 29565
subst 29472 29473 29421 29561 29566
* 29415 1
+ 55 4616
= 29568 29569
spec 4619 231 4620
spec 29570 29413 29571
subst 29418 29468 29421 29567 29572
subst 29418 29421 28955 29465 29573
* 193 1
s 29575
* 29412 29576
* 29415 28945
= 29578 29568
= 28945 1
+ 29143 51
+ 29147 51
= 29582 1
+ 51 28939
+ 1 29584
spec 27110 28939 27112
+ 28939 51
+ 1 29587
+ 1442 51
+ 5 29589
= 29590 8
= 29010 29347
spec 15 28939 4526
spec 29592 51 29593
refl 29588
law 29595
subst 29591 29587 29584 29594 29596
spec 29183 51 29184
subst 29583 29588 29585 29597 29598
subst 29583 29585 29413 29586 29599
s 29143
= 1 29582
+ 29143 0
s 29603
+ 29147 0
s 29605
= 29606 193
add0 29143
law 29608
refl 29604
law 29610
subst 29607 29603 29143 29609 29611
addS 29143 0
law 29613
subst 29583 29604 29601 29612 29614
refl 29581
law 29616
subst 29602 29581 29601 29615 29617
= 28945 193
= 28944 1
* 231 1
* 4615 5
= 29622 1
+ 55 28939
+ 232 1442
= 29625 29347
refl 29624
law 29627
subst 29626 55 1 21335 29628
spec 4618 1 29322
subst 29623 29624 29143 29629 29630
= 28944 64
refl 29575
law 29633
subst 29632 193 231 28213 29634
subst 29620 29621 29143 29631 29635
refl 29576
law 29637
subst 29619 29575 29143 29636 29638
subst 29580 29601 29581 29618 29639
subst 29580 29581 29413 29600 29640
refl 29577
law 29642
subst 29579 29576 29413 29641 29643
* 1 28945
= 28946 29645
s 193
= 14550 1
+ 231 51
+ 4615 51
= 29650 1
+ 51 15004
+ 51 28168
= 29653 231
refl 29652
law 29655
subst 29654 15004 231 28197 29656
spec 19239 51 28192
subst 29651 29652 29412 29657 29658
s 231
= 1 29650
+ 231 0
s 29662
+ 4615 0
s 29664
= 29665 193
add0 231
law 29667
refl 29663
law 29669
subst 29666 29662 231 29668 29670
addS 231 0
law 29672
subst 29651 29663 29660 29671 29673
refl 29649
law 29675
subst 29661 29649 29660 29674 29676
= 14550 193
refl 29647
law 29679
subst 29678 193 231 28213 29680
subst 29648 29660 29649 29677 29681
subst 29648 29649 29412 29659 29682
* 29647 29576
refl 29684
law 29685
subst 29646 29647 29412 29683 29686
subst 28947 29577 29414 29644 29687
subst 28947 29414 28955 29574 29688
subst 28947 28955 28958 29411 29689
subst 28942 193 5 28943 29690
mp 28935 28936 29691
intro 29692
mp 28932 4526 29693
intro 29694
gen 29695
mp 196 28926 29696
intro 29697
dne 29698
intro 29699
gen 29700
mp 1450 28924 29701
intro 29702
spec 17437 1 17438
mp 1386 29704 4526
mp 15218 29705 15260
intro 29706
mp 192 15272 29707
intro 29708
gen 29709
mp 1441 29703 29710
intro 29711
imp 16045 1425
imp 1386 29713
all 29714
imp 29715 1429
imp 29716 89
imp 29717 89
imp 1386 29718
imp 29719 89
imp 29720 89
all 29721
imp 29722 89
imp 1437 29723
all 29724
imp 15191 1425
imp 1386 29726
all 29727
imp 29728 200
imp 29729 89
imp 29730 89
imp 1386 29731
imp 29732 89
imp 29733 89
all 29734
imp 29735 89
ind 1437
= 59 168
imp 29738 89
all 29739
imp 29740 89
imp 15191 29741
imp 1386 29742
all 29743
imp 102 89
imp 29744 29745
imp 29746 89
imp 29747 89
imp 1045 29748
imp 29749 89
spec 29734 193 4526
mp 1045 4526 28137
= 231 0
imp 29753 89
all 29754
imp 29755 89
spec 181 0 4526
imp 108 1386
imp 1382 29758
all 29759
spec 125 51 4526
spec 29760 1 29761
spec 29759 0 29762
mp 1386 29763 4526
mp 15191 29764 4526
mp 29756 29757 29765
intro 29766
dne 29767
intro 29768
intro 29769
gen 29770
mp 29744 4526 29771
mp 102 29772 25093
intro 29773
mp 29747 29752 29774
intro 29775
mp 29750 29751 29776
intro 29777
mp 29736 29737 29778
= 8 249
imp 29780 89
all 29781
imp 29782 89
imp 29783 1425
imp 1386 29784
all 29785
imp 1638 89
imp 29786 29787
imp 29788 89
imp 29789 89
imp 1386 29790
imp 29791 89
imp 29792 89
all 29793
imp 29794 89
* 5 168
= 231 29796
imp 29797 89
all 29798
imp 29799 89
* 17 247
= 59 29801
imp 29802 89
all 29803
imp 29804 89
imp 16045 29805
imp 1386 29806
all 29807
= 113 29796
imp 29809 89
all 29810
imp 29811 89
imp 29812 89
imp 29808 29813
imp 29814 89
imp 29815 89
imp 29800 29816
imp 29817 89
spec 29793 29389 4526
= 231 168
imp 29820 89
all 29821
imp 29822 89
spec 1393 1 4526
spec 1392 6 29824
mp 1386 29825 4526
spec 1045 5 4526
mp 29823 29826 29827
mp 29800 4526 29828
= 1 168
imp 29830 89
= 70 112
imp 29832 89
all 29833
imp 29834 89
= 70 148
imp 29836 89
all 29837
imp 29838 89
imp 29835 29839
spec 1406 1 4526
spec 1405 5 29841
spec 29840 168 29842
imp 1466 1510
imp 1386 29844
spec 29845 1 4526
mp 1386 29846 4526
spec 1408 17 12484
spec 209 168 12482
mp 16045 29849 4526
mp 29831 29850 4526
mp 675 29848 29851
mp 1421 29847 29852
mp 1425 29843 29853
mp 29805 4526 29854
intro 29855
= 64 29796
spec 29803 5 4526
= 13915 29801
subst 4541 1 168 4526 4561
* 1 247
= 663 29861
spec 66 168 4526
spec 29862 5 29863
subst 29859 168 1 29860 29864
mp 29857 29858 29865
intro 29866
mp 29805 4526 29867
intro 29868
mp 29831 29856 29869
intro 29870
dne 29871
intro 29872
intro 29873
gen 29874
mp 29808 4526 29875
= 8 29796
imp 29877 89
all 29878
imp 29879 89
spec 24351 1 24352
spec 25249 29389 29881
mp 121 29882 4526
spec 1416 1 4526
spec 1415 6 29884
mp 29823 29885 29827
mp 29880 29883 29886
mp 29812 29876 29887
intro 29888
mp 29815 29829 29889
intro 29890
mp 29818 29819 29891
intro 29892
intro 29893
mp 121 4526 4526
intro 29895
intro 29896
mp 1430 4526 29897
intro 29898
dne 29899
mp 121 29894 29900
intro 29901
mp 1428 4526 4526
intro 29903
intro 29904
mp 1430 4526 29905
intro 29906
dne 29907
mp 1428 29902 29908
intro 29909
mp 1431 4526 4526
intro 29911
intro 29912
mp 1433 4526 29913
intro 29914
dne 29915
mp 1431 29910 29916
intro 29917
mp 1433 4526 24522
intro 29919
dne 29920
mp 1386 29918 29921
intro 29922
mp 1434 29923 4526
mp 29795 4526 29924
intro 29925
gen 29926
mp 1436 4526 29927
intro 29928
dne 29929
intro 29930
gen 29931
mp 29725 29779 29932
gen 29933
mp 1439 29712 29934
intro 29935
+ 25757 1
= 29937 69
imp 29938 89
all 29939
imp 29940 89
= 25 25757
imp 29942 89
all 29943
imp 29944 89
= 113 26500
imp 29946 89
all 29947
imp 29948 89
+ 26500 1
= 29950 5
imp 29951 89
all 29952
imp 29953 89
imp 29954 121
imp 29949 29955
spec 25250 17392 25251
spec 29956 59 29957
= 5 17392
imp 14528 121
spec 110 5 4526
spec 29960 17392 29961
= 1 25757
refl 17392
law 29964
subst 29963 17392 5 25775 29965
mp 29959 29962 29966
mp 29945 29958 29967
= 29950 148
imp 29969 89
all 29970
imp 29971 89
imp 1386 29972
imp 16700 29973
= 147 6733
imp 29975 89
all 29976
imp 29977 89
imp 108 29978
imp 16756 29979
all 29980
= 4628 112
imp 29982 89
all 29983
imp 29984 89
+ 17526 1
= 29986 148
imp 29987 89
all 29988
imp 29989 89
imp 108 29990
imp 29985 29991
all 29992
all 29993
spec 157 5 4526
spec 29994 5 29995
spec 29981 51 29996
spec 29974 1 29997
mp 17134 29998 24555
mp 1386 29999 4526
mp 29941 29968 30000
intro 30001
gen 30002
gen 30003
mp 1417 29936 30004
intro 30005
+ 28170 1
= 30007 28168
imp 30008 89
all 30009
imp 30010 89
= 19643 18
imp 30012 89
all 30013
imp 30014 89
imp 30015 13149
all 30016
spec 166 5 4526
spec 30017 1 30018
spec 164 51 30019
= 169 28168
imp 30021 89
all 30022
imp 30023 89
= 30007 168
imp 30025 89
all 30026
imp 30027 89
+ 26638 1
= 30029 247
imp 30030 89
all 30031
imp 30032 89
= 30029 5
imp 30034 89
all 30035
imp 30036 89
imp 14313 30037
imp 30033 30038
+ 4627 1
= 30040 17
imp 30041 89
all 30042
imp 30043 89
= 30040 5
imp 30045 89
all 30046
imp 30047 89
imp 108 30048
imp 30044 30049
all 30050
spec 125 28168 4526
spec 30051 6 30052
spec 30039 15004 30053
= 28168 6
imp 28172 30037
spec 110 28168 4526
spec 30056 6 30057
refl 6
law 30059
subst 29830 6 4615 28185 30060
subst 28172 4615 6 30061 28169
mp 30055 30058 30062
mp 30028 30054 30063
= 7 28168
imp 30065 89
all 30066
imp 30067 89
= 248 168
imp 30069 89
all 30070
imp 30071 89
imp 186 14313
imp 30072 30073
spec 15045 193 15046
spec 30074 15004 30075
mp 173 30076 4526
= 193 15004
imp 28195 186
spec 110 193 4526
spec 30079 15004 30080
subst 28198 15004 231 28197 28211
subst 28195 231 15004 30082 28213
mp 30078 30081 30083
mp 30068 30077 30084
mp 30024 30064 30085
mp 30011 30020 30086
intro 30087
gen 30088
gen 30089
mp 1410 30006 30090
intro 30091
= 6685 1451
imp 30093 89
all 30094
imp 30095 89
* 112 64
= 30097 69
spec 30094 64 4526
* 127 17521
= 30100 1
* 1395 5
* 6733 17
= 30103 13915
refl 30102
law 30105
subst 30104 1395 17 4526 30106
= 1 30103
spec 6666 1 6667
spec 6736 5 30109
subst 30108 30102 30097 30110 30106
subst 30101 30102 69 30107 30111
mp 30098 30099 30112
intro 30113
mp 30096 4526 30114
intro 30115
gen 30116
mp 1398 4526 30117
intro 30118
dne 30119
intro 30120
gen 30121
gen 30122
gen 30123
mp 1407 30092 30124
intro 30125
+ 14894 1
= 30127 69
imp 30128 89
all 30129
imp 30130 89
= 231 14894
imp 30132 89
all 30133
imp 30134 89
= 30127 5
imp 30136 89
all 30137
imp 30138 89
imp 30139 1386
imp 30135 30140
spec 29760 14894 29761
spec 30141 59 30142
= 51 14894
= 51 1
imp 30145 1386
spec 110 51 4526
spec 30146 14894 30147
= 1 14894
refl 14894
law 30150
subst 30149 14894 51 14977 30151
mp 30144 30148 30152
mp 30135 30143 30153
= 30127 148
imp 30155 89
all 30156
imp 30157 89
imp 1386 30158
imp 1572 30159
= 25306 6733
imp 30161 89
all 30162
imp 30163 89
imp 108 30164
imp 1462 30165
all 30166
spec 25321 5 25322
spec 30167 51 30168
spec 30160 1 30169
mp 1382 30170 4526
mp 1386 30171 4526
mp 30131 30154 30172
intro 30173
intro 30174
gen 30175
gen 30176
mp 1394 30126 30177
intro 30178
= 51 382
imp 30180 89
all 30181
imp 30182 89
imp 30183 89
imp 380 30184
imp 30185 89
imp 14864 30186
imp 1363 30187
all 30188
all 30189
imp 30190 14884
imp 30191 89
imp 30192 89
imp 14857 30193
imp 30194 89
imp 30195 89
all 30196
imp 30197 89
spec 1376 51 4526
= 373 14928
imp 30200 89
all 30201
imp 30202 89
+ 14933 371
= 51 30204
imp 30205 89
all 30206
imp 30207 89
imp 30208 89
imp 30203 30209
imp 30210 89
imp 14923 30211
imp 1363 30212
all 30213
all 30214
imp 30215 14946
imp 30216 89
imp 30217 89
imp 14908 30218
imp 30219 89
spec 30196 51 4526
mp 30215 4526 15058
mp 14908 30222 15022
intro 30223
mp 30217 15023 30224
intro 30225
mp 30220 30221 30226
intro 30227
mp 30198 30199 30228
intro 30229
mp 1378 30179 30230
intro 30231
intro 15227
mp 1263 4526 30233
spec 15045 1 15046
spec 27247 5 30235
mp 186 30236 4526
mp 204 30237 4526
mp 15027 15028 30238
intro 30239
dne 30240
intro 30241
mp 1353 30234 30242
intro 30243
intro 30244
gen 30245
gen 30246
mp 1359 30232 30247
intro 30248
imp 698 89
all 30250
+ 1549 5
= 30252 17
imp 30253 89
all 30254
imp 30255 89
imp 30256 89
imp 707 30257
imp 30258 89
imp 30259 89
all 30260
imp 30261 89
* 193 5
spec 1249 30263 4526
spec 30262 17 30264
imp 715 89
all 30266
imp 30267 89
spec 30266 1 4526
= 30252 265
imp 30270 89
all 30271
imp 30272 89
imp 30273 89
imp 707 30274
imp 30275 89
imp 30276 715
* 1475 1
+ 30278 5
= 30279 292
imp 30280 89
all 30281
imp 30282 89
imp 30283 89
imp 11689 30284
imp 30285 89
imp 30286 11698
all 30287
= 691 285
imp 30289 89
all 30290
imp 30291 89
imp 30292 89
imp 361 30293
imp 30294 89
= 285 363
imp 30296 89
all 30297
imp 30298 89
imp 30299 89
imp 361 30300
imp 30301 89
imp 30295 30302
all 30303
all 30304
spec 1254 112 4526
spec 30305 17 30306
spec 30288 5 30307
spec 30277 1 30308
mp 698 30309 4526
mp 370 30269 30310
intro 30311
mp 30268 4526 30312
intro 30313
gen 30314
mp 30251 30265 30315
intro 30316
dne 30317
gen 30318
gen 30319
gen 30320
mp 1261 30249 30321
intro 30322
mp 361 4526 4526
intro 30324
intro 30325
mp 697 4526 30326
intro 30327
dne 30328
mp 361 4526 30329
mp 695 4526 4526
intro 30331
intro 30332
mp 697 4526 30333
intro 30334
dne 30335
spec 279 1 4526
+ 25196 17
= 30338 42
= 1549 276
spec 66 357 4526
spec 30340 1 30341
refl 691
law 30343
subst 30339 690 362 30342 30344
= 1 30338
subst 30346 691 127 4526 30344
subst 22158 691 363 30345 30347
mp 364 30337 30348
intro 30349
mp 281 4526 30350
intro 30351
gen 30352
mp 694 30336 30353
intro 30354
dne 30355
mp 367 30330 30356
intro 30357
intro 30358
gen 30359
gen 30360
gen 30361
gen 30362
mp 1255 30323 30363
intro 30364
= 676 168
imp 30366 89
all 30367
imp 30368 89
imp 30369 89
imp 675 30370
imp 30371 89
imp 30372 89
all 30373
imp 30374 89
imp 1248 30375
all 30376
= 7 168
imp 30378 89
all 30379
imp 30380 89
+ 2110 5
= 30382 0
imp 30383 89
all 30384
imp 30385 89
imp 30386 89
imp 30381 30387
imp 30388 89
imp 30389 89
all 30390
imp 30391 89
ind 1248
+ 58 0
= 30394 0
imp 30395 89
all 30396
imp 30397 89
imp 30398 89
imp 1045 30399
imp 30400 89
spec 30390 0 4526
* 193 0
+ 30403 0
= 30404 0
spec 30396 0 4526
* 6 0
+ 30407 0
= 30408 1
mul0 193
law 30410
add0 30403
law 30412
subst 30409 30403 0 30411 30413
mp 30405 30406 30414
intro 30415
mp 30398 29752 30416
intro 30417
mp 30401 30402 30418
intro 30419
mp 30392 30393 30420
+ 647 5
= 30422 247
imp 30423 89
all 30424
imp 30425 89
imp 30426 89
imp 16964 30427
imp 30428 89
imp 30429 89
all 30430
imp 30431 89
mp 1242 4526 4526
intro 30433
intro 30434
mp 1244 4526 30435
intro 30436
dne 30437
+ 18524 5
= 30439 249
imp 30440 89
all 30441
imp 30442 89
imp 30443 89
imp 838 30444
imp 30445 89
imp 30446 89
all 30447
imp 30448 89
= 6 247
imp 30450 89
= 14269 249
imp 30452 89
all 30453
imp 30454 89
+ 647 168
= 30456 247
imp 30457 89
all 30458
imp 30459 89
imp 30460 89
imp 30455 30461
imp 30462 89
spec 30447 6 4526
imp 28167 89
imp 30465 16040
imp 14313 30466
spec 210 6 4526
spec 30467 247 30468
mp 24561 30469 4526
mp 30451 30470 4526
mp 30455 4526 30471
+ 663 6
= 30473 168
spec 30458 1 4526
+ 250 168
= 30476 1
s 676
+ 250 17
s 30479
= 30480 193
refl 30478
law 30482
subst 30481 676 17 4526 30483
addS 663 5
law 30485
subst 30477 30478 168 30484 30486
mp 30474 30475 30487
intro 30488
mp 30460 30472 30489
intro 30490
mp 30463 30464 30491
intro 30492
mp 30449 4526 30493
intro 30494
+ 647 0
= 30496 247
imp 30497 89
all 30498
imp 30499 89
imp 30500 89
imp 18389 30501
imp 30502 89
spec 30447 0 4526
spec 1045 112 4526
mp 18389 4526 30505
* 247 193
+ 30507 0
= 30508 168
spec 30498 193 4526
* 249 6
+ 30511 0
= 30512 1
+ 663 247
+ 250 249
= 30515 1
+ 64 1
+ 64 168
= 30517 30518
= 1 249
subst 29830 6 247 4526 30060
refl 247
law 30522
subst 30520 247 6 30521 30523
+ 58 6
refl 30525
law 30526
subst 30519 6 247 30524 30527
subst 30516 30473 168 30487 30528
mulS 247 1
law 30530
add0 30507
law 30532
subst 30513 30507 30514 30531 30533
subst 30513 30514 168 30529 30534
mp 30509 30510 30535
intro 30536
mp 30500 30506 30537
intro 30538
mp 30503 30504 30539
intro 30540
mp 30449 4526 30541
intro 30542
mp 30451 30495 30543
intro 30544
dne 30545
mp 30449 4526 30546
intro 30547
gen 30548
mp 1241 30438 30549
intro 30550
dne 30551
intro 30552
mp 675 4526 4526
intro 30554
intro 30555
mp 1244 4526 30556
intro 30557
dne 30558
mp 675 30553 30559
mp 30432 4526 30560
intro 30561
gen 30562
mp 1247 4526 30563
intro 30564
dne 30565
intro 30566
gen 30567
mp 30377 30421 30568
gen 30569
mp 1250 30365 30570
intro 30571
imp 1429 1421
spec 206 5 4526
spec 30573 1 30574
mp 200 30575 4526
imp 2461 1225
imp 132 191
imp 30578 89
imp 30577 30579
imp 30580 89
imp 30581 89
all 30582
imp 30583 89
spec 30582 1 4526
intro 4526
mp 1229 4526 30586
mp 117 4526 4526
intro 30588
dne 30589
intro 30590
mp 1230 30587 30591
intro 30592
mp 1233 30585 30593
intro 30594
mp 30584 4526 30595
intro 30596
gen 30597
mp 203 30576 30598
intro 30599
dne 30600
mp 1236 4526 30601
intro 30602
= 14986 5
imp 204 30604
imp 108 1262
imp 30606 89
imp 30605 30607
imp 30608 89
spec 1234 0 4526
= 17162 1
spec 214 1 4526
spec 213 5 30612
mp 204 30613 4526
mp 108 30614 4526
subst 30611 1 5 30615 28203
intro 30616
mp 30605 4526 30617
mp 30606 30618 30233
intro 30619
mp 30609 30610 30620
intro 30621
mp 1236 4526 30622
intro 30623
mp 200 30603 30624
intro 30625
dne 30626
gen 30627
gen 30628
mp 1238 30572 30629
intro 30630
= 0 239
imp 30632 89
all 30633
imp 30634 89
imp 30635 89
imp 237 30636
imp 30637 89
= 0 277
imp 30639 89
all 30640
imp 30641 89
imp 30642 89
imp 275 30643
imp 30644 89
= 286 333
imp 30646 89
all 30647
imp 30648 89
imp 30649 16868
= 6884 285
imp 30651 89
all 30652
imp 30653 89
imp 30654 302
imp 30655 89
imp 30650 30656
imp 30657 89
* 307 294
s 30659
= 248 30660
imp 30661 89
all 30662
imp 30663 89
* 1 30660
+ 30665 112
= 287 30666
imp 30667 89
all 30668
imp 30669 89
imp 30670 89
imp 30664 30671
imp 30672 89
= 8055 285
imp 30674 89
all 30675
imp 30676 89
imp 30677 331
= 334 308
imp 10334 505
imp 30680 89
imp 30681 89
imp 30679 30682
imp 30683 89
imp 30684 89
all 30685
imp 30686 89
imp 30687 89
all 30688
imp 30689 89
imp 30690 89
all 30691
imp 30692 89
imp 30693 89
all 30694
imp 30695 89
imp 30649 30696
imp 30697 89
imp 30678 30698
imp 30699 89
imp 30700 10388
imp 30701 89
imp 30702 89
imp 30673 30703
imp 30704 89
imp 30705 89
imp 30658 30706
imp 30707 89
imp 30708 89
all 30709
imp 30710 89
imp 30711 89
all 30712
imp 30713 89
imp 30714 89
all 30715
imp 30716 89
imp 30717 89
all 30718
imp 30719 89
= 0 592
imp 30721 89
all 30722
imp 30723 89
imp 30724 89
imp 590 30725
imp 30726 89
imp 30727 89
imp 30720 30728
imp 30729 89
imp 30730 89
imp 30645 30731
imp 30732 89
imp 30733 89
all 30734
imp 30735 89
imp 30736 89
all 30737
imp 30738 89
imp 738 30739
all 30740
imp 30741 89
imp 30638 30742
imp 30743 89
imp 30744 89
imp 30638 30745
imp 30746 89
imp 30747 89
all 30748
imp 30749 89
spec 1218 0 4526
* 51 0
s 30752
= 231 30753
imp 30754 89
all 30755
imp 30756 89
* 1 30753
+ 30758 0
= 0 30759
imp 30760 89
all 30761
imp 30762 89
imp 30763 89
imp 30757 30764
imp 30765 89
* 247 0
s 30767
= 169 30768
imp 30769 89
all 30770
imp 30771 89
* 1 30768
+ 30773 17
= 0 30774
imp 30775 89
all 30776
imp 30777 89
imp 30778 89
imp 30772 30779
imp 30780 89
* 584 0
s 30782
= 583 30783
imp 30784 89
all 30785
imp 30786 89
* 1 30783
+ 30788 18
= 0 30789
imp 30790 89
all 30791
imp 30792 89
imp 30793 89
imp 30787 30794
imp 30795 89
imp 30796 89
imp 3312 30797
imp 30798 89
imp 30799 89
imp 30781 30800
imp 30801 89
imp 30802 89
all 30803
imp 30804 89
imp 30805 89
all 30806
imp 30807 89
imp 738 30808
all 30809
imp 30810 89
imp 30766 30811
imp 30812 89
imp 30813 89
imp 30766 30814
imp 30815 89
spec 30748 0 4526
spec 1045 30752 4526
mp 30757 4526 30818
* 0 30753
+ 30820 0
= 0 30821
spec 30761 0 4526
= 1 30821
= 30821 1
= 30821 14986
= 30820 1
* 0 51
spec 49 51 4526
= 30820 48
= 30753 193
mul0 51
law 30832
refl 30753
law 30834
subst 30831 30752 0 30833 30835
refl 30820
law 30837
subst 30830 30753 51 30836 30838
subst 30827 30828 0 30829 30839
refl 30821
law 30841
subst 30826 30820 0 30840 30842
subst 30825 4569 0 4571 30843
subst 30824 30821 0 30844 30842
mp 30822 30823 30845
intro 30846
mp 30763 30819 30847
intro 30848
mp 30766 4526 30849
mp 30810 30850 27258
intro 30851
mp 30813 30850 30852
intro 30853
mp 30816 30817 30854
intro 30855
mp 30750 30751 30856
intro 30857
gen 30858
gen 30859
gen 30860
gen 30861
mp 1224 30631 30862
intro 30863
imp 97 1045
spec 175 0 4526
spec 30865 1 30866
mp 97 30867 15224
gen 30868
mp 1046 30864 30869
intro 30870
imp 10878 3805
all 30872
imp 30873 89
imp 1314 30874
imp 30875 89
imp 30876 89
imp 246 30877
imp 30878 89
imp 30879 89
all 30880
imp 30881 89
imp 30882 89
all 30883
imp 30884 89
* 5 763
s 30886
+ 30887 1
= 30888 376
imp 30889 89
all 30890
imp 30891 89
+ 381 30886
= 127 30893
imp 30894 89
all 30895
imp 30896 89
imp 30897 89
imp 30892 30898
imp 30899 89
imp 370 30900
imp 1269 30901
all 30902
all 30903
imp 30904 13555
imp 30905 89
imp 30906 89
imp 350 30907
imp 30908 89
imp 30909 89
all 30910
imp 30911 89
imp 30912 89
all 30913
imp 30914 89
= 112 8
imp 30916 89
imp 30915 30917
imp 30918 89
imp 30919 89
imp 30885 30920
imp 30921 89
imp 30922 89
all 30923
imp 30924 89
imp 30925 89
all 30926
imp 30927 89
imp 4904 5046
all 30929
imp 30930 89
imp 1840 30931
imp 30932 89
imp 30933 89
imp 246 30934
imp 30935 89
imp 30936 89
all 30937
imp 30938 89
imp 30939 89
all 30940
imp 30941 89
imp 742 4972
all 30943
all 30944
imp 30945 779
imp 30946 89
imp 30947 89
imp 350 30948
imp 30949 89
imp 30950 89
all 30951
imp 30952 89
imp 30953 89
all 30954
imp 30955 89
= 127 8
imp 30957 89
imp 30956 30958
imp 30959 89
imp 30960 89
imp 30942 30961
imp 30962 89
imp 30963 89
all 30964
imp 30965 89
imp 30966 89
all 30967
imp 30968 89
= 169 22859
imp 30970 89
all 30971
imp 30972 89
+ 22864 17
= 127 30974
imp 30975 89
all 30976
imp 30977 89
imp 30978 89
imp 30973 30979
imp 30980 89
= 583 22768
imp 30982 89
all 30983
imp 30984 89
+ 22773 18
= 127 30986
imp 30987 89
all 30988
imp 30989 89
imp 30990 89
imp 30985 30991
imp 30992 89
imp 30993 89
imp 30956 30994
imp 30995 89
imp 30996 89
imp 30981 30997
imp 30998 89
imp 30999 89
all 31000
imp 31001 89
imp 31002 89
all 31003
= 432 249
imp 31005 89
all 31006
imp 31007 89
spec 885 112 4526
spec 92 247 4526
mp 31008 31009 31010
imp 5064 4942
all 31012
imp 31013 89
imp 2498 31014
imp 31015 89
imp 31016 89
imp 246 31017
imp 31018 89
imp 31019 89
all 31020
imp 31021 89
imp 31022 89
all 31023
imp 31024 89
imp 842 5139
all 31026
all 31027
imp 31028 862
imp 31029 89
imp 31030 89
imp 350 31031
imp 31032 89
imp 31033 89
all 31034
imp 31035 89
imp 31036 89
all 31037
imp 31038 89
= 265 8
imp 31040 89
imp 31039 31041
imp 31042 89
imp 31043 89
imp 31025 31044
imp 31045 89
imp 31046 89
all 31047
imp 31048 89
imp 31049 89
all 31050
imp 31051 89
imp 7143 5109
all 31053
imp 31054 89
imp 2223 31055
imp 31056 89
imp 31057 89
imp 246 31058
imp 31059 89
imp 31060 89
all 31061
imp 31062 89
imp 31063 89
all 31064
imp 31065 89
imp 2178 7883
all 31067
all 31068
imp 31069 5155
imp 31070 89
imp 31071 89
imp 350 31072
imp 31073 89
imp 31074 89
all 31075
imp 31076 89
imp 31077 89
all 31078
imp 31079 89
= 292 8
imp 31081 89
imp 31080 31082
imp 31083 89
imp 31084 89
imp 31066 31085
imp 31086 89
imp 31087 89
all 31088
imp 31089 89
imp 31090 89
all 31091
imp 31092 89
imp 1816 31014
imp 31094 89
imp 31095 89
imp 246 31096
imp 31097 89
imp 31098 89
all 31099
imp 31100 89
imp 31101 89
all 31102
imp 31103 89
= 265 25
imp 31105 89
imp 31039 31106
imp 31107 89
imp 31108 89
imp 31104 31109
imp 31110 89
imp 31111 89
all 31112
imp 31113 89
spec 31091 5 4526
spec 31112 1 4526
= 265 239
imp 31117 89
all 31118
imp 31119 89
imp 31120 89
imp 237 31121
imp 31122 89
= 265 1005
imp 31124 89
all 31125
imp 31126 89
imp 31127 89
imp 1003 31128
imp 31129 89
= 461 592
imp 31131 89
all 31132
imp 31133 89
imp 31134 89
imp 590 31135
imp 31136 89
imp 31137 89
imp 3794 31138
imp 31139 89
imp 31140 89
imp 14679 31141
imp 31142 89
imp 31143 89
all 31144
imp 31145 89
imp 31146 89
all 31147
imp 31148 89
imp 10878 31149
all 31150
imp 31151 89
imp 31130 31152
imp 31153 89
imp 31154 89
imp 31123 31155
imp 31156 89
imp 31157 89
all 31158
imp 31159 89
spec 30940 112 4526
imp 948 11992
imp 31162 89
imp 31163 89
imp 11976 31164
imp 31165 89
imp 31166 89
all 31167
imp 31168 89
imp 31169 89
all 31170
imp 31171 89
imp 914 31172
all 31173
imp 31174 89
imp 30981 31175
imp 31176 89
imp 31177 89
imp 11913 31178
imp 31179 89
spec 31158 17 4526
mp 11913 4526 4526
mp 30981 4526 4526
imp 3794 12033
imp 31184 89
imp 31185 89
imp 12017 31186
imp 31187 89
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
all 31192
imp 31193 89
imp 4011 31194
spec 31195 1 4526
imp 22715 186
imp 465 31197
spec 27248 292 27249
spec 31198 469 31199
mp 914 31200 4526
mp 22711 31201 22721
mp 3969 31196 31202
intro 31203
gen 31204
mp 31174 31183 31205
intro 31206
mp 31177 31182 31207
intro 31208
mp 31180 31181 31209
intro 31210
mp 31160 31161 31211
intro 31212
mp 30942 4526 31213
mp 30956 4526 4526
= 7127 22797
imp 31216 89
all 31217
imp 31218 89
+ 22802 292
= 265 31220
imp 31221 89
all 31222
imp 31223 89
imp 31224 89
imp 31219 31225
imp 31226 89
imp 22822 22158
imp 31227 31228
* 3537 265
s 31230
= 169 31231
imp 31232 89
all 31233
imp 31234 89
* 1 31231
+ 31236 17
= 292 31237
imp 31238 89
all 31239
imp 31240 89
imp 31241 89
imp 31235 31242
imp 31243 89
= 7 31231
imp 31245 89
all 31246
imp 31247 89
+ 31236 5
= 292 31249
imp 31250 89
all 31251
imp 31252 89
imp 31253 89
imp 31248 31254
imp 31255 89
imp 31256 104
imp 31244 31257
all 31258
spec 14672 394 14693
spec 31259 127 31260
spec 31229 8 31261
mp 22781 31262 4526
mp 30993 31263 4526
mp 30957 31215 31264
intro 31265
mp 30960 31214 31266
intro 31267
mp 30963 31116 31268
intro 31269
mp 31114 31115 31270
intro 31271
intro 31272
mp 30993 4526 4526
intro 31274
intro 31275
mp 30995 4526 31276
intro 31277
dne 31278
mp 30993 31273 31279
intro 31280
intro 31215
intro 31282
mp 30995 4526 31283
intro 31284
dne 31285
mp 30956 31281 31286
intro 31287
mp 30996 4526 4526
intro 31289
intro 31290
mp 30998 4526 31291
intro 31292
dne 31293
mp 30996 31288 31294
intro 31295
intro 31183
intro 31297
mp 30998 4526 31298
intro 31299
dne 31300
mp 30981 31296 31301
intro 31302
mp 30999 31303 4526
mp 31093 4526 31304
intro 31305
gen 31306
mp 31001 4526 31307
intro 31308
dne 31309
mp 31052 4526 31310
intro 31311
gen 31312
mp 31004 31011 31313
intro 31314
dne 31315
intro 31316
mp 886 4526 4526
intro 31318
intro 31319
mp 888 4526 31320
intro 31321
dne 31322
mp 886 31317 31323
intro 31324
mp 888 4526 22908
intro 31326
dne 31327
mp 834 31325 31328
intro 31329
mp 889 4526 4526
intro 31331
intro 31332
mp 891 4526 31333
intro 31334
dne 31335
mp 889 31330 31336
intro 31337
mp 891 4526 13111
intro 31339
dne 31340
mp 246 31338 31341
intro 31342
mp 892 31343 4526
mp 30969 4526 31344
intro 31345
gen 31346
mp 894 4526 31347
intro 31348
dne 31349
mp 30928 4526 31350
intro 31351
gen 31352
mp 897 4526 31353
intro 31354
dne 31355
intro 31356
gen 31357
gen 31358
gen 31359
mp 1041 30871 31360
intro 31361
spec 22968 0 23011
mp 734 31363 4526
mp 246 31364 4526
intro 31365
mp 803 4526 4526
intro 31367
intro 31368
mp 805 4526 31369
intro 31370
dne 31371
mp 803 31366 31372
intro 31373
mp 805 4526 23018
intro 31375
dne 31376
mp 734 31374 31377
intro 31378
mp 806 4526 4526
intro 31380
intro 31381
mp 808 4526 31382
intro 31383
dne 31384
mp 806 31379 31385
intro 31386
mp 808 4526 13111
intro 31388
dne 31389
mp 246 31387 31390
intro 31391
mp 809 31392 4526
mp 13606 4526 31393
intro 31394
gen 31395
mp 811 4526 31396
intro 31397
dne 31398
mp 331 4526 31399
intro 31400
gen 31401
mp 814 4526 31402
intro 31403
dne 31404
intro 31405
gen 31406
gen 31407
mp 818 31362 31408
intro 31409
+ 1549 17
= 31411 265
imp 31412 89
all 31413
imp 31414 89
imp 31415 89
imp 275 31416
imp 31417 89
+ 25347 112
= 31419 292
imp 31420 89
all 31421
imp 31422 89
imp 31423 89
imp 12287 31424
imp 31425 89
+ 25347 5
= 31427 292
imp 31428 89
all 31429
imp 31430 89
imp 31431 89
imp 12347 31432
imp 31433 89
imp 31434 14528
imp 31426 31435
+ 25359 17
= 31437 285
imp 31438 89
all 31439
imp 31440 89
imp 31441 89
imp 12171 31442
imp 31443 89
= 7 12167
imp 31445 89
all 31446
imp 31447 89
+ 25359 5
= 31449 285
imp 31450 89
all 31451
imp 31452 89
imp 31453 89
imp 31448 31454
imp 31455 89
imp 31456 104
imp 31444 31457
all 31458
= 664 461
imp 31460 89
all 31461
imp 31462 89
imp 31463 89
imp 662 31464
imp 31465 89
= 676 461
imp 31467 89
all 31468
imp 31469 89
imp 31470 89
imp 675 31471
imp 31472 89
imp 31473 104
imp 31466 31474
all 31475
all 31476
spec 688 127 4526
spec 31477 356 31478
spec 31459 5 31479
spec 31436 1 31480
imp 12355 31434
+ 25381 5
= 31483 285
imp 31484 89
all 31485
imp 31486 89
imp 31487 89
imp 1596 31488
imp 31489 89
imp 1605 31490
all 31491
= 461 363
imp 31493 89
all 31494
imp 31495 89
imp 31496 89
imp 361 31497
imp 31498 89
= 691 461
imp 31500 89
all 31501
imp 31502 89
imp 31503 89
imp 361 31504
imp 31505 89
imp 31499 31506
all 31507
all 31508
spec 702 127 4526
spec 31509 112 31510
spec 31492 17 31511
spec 31482 5 31512
mp 284 31513 4526
mp 31418 31481 31514
spec 31482 1 31512
mp 715 31516 4526
mp 30276 31515 31517
intro 31518
intro 31519
gen 31520
gen 31521
gen 31522
gen 31523
gen 31524
mp 722 31410 31525
intro 31526
mp 369 4526 30326
intro 31528
dne 31529
mp 361 4526 31530
spec 31413 1 4526
= 30338 1
subst 31533 363 127 25123 30345
mp 692 31532 31534
intro 31535
mp 31415 4526 31536
intro 31537
gen 31538
mp 366 25116 31539
intro 31540
dne 31541
mp 695 31531 31542
intro 31543
intro 31544
gen 31545
gen 31546
gen 31547
gen 31548
mp 703 31527 31549
intro 31550
imp 649 89
all 31552
= 645 30479
= 6839 24358
imp 31555 17425
spec 22218 17 22219
spec 31556 250 31557
+ 19491 127
= 31559 1
+ 18524 112
+ 19491 112
= 31561 31562
imp 1421 14528
imp 121 31564
spec 214 5 4526
spec 31565 1 31566
= 248 394
imp 31568 89
all 31569
imp 31570 89
+ 2083 112
= 31572 292
+ 18524 127
= 31574 292
imp 31575 204
imp 31573 31576
imp 15694 31577
+ 470 127
= 31579 285
+ 19885 265
= 31581 285
imp 31582 204
imp 31580 31583
imp 15797 31584
all 31585
= 7127 978
imp 31587 89
all 31588
imp 31589 89
+ 998 265
= 31591 461
+ 19725 17
= 31593 461
imp 31594 204
imp 31592 31595
imp 31590 31596
all 31597
all 31598
+ 1273 112
= 31600 762
* 978 1
+ 31602 17
= 31603 762
imp 31604 204
imp 31601 31605
imp 16604 31606
all 31607
all 31608
all 31609
= 645 333
= 648 333
imp 31612 204
imp 31611 31613
imp 644 31614
all 31615
all 31616
all 31617
all 31618
spec 657 265 4526
spec 31619 127 31620
spec 31610 17 31621
spec 31599 112 31622
spec 31586 1 31623
spec 31578 5 31624
mp 31571 31625 4526
mp 649 31626 4526
mp 646 31627 4526
mp 108 31567 31628
= 31559 292
= 31561 292
imp 31631 1421
imp 31630 31632
imp 16268 31633
+ 470 265
= 31635 285
+ 19885 127
= 31637 285
imp 31638 204
imp 31636 31639
imp 16383 31640
all 31641
+ 998 292
= 31643 461
imp 31644 31595
imp 16501 31645
all 31646
all 31647
spec 31610 112 31621
spec 31648 17 31649
spec 31642 5 31650
spec 31634 1 31651
mp 644 31652 4526
mp 646 31653 4526
mp 649 31654 4526
mp 204 31629 31655
subst 4229 5 1 31656 4537
subst 4541 1 5 31657 4561
refl 30479
law 31659
subst 31563 5 1 31658 31660
= 1 31572
refl 648
law 31663
subst 31662 648 265 4526 31664
subst 22094 648 30479 31661 31665
subst 31560 265 30479 31666 4526
mp 31554 31558 31667
mp 16084 4526 31668
intro 31669
gen 31670
mp 31553 4526 31671
intro 31672
dne 31673
mp 37 4526 31674
intro 31675
gen 31676
mp 667 4526 31677
intro 31678
dne 31679
intro 31680
mp 680 4526 4526
intro 31682
intro 31683
mp 682 4526 31684
intro 31685
dne 31686
mp 680 31681 31687
intro 31688
mp 682 4526 30556
intro 31690
dne 31691
mp 675 31689 31692
intro 31693
mp 683 31694 4526
intro 31695
mp 668 4526 4526
intro 31697
intro 31698
mp 670 4526 31699
intro 31700
dne 31701
mp 668 31696 31702
intro 31703
mp 662 4526 4526
intro 31705
intro 31706
mp 670 4526 31707
intro 31708
dne 31709
mp 662 31704 31710
intro 31711
mp 671 31712 4526
intro 31713
intro 31714
gen 31715
gen 31716
gen 31717
gen 31718
mp 689 31551 31719
intro 31720
s 31559
+ 31722 1
= 31723 31559
imp 31724 89
all 31725
imp 31726 89
spec 181 645 4526
+ 31572 1
= 31729 31559
imp 31730 89
all 31731
imp 31732 89
= 31723 31572
imp 31734 89
all 31735
imp 31736 89
+ 19494 265
s 31738
+ 31739 1
+ 19490 127
= 31740 31741
imp 31742 89
all 31743
imp 31744 89
+ 31741 1
= 31746 5
imp 31747 89
all 31748
imp 31749 89
= 31740 5
imp 31751 89
all 31752
imp 31753 89
imp 31750 31754
imp 31745 31755
* 307 127
+ 31757 292
s 31758
+ 31759 1
= 31760 17
imp 31761 89
all 31762
imp 31763 89
= 31760 5
imp 31765 89
all 31766
imp 31767 89
imp 108 31768
imp 31764 31769
all 31770
s 645
spec 125 31772 4526
spec 31771 648 31773
spec 31756 645 31774
+ 19491 394
+ 31776 1
= 31777 31572
imp 31778 89
all 31779
imp 31780 89
= 31723 31776
imp 31782 89
all 31783
imp 31784 89
+ 19494 469
= 31740 31786
imp 31787 89
all 31788
imp 31789 89
+ 31786 1
= 31791 5
imp 31792 89
all 31793
imp 31794 89
imp 31795 31754
imp 31790 31796
spec 31771 30515 31773
spec 31797 648 31798
+ 19491 249
+ 31800 1
= 31801 31776
imp 31802 89
all 31803
imp 31804 89
= 31723 31800
imp 31806 89
all 31807
imp 31808 89
+ 19494 394
= 31740 31810
imp 31811 89
all 31812
imp 31813 89
+ 31810 1
= 31815 5
imp 31816 89
all 31817
imp 31818 89
imp 31819 31754
imp 31814 31820
+ 250 247
spec 31771 31822 31773
spec 31821 30515 31823
= 31772 31822
= 31722 1
imp 31826 31754
spec 110 31772 4526
spec 31827 31822 31828
= 1 31800
addS 250 112
law 31831
refl 31822
law 31833
subst 31830 31822 31772 31832 31834
mp 31825 31829 31835
mp 31809 31824 31836
+ 19491 1
= 31838 19491
imp 31839 89
all 31840
imp 31841 89
+ 19494 1
= 31843 19494
imp 31844 89
all 31845
imp 31846 89
+ 19494 5
= 31815 31848
imp 31849 89
all 31850
imp 31851 89
imp 16096 31852
imp 31847 31853
+ 31757 1
= 31855 31757
imp 31856 89
all 31857
imp 31858 89
+ 31757 17
+ 31860 1
+ 31757 5
= 31861 31862
imp 31863 89
all 31864
imp 31865 89
imp 108 31866
imp 31859 31867
all 31868
+ 14697 1
= 31870 112
imp 31871 89
all 31872
imp 31873 89
+ 14697 17
+ 31875 1
= 31876 135
imp 31877 89
all 31878
imp 31879 89
imp 108 31880
imp 31874 31881
all 31882
all 31883
spec 144 250 4526
spec 31884 250 31885
spec 31869 247 31886
spec 31854 249 31887
spec 92 250 4526
mp 31842 31888 31889
mp 644 31890 4526
mp 31805 31837 31891
mp 31785 31799 31892
+ 2083 1
= 31894 31572
imp 31895 89
all 31896
imp 31897 89
= 31777 2083
imp 31899 89
all 31900
imp 31901 89
= 31791 19490
imp 31903 89
all 31904
imp 31905 89
+ 19490 1
= 31907 5
imp 31908 89
all 31909
imp 31910 89
imp 31911 31795
imp 31906 31912
+ 31757 307
+ 31914 1
= 31915 17
imp 31916 89
all 31917
imp 31918 89
= 31915 5
imp 31920 89
all 31921
imp 31922 89
imp 108 31923
imp 31919 31924
all 31925
spec 125 30515 4526
spec 31926 647 31927
spec 31913 648 31928
* 394 168
+ 31930 1
= 31931 2083
imp 31932 89
all 31933
imp 31934 89
= 31777 31930
imp 31936 89
all 31937
imp 31938 89
* 469 247
= 31791 31940
imp 31941 89
all 31942
imp 31943 89
+ 31940 1
= 31945 5
imp 31946 89
all 31947
imp 31948 89
imp 31949 31795
imp 31944 31950
spec 31926 30511 31927
spec 31951 647 31952
= 30515 30511
= 31776 1
imp 31955 31795
spec 110 30515 4526
spec 31956 30511 31957
= 1 31930
mulS 249 5
law 31960
refl 30511
law 31962
subst 31959 30511 30515 31961 31963
mp 31954 31958 31964
mp 31939 31953 31965
= 31945 470
imp 31967 89
all 31968
imp 31969 89
imp 14313 31970
imp 22858 31971
= 1855 307
imp 31973 89
all 31974
imp 31975 89
+ 18527 1
= 31977 998
imp 31978 89
all 31979
imp 31980 89
imp 108 31981
imp 31976 31982
all 31983
+ 12824 1
= 31985 148
imp 31986 89
all 31987
imp 31988 89
imp 108 31989
imp 15848 31990
all 31991
all 31992
spec 157 249 4526
spec 31993 249 31994
spec 31984 6 31995
spec 31972 1 31996
mp 4291 31997 4532
mp 186 31998 4526
mp 31935 31966 31999
mp 31902 31929 32000
= 648 648
spec 31896 17 4526
mp 32002 32003 31664
intro 32004
mp 31898 32001 32005
mp 31781 31893 32006
mp 31737 31775 32007
= 648 645
= 31572 1
imp 32010 31750
spec 110 648 4526
spec 32011 645 32012
= 1 31559
refl 645
law 32015
subst 32014 645 265 4526 32016
subst 32010 265 645 32017 4526
mp 32009 32013 32018
mp 31733 32008 32019
mp 31727 31728 32020
intro 32021
mp 186 32022 23065
intro 32023
dne 32024
intro 32025
intro 32026
intro 32027
gen 32028
gen 32029
gen 32030
gen 32031
gen 32032
gen 32033
mp 658 31721 32034
intro 32035
imp 4541 89
spec 209 5 12482
mp 204 32038 30576
spec 29960 1 29961
subst 4541 1 5 4526 4561
mp 104 32040 32041
mp 108 4526 32042
intro 32043
mp 32037 32039 32044
intro 32045
gen 32046
gen 32047
mp 640 32036 32048
intro 32049
mp 633 32050 30586
intro 32051
imp 117 89
= 221 220
* 112 193
= 220 32055
imp 32056 16086
imp 2461 32057
= 32055 221
= 112 5
imp 32059 32060
imp 13149 32061
all 32062
spec 226 5 4526
spec 32063 17 32064
spec 32058 1 32065
imp 29787 1466
spec 206 17 4526
spec 32067 5 32068
mp 32053 32069 4526
mp 1228 32066 32070
* 112 6
= 1 32072
refl 220
law 32074
subst 32073 220 221 4526 32075
mp 32054 32071 32076
subst 4229 5 17 32077 4537
mp 37 4526 32078
intro 32079
= 32055 220
imp 32081 16084
imp 132 32082
* 127 193
= 32084 221
= 127 5
imp 32085 32086
imp 13164 32087
all 32088
spec 226 17 4526
spec 32089 5 32090
spec 32083 1 32091
mp 117 32092 4526
mp 222 32093 4526
mp 37 4526 32094
intro 32095
mp 32053 32080 32096
intro 32097
dne 32098
intro 32099
gen 32100
gen 32101
gen 32102
mp 230 32052 32103
intro 32104
= 29389 0
= 127 128
= 1 4636
refl 17172
law 32109
subst 32108 17172 112 26645 32110
subst 32107 0 1 15260 32111
subst 17512 113 17 4526 32112
intro 32113
= 30517 0
= 20891 0
imp 32116 191
spec 218 64 4526
spec 32117 1 32118
+ 17521 5
= 32120 1
= 1 29796
mulS 1 5
law 32123
refl 29389
law 32125
subst 32122 29389 30517 32124 32126
subst 32121 29389 0 4526 32127
mp 32115 32119 32128
mp 191 32114 32129
intro 32130
+ 32072 29389
+ 32072 0
= 32132 32133
+ 1 29796
= 32135 14986
= 29796 0
imp 32136 32137
+ 1 29801
= 32139 13
= 29801 5
imp 32140 32141
all 32142
spec 46 29389 4526
spec 32143 0 32144
spec 32138 32072 32145
* 127 168
+ 32147 29796
= 32148 1
* 113 6
* 19642 168
= 32151 1
* 17 6
* 112 168
= 32154 1
+ 32147 0
= 1 32156
add0 32072
law 32158
refl 32133
law 32160
subst 32157 32133 32072 32159 32161
= 1 32147
refl 32072
law 32164
subst 32163 32072 32153 4526 32165
subst 32155 32072 32133 32162 32166
* 1 168
= 32151 32168
refl 32150
law 32170
subst 32169 113 17 4526 32171
subst 32152 32153 32133 32167 32172
+ 14924 112
+ 64 32174
+ 1 32175
= 1 32151
* 24358 4615
* 8628 28152
= 32179 1
+ 1 64
+ 32181 32174
+ 28423 1
+ 5 20891
= 32183 32184
spec 22 64 7027
spec 32185 32174 32186
* 1 4615
* 112 4615
+ 32188 32189
* 5 28152
* 127 28152
+ 32191 32192
= 32193 1
+ 32181 32189
+ 28423 32192
= 32196 32183
= 32192 1
+ 112 14924
spec 6840 14924 6841
+ 26500 148
* 127 51
+ 32202 146
= 32203 1
+ 112 148
+ 127 146
= 32206 128
refl 32205
law 32208
subst 32207 148 14924 27015 32209
= 32203 28733
spec 53 112 4526
refl 32201
law 32213
subst 32211 26500 112 32212 32214
subst 32204 32205 32199 32210 32215
* 127 231
+ 32202 6685
= 32217 32218
spec 28501 51 28502
spec 32219 5 32220
subst 32198 32201 32199 32216 32221
subst 32198 32199 32174 32200 32222
refl 32195
law 32224
subst 32197 32189 32174 32223 32225
+ 1 32192
= 32193 32227
= 32191 1
+ 52 64
+ 17392 17521
+ 1 17521
= 32231 32232
refl 32230
law 32234
subst 32233 52 1 17395 32235
spec 25817 5 25818
subst 32229 32230 32181 32236 32237
refl 32190
law 32239
subst 32228 32188 32181 32238 32240
subst 32194 32195 32182 32226 32241
* 8628 1
+ 59 6685
= 32243 32244
spec 79 112 25828
spec 32245 4615 32246
subst 32180 32190 32182 32242 32247
subst 32180 32182 32176 32187 32248
* 24358 6
* 8628 168
= 32251 32243
refl 32250
law 32253
subst 32252 6 4615 28185 32254
spec 6840 1 6841
subst 32169 113 24358 32256 32171
subst 32152 32250 32178 32255 32257
subst 32152 32178 32176 32249 32258
subst 32177 32150 32176 32259 32171
+ 32174 32181
+ 14123 127
+ 32262 28423
= 32263 1
+ 64 112
+ 1 32265
+ 14924 32266
+ 17521 127
+ 5 32268
+ 14123 32269
= 32270 1
+ 14924 32265
+ 1 32272
+ 14123 32268
+ 5 32274
= 32275 8
+ 14123 20891
+ 17521 27614
= 32277 32278
spec 28625 64 28626
spec 32279 112 32280
refl 32273
law 32282
subst 32276 32272 32175 32281 32283
spec 28625 1 28626
spec 27616 32265 32285
subst 32271 32273 32176 32284 32286
+ 112 32181
+ 14924 32288
+ 127 28423
+ 14123 32290
= 32291 27614
= 32290 1
+ 112 64
+ 1 32294
+ 127 17521
+ 5 32296
= 32297 8
spec 6840 64 6841
refl 32295
law 32300
subst 32298 32294 32265 32299 32301
spec 26127 64 26128
subst 32293 32295 32266 32302 32303
refl 32289
law 32305
subst 32292 32288 32266 32304 32306
+ 32262 1
+ 14123 128
= 32308 32309
+ 2797 5
+ 32311 1
= 32312 28621
all 32313
spec 23 14924 4526
spec 32314 112 32315
spec 32310 32181 32316
subst 32264 32289 32267 32307 32317
subst 32264 32267 32176 32287 32318
+ 32174 29389
+ 32262 29796
= 32321 32308
= 29796 1
= 29796 59
subst 32324 6 4615 28185 32126
subst 32323 32188 32181 32238 32325
refl 32320
law 32327
subst 32322 29389 32181 32326 32328
= 32148 32135
= 32147 1
= 32147 6685
subst 32332 6 4615 28185 32165
subst 32331 32189 32174 32223 32333
refl 32132
law 32335
subst 32330 32072 32174 32334 32336
subst 32149 32320 32261 32329 32337
subst 32149 32261 32176 32319 32338
subst 32149 32176 32150 32260 32339
subst 32149 32150 32133 32173 32340
mp 32134 32146 32341
mp 32106 32131 32342
mp 16084 4526 32343
intro 32344
gen 32345
mp 116 4526 32346
intro 32347
dne 32348
intro 32349
intro 32350
gen 32351
gen 32352
gen 32353
mp 227 32105 32354
intro 32355
+ 5 193
= 32357 0
= 193 0
imp 32358 32359
imp 217 32360
all 32361
= 14986 0
imp 32363 1262
ind 217
mp 32364 32365 30233
= 9 0
nz 8
law 32368
= 582 1
+ 17 6
= 1 32371
addS 5 1
law 32373
refl 32357
law 32375
subst 32372 32357 9 32374 32376
subst 32370 32357 0 4526 32377
mp 32367 32369 32378
intro 32379
dne 32380
intro 32381
intro 32382
gen 32383
mp 32362 32366 32384
gen 32385
mp 219 32356 32386
intro 32387
spec 14531 1 14532
mp 108 32389 4526
mp 187 32390 4526
mp 186 30236 32391
mp 204 32392 4526
mp 15027 15028 32393
intro 32394
dne 32395
intro 32396
intro 32397
gen 32398
gen 32399
mp 215 32388 32400
intro 32401
spec 2454 1 4526
= 16186 1
= 1 133
refl 135
law 32406
subst 32405 135 17 4526 32407
subst 16107 17 135 32408 16109
= 16186 128
+ 51 24358
+ 112 193
+ 127 6
= 1 32413
= 32413 1
+ 112 231
+ 127 4615
= 32417 1
+ 51 113
+ 51 19642
= 32420 231
refl 32419
law 32422
subst 32421 113 24358 32256 32423
+ 127 231
+ 51 128
= 32425 32426
spec 26118 51 26119
spec 32427 1 32428
subst 32418 32419 32411 32424 32429
= 32413 128
refl 32412
law 32432
subst 32431 193 231 28213 32433
subst 32415 32416 32411 32430 32434
subst 32414 32412 32411 32435 32433
+ 26455 1
+ 4582 5
= 32438 1
+ 4582 1
= 32440 32426
spec 19240 112 19241
spec 32441 1 32442
subst 32439 32419 32411 32424 32443
= 16186 13
refl 248
law 32446
subst 32445 247 26455 26655 32447
subst 32404 32437 32411 32444 32448
subst 32404 32411 32412 32436 32449
subst 32410 193 5 28943 32450
subst 32404 135 17 32409 32451
mp 2419 32403 32452
intro 32453
mp 2456 4526 32454
intro 32455
gen 32456
mp 196 15273 32457
intro 32458
dne 32459
mp 2422 4526 32460
intro 32461
= 112 113
= 1 17172
refl 17164
law 32465
subst 32464 17164 17 28571 32466
subst 32463 0 1 15260 32467
subst 4225 25 5 4526 32468
mp 37 4526 32469
intro 32470
dne 32471
mp 2422 4526 32472
intro 32473
mp 192 32462 32474
intro 32475
dne 32476
mp 2422 4526 32477
intro 32478
gen 32479
mp 107 4526 32480
intro 32481
dne 32482
intro 32483
intro 32484
gen 32485
gen 32486
mp 211 32402 32487
intro 32488
imp 2045 15998
all 32490
imp 206 32491
all 32492
imp 97 89
imp 32494 15191
all 32495
ind 206
mp 97 4526 15224
intro 32498
dne 32499
intro 32500
gen 32501
mp 32496 32497 32502
spec 175 1 4526
spec 174 17 32504
spec 32067 1 4526
= 432 6
imp 32507 89
all 32508
imp 32509 89
imp 1638 32510
spec 175 17 4526
spec 32511 1 32512
mp 121 32513 4526
subst 12413 193 5 28943 32514
mp 2422 4526 32515
intro 32516
mp 1429 32506 32517
mp 1421 32505 32518
subst 29783 193 5 28943 32519
mp 15079 4526 32520
intro 32521
gen 32522
mp 196 15273 32523
intro 32524
dne 32525
mp 15998 4526 32526
intro 32527
spec 97 6 4526
subst 16045 0 1 15260 32529
mp 15998 4526 32530
intro 32531
mp 192 32528 32532
intro 32533
dne 32534
intro 32535
gen 32536
intro 32537
gen 32538
mp 32493 32503 32539
mp 207 32489 32540
intro 32541
imp 32359 89
= 6 193
imp 32544 89
all 32545
imp 32546 89
imp 32543 32547
imp 198 32548
all 32549
imp 1262 89
= 0 193
imp 32552 89
all 32553
imp 32554 89
imp 32551 32555
ind 198
mp 1262 4526 15227
intro 32558
dne 32559
intro 32560
mp 32556 32557 32561
= 193 193
spec 32545 1 4526
refl 193
law 32565
mp 32563 32564 32566
intro 32567
intro 32568
intro 32569
gen 32570
mp 32550 32562 32571
mp 199 32542 32572
intro 32573
spec 110 1 4526
spec 109 5 32575
subst 4229 5 1 4526 4537
mp 4541 32576 32577
mp 204 30237 32578
mp 15027 15028 32579
intro 32580
intro 32581
gen 32582
gen 32583
mp 190 32574 32584
intro 32585
nz 1
law 32587
= 32357 17162
+ 1 6
= 32590 14986
= 6 0
imp 32591 32592
+ 1 168
= 32594 13
= 168 5
imp 32595 32596
all 32597
spec 46 193 4526
spec 32598 0 32599
spec 32593 5 32600
= 32371 1
= 1 17164
refl 17162
law 32604
subst 32603 17162 5 17387 32605
subst 28151 5 17162 32606 4526
+ 17 4615
= 32608 1
+ 17 231
= 32610 28161
spec 25963 51 25964
spec 32611 1 32612
subst 32609 19238 28148 28159 32613
= 32371 25
subst 32615 193 231 28213 32376
subst 32602 27109 28148 32614 32616
subst 32602 28148 7 28190 32617
subst 32602 7 17162 32607 32618
mp 32589 32601 32619
mp 32359 32588 32620
mp 89 4526 32621
intro 32622
gen 32623
mp 179 4526 32624
intro 32625
dne 32626
intro 32627
gen 32628
mp 182 32586 32629
intro 32630
spec 30070 1 4526
+ 247 5
= 32633 193
= 1 135
refl 25
law 32636
subst 32635 25 5 4526 32637
subst 4229 5 25 32638 4537
= 32633 1
+ 51 42
s 25
= 1 12296
= 12296 1
+ 42 51
+ 8423 51
= 32646 1
+ 1 28152
spec 27110 17 27112
+ 1 28170
+ 5 26638
= 32651 8
refl 32650
law 32653
subst 32652 28170 28152 28566 32654
+ 8423 1
= 32656 25961
spec 22 17 7027
spec 32657 51 32658
subst 32647 32650 32648 32655 32659
subst 32647 32648 32641 32649 32660
s 42
= 1 32646
+ 42 0
s 32664
+ 8423 0
s 32666
= 32667 193
add0 42
law 32669
refl 32665
law 32671
subst 32668 32664 42 32670 32672
addS 42 0
law 32674
subst 32647 32665 32662 32673 32675
refl 32645
law 32677
subst 32663 32645 32662 32676 32678
= 12296 193
spec 24359 1 24360
refl 32642
law 32682
subst 32680 25 42 32681 32683
subst 32644 32662 32645 32679 32684
subst 32644 32645 32641 32661 32685
subst 32643 32642 32641 32686 32683
+ 26455 5
= 32688 1
+ 51 135
= 32690 231
refl 28161
law 32692
subst 32691 25 42 32681 32693
= 32437 32419
spec 19240 17 19241
spec 32695 1 32696
subst 32689 28161 32641 32694 32697
= 32633 13
refl 169
law 32700
subst 32699 168 28152 28581 32701
subst 32640 28160 32641 32698 32702
subst 32640 32641 32642 32687 32703
subst 32634 25 5 32639 32704
mp 170 32632 32705
intro 32706
mp 30072 4526 32707
intro 32708
gen 32709
mp 107 4526 32710
intro 32711
dne 32712
intro 32713
gen 32714
gen 32715
mp 176 32631 32716
intro 32717
spec 130 1 4526
+ 113 5
= 32720 18
= 19643 113
= 19642 112
imp 32722 32723
= 24058 8
= 24057 5
imp 32725 32726
all 32727
spec 40 113 4526
spec 32728 17 32729
spec 32724 5 32730
+ 19642 17
= 32732 1
+ 1 8423
+ 133 5
= 1 32735
= 32735 1
+ 17 127
+ 32738 5
= 32739 1
+ 5 24358
spec 32 112 25979
+ 17 19642
= 32743 25
refl 25961
law 32745
subst 32744 113 24358 32256 32746
+ 32738 1
+ 17 128
= 32748 32749
spec 25664 112 25665
spec 32750 1 32751
subst 32740 25961 32741 32747 32752
subst 32740 32741 32734 32742 32753
= 32735 13
spec 6840 5 6841
refl 159
law 32757
subst 32755 135 8423 32756 32758
subst 32737 32656 32734 32754 32759
subst 32736 159 32734 32760 32758
+ 24358 5
+ 8628 17
= 32763 1
+ 1 135
+ 5 133
= 32766 8
refl 32765
law 32768
subst 32767 135 8423 32756 32769
+ 8628 1
= 32771 26126
spec 22 112 7027
spec 32772 5 32773
subst 32764 32765 32734 32770 32774
= 32732 42
refl 32720
law 32777
subst 32776 113 24358 32256 32778
subst 32733 32762 32734 32775 32779
subst 32733 32734 159 32761 32780
subst 32733 159 18 4526 32781
mp 32721 32731 32782
mp 114 32719 32783
intro 32784
mp 132 4526 32785
intro 32786
gen 32787
mp 162 4526 32788
intro 32789
dne 32790
intro 32791
gen 32792
gen 32793
gen 32794
mp 167 32718 32795
intro 32796
+ 20631 1
= 32798 146
imp 32799 89
all 32800
imp 32801 89
+ 20633 1
= 32803 20631
imp 32804 89
all 32805
imp 32806 89
+ 14924 6685
+ 20631 32808
= 32809 146
spec 32805 32808 4526
+ 14123 64
+ 20633 32812
= 32813 7055
= 1 6330
refl 1554
law 32816
subst 32815 1554 127 4526 32817
subst 6353 127 1554 32818 6355
* 6330 5
+ 14123 32820
+ 20633 32821
* 6330 1
= 32822 32823
= 1 19642
refl 113
law 32826
subst 32825 113 17 4526 32827
subst 16107 17 113 32828 16109
= 32822 1
+ 14924 2797
+ 4598 32831
+ 64 32832
* 1554 113
* 6330 19642
= 1 32835
= 32835 1
* 9059 24358
+ 17 292
* 32839 8628
= 32840 1
+ 64 14924
+ 4598 2797
+ 32842 32843
+ 17521 14123
+ 13838 14039
+ 32845 32846
= 32847 1
+ 14924 32843
+ 64 32849
+ 14123 32846
+ 17521 32851
= 32852 20891
+ 14123 25636
+ 13838 27614
= 32854 32855
spec 28625 4598 28626
spec 32856 2797 32857
refl 32850
law 32859
subst 32853 32849 32832 32858 32860
+ 32845 1
= 32862 32278
spec 21793 14924 21794
spec 32863 32843 32864
subst 32848 32850 32833 32861 32865
* 5 24358
* 265 24358
+ 32867 32868
* 17 8628
* 292 8628
+ 32870 32871
= 32872 1
+ 32842 32868
+ 32845 32871
= 32875 32862
= 32871 1
+ 4597 20631
+ 18242 20633
= 32879 1
+ 4598 20631
+ 13838 20633
= 32882 25636
refl 32881
law 32884
subst 32883 20631 2797 20636 32885
+ 1 20633
= 32879 32887
refl 32878
law 32889
subst 32888 4597 4598 20681 32890
subst 32880 32881 32843 32886 32891
* 292 8
+ 18242 17504
= 32893 32894
spec 20755 1 20756
spec 32895 112 32896
subst 32877 32878 32843 32892 32897
refl 32874
law 32899
subst 32876 32868 32843 32898 32900
+ 1 32871
= 32872 32902
= 32870 1
+ 59 14924
+ 69 14123
= 32906 28445
refl 32905
law 32908
subst 32907 59 64 20903 32909
spec 72 112 21321
subst 32904 32905 32842 32910 32911
refl 32869
law 32913
subst 32903 32867 32842 32912 32914
subst 32873 32874 32844 32901 32915
* 32839 1
+ 70 17504
= 32917 32918
spec 20937 265 20938
spec 32919 24358 32920
subst 32841 32869 32844 32916 32921
subst 32841 32844 32833 32866 32922
* 9059 113
* 32839 19642
= 32925 32917
refl 32924
law 32927
subst 32926 113 24358 32256 32928
* 1 19642
= 32835 32930
spec 6473 5 6474
refl 32834
law 32933
subst 32931 1554 9059 32932 32934
subst 32837 32924 32838 32929 32935
subst 32837 32838 32833 32923 32936
subst 32836 32834 32833 32937 32934
+ 4598 14924
+ 64 32939
+ 2797 32940
+ 13838 14123
+ 17521 32942
+ 14039 32943
= 32944 1
+ 2797 32939
+ 64 32946
+ 14039 32942
+ 17521 32948
= 32949 20891
= 32948 1
+ 2797 14924
+ 4598 32952
+ 14039 14123
+ 13838 32954
= 32955 25636
+ 14039 1
+ 1 14039
= 32957 32958
spec 15 2797 4526
spec 32959 14924 32960
refl 32953
law 32962
subst 32956 32952 32831 32961 32963
+ 14039 25636
+ 13838 32957
= 32965 32966
+ 14073 8
+ 14073 1
+ 5 32969
= 32968 32970
all 32971
spec 34 2797 4526
spec 32972 4598 32973
spec 32967 14924 32974
subst 32951 32953 32832 32964 32975
refl 32947
law 32977
subst 32950 32946 32832 32976 32978
+ 14039 20891
+ 17521 32957
= 32980 32981
spec 32972 64 32973
spec 32982 32939 32983
subst 32945 32947 32833 32979 32984
* 1554 1
+ 14924 32986
+ 2797 32987
+ 14039 32821
= 32989 32957
= 32821 1
+ 64 4598
+ 14924 32992
+ 17521 13838
+ 14123 32994
= 32995 1
+ 14924 4598
+ 64 32997
+ 14123 13838
+ 17521 32999
= 33000 20891
spec 28446 4598 28447
refl 32998
law 33003
subst 33001 32997 32939 33002 33004
spec 32279 4598 32280
subst 32996 32998 32940 33005 33006
= 32821 27614
= 32820 1
* 9059 1
* 32839 5
= 33011 1
+ 59 4597
+ 69 18242
= 33014 1
+ 64 4597
+ 17521 18242
= 33017 20891
refl 33016
law 33019
subst 33018 4597 4598 20681 33020
= 33014 21333
refl 33013
law 33023
subst 33022 59 64 20903 33024
subst 33015 33016 32992 33021 33025
spec 32919 1 32920
subst 33012 33013 32992 33026 33027
= 32820 64
refl 32986
law 33030
subst 33029 1554 9059 32932 33031
subst 33009 33010 32992 33028 33032
refl 32987
law 33034
subst 33008 32986 32992 33033 33035
subst 32991 32993 32940 33007 33036
refl 32988
law 33038
subst 32990 32987 32940 33037 33039
+ 1 32821
= 32822 33041
+ 20631 32987
refl 33043
law 33044
subst 33042 20631 2797 20636 33045
subst 32830 32988 32941 33040 33046
subst 32830 32941 32833 32985 33047
subst 32830 32833 32834 32938 33048
subst 32824 113 17 32829 33049
subst 32814 1554 127 32819 33050
mp 32810 32811 33051
intro 33052
mp 32807 4526 33053
intro 33054
gen 33055
mp 116 4526 33056
intro 33057
dne 33058
mp 32802 4526 33059
intro 33060
gen 33061
mp 131 4526 33062
intro 33063
dne 33064
intro 33065
intro 33066
gen 33067
gen 33068
gen 33069
gen 33070
mp 158 32797 33071
intro 33072
+ 1800 1
= 33074 133
imp 33075 89
all 33076
imp 33077 89
+ 15696 1
= 33079 1800
imp 33080 89
all 33081
imp 33082 89
+ 1800 8
= 33084 133
spec 33081 8 4526
+ 15696 18
= 33087 24358
+ 6330 1
= 33087 33089
= 33087 1
+ 112 265
+ 5 33092
+ 1 33093
+ 1554 113
+ 6330 19642
= 1 33096
= 33096 1
+ 9059 24358
+ 32839 8628
= 33100 1
+ 1 33092
+ 5 33102
spec 32 33092 25979
+ 265 24358
+ 5 33105
+ 292 8628
+ 17 33107
= 33108 25
= 33107 1
+ 1 1800
+ 5 15696
= 33112 8
spec 6473 112 6474
refl 33111
law 33115
subst 33113 1800 33092 33114 33116
spec 7080 112 7081
subst 33110 33111 33102 33117 33118
refl 33106
law 33120
subst 33109 33105 33102 33119 33121
+ 32839 1
+ 17 1862
= 33123 33124
spec 25664 265 25665
spec 33125 24358 33126
subst 33101 33106 33103 33122 33127
subst 33101 33103 33094 33104 33128
+ 9059 113
+ 32839 19642
= 33131 33123
refl 33130
law 33133
subst 33132 113 24358 32256 33134
+ 1 19642
= 33096 33136
refl 33095
law 33138
subst 33137 1554 9059 32932 33139
subst 33098 33130 33099 33135 33140
subst 33098 33099 33094 33129 33141
subst 33097 33095 33094 33142 33139
+ 33092 13
+ 127 292
+ 33145 25713
= 33146 1
+ 1 9059
+ 112 33148
+ 5 32839
+ 127 33150
= 33151 1
+ 112 9059
+ 1 33153
+ 127 32839
+ 5 33155
= 33156 8
+ 127 25
= 33158 32749
spec 26118 5 26119
spec 33159 265 33160
refl 33154
law 33162
subst 33157 33153 33093 33161 33163
spec 26127 9059 26128
subst 33152 33154 33094 33164 33165
+ 265 13
+ 112 33167
+ 292 25713
+ 127 33169
= 33170 128
= 33169 1
+ 1 1554
+ 5 6330
= 33174 8
refl 33173
law 33176
subst 33175 1554 9059 32932 33177
spec 7080 5 7081
subst 33172 33173 33148 33178 33179
refl 33168
law 33181
subst 33171 33167 33148 33180 33182
+ 33145 1
+ 127 1862
= 33184 33185
+ 1554 1
= 33187 26115
all 33188
spec 23 112 4526
spec 33189 265 33190
spec 33186 13 33191
subst 33147 33168 33149 33183 33192
subst 33147 33149 33094 33166 33193
+ 33092 8
+ 33145 18
= 33196 33184
refl 33195
law 33198
subst 33197 8 13 25921 33199
+ 1 18
= 33087 33201
refl 33084
law 33203
subst 33202 1800 33092 33114 33204
subst 33091 33195 33144 33200 33205
subst 33091 33144 33094 33194 33206
subst 33091 33094 33095 33143 33207
subst 33090 113 17 32829 33208
subst 33088 1554 127 32819 33209
mp 33085 33086 33210
intro 33211
mp 33083 4526 33212
intro 33213
gen 33214
mp 116 4526 33215
intro 33216
dne 33217
mp 33078 4526 33218
intro 33219
gen 33220
mp 131 4526 33221
intro 33222
dne 33223
intro 33224
intro 33225
gen 33226
gen 33227
gen 33228
gen 33229
mp 145 33073 33230
intro 33231
= 19644 17
spec 29983 8 4526
+ 265 18
= 33235 1
= 33235 13
= 1 24057
subst 33238 19642 112 4526 24186
subst 15596 112 19642 33239 15598
+ 1 8628
+ 24057 5
= 1 33242
= 33242 1
+ 24355 5
= 33245 1
+ 5 6839
spec 32 127 25979
+ 17 1554
= 33249 25
spec 4630 1 4631
refl 26126
law 33252
subst 33250 128 6839 33251 33253
+ 24355 1
+ 17 4628
= 33255 33256
spec 25664 127 25665
spec 33257 1 33258
subst 33246 26126 33247 33254 33259
subst 33246 33247 33241 33248 33260
= 33242 13
spec 4630 5 4631
refl 19643
law 33264
subst 33262 19642 8628 33263 33265
subst 33244 32771 33241 33261 33266
subst 33243 19643 33241 33267 33265
+ 127 13
+ 265 25713
= 33270 1
+ 5 24057
= 33272 8
refl 33136
law 33274
subst 33273 19642 8628 33263 33275
all 7080
spec 34 127 4526
spec 33277 1 33278
spec 26117 5 33279
subst 33271 33136 33241 33276 33280
= 33235 4628
refl 19644
law 33283
subst 33282 8 13 25921 33284
subst 33236 33269 33241 33281 33285
subst 33236 33241 19643 33268 33286
subst 33237 19642 112 33240 33287
subst 33236 113 17 32829 33288
mp 33233 33234 33289
intro 33290
mp 29985 4526 33291
intro 33292
gen 33293
mp 116 4526 33294
intro 33295
dne 33296
mp 13149 4526 33297
intro 33298
gen 33299
mp 116 4526 33300
intro 33301
dne 33302
intro 33303
intro 33304
gen 33305
gen 33306
gen 33307
mp 126 33232 33308
intro 33309
spec 106 0 4526
= 17164 1
subst 33312 5 1 4526 17387
mp 30611 33311 33313
intro 33314
intro 33315
gen 33316
gen 33317
mp 111 33310 33318
intro 33319
= 15004 193
spec 100 51 4526
= 1 6
subst 33323 193 231 28213 32566
subst 28199 231 193 33324 28197
mp 33321 33322 33325
intro 33326
gen 33327
mp 103 33320 33328
intro 33329
spec 95 1 4526
spec 3 1 4526
mp 3 33331 33332
intro 33333
gen 33334
mp 98 33330 33335
intro 33336
= 14986 1
spec 90 0 4526
mp 33338 33339 28203
intro 33340
gen 33341
mp 93 33337 33342
intro 33343
* 69 193
* 17 221
= 33345 33346
imp 84 33347
all 33348
* 5 4579
= 1327 33350
ind 84
* 69 0
= 33353 1
* 17 0
= 33355 70
= 1 527
mul0 1
law 33358
refl 4579
law 33360
subst 33357 4579 0 33359 33361
refl 527
law 33363
subst 33356 0 4579 33362 33364
= 1 33355
mul0 5
law 33367
subst 33366 527 0 33368 33364
subst 15218 527 33350 33365 33369
mul0 59
law 33371
subst 33354 0 33350 33370 33372
mp 33351 33352 33373
* 1451 6
= 33375 1
+ 82 69
+ 13652 1451
= 33378 1
+ 83 69
+ 28866 1451
= 33381 1
+ 59 5
* 17 33383
+ 69 17
* 112 33385
= 33386 1395
= 1 32153
mulS 5 1
law 33389
refl 221
law 33391
subst 33388 221 33383 33390 33392
refl 33384
law 33394
subst 33387 33383 221 33393 33395
= 1 33386
+ 69 1
* 112 33398
+ 28866 1395
= 33399 33400
spec 26513 59 26514
spec 33401 5 33402
subst 33397 33384 33380 33403 33395
subst 33382 33384 33346 33396 33404
= 33378 27958
refl 33377
law 33407
subst 33406 82 83 4526 33408
subst 33379 33380 33346 33405 33409
mulS 69 1
law 33411
subst 33376 33377 33346 33410 33412
intro 33413
gen 33414
mp 33349 33374 33415
gen 33416
gen 33417
mp 87 33344 33418
intro 33419
* 6343 5
= 33421 1
* 1 18
* 5 6343
= 33424 1
+ 13915 64
+ 14924 17521
= 33427 1
+ 70 64
+ 148 17521
+ 148 1
= 33430 33431
spec 66 1 4526
spec 65 5 33433
refl 33429
law 33435
subst 33432 64 59 33434 33436
= 33427 32232
spec 65 17 33433
refl 33426
law 33440
subst 33438 13915 70 33439 33441
subst 33428 33429 77 33437 33442
* 5 113
+ 14924 59
= 33444 33445
spec 73 17 25803
spec 33446 5 33447
subst 33425 33426 77 33443 33448
* 6343 1
* 1 6343
= 33450 33451
spec 66 18 4526
spec 33452 1 33453
subst 33422 33423 77 33449 33454
gen 33455
gen 33456
gen 33457
mp 81 33420 33458
intro 33459
* 17 32357
+ 69 220
= 33461 33462
imp 72 33463
all 33464
* 5 14986
+ 59 527
= 33466 33467
ind 72
* 17 17162
= 33470 1
= 69 1
+ 59 0
+ 69 0
= 33474 33398
refl 33473
law 33476
subst 33475 0 527 33369 33477
= 1 33474
add0 59
law 33480
subst 33479 33473 59 33481 33477
subst 33472 33473 33467 33478 33482
= 33470 70
refl 33466
law 33485
subst 33484 14986 1 28203 33486
subst 33471 59 33467 33483 33487
mp 33468 33469 33488
* 112 32371
= 33490 1
* 17 9
* 112 582
= 33493 1
+ 68 17
* 112 18
+ 33496 112
= 33497 1
+ 71 17
+ 1451 148
+ 33500 112
= 33501 1
+ 70 17
+ 69 33503
+ 148 112
+ 1451 33505
+ 1451 1
= 33506 33507
mulS 17 1
law 33509
subst 32073 220 33503 33510 32075
refl 33504
law 33512
subst 33508 33503 220 33511 33513
+ 33500 1
+ 1451 33431
= 33515 33516
+ 4588 5
+ 33518 1
+ 4588 8
= 33519 33520
all 33521
spec 23 69 4526
spec 33522 70 33523
spec 33517 17 33524
subst 33502 33504 33462 33514 33525
= 33497 24358
refl 33495
law 33528
subst 33527 68 71 4526 33529
subst 33498 33499 33462 33526 33530
mulS 17 8
law 33532
subst 33494 33495 33462 33531 33533
= 33490 1395
refl 33461
law 33536
subst 33535 32357 9 32374 33537
subst 33491 33492 33462 33534 33538
intro 33539
gen 33540
mp 33465 33489 33541
gen 33542
gen 33543
mp 75 33460 33544
intro 33545
= 221 30263
imp 65 33547
all 33548
= 4579 48
ind 65
= 527 1
* 0 5
= 1 33553
spec 49 1 4526
refl 48
law 33556
subst 33554 48 0 33555 33557
subst 33552 0 48 33558 33359
mp 33550 33551 33559
= 32153 1
= 33385 1
+ 64 5
= 1 23745
spec 62 1 4526
spec 61 5 33565
refl 30263
law 33567
subst 33564 30263 33563 33566 33568
= 33385 42
refl 33383
law 33571
subst 33570 59 64 4526 33572
subst 33562 33563 30263 33569 33573
subst 33561 33383 30263 33574 33390
intro 33575
gen 33576
mp 33549 33560 33577
gen 33578
mp 67 33546 33579
intro 33580
* 6 193
+ 221 193
= 33582 33583
imp 61 33584
all 33585
+ 4579 0
= 30403 33587
ind 61
= 30407 1
+ 527 0
= 1 33591
add0 4579
law 33593
refl 33587
law 33595
subst 33592 33587 4579 33594 33596
subst 15218 4579 33587 33597 33362
subst 33590 0 33587 33598 30411
mp 33588 33589 33599
* 168 6
= 33601 1
+ 371 168
= 33603 1
+ 60 6
+ 69 5
+ 33606 168
= 33607 1
+ 60 5
s 33609
+ 33606 17
s 33611
= 33612 1
+ 33383 1
s 33614
+ 33385 5
s 33616
= 33617 1
+ 33383 193
+ 33385 6
= 33620 32590
refl 33619
law 33622
subst 33621 33383 221 33393 33623
= 1 33620
addS 33383 1
law 33626
subst 33625 33619 33615 33627 33623
subst 33618 33619 33583 33624 33628
= 33612 193
+ 33606 1
+ 33398 5
= 33631 33632
+ 1537 1
+ 33507 5
= 33634 33635
all 33636
spec 29 59 4526
spec 33637 1 33638
spec 33633 5 33639
refl 33610
law 33641
subst 33630 33609 33614 33640 33642
subst 33613 33615 33583 33629 33643
addS 60 5
law 33645
subst 33608 33610 33583 33644 33646
= 33603 32594
subst 33648 58 60 4526 30527
subst 33604 33605 33583 33647 33649
mulS 6 1
law 33651
subst 33602 30525 33583 33650 33652
intro 33653
gen 33654
mp 33586 33600 33655
gen 33656
mp 63 33581 33657
intro 33658
* 51 193
= 33660 193
imp 56 33661
all 33662
= 30752 0
ind 56
mp 33664 33665 30833
* 51 6
= 33667 1
+ 55 51
+ 232 51
= 33670 1
+ 55 0
s 33672
+ 232 0
s 33674
= 33675 1
s 55
= 233 193
refl 33677
law 33679
subst 33678 55 1 4526 33680
= 33675 193
add0 55
law 33683
refl 33673
law 33685
subst 33682 33672 55 33684 33686
subst 33676 33677 193 33681 33687
addS 55 0
law 33689
subst 33671 33673 193 33688 33690
mulS 51 1
law 33692
subst 33668 33669 193 33691 33693
intro 33694
gen 33695
mp 33663 33666 33696
mp 57 33659 33697
intro 33698
= 17392 1
+ 4579 1
+ 527 5
= 33702 1
= 33702 13
refl 33701
law 33705
subst 33704 4579 0 33359 33706
subst 33703 2 1 33332 33707
mulS 1 0
law 33709
subst 33700 33701 1 33708 33710
gen 33711
mp 54 33699 33712
intro 33713
* 0 193
= 33715 0
imp 49 33716
all 33717
* 0 0
= 33719 0
ind 49
mul0 0
law 33722
mp 33720 33721 33723
* 0 6
= 33725 1
+ 48 0
+ 33553 0
= 33728 1
add0 48
law 33730
subst 33729 48 0 4526 33731
mulS 0 1
law 33733
subst 33726 33727 0 33732 33734
intro 33735
gen 33736
mp 33718 33724 33737
mp 50 33714 33738
intro 33739
= 113 25
imp 33741 16084
= 128 8
imp 33743 32086
all 33744
spec 40 17 4526
spec 33745 5 33746
spec 33742 1 33747
= 135 1
= 8423 1
spec 14 5 28196
subst 33750 13 8 33751 4526
subst 33749 42 8 33752 32681
mp 36 33748 33753
intro 33754
gen 33755
gen 33756
gen 33757
mp 47 33740 33758
intro 33759
+ 17 193
= 33761 32357
imp 33762 37
imp 38 33763
all 33764
= 17162 14986
imp 33766 104
ind 38
subst 33312 14986 1 28203 4526
subst 14528 17162 1 33769 32606
intro 33770
mp 33767 33768 33771
= 32642 9
inj 25 8
law 33774
+ 112 6
= 33776 1
subst 33777 32357 9 32374 4526
= 1 33776
addS 17 1
law 33780
refl 33761
law 33782
subst 33779 33761 32642 33781 33783
subst 32644 33761 9 33778 33784
mp 33773 33775 33785
mp 36 4526 33786
intro 33787
intro 33788
gen 33789
mp 33765 33772 33790
gen 33791
gen 33792
mp 41 33760 33793
intro 33794
+ 112 18
= 33796 1
+ 6343 5
= 33798 1
+ 25713 1
+ 6600 1
= 33801 26374
spec 25664 17 25665
spec 33802 1 33803
= 33798 13
spec 24359 5 24360
refl 19
law 33807
subst 33805 18 25713 33806 33808
subst 33799 33800 31 33804 33809
= 1 33798
+ 6343 1
= 33812 26373
spec 19646 5 19647
spec 33813 1 33814
subst 33811 19 20 33815 33808
subst 33797 19 31 33810 33816
gen 33817
gen 33818
gen 33819
mp 35 33795 33820
intro 33821
+ 17 13
+ 135 17
= 1 33824
spec 19646 1 19647
spec 25663 5 33826
refl 26
law 33828
subst 33825 26 33823 33827 33829
= 33796 113
refl 20
law 33832
subst 33831 8 13 25921 33833
subst 33797 33823 26 33830 33834
subst 33799 20 26 33835 33815
gen 33836
gen 33837
gen 33838
mp 30 33822 33839
intro 33840
+ 18 193
+ 17 32357
= 33842 33843
imp 21 33844
all 33845
+ 8 0
+ 5 14986
= 33847 33848
ind 21
+ 18 0
= 33851 1
= 18 25
= 1 17162
refl 14986
law 33855
subst 33854 14986 1 28203 33856
subst 33853 1 14986 33857 16974
add0 8
law 33859
subst 33852 8 33848 33858 33860
mp 33849 33850 33861
+ 6343 6
= 33863 1
s 19
s 33798
= 33866 1
s 20
s 33796
= 33869 1
+ 17 9
+ 112 582
= 33872 113
refl 33871
law 33874
subst 33873 9 32357 32377 33875
= 1 33872
addS 17 8
law 33878
subst 33877 33871 33868 33879 33875
subst 33870 33871 33843 33876 33880
= 33866 193
refl 33865
law 33883
subst 33882 19 20 4526 33884
subst 33867 33868 33843 33881 33885
addS 18 1
law 33887
subst 33864 33865 33843 33886 33888
intro 33889
gen 33890
mp 33846 33862 33891
gen 33892
gen 33893
mp 24 33841 33894
intro 33895
= 32357 28143
imp 14 33897
all 33898
= 14986 2
ind 14
= 1 23099
refl 2
law 33903
subst 33902 2 1 33332 33904
subst 30611 1 2 33905 28203
mp 33900 33901 33906
s 13
= 1 28146
spec 11 1 4526
spec 10 5 33910
subst 33909 28143 33908 33911 28215
= 582 193
refl 9
law 33914
subst 33913 8 13 4526 33915
subst 32370 33908 28143 33912 33916
subst 32602 9 28143 33917 32374
intro 33918
gen 33919
mp 33899 33907 33920
gen 33921
mp 16 33896 33922
intro 33923
+ 6 193
s 32357
= 33925 33926
imp 10 33927
all 33928
+ 193 0
= 33930 28200
ind 10
+ 6 0
= 33933 1
subst 32544 1 14986 33857 32566
add0 193
law 33936
subst 33934 193 28200 33935 33937
mp 33931 33932 33938
+ 168 6
= 33940 1
s 7
s 28149
= 33943 1
s 9
s 582
= 33946 193
refl 33945
law 33948
subst 33947 9 32357 32377 33949
= 33943 193
refl 33942
law 33952
subst 33951 7 9 4526 33953
subst 33944 33945 33926 33950 33954
addS 6 1
law 33956
subst 33941 33942 33926 33955 33957
intro 33958
gen 33959
mp 33929 33939 33960
gen 33961
mp 12 33924 33962
intro 33963
+ 0 193
= 33965 193
imp 3 33966
all 33967
= 4569 0
ind 3
mp 33969 33970 4571
+ 0 6
= 33972 1
s 2
s 23099
= 33975 193
refl 33974
law 33977
subst 33976 2 1 4526 33978
addS 0 1
law 33980
subst 33973 33974 193 33979 33981
intro 33982
gen 33983
mp 33968 33971 33984
mp 4 33964 33985"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 5 result12 bodyOk)))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((((∀ n14 : Nat, (((n7 + n14) = n2) → False)) → False) → ((n7 + n10) = n2)) → ((((∀ n14 : Nat, (((n2 + n14) = n7) → False)) → False) → (n10 = 0)) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n7) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n7) → False)) → False) → (n12 = 0)) → ((((∀ n14 : Nat, (((n7 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n7 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n7) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n7) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n7) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n12) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * 0)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 = ((n11 * n12) * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = 0)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n7)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n21 : Nat, ((((Nat.succ n4) + n21) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n14) * n1))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n19) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * n6)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = ((n18 * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n8)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n21 : Nat, ((((Nat.succ n4) + n21) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ n14) * n3))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n19) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * n6)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = ((n18 * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n21 : Nat, ((((Nat.succ n4) + n21) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n14) * n1))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n19) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * (Nat.succ n6))) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * (Nat.succ n6)))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = ((n18 * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n10)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n21 : Nat, ((((Nat.succ n4) + n21) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ n14) * n3))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n19) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * (Nat.succ n6))) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * (Nat.succ n6)))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = ((n18 * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ n6))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ n6)))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 + n8) = ((n10 + n7) + (((Nat.succ n4) * n5) * n11)))))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ n4)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((((((∀ n19 : Nat, (((n12 + n19) = (Nat.succ n4)) → False)) → False) → ((n12 + n15) = (Nat.succ n4))) → ((((∀ n19 : Nat, ((((Nat.succ n4) + n19) = n12) → False)) → False) → (n15 = 0)) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n12) * n1))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ n4)) + n19) = n12) → False)) → False) → (n17 = 0)) → ((((∀ n19 : Nat, (((n12 + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n12 + n19) = (Nat.succ n4)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n4)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n12) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n17) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n6)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n14 = ((n16 * n17) * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ n4)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((((((∀ n19 : Nat, (((n12 + n19) = (Nat.succ n4)) → False)) → False) → ((n12 + n15) = (Nat.succ n4))) → ((((∀ n19 : Nat, ((((Nat.succ n4) + n19) = n12) → False)) → False) → (n15 = 0)) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n12) * n3))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ n4)) + n19) = n12) → False)) → False) → (n17 = 0)) → ((((∀ n19 : Nat, (((n12 + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n12 + n19) = (Nat.succ n4)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n4)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n12) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n17) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n6)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n14 = ((n16 * n17) * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n4) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ n12))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ n12)))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n4) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n7 = (n8 + (((Nat.succ n4) * n5) * n9)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n2)) → (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((∃ n14 : Nat, ((n7 + n14) = n2)) → ((n7 + n10) = n2)) ∧ ((∃ n14 : Nat, ((n2 + n14) = n7)) → (n10 = 0))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n7) * n1))) + n11)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n7)) → (n12 = 0)) ∧ ((∃ n14 : Nat, ((n7 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n7 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n7)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n7) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n7) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n12) = n15))))))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * 0)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * 0))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (n9 = ((n11 * n12) * n13)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (n4 = 0)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n7)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n21 : Nat, (((Nat.succ n4) + n21) = n14)) → (n17 = 0))) ∧ (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n14) * n1))) + n18)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n14)) → (n19 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n19) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * n6)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n6))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (n16 = ((n18 * n19) * n20)))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n8)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n21 : Nat, (((Nat.succ n4) + n21) = n14)) → (n17 = 0))) ∧ (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ n14) * n3))) + n18)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n14)) → (n19 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n19) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * n6)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n6))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (n16 = ((n18 * n19) * n20)))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n21 : Nat, (((Nat.succ n4) + n21) = n14)) → (n17 = 0))) ∧ (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n14) * n1))) + n18)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n14)) → (n19 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n19) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * (Nat.succ n6))) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * (Nat.succ n6)))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (n16 = ((n18 * n19) * n20)))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n10)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n21 : Nat, (((Nat.succ n4) + n21) = n14)) → (n17 = 0))) ∧ (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ n14) * n3))) + n18)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n14)) → (n19 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n19) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * (Nat.succ n6))) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * (Nat.succ n6)))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (n16 = ((n18 * n19) * n20)))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ n6))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ n6)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)))))))) → ((n9 + n8) = ((n10 + n7) + (((Nat.succ n4) * n5) * n11)))))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ n4))) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, ((n12 + n19) = (Nat.succ n4))) → ((n12 + n15) = (Nat.succ n4))) ∧ ((∃ n19 : Nat, (((Nat.succ n4) + n19) = n12)) → (n15 = 0))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n12) * n1))) + n16)))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ n4)) + n19) = n12)) → (n17 = 0)) ∧ ((∃ n19 : Nat, ((n12 + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n12 + n19) = (Nat.succ n4)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n4))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n12)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n17) = n20))))))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n6)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n6))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (n14 = ((n16 * n17) * n18)))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n8)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ n4))) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, ((n12 + n19) = (Nat.succ n4))) → ((n12 + n15) = (Nat.succ n4))) ∧ ((∃ n19 : Nat, (((Nat.succ n4) + n19) = n12)) → (n15 = 0))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n12) * n3))) + n16)))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ n4)) + n19) = n12)) → (n17 = 0)) ∧ ((∃ n19 : Nat, ((n12 + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n12 + n19) = (Nat.succ n4)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n4))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n12)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n17) = n20))))))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n6)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n6))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (n14 = ((n16 * n17) * n18)))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n4)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ n12))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ n12)))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n4) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n14)))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → (n7 = (n8 + (((Nat.succ n4) * n5) * n9)))))))))))))))))) :=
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
