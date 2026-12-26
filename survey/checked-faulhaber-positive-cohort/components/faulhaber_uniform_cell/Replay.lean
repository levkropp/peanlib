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
s 0
v n0
+ 1 2
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
v n1
* 11 14
s 15
= 13 16
imp 17 6
all 18
imp 19 6
v n2
* 2 16
+ 22 11
= 21 23
imp 24 6
all 25
imp 26 6
imp 27 6
imp 20 28
imp 29 6
s 21
+ 31 2
v n17
= 32 33
imp 34 6
all 35
imp 36 6
s 14
+ 38 2
v n3
* 31 40
s 41
= 39 42
imp 43 6
all 44
imp 45 6
v n4
* 2 42
+ 48 14
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
* 31 14
s 57
+ 58 2
s 31
* 60 40
s 61
= 59 62
imp 63 6
all 64
imp 65 6
* 2 62
+ 67 57
= 47 68
imp 69 6
all 70
imp 71 6
imp 72 6
imp 66 73
imp 74 6
imp 56 75
imp 37 76
all 77
all 78
v n7
s 80
+ 81 2
v n15
s 83
* 84 14
s 85
= 82 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 80
= 21 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 79 100
imp 101 6
imp 102 6
imp 30 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
= 32 84
imp 112 6
all 113
imp 114 6
imp 115 76
all 116
all 117
v n13
s 119
s 120
* 121 14
s 122
= 3 123
imp 124 6
all 125
imp 126 6
* 2 123
+ 128 0
= 21 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 127 134
imp 135 6
imp 136 6
imp 118 137
imp 138 6
imp 139 6
imp 30 140
imp 141 6
imp 142 6
all 143
imp 144 6
imp 145 6
all 146
imp 147 6
= 40 10
= 21 10
imp 149 150
+ 11 2
= 152 47
imp 153 6
all 154
imp 155 6
v n5
= 39 157
imp 158 6
all 159
imp 160 6
* 47 40
+ 162 2
= 163 157
imp 164 6
imp 161 165
imp 166 6
imp 167 6
all 168
imp 169 6
imp 156 170
imp 171 6
imp 151 172
imp 173 6
v n12
s 175
+ 176 2
v n11
= 177 178
imp 179 6
all 180
imp 181 6
= 14 10
imp 182 183
+ 178 2
= 185 175
imp 186 6
all 187
imp 188 6
v n14
+ 190 40
= 191 83
v n20
= 32 193
imp 194 6
all 195
imp 196 6
imp 197 76
all 198
all 199
s 157
+ 201 2
v n18
s 203
* 204 14
s 205
= 202 206
imp 207 6
all 208
imp 209 6
* 2 206
+ 211 157
= 21 212
imp 213 6
all 214
imp 215 6
imp 216 6
imp 210 217
imp 218 6
imp 219 6
imp 200 220
imp 221 6
imp 222 6
imp 30 223
imp 224 6
imp 225 6
all 226
imp 227 6
imp 228 6
all 229
imp 230 6
v n19
= 32 232
imp 233 6
all 234
imp 235 6
imp 236 76
all 237
all 238
s 47
+ 240 2
s 33
* 242 14
s 243
= 241 244
imp 245 6
all 246
imp 247 6
* 2 244
+ 249 47
= 21 250
imp 251 6
all 252
imp 253 6
imp 254 6
imp 248 255
imp 256 6
imp 257 6
imp 239 258
imp 259 6
imp 260 6
imp 30 261
imp 262 6
imp 263 6
all 264
imp 265 6
imp 266 6
all 267
imp 268 6
= 32 4
imp 270 6
all 271
imp 272 6
imp 273 76
all 274
all 275
s 40
+ 277 2
* 1 14
s 279
= 278 280
imp 281 6
all 282
imp 283 6
* 2 280
+ 285 40
= 21 286
imp 287 6
all 288
imp 289 6
imp 290 6
imp 284 291
imp 292 6
imp 293 6
imp 276 294
imp 295 6
imp 296 6
imp 30 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 302 6
all 303
imp 304 6
* 14 2
* 306 157
= 307 21
imp 308 6
imp 305 309
imp 310 6
imp 311 6
imp 269 312
imp 313 6
imp 314 6
imp 231 315
imp 316 6
imp 317 6
imp 192 318
imp 319 6
imp 320 6
all 321
imp 322 6
imp 323 6
all 324
imp 325 6
imp 326 6
all 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 189 332
imp 333 6
imp 184 334
imp 335 6
s 178
* 337 190
s 338
= 39 339
imp 340 6
all 341
imp 342 6
* 2 339
+ 344 14
= 83 345
imp 346 6
all 347
imp 348 6
imp 349 6
imp 343 350
imp 351 6
v n9
* 21 14
* 354 2
= 353 355
imp 356 6
imp 352 357
imp 358 6
imp 359 6
imp 336 360
imp 361 6
imp 362 6
imp 174 363
imp 364 6
imp 365 6
imp 148 366
imp 367 6
imp 368 6
imp 111 369
imp 370 6
imp 371 6
all 372
imp 373 6
imp 374 6
all 375
imp 376 6
imp 377 6
all 378
imp 379 6
imp 380 6
all 381
imp 382 6
imp 383 6
all 384
imp 385 6
= 32 175
imp 387 6
all 388
imp 389 6
imp 390 76
all 391
all 392
v n10
s 394
* 395 14
s 396
= 3 397
imp 398 6
all 399
imp 400 6
* 2 397
+ 402 0
= 21 403
imp 404 6
all 405
imp 406 6
imp 407 6
imp 401 408
imp 409 6
imp 410 6
imp 393 411
imp 412 6
imp 413 6
imp 30 414
imp 415 6
imp 416 6
all 417
imp 418 6
imp 419 6
all 420
imp 421 6
= 32 395
imp 423 6
all 424
imp 425 6
imp 426 76
all 427
all 428
s 4
s 430
* 431 14
s 432
= 202 433
imp 434 6
all 435
imp 436 6
* 2 433
+ 438 157
= 21 439
imp 440 6
all 441
imp 442 6
imp 443 6
imp 437 444
imp 445 6
imp 446 6
imp 429 447
imp 448 6
imp 449 6
imp 30 450
imp 451 6
imp 452 6
all 453
imp 454 6
imp 455 6
all 456
imp 457 6
= 82 0
imp 459 6
all 460
imp 461 6
imp 462 183
+ 0 2
= 464 80
imp 465 6
all 466
imp 467 6
+ 353 40
= 469 394
= 32 83
imp 471 6
all 472
imp 473 6
imp 474 76
all 475
all 476
* 120 14
s 478
= 202 479
imp 480 6
all 481
imp 482 6
* 2 479
+ 484 157
= 21 485
imp 486 6
all 487
imp 488 6
imp 489 6
imp 483 490
imp 491 6
imp 492 6
imp 477 493
imp 494 6
imp 495 6
imp 30 496
imp 497 6
imp 498 6
all 499
imp 500 6
imp 501 6
all 502
imp 503 6
= 32 190
imp 505 6
all 506
imp 507 6
imp 508 76
all 509
all 510
* 176 14
s 512
= 241 513
imp 514 6
all 515
imp 516 6
* 2 513
+ 518 47
= 21 519
imp 520 6
all 521
imp 522 6
imp 523 6
imp 517 524
imp 525 6
imp 526 6
imp 511 527
imp 528 6
imp 529 6
imp 30 530
imp 531 6
imp 532 6
all 533
imp 534 6
imp 535 6
all 536
imp 537 6
imp 538 312
imp 539 6
imp 540 6
imp 504 541
imp 542 6
imp 543 6
imp 470 544
imp 545 6
imp 546 6
all 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 468 558
imp 559 6
imp 463 560
imp 561 6
* 1 353
s 563
= 39 564
imp 565 6
all 566
imp 567 6
* 2 564
+ 569 14
= 394 570
imp 571 6
all 572
imp 573 6
imp 574 6
imp 568 575
imp 576 6
* 47 21
* 40 14
* 579 2
= 578 580
imp 577 581
imp 562 582
imp 458 583
imp 422 584
imp 386 585
imp 9 586
all 587
all 588
all 589
all 590
all 591
all 592
all 593
all 594
all 595
all 596
= 241 4
imp 598 6
all 599
imp 600 6
= 32 394
imp 602 6
all 603
imp 604 6
* 31 4
s 606
= 39 607
imp 608 6
all 609
imp 610 6
* 2 607
+ 612 14
= 353 613
imp 614 6
all 615
imp 616 6
imp 617 6
imp 611 618
imp 619 6
= 82 244
imp 621 6
all 622
imp 623 6
+ 249 80
= 21 625
imp 626 6
all 627
imp 628 6
imp 629 6
imp 624 630
imp 631 6
imp 632 6
imp 239 633
imp 634 6
imp 635 6
imp 30 636
imp 637 6
imp 638 6
all 639
imp 640 6
imp 641 6
all 642
imp 643 6
= 32 337
imp 645 6
all 646
imp 647 6
imp 648 76
all 649
all 650
s 353
s 652
* 653 14
s 654
= 3 655
imp 656 6
all 657
imp 658 6
* 2 655
+ 660 0
= 21 661
imp 662 6
all 663
imp 664 6
imp 665 6
imp 659 666
imp 667 6
imp 668 6
imp 651 669
imp 670 6
imp 671 6
imp 30 672
imp 673 6
imp 674 6
all 675
imp 676 6
imp 677 6
all 678
imp 679 6
= 82 80
imp 681 6
all 682
imp 683 6
imp 684 183
+ 80 2
= 686 80
imp 687 6
all 688
imp 689 6
+ 394 40
= 691 394
= 241 479
imp 693 6
all 694
imp 695 6
+ 484 47
= 21 697
imp 698 6
all 699
imp 700 6
imp 701 6
imp 696 702
imp 703 6
imp 704 6
imp 477 705
imp 706 6
imp 707 6
imp 30 708
imp 709 6
imp 710 6
all 711
imp 712 6
imp 713 6
all 714
imp 715 6
imp 716 312
imp 717 6
imp 718 6
imp 504 719
imp 720 6
imp 721 6
imp 692 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
all 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
imp 690 736
imp 737 6
imp 685 738
imp 739 6
v n16
* 81 741
s 742
= 39 743
imp 744 6
all 745
imp 746 6
* 2 743
+ 748 14
= 33 749
imp 750 6
all 751
imp 752 6
imp 753 6
imp 747 754
imp 755 6
= 157 355
imp 757 6
imp 756 758
imp 759 6
imp 760 6
imp 740 761
imp 762 6
imp 763 6
imp 174 764
imp 765 6
imp 766 6
imp 680 767
imp 768 6
imp 769 6
imp 644 770
imp 771 6
imp 772 6
all 773
imp 774 6
imp 775 6
all 776
imp 777 6
imp 778 6
all 779
imp 780 6
imp 781 6
all 782
imp 783 6
imp 784 6
all 785
imp 786 6
imp 620 787
imp 605 788
all 789
all 790
= 278 397
imp 792 6
all 793
imp 794 6
+ 402 40
= 21 796
imp 797 6
all 798
imp 799 6
imp 800 6
imp 795 801
imp 802 6
imp 803 6
imp 393 804
imp 805 6
imp 806 6
imp 30 807
imp 808 6
imp 809 6
all 810
imp 811 6
imp 812 6
all 813
imp 814 6
* 1 4
s 816
= 32 817
imp 818 6
all 819
imp 820 6
* 2 817
+ 822 21
= 353 823
imp 824 6
all 825
imp 826 6
imp 827 6
imp 821 828
imp 829 6
= 2 10
imp 462 831
* 306 47
= 833 21
imp 834 6
imp 305 835
imp 836 6
imp 837 6
imp 538 838
imp 839 6
imp 840 6
imp 504 841
imp 842 6
imp 843 6
imp 470 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 855 6
all 856
imp 857 6
imp 468 858
imp 859 6
imp 832 860
imp 861 6
= 47 306
imp 863 6
imp 862 864
imp 865 6
imp 866 6
imp 830 867
imp 868 6
imp 869 6
all 870
imp 871 6
imp 872 6
all 873
imp 874 6
= 32 120
imp 876 6
all 877
imp 878 6
imp 879 76
all 880
all 881
s 337
* 883 14
s 884
= 3 885
imp 886 6
all 887
imp 888 6
* 2 885
+ 890 0
= 21 891
imp 892 6
all 893
imp 894 6
imp 895 6
imp 889 896
imp 897 6
imp 898 6
imp 882 899
imp 900 6
imp 901 6
imp 30 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 907 6
all 908
imp 909 6
+ 395 2
= 911 353
imp 912 6
all 913
imp 914 6
imp 915 183
+ 353 2
= 917 394
imp 918 6
all 919
imp 920 6
+ 175 40
= 922 119
= 32 203
imp 924 6
all 925
imp 926 6
imp 927 76
all 928
all 929
s 741
* 931 14
s 932
= 202 933
imp 934 6
all 935
imp 936 6
* 2 933
+ 938 157
= 21 939
imp 940 6
all 941
imp 942 6
imp 943 6
imp 937 944
imp 945 6
imp 946 6
imp 930 947
imp 948 6
imp 949 6
imp 30 950
imp 951 6
imp 952 6
all 953
imp 954 6
imp 955 6
all 956
imp 957 6
= 241 86
imp 959 6
all 960
imp 961 6
+ 91 47
= 21 963
imp 964 6
all 965
imp 966 6
imp 967 6
imp 962 968
imp 969 6
imp 970 6
imp 79 971
imp 972 6
imp 973 6
imp 30 974
imp 975 6
imp 976 6
all 977
imp 978 6
imp 979 6
all 980
imp 981 6
imp 982 312
imp 983 6
imp 984 6
imp 958 985
imp 986 6
imp 987 6
imp 923 988
imp 989 6
imp 990 6
all 991
imp 992 6
imp 993 6
all 994
imp 995 6
imp 996 6
all 997
imp 998 6
imp 999 6
all 1000
imp 1001 6
imp 921 1002
imp 1003 6
imp 916 1004
imp 1005 6
* 652 190
s 1007
= 39 1008
imp 1009 6
all 1010
imp 1011 6
* 2 1008
+ 1013 14
= 83 1014
imp 1015 6
all 1016
imp 1017 6
imp 1018 6
imp 1012 1019
imp 1020 6
= 0 355
imp 1022 6
imp 1021 1023
imp 1024 6
imp 1025 6
imp 1006 1026
imp 1027 6
imp 1028 6
imp 174 1029
imp 1030 6
imp 1031 6
imp 910 1032
imp 1033 6
imp 1034 6
imp 111 1035
imp 1036 6
imp 1037 6
all 1038
imp 1039 6
imp 1040 6
all 1041
imp 1042 6
imp 1043 6
all 1044
imp 1045 6
imp 1046 6
all 1047
imp 1048 6
imp 1049 6
all 1050
imp 1051 6
= 21 14
imp 1052 1053
imp 875 1054
imp 815 1055
imp 791 1056
imp 601 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
imp 597 1068"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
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
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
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
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
+ 844 1
= 2043 761
imp 2044 89
all 2045
imp 2046 89
v n17
= 169 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 286
all 2053
all 2054
s 1111
* 2056 5
s 2057
= 1097 2058
imp 2059 89
all 2060
imp 2061 89
* 1 2058
+ 2063 590
= 17 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 2062 2069
imp 2070 89
imp 2071 89
imp 2055 2072
imp 2073 89
imp 2074 89
imp 247 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
= 169 2056
imp 2084 89
all 2085
imp 2086 89
imp 2087 286
all 2088
all 2089
s 1120
* 2091 5
s 2092
= 2043 2093
imp 2094 89
all 2095
imp 2096 89
* 1 2093
+ 2098 583
= 17 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2097 2104
imp 2105 89
imp 2106 89
imp 2090 2107
imp 2108 89
imp 2109 89
imp 247 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
= 112 0
= 17 0
imp 2119 2120
= 7 435
imp 2122 89
all 2123
imp 2124 89
* 127 112
+ 2126 1
= 2127 435
imp 2128 89
imp 2125 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 430 2134
imp 2135 89
imp 2121 2136
imp 2137 89
+ 1157 1
= 2139 1035
imp 2140 89
all 2141
imp 2142 89
imp 2143 1461
+ 1035 1
= 2145 1156
imp 2146 89
all 2147
imp 2148 89
+ 1148 112
= 2150 1111
v n20
= 169 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 286
all 2157
all 2158
v n18
s 2160
* 2161 5
s 2162
= 902 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 435
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
imp 2176 89
imp 2159 2177
imp 2178 89
imp 2179 89
imp 247 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
v n19
= 169 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 286
all 2194
all 2195
s 2048
* 2197 5
s 2198
= 633 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 127
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
imp 2212 89
imp 2196 2213
imp 2214 89
imp 2215 89
imp 247 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 1544
imp 2225 89
imp 2226 89
imp 2188 2227
imp 2228 89
imp 2229 89
imp 2151 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2149 2244
imp 2245 89
imp 2144 2246
imp 2247 89
* 1476 1148
s 2249
= 7 2250
imp 2251 89
all 2252
imp 2253 89
* 1 2250
+ 2255 5
= 1111 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2254 2261
imp 2262 89
= 794 82
imp 2264 89
imp 2263 2265
imp 2266 89
imp 2267 89
imp 2248 2268
imp 2269 89
imp 2270 89
imp 2138 2271
imp 2272 89
imp 2273 89
imp 2118 2274
imp 2275 89
imp 2276 89
imp 2083 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
= 2043 1513
imp 2295 89
all 2296
imp 2297 89
+ 1518 583
= 17 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2298 2304
imp 2305 89
imp 2306 89
imp 1510 2307
imp 2308 89
imp 2309 89
imp 247 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
= 169 1511
imp 2319 89
all 2320
imp 2321 89
imp 2322 286
all 2323
all 2324
s 903
* 2326 5
s 2327
= 902 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 435
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
imp 2325 2342
imp 2343 89
imp 2344 89
imp 247 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 1101 1461
imp 1184 1544
imp 2355 89
imp 2356 89
imp 1147 2357
imp 2358 89
imp 2359 89
imp 1110 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 1108 2374
imp 2375 89
imp 2354 2376
imp 2377 89
* 844 794
s 2379
= 7 2380
imp 2381 89
all 2382
imp 2383 89
* 1 2380
+ 2385 5
= 894 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
* 148 1
= 146 2394
imp 2393 2395
imp 2378 2396
imp 2353 2397
imp 2318 2398
imp 2294 2399
imp 2047 2400
all 2401
all 2402
all 2403
all 2404
all 2405
all 2406
all 2407
all 2408
all 2409
all 2410
imp 2411 2411
= 169 17
imp 2413 89
all 2414
imp 2415 89
imp 2416 191
= 25 17
imp 2418 89
all 2419
imp 2420 89
= 1033 435
imp 930 1735
imp 2423 89
imp 2424 89
imp 2422 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2421 2439
imp 2440 89
imp 2417 2441
imp 2442 89
imp 2443 1342
all 2444
all 2445
* 844 761
s 2447
= 169 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 17
= 794 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
imp 1101 191
imp 1184 1618
imp 2463 89
imp 2464 89
imp 1147 2465
imp 2466 89
imp 2467 89
imp 1110 2468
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
imp 2479 89
all 2480
imp 2481 89
imp 1108 2482
imp 2483 89
imp 2462 2484
imp 2485 89
= 127 59
imp 2487 89
imp 2486 2488
imp 2489 89
imp 2490 89
imp 2461 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
hyp
= 112 17
= 127 112
= 736 1923
imp 2502 89
all 2503
imp 2504 89
+ 1928 112
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
imp 2513 89
imp 1920 2514
imp 2515 89
imp 2516 89
imp 247 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
spec 888 634 2499
= 435 127
+ 903 1
= 2530 761
imp 2531 89
all 2532
imp 2533 89
imp 2534 191
+ 761 1
= 2536 761
imp 2537 89
all 2538
imp 2539 89
+ 1035 112
= 2541 1035
v n16
= 169 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 286
all 2548
all 2549
s 1148
* 2551 5
s 2552
= 902 2553
imp 2554 89
all 2555
imp 2556 89
* 1 2553
+ 2558 435
= 17 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2557 2564
imp 2565 89
imp 2566 89
imp 2550 2567
imp 2568 89
imp 2569 89
imp 247 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
= 633 2553
imp 2579 89
all 2580
imp 2581 89
+ 2558 127
= 17 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
imp 2550 2591
imp 2592 89
imp 2593 89
imp 247 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 1618
imp 2603 89
imp 2604 89
imp 2578 2605
imp 2606 89
imp 2607 89
imp 2542 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2540 2622
imp 2623 89
imp 2535 2624
imp 2625 89
imp 2626 89
all 2627
+ 1043 1
= 2629 17
imp 2630 89
all 2631
imp 2632 89
imp 2633 191
= 25 794
imp 2635 89
all 2636
imp 2637 89
= 1033 1156
= 902 2058
imp 2640 89
all 2641
imp 2642 89
+ 2063 435
= 17 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2643 2649
imp 2650 89
imp 2651 89
imp 2055 2652
imp 2653 89
imp 2654 89
imp 247 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 1735
imp 2664 89
imp 2665 89
imp 2639 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2638 2680
imp 2681 89
imp 2634 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
spec 2041 583 2499
spec 2687 583 2688
= 583 435
* 1043 1148
s 2691
= 7 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 5
= 1111 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 89
all 2706
* 168 1111
s 2708
= 7 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 5
= 2543 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
= 2048 259
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 257 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
all 2735
spec 406 1119 2499
spec 2736 1156 2737
spec 2725 590 2738
= 590 583
= 112 193
imp 2741 89
all 2742
imp 2120 89
spec 198 17 2499
= 0 17
= 0 1
imp 2747 89
imp 315 2748
spec 189 0 2499
spec 2749 17 2750
= 169 2551
imp 2752 89
all 2753
imp 2754 89
imp 2755 286
all 2756
all 2757
s 1157
* 2759 5
s 2760
= 736 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 112
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
imp 2774 89
imp 2758 2775
imp 2776 89
imp 2777 89
imp 247 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 315
spec 1726 903 2499
spec 2787 17 2788
mp 1685 2789 2499
mp 564 2751 2790
= 1 112
refl 17
law 2793
subst 2792 17 0 2499 2794
mp 2746 2791 2795
intro 2796
mp 2744 2745 2797
= 761 590
* 761 193
* 590 193
= 2800 2801
* 794 193
= 2803 2800
= 794 761
imp 2804 2805
* 894 193
= 2807 221
= 894 5
imp 2808 2809
all 2810
spec 229 761 2499
spec 2811 590 2812
spec 2806 1 2813
* 794 1
* 761 1
= 2815 2816
* 794 127
= 2818 1
* 435 127
* 2820 112
* 590 112
* 583 435
* 2823 127
= 2824 1
* 435 112
* 2826 127
* 583 127
* 2828 435
= 2829 1
* 583 5
* 2831 127
* 590 17
* 2833 435
= 2834 1
* 2828 5
* 761 127
= 1 2837
* 1511 1111
s 2839
= 169 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 17
= 2543 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
+ 1476 1
= 2854 894
imp 2855 89
all 2856
imp 2857 89
imp 2858 1102
+ 894 1
= 2860 1035
imp 2861 89
all 2862
imp 2863 89
+ 1119 112
= 2865 1148
= 902 2199
imp 2867 89
all 2868
imp 2869 89
+ 2204 435
= 17 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2870 2876
imp 2877 89
imp 2878 89
imp 2196 2879
imp 2880 89
imp 2881 89
imp 247 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
= 169 2160
imp 2891 89
all 2892
imp 2893 89
imp 2894 286
all 2895
all 2896
s 2543
* 2898 5
s 2899
= 633 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 127
= 17 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
imp 2913 89
imp 2897 2914
imp 2915 89
imp 2916 89
imp 247 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 1190
imp 2926 89
imp 2927 89
imp 2890 2928
imp 2929 89
imp 2930 89
imp 2866 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2864 2945
imp 2946 89
imp 2859 2947
imp 2948 89
= 2043 2761
imp 2950 89
all 2951
imp 2952 89
+ 2766 583
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2953 2959
imp 2960 89
imp 2961 89
imp 2758 2962
imp 2963 89
imp 2964 89
imp 247 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
= 2629 2900
imp 2974 89
all 2975
imp 2976 89
+ 2905 794
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 89
imp 2897 2986
imp 2987 89
imp 2988 89
imp 247 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
v n23
= 169 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 286
all 3003
all 3004
v n21
s 3006
* 3007 5
s 3008
= 1097 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 590
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
imp 3022 89
imp 3005 3023
imp 3024 89
imp 3025 89
imp 247 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
s 2189
= 169 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 286
all 3040
all 3041
s 2197
* 3043 5
s 3044
= 2043 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 583
= 17 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
imp 3058 89
imp 3042 3059
imp 3060 89
imp 3061 89
imp 247 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
+ 2898 1
= 3071 1111
imp 3072 89
all 3073
imp 3074 89
imp 3075 1461
+ 1111 1
= 3077 2543
imp 3078 89
all 3079
imp 3080 89
+ 2160 112
= 3082 2189
v n24
= 169 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 286
all 3089
all 3090
v n22
s 3092
* 3093 5
s 3094
= 902 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 435
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
imp 3108 89
imp 3091 3109
imp 3110 89
imp 3111 89
imp 247 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
= 633 3009
imp 3121 89
all 3122
imp 3123 89
+ 3014 127
= 17 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3124 3130
imp 3131 89
imp 3132 89
imp 3005 3133
imp 3134 89
imp 3135 89
imp 247 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 1544
imp 3145 89
imp 3146 89
imp 3120 3147
imp 3148 89
imp 3149 89
imp 3083 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3081 3164
imp 3165 89
imp 3076 3166
imp 3167 89
* 2056 2152
s 3169
= 7 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 5
= 3006 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
= 1156 82
imp 3184 89
imp 3183 3185
imp 3186 89
imp 3187 89
imp 3168 3188
imp 3189 89
imp 3190 89
imp 2138 3191
imp 3192 89
imp 3193 89
imp 3070 3194
imp 3195 89
imp 3196 89
imp 3034 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
+ 1511 1
= 3215 1148
imp 3216 89
all 3217
imp 3218 89
= 2854 1111
imp 3220 89
all 3221
imp 3222 89
= 1097 3095
imp 3224 89
all 3225
imp 3226 89
+ 3100 590
= 17 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3227 3233
imp 3234 89
imp 3235 89
imp 3091 3236
imp 3237 89
imp 3238 89
imp 247 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
s 2152
= 169 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 286
all 3253
all 3254
s 2161
* 3256 5
s 3257
= 2043 3258
imp 3259 89
all 3260
imp 3261 89
* 1 3258
+ 3263 583
= 17 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3262 3269
imp 3270 89
imp 3271 89
imp 3255 3272
imp 3273 89
imp 3274 89
imp 247 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
+ 2197 1
= 3284 2543
imp 3285 89
all 3286
imp 3287 89
imp 3288 1461
+ 2543 1
= 3290 2048
imp 3291 89
all 3292
imp 3293 89
+ 2189 112
= 3295 2152
v n25
= 169 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 286
all 3302
all 3303
s 2998
* 3305 5
s 3306
= 902 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 435
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 89
imp 3304 3321
imp 3322 89
imp 3323 89
imp 247 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
= 633 3095
imp 3333 89
all 3334
imp 3335 89
+ 3100 127
= 17 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3336 3342
imp 3343 89
imp 3344 89
imp 3091 3345
imp 3346 89
imp 3347 89
imp 247 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 1544
imp 3357 89
imp 3358 89
imp 3332 3359
imp 3360 89
imp 3361 89
imp 3296 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3294 3376
imp 3377 89
imp 3289 3378
imp 3379 89
* 2898 3006
s 3381
= 7 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 5
= 3092 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
= 1119 82
imp 3396 89
imp 3395 3397
imp 3398 89
imp 3399 89
imp 3380 3400
imp 3401 89
imp 3402 89
imp 2138 3403
imp 3404 89
imp 3405 89
imp 3283 3406
imp 3407 89
imp 3408 89
imp 3247 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
= 3215 2199
imp 3427 89
all 3428
imp 3429 89
+ 2204 894
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
imp 3438 89
imp 2196 3439
imp 3440 89
imp 3441 89
imp 247 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
= 1097 2093
imp 3451 89
all 3452
imp 3453 89
+ 2098 590
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 3462 89
imp 2090 3463
imp 3464 89
imp 3465 89
imp 247 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
= 435 0
imp 2143 3475
* 59 794
= 3477 17
imp 3478 89
imp 999 3479
imp 3480 89
imp 3481 89
imp 2224 3482
imp 3483 89
imp 3484 89
imp 2188 3485
imp 3486 89
imp 3487 89
imp 2151 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 2149 3502
imp 3503 89
imp 3476 3504
imp 3505 89
* 1476 2543
s 3507
= 7 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 5
= 2048 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
* 590 435
* 3522 1
= 2837 3523
imp 3521 3524
imp 3506 3525
imp 3474 3526
imp 3450 3527
imp 3426 3528
imp 3223 3529
= 2139 2543
imp 3531 89
all 3532
imp 3533 89
= 1097 3307
imp 3535 89
all 3536
imp 3537 89
+ 3312 590
= 17 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3538 3544
imp 3545 89
imp 3546 89
imp 3304 3547
imp 3548 89
imp 3549 89
imp 247 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
= 169 3007
imp 3559 89
all 3560
imp 3561 89
imp 3562 286
all 3563
all 3564
s 3035
* 3566 5
s 3567
= 2043 3568
imp 3569 89
all 3570
imp 3571 89
* 1 3568
+ 3573 583
= 17 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3572 3579
imp 3580 89
imp 3581 89
imp 3565 3582
imp 3583 89
imp 3584 89
imp 247 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
+ 2161 1
= 3594 2048
imp 3595 89
all 3596
imp 3597 89
imp 3598 1461
+ 2048 1
= 3600 2160
imp 3601 89
all 3602
imp 3603 89
+ 2152 112
= 3605 3006
v n26
= 169 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 286
all 3612
all 3613
s 3084
* 3615 5
s 3616
= 902 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 435
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
imp 3630 89
imp 3614 3631
imp 3632 89
imp 3633 89
imp 247 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 633 3307
imp 3643 89
all 3644
imp 3645 89
+ 3312 127
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3646 3652
imp 3653 89
imp 3654 89
imp 3304 3655
imp 3656 89
imp 3657 89
imp 247 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 1544
imp 3667 89
imp 3668 89
imp 3642 3669
imp 3670 89
imp 3671 89
imp 3606 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3604 3686
imp 3687 89
imp 3599 3688
imp 3689 89
* 2197 3092
s 3691
= 7 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 5
= 2998 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
= 1148 82
imp 3706 89
imp 3705 3707
imp 3708 89
imp 3709 89
imp 3690 3710
imp 3711 89
imp 3712 89
imp 2138 3713
imp 3714 89
imp 3715 89
imp 3593 3716
imp 3717 89
imp 3718 89
imp 3558 3719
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
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
= 2854 2163
imp 3737 89
all 3738
imp 3739 89
+ 2168 1035
= 17 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3740 3746
imp 3747 89
imp 3748 89
imp 2159 3749
imp 3750 89
imp 3751 89
imp 247 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
= 169 2898
imp 3761 89
all 3762
imp 3763 89
imp 3764 286
all 3765
all 3766
s 2551
* 3768 5
s 3769
= 2530 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 761
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
imp 3783 89
imp 3767 3784
imp 3785 89
imp 3786 89
imp 247 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
+ 1120 1
= 3796 1156
imp 3797 89
all 3798
imp 3799 89
imp 3800 1461
+ 1156 1
= 3802 1119
imp 3803 89
all 3804
imp 3805 89
+ 1111 112
= 3807 2543
= 169 3006
imp 3809 89
all 3810
imp 3811 89
imp 3812 286
all 3813
all 3814
* 3035 5
s 3816
= 902 3817
imp 3818 89
all 3819
imp 3820 89
* 1 3817
+ 3822 435
= 17 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
imp 3830 89
imp 3815 3831
imp 3832 89
imp 3833 89
imp 247 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
= 633 2163
imp 3843 89
all 3844
imp 3845 89
+ 2168 127
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
imp 3854 89
imp 2159 3855
imp 3856 89
imp 3857 89
imp 247 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 1544
imp 3867 89
imp 3868 89
imp 3842 3869
imp 3870 89
imp 3871 89
imp 3808 3872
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
imp 3806 3886
imp 3887 89
imp 3801 3888
imp 3889 89
* 1157 2048
s 3891
= 7 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 5
= 2160 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
* 794 435
* 761 5
* 3907 1
= 3906 3908
imp 3905 3909
imp 3890 3910
imp 3795 3911
imp 3760 3912
imp 3736 3913
imp 3534 3914
all 3915
= 3796 2048
imp 3917 89
all 3918
imp 3919 89
= 1097 3617
imp 3921 89
all 3922
imp 3923 89
+ 3622 590
= 17 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3924 3930
imp 3931 89
imp 3932 89
imp 3614 3933
imp 3934 89
imp 3935 89
imp 247 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
= 169 3093
imp 3945 89
all 3946
imp 3947 89
imp 3948 286
all 3949
all 3950
s 3248
* 3952 5
s 3953
= 2043 3954
imp 3955 89
all 3956
imp 3957 89
* 1 3954
+ 3959 583
= 17 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3958 3965
imp 3966 89
imp 3967 89
imp 3951 3968
imp 3969 89
imp 3970 89
imp 247 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
+ 3035 1
= 3980 2160
imp 3981 89
all 3982
imp 3983 89
imp 3984 1461
+ 2160 1
= 3986 2189
imp 3987 89
all 3988
imp 3989 89
+ 3006 112
= 3991 3092
v n27
= 169 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 286
all 3998
all 3999
s 3297
* 4001 5
s 4002
= 902 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 435
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
imp 4016 89
imp 4000 4017
imp 4018 89
imp 4019 89
imp 247 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
= 633 3617
imp 4029 89
all 4030
imp 4031 89
+ 3622 127
= 17 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
imp 4040 89
imp 3614 4041
imp 4042 89
imp 4043 89
imp 247 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 1544
imp 4053 89
imp 4054 89
imp 4028 4055
imp 4056 89
imp 4057 89
imp 3992 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 3990 4072
imp 4073 89
imp 3985 4074
imp 4075 89
* 2161 2998
s 4077
= 7 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 5
= 3084 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
= 1111 82
imp 4092 89
imp 4091 4093
imp 4094 89
imp 4095 89
imp 4076 4096
imp 4097 89
imp 4098 89
imp 2138 4099
imp 4100 89
imp 4101 89
imp 3979 4102
imp 4103 89
imp 4104 89
imp 3944 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
= 2139 3817
imp 4123 89
all 4124
imp 4125 89
+ 3822 1156
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4126 4132
imp 4133 89
imp 4134 89
imp 3815 4135
imp 4136 89
imp 4137 89
imp 247 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
= 169 2197
imp 4147 89
all 4148
imp 4149 89
imp 4150 286
all 4151
all 4152
s 2056
* 4154 5
s 4155
= 902 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 435
= 17 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
imp 4169 89
imp 4153 4170
imp 4171 89
imp 4172 89
imp 247 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
+ 2551 1
= 4182 1119
imp 4183 89
all 4184
imp 4185 89
imp 4186 1461
+ 1119 1
= 4188 1148
imp 4189 89
all 4190
imp 4191 89
+ 2543 112
= 4193 2048
= 169 3092
imp 4195 89
all 4196
imp 4197 89
imp 4198 286
all 4199
all 4200
* 3248 5
s 4202
= 902 4203
imp 4204 89
all 4205
imp 4206 89
* 1 4203
+ 4208 435
= 17 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
imp 4216 89
imp 4201 4217
imp 4218 89
imp 4219 89
imp 247 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
= 633 3817
imp 4229 89
all 4230
imp 4231 89
+ 3822 127
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 3815 4241
imp 4242 89
imp 4243 89
imp 247 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 1544
imp 4253 89
imp 4254 89
imp 4228 4255
imp 4256 89
imp 4257 89
imp 4194 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4192 4272
imp 4273 89
imp 4187 4274
imp 4275 89
* 1120 2160
s 4277
= 7 4278
imp 4279 89
all 4280
imp 4281 89
* 1 4278
+ 4283 5
= 2189 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
* 894 17
* 794 5
* 4293 1
= 4292 4294
imp 4291 4295
imp 4276 4296
imp 4181 4297
imp 4146 4298
imp 4122 4299
imp 3920 4300
all 4301
all 4302
= 4182 2160
imp 4304 89
all 4305
imp 4306 89
= 1097 4003
imp 4308 89
all 4309
imp 4310 89
+ 4008 590
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 4319 89
imp 4000 4320
imp 4321 89
imp 4322 89
imp 247 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
= 169 3305
imp 4332 89
all 4333
imp 4334 89
imp 4335 286
all 4336
all 4337
s 3007
* 4339 5
s 4340
= 2043 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 583
= 17 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
imp 4354 89
imp 4338 4355
imp 4356 89
imp 4357 89
imp 247 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
+ 3248 1
= 4367 2189
imp 4368 89
all 4369
imp 4370 89
imp 4371 1461
+ 2189 1
= 4373 2152
imp 4374 89
all 4375
imp 4376 89
+ 3092 112
= 4378 2998
v n28
= 169 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 286
all 4385
all 4386
s 3607
* 4388 5
s 4389
= 902 4390
imp 4391 89
all 4392
imp 4393 89
* 1 4390
+ 4395 435
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4394 4401
imp 4402 89
imp 4403 89
imp 4387 4404
imp 4405 89
imp 4406 89
imp 247 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
= 633 4003
imp 4416 89
all 4417
imp 4418 89
+ 4008 127
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
imp 4427 89
imp 4000 4428
imp 4429 89
imp 4430 89
imp 247 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 1544
imp 4440 89
imp 4441 89
imp 4415 4442
imp 4443 89
imp 4444 89
imp 4379 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4377 4459
imp 4460 89
imp 4372 4461
imp 4462 89
* 3035 3084
s 4464
= 7 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 5
= 3297 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
= 2543 82
imp 4479 89
imp 4478 4480
imp 4481 89
imp 4482 89
imp 4463 4483
imp 4484 89
imp 4485 89
imp 2138 4486
imp 4487 89
imp 4488 89
imp 4366 4489
imp 4490 89
imp 4491 89
imp 4331 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
= 2043 4203
imp 4510 89
all 4511
imp 4512 89
+ 4208 583
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 4201 4522
imp 4523 89
imp 4524 89
imp 247 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
= 169 2161
imp 4534 89
all 4535
imp 4536 89
imp 4537 286
all 4538
all 4539
s 2898
* 4541 5
s 4542
= 902 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 435
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
imp 4556 89
imp 4540 4557
imp 4558 89
imp 4559 89
imp 247 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
+ 2056 1
= 4569 1148
imp 4570 89
all 4571
imp 4572 89
imp 4573 1461
+ 1148 1
= 4575 1111
imp 4576 89
all 4577
imp 4578 89
+ 2048 112
= 4580 2160
= 902 3009
imp 4582 89
all 4583
imp 4584 89
+ 3014 435
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4585 4591
imp 4592 89
imp 4593 89
imp 3005 4594
imp 4595 89
imp 4596 89
imp 247 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
= 633 4203
imp 4606 89
all 4607
imp 4608 89
+ 4208 127
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 89
imp 4201 4618
imp 4619 89
imp 4620 89
imp 247 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 1544
imp 4630 89
imp 4631 89
imp 4605 4632
imp 4633 89
imp 4634 89
imp 4581 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4579 4649
imp 4650 89
imp 4574 4651
imp 4652 89
* 2551 2189
s 4654
= 7 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 5
= 2152 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
* 1035 17
= 4669 2394
imp 4668 4670
imp 4653 4671
imp 4568 4672
imp 4533 4673
imp 4509 4674
imp 4307 4675
all 4676
all 4677
all 4678
= 4569 2189
imp 4680 89
all 4681
imp 4682 89
= 1097 4390
imp 4684 89
all 4685
imp 4686 89
+ 4395 590
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
imp 4695 89
imp 4387 4696
imp 4697 89
imp 4698 89
imp 247 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
= 169 3615
imp 4708 89
all 4709
imp 4710 89
imp 4711 286
all 4712
all 4713
s 3093
* 4715 5
s 4716
= 2043 4717
imp 4718 89
all 4719
imp 4720 89
* 1 4717
+ 4722 583
= 17 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4721 4728
imp 4729 89
imp 4730 89
imp 4714 4731
imp 4732 89
imp 4733 89
imp 247 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
+ 3007 1
= 4743 2152
imp 4744 89
all 4745
imp 4746 89
imp 4747 1461
+ 2152 1
= 4749 3006
imp 4750 89
all 4751
imp 4752 89
+ 2998 112
= 4754 3084
v n29
= 169 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 286
all 4761
all 4762
s 3993
* 4764 5
s 4765
= 902 4766
imp 4767 89
all 4768
imp 4769 89
* 1 4766
+ 4771 435
= 17 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4770 4777
imp 4778 89
imp 4779 89
imp 4763 4780
imp 4781 89
imp 4782 89
imp 247 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
= 633 4390
imp 4792 89
all 4793
imp 4794 89
+ 4395 127
= 17 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4795 4801
imp 4802 89
imp 4803 89
imp 4387 4804
imp 4805 89
imp 4806 89
imp 247 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 1544
imp 4816 89
imp 4817 89
imp 4791 4818
imp 4819 89
imp 4820 89
imp 4755 4821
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
imp 4753 4835
imp 4836 89
imp 4748 4837
imp 4838 89
* 3248 3297
s 4840
= 7 4841
imp 4842 89
all 4843
imp 4844 89
* 1 4841
+ 4846 5
= 3607 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4845 4852
imp 4853 89
imp 4854 2265
imp 4855 89
imp 4856 89
imp 4839 4857
imp 4858 89
imp 4859 89
imp 2138 4860
imp 4861 89
imp 4862 89
imp 4742 4863
imp 4864 89
imp 4865 89
imp 4707 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
= 2043 3009
imp 4884 89
all 4885
imp 4886 89
+ 3014 583
= 17 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
imp 4895 89
imp 3005 4896
imp 4897 89
imp 4898 89
imp 247 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
= 902 3045
imp 4908 89
all 4909
imp 4910 89
+ 3050 435
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4911 4917
imp 4918 89
imp 4919 89
imp 3042 4920
imp 4921 89
imp 4922 89
imp 247 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 3183 2395
imp 3168 4932
imp 4931 4933
imp 4907 4934
imp 4883 4935
imp 4683 4936
all 4937
all 4938
all 4939
all 4940
= 2043 2152
imp 4942 89
all 4943
imp 4944 89
= 1097 4766
imp 4946 89
all 4947
imp 4948 89
+ 4771 590
= 17 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4949 4955
imp 4956 89
imp 4957 89
imp 4763 4958
imp 4959 89
imp 4960 89
imp 247 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
+ 3093 1
= 4970 1035
imp 4971 89
all 4972
imp 4973 89
imp 4974 1461
= 2145 3092
imp 4976 89
all 4977
imp 4978 89
= 2150 3297
v n30
= 169 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 286
all 4986
all 4987
s 4380
* 4989 5
s 4990
= 902 4991
imp 4992 89
all 4993
imp 4994 89
* 1 4991
+ 4996 435
= 17 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4995 5002
imp 5003 89
imp 5004 89
imp 4988 5005
imp 5006 89
imp 5007 89
imp 247 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 2227
imp 5017 89
imp 5018 89
imp 4980 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 4979 5033
imp 5034 89
imp 4975 5035
imp 5036 89
* 1476 3607
s 5038
= 7 5039
imp 5040 89
all 5041
imp 5042 89
* 1 5039
+ 5044 5
= 3993 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5043 5050
imp 5051 89
imp 5052 2265
imp 5053 89
imp 5054 89
imp 5037 5055
imp 5056 89
imp 5057 89
imp 2138 5058
imp 5059 89
imp 5060 89
imp 2118 5061
imp 5062 89
imp 5063 89
imp 4969 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
= 2043 3095
imp 5082 89
all 5083
imp 5084 89
+ 3100 583
= 17 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 89
imp 3091 5094
imp 5095 89
imp 5096 89
imp 247 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
= 3284 583
imp 5106 89
all 5107
imp 5108 89
imp 5109 1461
= 1104 2048
imp 5111 89
all 5112
imp 5113 89
= 1109 2152
imp 3332 2357
imp 5116 89
imp 5117 89
imp 5115 5118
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
imp 5114 5132
imp 5133 89
imp 5110 5134
imp 5135 89
* 844 3006
s 5137
= 7 5138
imp 5139 89
all 5140
imp 5141 89
* 1 5138
+ 5143 5
= 3092 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5142 5149
imp 5150 89
imp 5151 2395
imp 5136 5152
imp 2353 5153
imp 5105 5154
imp 5081 5155
imp 4945 5156
all 5157
all 5158
all 5159
all 5160
all 5161
= 2043 3006
imp 5163 89
all 5164
imp 5165 89
= 1097 4991
imp 5167 89
all 5168
imp 5169 89
+ 4996 590
= 17 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5170 5176
imp 5177 89
imp 5178 89
imp 4988 5179
imp 5180 89
imp 5181 89
imp 247 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
* 1476 3993
s 5191
= 7 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 5
= 4380 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
imp 5205 2265
imp 5206 89
imp 5207 89
imp 2248 5208
imp 5209 89
imp 5210 89
imp 2138 5211
imp 5212 89
imp 5213 89
imp 2118 5214
imp 5215 89
imp 5216 89
imp 5190 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
= 2043 3307
imp 5235 89
all 5236
imp 5237 89
+ 3312 583
= 17 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5238 5244
imp 5245 89
imp 5246 89
imp 3304 5247
imp 5248 89
imp 5249 89
imp 247 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
* 844 3092
s 5259
= 7 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 5
= 2998 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
imp 5273 2395
imp 2378 5274
imp 2353 5275
imp 5258 5276
imp 5234 5277
imp 5166 5278
all 5279
all 5280
all 5281
all 5282
all 5283
all 5284
* 1476 4380
s 5286
= 7 5287
imp 5288 89
all 5289
imp 5290 89
* 1 5287
+ 5292 5
= 4756 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5291 5298
imp 5299 89
imp 5300 2265
imp 5301 89
imp 5302 89
imp 2248 5303
imp 5304 89
imp 5305 89
imp 2138 5306
imp 5307 89
imp 5308 89
imp 2118 5309
imp 5310 89
imp 5311 89
imp 2083 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
* 844 2998
s 5330
= 7 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 5
= 3084 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
imp 5344 2395
imp 2378 5345
imp 2353 5346
imp 2318 5347
imp 5329 5348
imp 2047 5349
all 5350
all 5351
all 5352
all 5353
all 5354
all 5355
all 5356
= 4981 2256
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 2254 5362
imp 5363 89
imp 5364 2265
imp 5365 89
imp 5366 89
imp 2248 5367
imp 5368 89
imp 5369 89
imp 2138 5370
imp 5371 89
imp 5372 89
imp 2118 5373
imp 5374 89
imp 5375 89
imp 2083 5376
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
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
= 3297 2386
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 2384 5398
imp 5399 89
imp 5400 2395
imp 2378 5401
imp 2353 5402
imp 2318 5403
imp 5393 5404
imp 2047 5405
all 5406
all 5407
all 5408
all 5409
all 5410
all 5411
all 5412
all 5413
mp 2411 2499 2499
spec 2410 1111 5415
spec 5414 1148 5416
spec 5357 1119 5417
spec 5285 894 5418
spec 5162 794 5419
spec 4941 590 5420
spec 4679 583 5421
spec 4303 112 5422
spec 3916 127 5423
spec 3530 5 5424
mp 3219 5425 2499
mp 3214 5426 2499
mp 2997 5427 2499
mp 2973 5428 2499
mp 2949 5429 2499
mp 2853 5430 2499
refl 2822
law 5432
subst 2838 2822 2836 5431 5433
* 127 583
* 5 5435
* 3522 17
= 1 5437
= 5437 1
* 5435 5
* 435 590
* 5441 17
= 5442 1
* 5 583
* 127 5444
* 17 590
* 435 5446
= 5447 1
* 5 127
* 5449 583
* 17 435
* 5451 1
* 435 1
* 17 5453
= 5452 5454
* 112 59
= 2394 5456
all 5457
spec 86 5 2499
spec 5458 127 5459
spec 5455 583 5460
* 127 5
* 5462 583
* 435 17
* 5464 590
* 1 590
= 5465 5466
* 1 435
= 5453 5468
spec 66 127 2499
spec 5469 5 5470
refl 5463
law 5472
subst 5467 5462 5449 5471 5473
= 1 5465
* 5464 1
* 435 70
= 5476 5477
* 2831 1
* 583 59
= 5479 5480
all 5481
spec 86 127 2499
spec 5482 5 5483
spec 5478 583 5484
subst 5475 5463 5445 5485 5473
subst 5448 5463 5450 5474 5486
subst 5448 5450 5436 5461 5487
* 127 2831
* 435 2833
= 5490 5453
* 590 1
= 5492 5466
spec 66 583 2499
spec 5493 5 5494
refl 5489
law 5496
subst 5491 2831 5444 5495 5497
* 5441 1
* 435 5492
= 5499 5500
spec 5482 583 5483
spec 5501 5 5502
subst 5443 5489 5445 5498 5503
subst 5443 5445 5436 5488 5504
* 1 17
= 5437 5506
spec 5493 127 5494
refl 2836
law 5509
subst 5507 2828 5435 5508 5510
subst 5439 5440 5436 5505 5511
subst 5438 2836 5436 5512 5510
* 5444 127
* 5446 435
= 5515 1
* 5 2828
* 17 3522
= 5518 70
refl 5517
law 5520
subst 5519 2828 5435 5508 5521
* 5446 1
* 17 5492
= 5523 5524
spec 5458 583 5459
spec 5525 127 5526
subst 5516 5517 5436 5522 5527
= 2834 5468
refl 2832
law 5530
subst 5529 2831 5444 5495 5531
subst 2835 5514 5436 5528 5532
subst 2835 5436 2836 5513 5533
subst 2835 2836 2822 5434 5534
= 5468 2834
= 1 2828
= 2828 1
* 583 17
* 5539 5
* 5492 17
= 5541 2833
= 3215 894
imp 5543 89
all 5544
imp 5545 89
imp 5546 2120
= 2860 894
imp 5548 89
all 5549
imp 5550 89
= 2865 1119
= 902 2900
imp 5553 89
all 5554
imp 5555 89
+ 2905 435
= 17 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5556 5562
imp 5563 89
imp 5564 89
imp 2897 5565
imp 5566 89
imp 5567 89
imp 247 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
* 59 583
= 5577 17
imp 5578 89
imp 999 5579
imp 5580 89
imp 5581 89
imp 2925 5582
imp 5583 89
imp 5584 89
imp 5576 5585
imp 5586 89
imp 5587 89
imp 5552 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5551 5602
imp 5603 89
imp 5547 5604
imp 5605 89
= 2854 1035
imp 5607 89
all 5608
imp 5609 89
imp 5610 191
= 2145 1035
imp 5612 89
all 5613
imp 5614 89
= 2150 1148
imp 2224 1618
imp 5617 89
imp 5618 89
imp 2890 5619
imp 5620 89
imp 5621 89
imp 5616 5622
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
imp 5633 89
all 5634
imp 5635 89
imp 5615 5636
imp 5637 89
imp 5611 5638
imp 5639 89
imp 5640 1342
spec 2445 794 2499
spec 5641 17 5642
mp 5606 5643 2499
subst 2792 17 51 5644 2794
* 590 51
* 5646 17
= 5647 1
= 1 2833
refl 2831
law 5650
subst 5649 2831 5444 5495 5651
= 5647 5506
* 583 51
spec 53 583 2499
* 5654 5
refl 5656
law 5657
subst 5653 5654 583 5655 5658
subst 5648 2831 5444 5495 5659
subst 5648 5444 2831 5652 5660
subst 5542 51 17 5645 5661
= 4569 1111
imp 5663 89
all 5664
imp 5665 89
imp 5666 1461
= 3077 1111
imp 5668 89
all 5669
imp 5670 89
= 3082 2160
imp 4605 3147
imp 5673 89
imp 5674 89
imp 5672 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5671 5689
imp 5690 89
imp 5667 5691
imp 5692 89
= 894 82
imp 5694 89
imp 3183 5695
imp 5696 89
imp 5697 89
imp 5693 5698
imp 5699 89
imp 5700 89
imp 2138 5701
imp 5702 89
imp 5703 89
imp 3070 5704
imp 5705 89
imp 5706 89
imp 3034 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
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
= 3071 2543
imp 5725 89
all 5726
imp 5727 89
imp 5728 1461
= 3290 2543
imp 5730 89
all 5731
imp 5732 89
= 3295 2189
imp 3120 3359
imp 5735 89
imp 5736 89
imp 5734 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5733 5751
imp 5752 89
imp 5729 5753
imp 5754 89
= 1035 82
imp 5756 89
imp 3395 5757
imp 5758 89
imp 5759 89
imp 5755 5760
imp 5761 89
imp 5762 89
imp 2138 5763
imp 5764 89
imp 5765 89
imp 3283 5766
imp 5767 89
imp 5768 89
imp 3247 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5610 2119
* 59 590
= 5788 17
imp 5789 89
imp 999 5790
imp 5791 89
imp 5792 89
imp 2224 5793
imp 5794 89
imp 5795 89
imp 2890 5796
imp 5797 89
imp 5798 89
imp 5616 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5615 5813
imp 5814 89
imp 5787 5815
imp 5816 89
* 2822 1
= 2828 5818
imp 3521 5819
imp 5817 5820
imp 3474 5821
imp 3450 5822
imp 5786 5823
imp 3223 5824
= 3284 2048
imp 5826 89
all 5827
imp 5828 89
imp 5829 1461
= 3600 2048
imp 5831 89
all 5832
imp 5833 89
= 3605 2152
imp 3332 3669
imp 5836 89
imp 5837 89
imp 5835 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5834 5852
imp 5853 89
imp 5830 5854
imp 5855 89
imp 3705 3185
imp 5857 89
imp 5858 89
imp 5856 5859
imp 5860 89
imp 5861 89
imp 2138 5862
imp 5863 89
imp 5864 89
imp 3593 5865
imp 5866 89
imp 5867 89
imp 3558 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
= 2139 1156
imp 5886 89
all 5887
imp 5888 89
imp 5889 1461
= 3802 1156
imp 5891 89
all 5892
imp 5893 89
= 3807 1111
imp 2188 3869
imp 5896 89
imp 5897 89
imp 5895 5898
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
imp 5909 89
all 5910
imp 5911 89
imp 5894 5912
imp 5913 89
imp 5890 5914
imp 5915 89
= 3522 3908
imp 3905 5917
imp 5916 5918
imp 3795 5919
imp 3760 5920
imp 5885 5921
imp 3534 5922
all 5923
= 3594 2160
imp 5925 89
all 5926
imp 5927 89
imp 5928 1461
= 3986 2160
imp 5930 89
all 5931
imp 5932 89
= 3991 3006
imp 3642 4055
imp 5935 89
imp 5936 89
imp 5934 5937
imp 5938 89
imp 5939 89
all 5940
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
imp 5933 5951
imp 5952 89
imp 5929 5953
imp 5954 89
imp 4091 3397
imp 5956 89
imp 5957 89
imp 5955 5958
imp 5959 89
imp 5960 89
imp 2138 5961
imp 5962 89
imp 5963 89
imp 3979 5964
imp 5965 89
imp 5966 89
imp 3944 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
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
= 3796 1119
imp 5985 89
all 5986
imp 5987 89
imp 5988 1461
= 4188 1119
imp 5990 89
all 5991
imp 5992 89
= 4193 2543
imp 3842 4255
imp 5995 89
imp 5996 89
imp 5994 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 5993 6011
imp 6012 89
imp 5989 6013
imp 6014 89
* 761 17
= 6016 4294
imp 4291 6017
imp 6015 6018
imp 4181 6019
imp 4146 6020
imp 5984 6021
imp 3920 6022
all 6023
all 6024
= 3980 2189
imp 6026 89
all 6027
imp 6028 89
imp 6029 1461
= 4373 2189
imp 6031 89
all 6032
imp 6033 89
= 4378 3092
imp 4028 4442
imp 6036 89
imp 6037 89
imp 6035 6038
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
imp 6034 6052
imp 6053 89
imp 6030 6054
imp 6055 89
imp 4478 3707
imp 6057 89
imp 6058 89
imp 6056 6059
imp 6060 89
imp 6061 89
imp 2138 6062
imp 6063 89
imp 6064 89
imp 4366 6065
imp 6066 89
imp 6067 89
imp 4331 6068
imp 6069 89
imp 6070 89
all 6071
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
= 4182 1148
imp 6086 89
all 6087
imp 6088 89
imp 6089 1461
= 4575 1148
imp 6091 89
all 6092
imp 6093 89
= 4580 2048
imp 4228 4632
imp 6096 89
imp 6097 89
imp 6095 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6094 6112
imp 6113 89
imp 6090 6114
imp 6115 89
* 794 17
= 6117 2394
imp 4668 6118
imp 6116 6119
imp 4568 6120
imp 4533 6121
imp 6085 6122
imp 4307 6123
all 6124
all 6125
all 6126
= 4367 2152
imp 6128 89
all 6129
imp 6130 89
imp 6131 1461
= 4749 2152
imp 6133 89
all 6134
imp 6135 89
= 4754 2998
imp 4415 4818
imp 6138 89
imp 6139 89
imp 6137 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6136 6154
imp 6155 89
imp 6132 6156
imp 6157 89
imp 6158 4857
imp 6159 89
imp 6160 89
imp 2138 6161
imp 6162 89
imp 6163 89
imp 4742 6164
imp 6165 89
imp 6166 89
imp 4707 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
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
imp 5693 4932
imp 4931 6185
imp 4907 6186
imp 6184 6187
imp 4683 6188
all 6189
all 6190
all 6191
all 6192
= 4743 1035
imp 6194 89
all 6195
imp 6196 89
imp 6197 1461
= 2145 3006
imp 6199 89
all 6200
imp 6201 89
= 2150 3084
imp 4791 2227
imp 6204 89
imp 6205 89
imp 6203 6206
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
imp 6202 6220
imp 6221 89
imp 6198 6222
imp 6223 89
imp 6224 5055
imp 6225 89
imp 6226 89
imp 2138 6227
imp 6228 89
imp 6229 89
imp 2118 6230
imp 6231 89
imp 6232 89
imp 4969 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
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
= 3071 583
imp 6251 89
all 6252
imp 6253 89
imp 6254 1461
= 1104 2543
imp 6256 89
all 6257
imp 6258 89
= 1109 2189
imp 3120 2357
imp 6261 89
imp 6262 89
imp 6260 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6259 6277
imp 6278 89
imp 6255 6279
imp 6280 89
imp 6281 5152
imp 2353 6282
imp 5105 6283
imp 6250 6284
imp 4945 6285
all 6286
all 6287
all 6288
all 6289
all 6290
spec 5285 794 5418
spec 6291 794 6292
spec 6193 435 6293
spec 6127 583 6294
spec 6025 112 6295
spec 5924 17 6296
spec 5825 5 6297
mp 3219 6298 2499
* 1511 1156
s 6300
= 2043 6301
imp 6302 89
all 6303
imp 6304 89
* 1 6301
+ 6306 583
= 1119 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6305 6312
imp 6313 89
* 1476 1119
s 6315
= 7 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 5
= 1148 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
= 435 82
imp 6330 89
imp 3395 6331
imp 6332 89
imp 6333 89
imp 5755 6334
imp 6335 89
imp 6336 89
imp 2138 6337
imp 6338 89
imp 6339 89
imp 3283 6340
imp 6341 89
imp 6342 89
imp 3247 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6329 6360
imp 3223 6361
* 168 1148
s 6363
= 7 6364
imp 6365 89
all 6366
imp 6367 89
* 1 6364
+ 6369 5
= 1111 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6368 6375
imp 6376 89
= 2043 1923
imp 6378 89
all 6379
imp 6380 89
+ 1928 583
= 17 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 6389 89
imp 1920 6390
imp 6391 89
imp 6392 89
imp 247 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
= 1097 590
imp 6402 89
all 6403
imp 6404 89
imp 6405 1461
+ 590 1
= 6407 590
imp 6408 89
all 6409
imp 6410 89
+ 894 112
= 6412 894
= 633 1122
imp 6414 89
all 6415
imp 6416 89
+ 1127 127
= 17 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6417 6423
imp 6424 89
imp 6425 89
imp 1118 6426
imp 6427 89
imp 6428 89
imp 247 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 1544
imp 6438 89
imp 6439 89
imp 1147 6440
imp 6441 89
imp 6442 89
imp 6413 6443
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
imp 6454 89
all 6455
imp 6456 89
imp 6411 6457
imp 6458 89
imp 6406 6459
imp 6460 89
* 938 3092
s 6462
= 7 6463
imp 6464 89
all 6465
imp 6466 89
* 1 6463
+ 6468 5
= 2998 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6467 6474
imp 6475 89
imp 6476 6331
imp 6477 89
imp 6478 89
imp 6461 6479
imp 6480 89
imp 6481 89
imp 2138 6482
imp 6483 89
imp 6484 89
imp 6401 6485
imp 6486 89
imp 6487 89
imp 3558 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6377 6505
imp 2547 6506
all 6507
spec 6508 794 2499
spec 6362 435 6509
mp 3219 6510 2499
mp 6314 6511 2499
mp 5724 6299 6512
mp 2997 6513 2499
mp 2973 6514 2499
mp 5606 6515 2499
mp 2853 6516 2499
subst 5538 5540 2831 5662 6517
refl 2826
law 6519
subst 5537 2826 2831 6518 6520
subst 5536 2831 2826 6521 5531
subst 2830 2832 2822 5535 6522
* 127 435
* 112 6524
= 1 2829
* 112 435
* 6527 127
* 5435 435
= 6529 1
* 112 2820
* 127 2823
* 127 1
= 6532 6533
* 583 1
* 1 583
= 6535 6536
spec 66 435 2499
spec 6537 127 6538
refl 6531
law 6540
subst 6534 2820 6524 6539 6541
* 5435 1
* 127 6535
= 6543 6544
* 435 5
* 6546 1
* 435 59
= 6547 6548
all 6549
spec 86 112 2499
spec 6550 435 6551
spec 6545 127 6552
subst 6530 6531 6525 6542 6553
= 2829 5468
spec 6537 112 6538
refl 2827
law 6557
subst 6555 2826 6527 6556 6558
subst 2830 6528 6525 6554 6559
subst 6526 2827 6525 6560 6558
* 6524 112
* 435 583
* 6563 127
= 6564 1
* 127 6527
* 435 5435
= 6567 1
* 112 127
* 6569 435
* 6524 1
* 127 5453
= 6571 6572
spec 6550 127 6551
spec 6573 435 6574
* 2126 435
* 2820 583
= 6577 6536
spec 5469 112 5470
refl 6576
law 6580
subst 6578 2126 6569 6579 6581
= 1 6577
* 2820 1
* 435 6533
= 6584 6585
spec 5482 112 5483
spec 6586 435 6587
subst 6583 6576 6566 6588 6581
subst 6568 6576 6570 6582 6589
subst 6568 6570 6525 6575 6590
* 127 2826
* 435 2828
= 6593 5453
refl 6592
law 6595
subst 6594 2826 6527 6556 6596
* 6563 1
* 435 6535
= 6598 6599
spec 5482 435 5483
spec 6600 112 6601
subst 6565 6592 6566 6597 6602
subst 6565 6566 6525 6591 6603
* 1 127
= 2824 6605
refl 2821
law 6607
subst 6606 2820 6524 6539 6608
subst 2825 6562 6525 6604 6609
subst 2825 6525 2827 6561 6610
subst 2825 2827 2822 6523 6611
= 6605 2824
= 1 794
refl 761
law 6615
subst 6614 761 2820 2499 6616
subst 6613 2820 761 6617 6608
subst 2819 2821 2822 6612 6618
subst 2817 112 193 2499 6619
mp 2802 2814 6620
mp 2799 2499 6621
intro 6622
gen 6623
mp 2743 2798 6624
intro 6625
dne 6626
mp 2740 2499 6627
intro 6628
gen 6629
mp 2707 2739 6630
intro 6631
dne 6632
mp 2690 2499 6633
intro 6634
gen 6635
mp 2628 2689 6636
intro 6637
dne 6638
mp 2529 2499 6639
intro 6640
gen 6641
mp 2527 2528 6642
intro 6643
dne 6644
intro 6645
mp 2487 2499 2499
intro 6647
intro 6648
mp 2489 2499 6649
intro 6650
dne 6651
mp 2487 6646 6652
intro 6653
mp 2486 2499 2499
intro 6655
intro 6656
mp 2489 2499 6657
intro 6658
dne 6659
mp 2486 6654 6660
intro 6661
mp 2490 2499 2499
intro 6663
intro 6664
mp 2492 2499 6665
intro 6666
dne 6667
mp 2490 6662 6668
intro 6669
mp 2461 2499 2499
intro 6671
intro 6672
mp 2492 2499 6673
intro 6674
dne 6675
mp 2461 6670 6676
intro 6677
mp 2493 6678 2499
mp 2501 2499 6679
intro 6680
gen 6681
mp 2495 2499 6682
intro 6683
dne 6684
mp 2500 2499 6685
intro 6686
gen 6687
mp 2498 2499 6688
intro 6689
dne 6690
intro 6691
intro 6692
intro 6693
intro 6694
intro 6695
gen 6696
gen 6697
gen 6698
gen 6699
gen 6700
gen 6701
gen 6702
gen 6703
gen 6704
gen 6705
intro 6706
intro 6707
imp 2416 1231
imp 1094 1288
imp 6710 89
imp 6711 89
imp 930 6712
imp 6713 89
imp 6714 89
imp 2422 6715
imp 6716 89
imp 6717 89
all 6718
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
imp 2421 6729
imp 6730 89
imp 6709 6731
imp 6732 89
= 736 112
imp 6734 89
all 6735
imp 6736 89
imp 6737 1461
= 113 112
imp 6739 89
all 6740
imp 6741 89
= 1771 583
imp 1070 1823
imp 6744 89
imp 6745 89
imp 6743 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6742 6760
imp 6761 89
imp 6738 6762
imp 6763 89
imp 6737 191
imp 1070 1848
imp 6766 89
imp 6767 89
imp 6743 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6742 6782
imp 6783 89
imp 6765 6784
imp 6785 89
imp 6786 104
imp 6764 6787
= 633 127
imp 6789 89
all 6790
imp 6791 89
imp 6792 1461
= 128 127
imp 6794 89
all 6795
imp 6796 89
= 1467 590
imp 1796 1547
imp 6799 89
imp 6800 89
imp 6798 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6797 6815
imp 6816 89
imp 6793 6817
imp 6818 89
imp 6792 191
imp 1538 1618
imp 6821 89
imp 6822 89
imp 1796 6823
imp 6824 89
imp 6825 89
imp 6798 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6797 6840
imp 6841 89
imp 6820 6842
imp 6843 89
imp 6844 104
imp 6819 6845
all 6846
= 902 112
imp 6848 89
all 6849
imp 6850 89
imp 6851 1461
= 113 435
imp 6853 89
all 6854
imp 6855 89
= 1771 761
imp 1503 1823
imp 6858 89
imp 6859 89
imp 6857 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6856 6874
imp 6875 89
imp 6852 6876
imp 6877 89
imp 6851 191
imp 1503 1848
imp 6880 89
imp 6881 89
imp 6857 6882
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
imp 6856 6896
imp 6897 89
imp 6879 6898
imp 6899 89
imp 6900 104
imp 6878 6901
all 6902
all 6903
spec 1874 5 2499
spec 6904 5 6905
spec 6847 1 6906
spec 6788 51 6907
mp 2443 6908 2499
spec 1901 5 2499
mp 6733 6909 6910
intro 6911
gen 6912
gen 6913
mp 2446 6708 6914
intro 6915
intro 2499
mp 2412 6916 6917
intro 6918
s 369
+ 6920 1
= 6921 17
imp 6922 89
all 6923
imp 6924 89
imp 6925 191
= 25 369
imp 6927 89
all 6928
imp 6929 89
= 1033 844
= 902 1923
imp 6932 89
all 6933
imp 6934 89
+ 1928 435
= 17 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6935 6941
imp 6942 89
imp 6943 89
imp 1920 6944
imp 6945 89
imp 6946 89
imp 247 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 1735
imp 6956 89
imp 6957 89
imp 6931 6958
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
imp 6930 6972
imp 6973 89
imp 6926 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
all 6979
imp 2041 6980
all 6981
imp 311 191
= 25 0
imp 6984 89
all 6985
imp 6986 89
= 1033 0
= 902 234
imp 6989 89
all 6990
imp 6991 89
+ 239 435
= 17 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6992 6998
imp 6999 89
imp 7000 89
imp 289 7001
imp 7002 89
imp 7003 89
imp 247 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 1735
imp 7013 89
imp 7014 89
imp 6988 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 6987 7029
imp 7030 89
imp 6983 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
all 7036
ind 2041
imp 315 890
imp 216 89
all 7040
imp 7041 89
= 892 0
imp 7012 1008
imp 7044 89
imp 7045 89
imp 7043 7046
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
imp 7042 7060
imp 7061 89
imp 7039 7062
imp 7063 89
spec 7034 0 2499
imp 315 7064
spec 1031 0 2499
spec 7066 1 7067
imp 2748 315
imp 97 7069
spec 210 0 2499
spec 7070 1 7071
spec 97 1 2499
mp 97 7072 7073
refl 0
law 7075
subst 191 0 1 2499 7076
mp 191 2499 7077
intro 7078
mp 2748 7074 7079
mp 315 7068 7080
mp 7064 7065 7081
intro 7082
mp 7036 2499 7083
intro 7084
imp 315 1231
imp 7012 1880
imp 7087 89
imp 7088 89
imp 7043 7089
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
imp 7042 7103
imp 7104 89
imp 7086 7105
imp 7106 89
spec 7034 51 2499
= 1 5
refl 1
law 7110
subst 7109 1 0 2499 7111
spec 1312 0 2499
subst 7107 0 1 7112 7113
mp 7107 7108 7114
intro 7115
mp 7036 2499 7116
intro 7117
mp 192 7085 7118
intro 7119
dne 7120
gen 7121
mp 7037 7038 7122
spec 198 1 2499
mp 192 7124 2499
= 1973 112
imp 7126 89
all 7127
imp 7128 89
imp 7129 191
= 113 632
imp 7131 89
all 7132
imp 7133 89
= 1771 938
imp 2007 1848
imp 7136 89
imp 7137 89
imp 7135 7138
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
imp 7149 89
all 7150
imp 7151 89
imp 7134 7152
imp 7153 89
imp 7130 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
= 633 17
imp 7160 89
all 7161
imp 7162 89
imp 7163 191
= 25 127
imp 7165 89
all 7166
imp 7167 89
= 1033 590
imp 1796 1735
imp 7170 89
imp 7171 89
imp 7169 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7168 7186
imp 7187 89
imp 7164 7188
imp 7189 89
imp 7190 89
all 7191
= 902 17
imp 7193 89
all 7194
imp 7195 89
imp 7196 191
= 25 435
imp 7198 89
all 7199
imp 7200 89
= 1033 761
imp 1503 1735
imp 7203 89
imp 7204 89
imp 7202 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7201 7219
imp 7220 89
imp 7197 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
spec 7226 1 2499
= 1644 127
imp 7228 89
all 7229
imp 7230 89
imp 7231 191
= 128 634
imp 7233 89
all 7234
imp 7235 89
= 1467 903
imp 1685 6823
imp 7238 89
imp 7239 89
imp 7237 7240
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
imp 7251 89
all 7252
imp 7253 89
imp 7236 7254
imp 7255 89
imp 7232 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
= 902 369
imp 7262 89
all 7263
imp 7264 89
imp 7265 191
= 736 435
imp 7267 89
all 7268
imp 7269 89
= 1912 761
imp 1503 1951
imp 7272 89
imp 7273 89
imp 7271 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7270 7288
imp 7289 89
imp 7266 7290
imp 7291 89
imp 7292 89
all 7293
= 2043 17
imp 7295 89
all 7296
imp 7297 89
imp 7298 191
= 25 583
imp 7300 89
all 7301
imp 7302 89
= 1033 794
= 902 1159
imp 7305 89
all 7306
imp 7307 89
+ 1164 435
= 17 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
imp 7316 89
imp 1155 7317
imp 7318 89
imp 7319 89
imp 247 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 1735
imp 7329 89
imp 7330 89
imp 7304 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7303 7345
imp 7346 89
imp 7299 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
spec 7352 6 2499
s 844
+ 7354 1
= 7355 435
imp 7356 89
all 7357
imp 7358 89
imp 7359 191
+ 435 1
= 7361 844
imp 7362 89
all 7363
imp 7364 89
+ 761 112
= 7366 1043
= 902 2761
imp 7368 89
all 7369
imp 7370 89
+ 2766 435
= 17 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7371 7377
imp 7378 89
imp 7379 89
imp 2758 7380
imp 7381 89
imp 7382 89
imp 247 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
= 633 1478
imp 7392 89
all 7393
imp 7394 89
+ 1483 127
= 17 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7395 7401
imp 7402 89
imp 7403 89
imp 1475 7404
imp 7405 89
imp 7406 89
imp 247 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 1618
imp 7416 89
imp 7417 89
imp 7391 7418
imp 7419 89
imp 7420 89
imp 7367 7421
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
imp 7365 7435
imp 7436 89
imp 7360 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7231 216
imp 1538 1692
imp 7444 89
imp 7445 89
imp 1685 7446
imp 7447 89
imp 7448 89
imp 7237 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7236 7463
imp 7464 89
imp 7443 7465
imp 7466 89
spec 7440 8 2499
= 7355 5
imp 7469 89
all 7470
imp 7471 89
= 18 0
imp 7472 7473
= 8 844
imp 7475 89
all 7476
imp 7477 89
= 892 1043
+ 583 435
* 59 7480
= 7481 17
imp 7482 89
imp 999 7483
imp 7484 89
imp 7485 89
imp 965 7486
imp 7487 89
imp 7488 89
imp 7391 7489
imp 7490 89
imp 7491 89
imp 7479 7492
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
imp 7503 89
all 7504
imp 7505 89
imp 7478 7506
imp 7507 89
imp 7474 7508
imp 7509 89
= 1 127
refl 112
law 7512
subst 7511 112 168 2499 7513
= 2043 127
imp 7515 89
all 7516
imp 7517 89
imp 7518 2120
= 128 583
imp 7520 89
all 7521
imp 7522 89
= 1467 794
imp 1538 5582
imp 7525 89
imp 7526 89
imp 7328 7527
imp 7528 89
imp 7529 89
imp 7524 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7523 7544
imp 7545 89
imp 7519 7546
imp 7547 89
= 2043 632
imp 7549 89
all 7550
imp 7551 89
imp 7552 191
= 633 583
imp 7554 89
all 7555
imp 7556 89
= 1578 794
imp 7328 1621
imp 7559 89
imp 7560 89
imp 7558 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7557 7575
imp 7576 89
imp 7553 7577
imp 7578 89
= 7355 632
imp 7580 89
all 7581
imp 7582 89
imp 7583 6984
= 633 844
imp 7585 89
all 7586
imp 7587 89
= 1578 1043
+ 583 127
* 59 7590
= 7591 17
imp 7592 89
imp 999 7593
imp 7594 89
imp 7595 89
imp 1614 7596
imp 7597 89
imp 7598 89
imp 7391 7599
imp 7600 89
imp 7601 89
imp 7589 7602
imp 7603 89
imp 7604 89
all 7605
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
imp 7588 7616
imp 7617 89
imp 7584 7618
imp 7619 89
imp 7579 7620
imp 7548 7621
= 1097 435
imp 7623 89
all 7624
imp 7625 89
imp 7626 1461
= 7361 590
imp 7628 89
all 7629
imp 7630 89
= 7366 894
imp 7415 1544
imp 7633 89
imp 7634 89
imp 1147 7635
imp 7636 89
imp 7637 89
imp 7632 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7631 7652
imp 7653 89
imp 7627 7654
imp 7655 89
= 1097 634
imp 7657 89
all 7658
imp 7659 89
imp 7660 191
= 902 590
imp 7662 89
all 7663
imp 7664 89
+ 903 112
= 7666 894
= 633 1660
imp 7668 89
all 7669
imp 7670 89
+ 1665 127
= 17 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7671 7677
imp 7678 89
imp 7679 89
imp 1657 7680
imp 7681 89
imp 7682 89
imp 247 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 1618
imp 7692 89
imp 7693 89
imp 1147 7694
imp 7695 89
imp 7696 89
imp 7667 7697
imp 7698 89
imp 7699 89
all 7700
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
imp 7665 7711
imp 7712 89
imp 7661 7713
imp 7714 89
s 938
+ 7716 1
= 7717 634
imp 7718 89
all 7719
imp 7720 89
imp 7721 216
= 902 938
imp 7723 89
all 7724
imp 7725 89
= 7666 1511
= 902 2093
imp 7728 89
all 7729
imp 7730 89
+ 2098 435
= 17 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7731 7737
imp 7738 89
imp 7739 89
imp 2090 7740
imp 7741 89
imp 7742 89
imp 247 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7691 1692
imp 7752 89
imp 7753 89
imp 7751 7754
imp 7755 89
imp 7756 89
imp 7727 7757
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
imp 7768 89
all 7769
imp 7770 89
imp 7726 7771
imp 7772 89
imp 7722 7773
imp 7774 89
imp 7715 7775
imp 7656 7776
all 7777
= 2530 112
imp 7779 89
all 7780
imp 7781 89
imp 7782 1461
= 113 761
imp 7784 89
all 7785
imp 7786 89
= 1771 1035
imp 2578 1823
imp 7789 89
imp 7790 89
imp 7788 7791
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
imp 7802 89
all 7803
imp 7804 89
imp 7787 7805
imp 7806 89
imp 7783 7807
imp 7808 89
= 2530 369
imp 7810 89
all 7811
imp 7812 89
imp 7813 191
= 736 761
imp 7815 89
all 7816
imp 7817 89
= 1912 1035
imp 2578 1951
imp 7820 89
imp 7821 89
imp 7819 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7818 7836
imp 7837 89
imp 7814 7838
imp 7839 89
+ 2326 1
= 7841 369
imp 7842 89
all 7843
imp 7844 89
imp 7845 216
= 736 903
imp 7847 89
all 7848
imp 7849 89
= 1912 1476
= 902 3770
imp 7852 89
all 7853
imp 7854 89
+ 3775 435
= 17 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7855 7861
imp 7862 89
imp 7863 89
imp 3767 7864
imp 7865 89
imp 7866 89
imp 247 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 2010
imp 7876 89
imp 7877 89
imp 7851 7878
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
imp 7889 89
all 7890
imp 7891 89
imp 7850 7892
imp 7893 89
imp 7846 7894
imp 7895 89
imp 7840 7896
imp 7809 7897
all 7898
all 7899
spec 2036 127 2499
spec 7900 17 7901
spec 7778 5 7902
spec 7622 1 7903
mp 6878 7904 2499
mp 7292 7905 2499
subst 7510 168 112 7514 7906
mp 7467 7468 7907
intro 7908
mp 7442 2499 7909
intro 7910
gen 7911
mp 7294 7353 7912
intro 7913
dne 7914
mp 7261 2499 7915
intro 7916
gen 7917
mp 7192 7227 7918
intro 7919
dne 7920
mp 7159 2499 7921
intro 7922
gen 7923
mp 196 7125 7924
intro 7925
dne 7926
mp 6979 2499 7927
intro 7928
+ 270 1
= 7930 5
imp 7931 89
all 7932
imp 7933 89
imp 7934 1231
= 8 168
imp 7936 89
all 7937
imp 7938 89
= 892 634
imp 2353 1880
imp 7941 89
imp 7942 89
imp 7940 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7939 7957
imp 7958 89
imp 7935 7959
imp 7960 89
spec 6977 51 2499
= 6921 5
imp 7963 89
all 7964
imp 7965 89
imp 7966 1231
= 8 369
imp 7968 89
all 7969
imp 7970 89
= 892 844
imp 6955 1880
imp 7973 89
imp 7974 89
imp 7972 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7971 7989
imp 7990 89
imp 7967 7991
imp 7992 89
spec 1312 6 2499
subst 7993 0 1 7112 7994
mp 7961 7962 7995
intro 7996
mp 6979 2499 7997
intro 7998
mp 192 7929 7999
intro 8000
dne 8001
gen 8002
intro 8003
gen 8004
mp 6982 7123 8005
mp 2042 6919 8006
intro 8007
imp 1765 89
imp 2500 89
= 17 112
imp 8011 89
= 112 1
imp 8013 89
= 633 5
imp 8015 89
all 8016
imp 8017 89
imp 8014 8018
imp 706 8019
spec 210 17 2499
spec 8020 112 8021
= 902 5
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
= 8 435
imp 8028 89
all 8029
imp 8030 89
imp 8027 8031
spec 1316 112 2499
spec 8032 17 8033
mp 8009 8034 2499
mp 1770 8022 8035
subst 2792 17 112 2499 2794
mp 2500 2499 8037
intro 8038
mp 8012 8036 8039
imp 1648 7473
imp 1614 7486
imp 8042 89
imp 8043 89
imp 1685 8044
imp 8045 89
imp 8046 89
imp 1650 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 638 8061
imp 8062 89
imp 8041 8063
imp 8064 89
imp 1572 1461
imp 1614 1544
imp 8067 89
imp 8068 89
imp 1503 8069
imp 8070 89
imp 8071 89
imp 1579 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 1577 8086
imp 8087 89
imp 8066 8088
imp 8089 89
imp 1460 2120
imp 1503 7527
imp 8092 89
imp 8093 89
imp 1468 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 1466 8108
imp 8109 89
imp 8091 8110
imp 8111 89
+ 632 5
= 8113 435
= 2043 435
imp 8115 89
all 8116
imp 8117 89
imp 8118 2119
= 7361 583
imp 8120 89
all 8121
imp 8122 89
= 7366 794
imp 7415 5793
imp 8125 89
imp 8126 89
imp 7328 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8123 8144
imp 8145 89
imp 8119 8146
imp 8147 89
= 2043 634
imp 8149 89
all 8150
imp 8151 89
imp 8152 191
= 902 583
imp 8154 89
all 8155
imp 8156 89
= 7666 794
imp 7328 7694
imp 8159 89
imp 8160 89
imp 8158 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8157 8175
imp 8176 89
imp 8153 8177
imp 8178 89
= 7355 634
imp 8180 89
all 8181
imp 8182 89
= 113 0
imp 8183 8184
= 902 844
imp 8186 89
all 8187
imp 8188 89
= 7666 1043
+ 590 127
* 59 8191
= 8192 17
imp 8193 89
imp 999 8194
imp 8195 89
imp 8196 89
imp 7691 8197
imp 8198 89
imp 8199 89
imp 7391 8200
imp 8201 89
imp 8202 89
imp 8190 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8189 8217
imp 8218 89
imp 8185 8219
imp 8220 89
imp 8179 8221
imp 8148 8222
imp 8114 8223
+ 634 17
= 8225 583
= 1097 844
imp 8227 89
all 8228
imp 8229 89
imp 8230 191
= 2043 590
imp 8232 89
all 8233
imp 8234 89
+ 1043 112
= 8236 894
= 633 2761
imp 8238 89
all 8239
imp 8240 89
+ 2766 127
= 17 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8241 8247
imp 8248 89
imp 8249 89
imp 2758 8250
imp 8251 89
imp 8252 89
imp 247 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 1618
imp 8262 89
imp 8263 89
imp 1147 8264
imp 8265 89
imp 8266 89
imp 8237 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8235 8281
imp 8282 89
imp 8231 8283
imp 8284 89
= 7717 844
imp 8286 89
all 8287
imp 8288 89
imp 8289 216
= 2043 938
imp 8291 89
all 8292
imp 8293 89
= 8236 1511
imp 8261 1692
imp 8296 89
imp 8297 89
imp 7751 8298
imp 8299 89
imp 8300 89
imp 8295 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8294 8315
imp 8316 89
imp 8290 8317
imp 8318 89
imp 8285 8319
imp 2378 8320
imp 8226 8321
all 8322
+ 844 17
= 8324 590
= 2530 590
imp 8326 89
all 8327
imp 8328 89
imp 8329 1461
= 6407 761
imp 8331 89
all 8332
imp 8333 89
= 6412 1035
imp 2578 6440
imp 8336 89
imp 8337 89
imp 8335 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8334 8352
imp 8353 89
imp 8330 8354
imp 8355 89
= 2530 938
imp 8357 89
all 8358
imp 8359 89
imp 8360 191
= 1097 761
imp 8362 89
all 8363
imp 8364 89
+ 1511 112
= 8366 1035
= 633 2093
imp 8368 89
all 8369
imp 8370 89
+ 2098 127
= 17 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8371 8377
imp 8378 89
imp 8379 89
imp 2090 8380
imp 8381 89
imp 8382 89
imp 247 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 1618
imp 8392 89
imp 8393 89
imp 2578 8394
imp 8395 89
imp 8396 89
imp 8367 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8365 8411
imp 8412 89
imp 8361 8413
imp 8414 89
= 7841 938
imp 8416 89
all 8417
imp 8418 89
imp 8419 216
= 1097 903
imp 8421 89
all 8422
imp 8423 89
= 8366 1476
imp 8391 1692
imp 8426 89
imp 8427 89
imp 7875 8428
imp 8429 89
imp 8430 89
imp 8425 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8424 8445
imp 8446 89
imp 8420 8447
imp 8448 89
imp 8415 8449
imp 8356 8450
imp 8325 8451
all 8452
all 8453
= 1455 761
= 2629 127
imp 8456 89
all 8457
imp 8458 89
imp 8459 1461
= 128 794
imp 8461 89
all 8462
imp 8463 89
= 1467 1156
imp 2663 1547
imp 8466 89
imp 8467 89
imp 8465 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8464 8482
imp 8483 89
imp 8460 8484
imp 8485 89
= 2629 632
imp 8487 89
all 8488
imp 8489 89
imp 8490 191
= 633 794
imp 8492 89
all 8493
imp 8494 89
= 1578 1156
imp 2663 1621
imp 8497 89
imp 8498 89
imp 8496 8499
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
imp 8510 89
all 8511
imp 8512 89
imp 8495 8513
imp 8514 89
imp 8491 8515
imp 8516 89
+ 1921 1
= 8518 632
imp 8519 89
all 8520
imp 8521 89
imp 8522 216
= 633 1043
imp 8524 89
all 8525
imp 8526 89
= 1578 1157
imp 4181 1695
imp 8529 89
imp 8530 89
imp 8528 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8527 8545
imp 8546 89
imp 8523 8547
imp 8548 89
imp 8517 8549
imp 8486 8550
imp 8455 8551
all 8552
all 8553
all 8554
spec 1723 127 2499
spec 8555 112 8556
spec 8454 1 8557
spec 8323 17 8558
spec 8224 5 8559
mp 1908 8560 2499
mp 8112 8561 2499
mp 8090 8562 2499
mp 8065 2499 8563
intro 8564
gen 8565
mp 1910 8040 8566
intro 8567
dne 8568
mp 2031 2499 8569
intro 8570
imp 1648 191
imp 1685 1621
imp 8573 89
imp 8574 89
imp 1650 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 638 8589
imp 8590 89
imp 8572 8591
imp 8592 89
= 1 18
= 13 51
= 1 17
imp 6737 1231
imp 1820 1288
imp 8598 89
imp 8599 89
imp 1070 8600
imp 8601 89
imp 8602 89
imp 6743 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 6742 8617
imp 8618 89
imp 8597 8619
imp 8620 89
imp 6792 2120
imp 1796 7527
imp 8623 89
imp 8624 89
imp 6798 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 6797 8639
imp 8640 89
imp 8622 8641
imp 8642 89
= 17 1
imp 6844 8644
imp 8643 8645
= 902 435
imp 8647 89
all 8648
imp 8649 89
imp 8650 1461
= 7361 435
imp 8652 89
all 8653
imp 8654 89
= 7366 761
imp 1503 7635
imp 8657 89
imp 8658 89
imp 8656 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8655 8673
imp 8674 89
imp 8651 8675
imp 8676 89
imp 8650 191
imp 1503 7418
imp 8679 89
imp 8680 89
imp 8656 8681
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
imp 8655 8695
imp 8696 89
imp 8678 8697
imp 8698 89
imp 8699 104
imp 8677 8700
all 8701
= 2043 112
imp 8703 89
all 8704
imp 8705 89
imp 8706 1461
= 113 583
imp 8708 89
all 8709
imp 8710 89
= 1771 794
imp 7328 1823
imp 8713 89
imp 8714 89
imp 8712 8715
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
imp 8726 89
all 8727
imp 8728 89
imp 8711 8729
imp 8730 89
imp 8707 8731
imp 8732 89
imp 8706 191
imp 7328 1848
imp 8735 89
imp 8736 89
imp 8712 8737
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
imp 8748 89
all 8749
imp 8750 89
imp 8711 8751
imp 8752 89
imp 8734 8753
imp 8754 89
imp 8755 104
imp 8733 8756
all 8757
all 8758
spec 1874 17 2499
spec 8759 17 8760
spec 8702 5 8761
spec 8646 51 8762
= 7 127
imp 8764 89
all 8765
imp 8766 89
imp 8767 2120
= 1467 127
imp 1258 7527
imp 8770 89
imp 8771 89
imp 8769 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 706 8786
imp 8787 89
imp 8768 8788
imp 8789 89
subst 8790 112 17 2499 2499
mp 6764 8763 8791
spec 1901 17 2499
mp 8621 8792 8793
refl 5
law 8795
subst 8596 5 51 8794 8796
= 302 51
imp 1642 191
imp 1572 8799
imp 7349 191
imp 7298 8801
all 8802
spec 1760 112 2499
spec 8803 168 8804
spec 8800 1 8805
= 7 632
imp 8807 89
all 8808
imp 8809 89
subst 7511 112 17 2499 7513
spec 92 168 2499
subst 8810 17 112 8811 8812
mp 1906 8806 8813
mp 1972 8814 2499
subst 7109 1 0 8815 7111
add0 51
law 8817
subst 8798 0 1 8816 8818
subst 8595 51 5 8797 8819
refl 8
law 8821
subst 8594 8 51 8820 8822
imp 8810 1231
= 1578 127
imp 1614 1288
imp 8826 89
imp 8827 89
imp 1258 8828
imp 8829 89
imp 8830 89
imp 8825 8831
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
imp 8018 8845
imp 8846 89
imp 8824 8847
imp 8848 89
= 369 193
refl 168
law 8851
subst 8850 17 112 8811 8852
spec 1901 168 2499
subst 8849 168 369 8853 8854
subst 8593 51 8 8823 8855
mp 2031 2499 8856
intro 8857
mp 8010 8571 8858
intro 8859
dne 8860
mp 2031 2499 8861
intro 8862
= 13 0
imp 1460 191
imp 1503 6823
imp 8866 89
imp 8867 89
imp 1468 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 1466 8882
imp 8883 89
imp 8865 8884
imp 8885 89
imp 8886 191
imp 1460 8887
spec 8803 17 8804
spec 8888 5 8889
mp 1765 8890 2499
mp 1844 8891 2499
subst 8596 5 0 8892 8796
= 2 0
= 113 369
imp 8895 89
all 8896
imp 8897 89
imp 706 8026
imp 1460 8899
= 2043 5
imp 8901 89
all 8902
imp 8903 89
imp 108 8904
imp 7298 8905
all 8906
spec 125 369 2499
spec 8907 17 8908
spec 8900 168 8909
mp 1765 8910 2499
spec 102 17 2499
mp 8898 8911 8912
mp 1906 8806 8913
mp 1972 8914 2499
subst 7109 1 0 8915 7111
add0 0
law 8917
subst 8894 0 1 8916 8918
subst 8864 0 5 8893 8919
subst 8594 8 0 8920 8822
= 1644 5
imp 8922 89
all 8923
imp 8924 89
imp 8925 890
= 8 634
imp 8927 89
all 8928
imp 8929 89
= 892 903
imp 1685 1008
imp 8932 89
imp 8933 89
imp 8931 8934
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
imp 8945 89
all 8946
imp 8947 89
imp 8930 8948
imp 8949 89
imp 8926 8950
imp 8951 89
imp 8925 8952
spec 1031 369 2499
spec 8953 168 8954
= 1644 6
imp 8956 89
all 8957
imp 8958 89
imp 8026 8959
spec 175 369 2499
spec 8960 17 8961
mp 1765 8962 2499
mp 1977 8955 8963
subst 8593 0 8 8921 8964
mp 2031 2499 8965
intro 8966
mp 8009 8863 8967
intro 8968
dne 8969
intro 8970
intro 8971
gen 8972
gen 8973
gen 8974
gen 8975
mp 2037 8008 8976
intro 8977
spec 888 1 2499
* 52 51
= 8980 1
+ 5 0
= 8982 5
+ 17 0
= 8984 17
= 1283 5
imp 8986 8621
imp 1341 8987
imp 1437 8988
imp 1437 8989
imp 8985 8990
+ 112 0
= 8992 112
= 902 974
imp 8994 89
all 8995
imp 8996 89
+ 979 435
= 17 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8997 9003
imp 9004 89
imp 9005 89
imp 972 9006
imp 9007 89
imp 9008 89
imp 247 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
= 633 974
imp 9018 89
all 9019
imp 9020 89
+ 979 127
= 17 9022
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 9021 9027
imp 9028 89
imp 9029 89
imp 972 9030
imp 9031 89
imp 9032 89
imp 247 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 6792 1231
imp 1538 1288
imp 9043 89
imp 9044 89
imp 1796 9045
imp 9046 89
imp 9047 89
imp 6798 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 6797 9062
imp 9063 89
imp 9042 9064
imp 9065 89
imp 1284 9066
imp 1341 9067
imp 9041 9068
imp 9017 9069
imp 8993 9070
all 9071
+ 127 0
= 9073 127
imp 8650 1231
imp 7415 1288
imp 9076 89
imp 9077 89
imp 1503 9078
imp 9079 89
imp 9080 89
imp 8656 9081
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
imp 9092 89
all 9093
imp 9094 89
imp 8655 9095
imp 9096 89
imp 9075 9097
imp 9098 89
imp 1284 9099
imp 1341 9100
imp 965 9101
imp 1258 9102
imp 9074 9103
all 9104
all 9105
= 2043 583
imp 9107 89
all 9108
imp 9109 89
imp 9110 1231
= 1104 583
imp 9112 89
all 9113
imp 9114 89
= 1109 794
imp 1184 1288
imp 9117 89
imp 9118 89
imp 7328 9119
imp 9120 89
imp 9121 89
imp 9116 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9115 9136
imp 9137 89
imp 9111 9138
imp 9139 89
imp 1284 9140
imp 999 9141
imp 1094 9142
imp 930 9143
imp 2422 9144
all 9145
all 9146
all 9147
imp 6405 1102
imp 6437 1190
imp 9150 89
imp 9151 89
imp 1147 9152
imp 9153 89
imp 9154 89
imp 6413 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 6411 9169
imp 9170 89
imp 9149 9171
imp 9172 89
imp 1096 9173
imp 999 9174
imp 1820 9175
imp 1070 9176
imp 6743 9177
all 9178
all 9179
all 9180
all 9181
= 2530 583
imp 9183 89
all 9184
imp 9185 89
imp 9186 1102
= 1104 761
imp 9188 89
all 9189
imp 9190 89
= 1109 1035
imp 2578 1193
imp 9193 89
imp 9194 89
imp 9192 9195
imp 9196 89
imp 9197 89
all 9198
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
imp 9191 9209
imp 9210 89
imp 9187 9211
imp 9212 89
imp 1096 9213
imp 999 9214
imp 1094 9215
imp 1796 9216
imp 7169 9217
all 9218
all 9219
all 9220
all 9221
all 9222
spec 1225 5 2499
spec 9223 5 9224
spec 9182 51 9225
spec 9148 0 9226
spec 9106 1 9227
spec 9072 1 9228
spec 8991 51 9229
add0 5
law 9231
mp 8983 9230 9232
mp 843 9233 2499
mp 843 9234 2499
mp 301 9235 2499
* 5 51
* 9237 51
= 9238 1
spec 53 1 2499
= 9238 52
refl 8980
law 9242
subst 9241 52 1 9240 9243
subst 9239 52 1 9240 9244
mp 8981 9236 9245
mp 6733 2499 9246
intro 9247
gen 9248
mp 887 8979 9249
intro 9250
dne 9251
gen 9252
mp 1902 8978 9253
intro 9254
= 736 905
imp 9256 89
all 9257
imp 9258 89
+ 910 112
= 17 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9259 9265
imp 9266 89
imp 9267 89
imp 901 9268
imp 9269 89
imp 9270 89
imp 247 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
spec 888 127 2499
imp 999 89
all 9283
spec 888 17 2499
= 69 193
imp 9286 89
all 9287
= 59 0
imp 9289 89
spec 198 59 2499
= 0 59
spec 2749 59 2750
= 302 148
imp 9294 89
all 9295
imp 9296 89
imp 315 9297
imp 564 9298
spec 322 5 2499
spec 9299 1 9300
= 736 1513
imp 9302 89
all 9303
imp 9304 89
+ 1518 112
= 17 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 9313 89
imp 1510 9314
imp 9315 89
imp 9316 89
imp 247 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 315
spec 1726 583 2499
spec 9326 5 9327
mp 1820 9328 2499
mp 311 9301 9329
= 736 940
imp 9331 89
all 9332
imp 9333 89
+ 945 112
= 17 9335
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 9334 9340
imp 9341 89
imp 9342 89
imp 937 9343
imp 9344 89
imp 9345 89
imp 247 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 315
spec 1726 112 2499
spec 9355 1 9356
mp 999 9357 2499
mp 315 9330 9358
mp 319 9293 9359
= 1 69
refl 59
law 9362
subst 9361 59 0 2499 9363
mp 9292 9360 9364
intro 9365
mp 9290 9291 9366
* 583 193
* 435 193
= 9368 9369
= 2801 9368
imp 9371 2740
= 2800 221
= 761 5
imp 9373 9374
all 9375
spec 229 583 2499
spec 9376 435 9377
spec 9372 1 9378
= 5492 6535
* 590 419
= 9381 1
* 69 583
* 435 69
* 419 590
= 9385 1
= 127 1
* 69 435
* 419 583
= 9389 1
* 5 5451
* 583 419
= 1 9392
= 9392 1
* 5 17
* 435 9395
* 17 112
* 583 9397
= 9398 1
* 5 5464
* 583 112
* 17 9401
= 9402 70
spec 6537 17 6538
refl 9400
law 9405
subst 9403 5464 5451 9404 9406
* 5 435
* 9408 17
* 17 583
* 9410 1
* 17 6535
= 9411 9412
spec 5458 435 5459
spec 9413 17 9414
* 6546 17
* 5539 112
* 1 112
= 9417 9418
spec 6537 5 6538
refl 9416
law 9421
subst 9419 6546 9408 9420 9422
= 1 9417
* 5539 1
* 583 70
= 9425 9426
* 590 5
* 9428 1
* 590 59
= 9429 9430
all 9431
spec 86 435 2499
spec 9432 5 9433
spec 9427 17 9434
subst 9424 9416 9396 9435 9422
subst 9399 9416 9409 9423 9436
subst 9399 9409 9400 9415 9437
subst 9399 9400 9391 9407 9438
= 9392 6535
= 324 9418
spec 66 17 2499
spec 9441 5 9442
refl 9384
law 9444
subst 9440 69 9395 9443 9445
subst 9394 9396 9391 9439 9446
subst 9393 9384 9391 9447 9445
* 9395 435
* 9397 1
* 17 324
= 9450 9451
spec 5458 17 5459
spec 9452 435 9453
= 9389 6536
refl 9388
law 9456
subst 9455 69 9395 9443 9457
subst 9390 9449 9391 9454 9458
subst 9390 9391 9384 9448 9459
= 1 9389
= 2043 1478
imp 9462 89
all 9463
imp 9464 89
+ 1483 583
= 17 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9465 9471
imp 9472 89
imp 9473 89
imp 1475 9474
imp 9475 89
imp 9476 89
imp 247 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
= 8191 761
= 2629 761
imp 9487 89
all 9488
imp 9489 89
imp 9490 3475
= 2536 794
imp 9492 89
all 9493
imp 9494 89
= 2541 1156
imp 2602 3482
imp 9497 89
imp 9498 89
imp 2663 9499
imp 9500 89
imp 9501 89
imp 9496 9502
imp 9503 89
imp 9504 89
all 9505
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
imp 9495 9516
imp 9517 89
imp 9491 9518
imp 9519 89
= 3215 794
imp 9521 89
all 9522
imp 9523 89
= 583 0
imp 9524 9525
+ 794 1
= 9527 894
imp 9528 89
all 9529
imp 9530 89
+ 1156 112
= 9532 1119
= 633 2058
imp 9534 89
all 9535
imp 9536 89
+ 2063 127
= 17 9538
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 9537 9543
imp 9544 89
imp 9545 89
imp 2055 9546
imp 9547 89
imp 9548 89
imp 247 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
* 59 894
= 9558 17
imp 9559 89
imp 999 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
imp 9565 89
imp 5576 9566
imp 9567 89
imp 9568 89
imp 9533 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9531 9583
imp 9584 89
imp 9526 9585
imp 9586 89
+ 761 435
= 9588 794
= 1097 1159
imp 9590 89
all 9591
imp 9592 89
+ 1164 590
= 17 9594
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 9593 9599
imp 9600 89
imp 9601 89
imp 1155 9602
imp 9603 89
imp 9604 89
imp 247 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
* 324 583
= 9614 127
imp 9279 9615
imp 9485 9616
imp 9613 9617
imp 9589 9618
imp 9587 9619
= 590 0
imp 2858 9621
* 59 1035
= 9623 17
imp 9624 89
imp 999 9625
imp 9626 89
imp 9627 89
imp 2925 9628
imp 9629 89
imp 9630 89
imp 2890 9631
imp 9632 89
imp 9633 89
imp 2866 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 2864 9648
imp 9649 89
imp 9622 9650
imp 9651 89
+ 794 583
= 9653 894
= 2530 1122
imp 9655 89
all 9656
imp 9657 89
+ 1127 761
= 17 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9658 9664
imp 9665 89
imp 9666 89
imp 1118 9667
imp 9668 89
imp 9669 89
imp 247 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
= 736 1045
imp 9679 89
all 9680
imp 9681 89
+ 1050 112
= 17 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 9682 9688
imp 9689 89
imp 9690 89
imp 1042 9691
imp 9692 89
imp 9693 89
imp 247 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
= 5788 435
imp 9702 9703
imp 1184 9704
imp 9678 9705
imp 9654 9706
imp 9652 9707
all 9708
= 761 0
imp 2143 9710
* 59 1156
= 9712 17
imp 9713 89
imp 999 9714
imp 9715 89
imp 9716 89
imp 2224 9717
imp 9718 89
imp 9719 89
imp 2188 9720
imp 9721 89
imp 9722 89
imp 2151 9723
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
imp 9734 89
all 9735
imp 9736 89
imp 2149 9737
imp 9738 89
imp 9711 9739
imp 9740 89
+ 894 590
= 9742 1035
imp 9325 1186
imp 6437 9744
imp 2578 9745
imp 9743 9746
imp 9741 9747
all 9748
all 9749
= 794 0
imp 3800 9751
* 59 1119
= 9753 17
imp 9754 89
imp 999 9755
imp 9756 89
imp 9757 89
imp 3866 9758
imp 9759 89
imp 9760 89
imp 3842 9761
imp 9762 89
imp 9763 89
imp 3808 9764
imp 9765 89
imp 9766 89
all 9767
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
imp 3806 9778
imp 9779 89
imp 9752 9780
imp 9781 89
imp 999 3478
imp 2602 9783
imp 2663 9784
imp 9496 9785
imp 9782 9786
all 9787
all 9788
all 9789
imp 4186 1102
imp 4252 1190
imp 9792 89
imp 9793 89
imp 4228 9794
imp 9795 89
imp 9796 89
imp 4194 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 4192 9811
imp 9812 89
imp 9791 9813
imp 9814 89
imp 9557 1443
imp 5576 9816
imp 9533 9817
imp 9815 9818
all 9819
all 9820
all 9821
all 9822
= 4569 583
imp 9824 89
all 9825
imp 9826 89
imp 9827 1102
= 1104 1111
imp 9829 89
all 9830
imp 9831 89
= 1109 2160
imp 4605 1193
imp 9834 89
imp 9835 89
imp 9833 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9832 9850
imp 9851 89
imp 9828 9852
imp 9853 89
= 1033 1148
imp 2890 1444
imp 9855 9856
imp 9854 9857
all 9858
all 9859
all 9860
all 9861
all 9862
spec 1453 761 2499
spec 9863 590 9864
spec 9823 435 9865
spec 9790 127 9866
spec 9750 112 9867
spec 9709 17 9868
spec 9620 5 9869
mp 9520 9870 2499
mp 9486 9871 2499
mp 9485 9872 2499
mp 1796 9873 2499
mp 965 9874 2499
subst 9461 9388 112 9875 9457
subst 9387 9388 9384 9460 9876
imp 9490 9525
imp 2602 9563
imp 9879 89
imp 9880 89
imp 2663 9881
imp 9882 89
imp 9883 89
imp 9496 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9495 9898
imp 9899 89
imp 9878 9900
imp 9901 89
imp 9524 9621
imp 9557 9628
imp 9904 89
imp 9905 89
imp 5576 9906
imp 9907 89
imp 9908 89
imp 9533 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9531 9923
imp 9924 89
imp 9903 9925
imp 9926 89
* 324 590
= 9928 127
imp 9279 9929
imp 9485 9930
imp 9613 9931
imp 9589 9932
imp 9927 9933
imp 2858 9710
imp 2925 9717
imp 9936 89
imp 9937 89
imp 2890 9938
imp 9939 89
imp 9940 89
imp 2866 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 2864 9955
imp 9956 89
imp 9935 9957
imp 9958 89
= 1185 435
imp 9702 9960
imp 1184 9961
imp 9678 9962
imp 9654 9963
imp 9959 9964
all 9965
imp 2143 9751
imp 2224 9758
imp 9968 89
imp 9969 89
imp 2188 9970
imp 9971 89
imp 9972 89
imp 2151 9973
imp 9974 89
imp 9975 89
all 9976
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
imp 2149 9987
imp 9988 89
imp 9967 9989
imp 9990 89
imp 9325 3478
imp 6437 9992
imp 2578 9993
imp 9743 9994
imp 9991 9995
all 9996
all 9997
= 894 0
imp 3800 9999
* 59 1148
= 10001 17
imp 10002 89
imp 999 10003
imp 10004 89
imp 10005 89
imp 3866 10006
imp 10007 89
imp 10008 89
imp 3842 10009
imp 10010 89
imp 10011 89
imp 3808 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 3806 10026
imp 10027 89
imp 10000 10028
imp 10029 89
imp 999 9559
imp 2602 10031
imp 2663 10032
imp 9496 10033
imp 10030 10034
all 10035
all 10036
all 10037
spec 9823 583 9865
spec 10038 127 10039
spec 9998 112 10040
spec 9966 17 10041
spec 9934 5 10042
mp 9902 10043 2499
mp 9486 10044 2499
mp 9485 10045 2499
mp 1796 10046 2499
mp 965 10047 2499
subst 9386 112 9384 9877 10048
* 5 9410
= 1 9385
* 9395 583
spec 9452 583 9453
= 9385 5466
refl 9383
law 10055
subst 10054 69 9395 9443 10056
subst 9386 10052 10050 10053 10057
subst 10051 9383 10050 10058 10056
* 583 9395
* 590 9397
= 10061 1
* 5 5539
* 17 2822
= 10064 70
spec 5493 17 5494
refl 10063
law 10067
subst 10065 5539 9410 10066 10068
* 5444 17
spec 5525 17 5526
* 2831 17
* 2833 112
= 10073 9418
refl 10072
law 10075
subst 10074 2831 5444 5495 10076
= 1 10073
* 2833 1
* 590 70
= 10079 10080
* 761 59
= 3908 10082
all 10083
spec 86 583 2499
spec 10084 5 10085
spec 10081 17 10086
subst 10078 10072 10060 10087 10076
subst 10062 10072 10070 10077 10088
subst 10062 10070 10063 10071 10089
subst 10062 10063 10050 10069 10090
= 9381 5492
* 583 69
refl 10093
law 10094
subst 10092 69 9395 9443 10095
subst 9382 10060 10050 10091 10096
subst 9382 10050 9383 10059 10097
subst 9382 9383 9384 10049 10098
subst 9380 69 193 2499 10099
mp 9370 9379 10100
mp 2690 2499 10101
intro 10102
gen 10103
mp 9288 9367 10104
intro 10105
dne 10106
mp 2529 2499 10107
intro 10108
gen 10109
mp 9284 9285 10110
intro 10111
dne 10112
mp 2501 2499 10113
intro 10114
gen 10115
mp 9281 9282 10116
intro 10117
dne 10118
mp 2500 2499 10119
intro 10120
gen 10121
mp 9281 9282 10122
intro 10123
dne 10124
mp 37 2499 10125
intro 10126
gen 10127
mp 1769 8035 10128
intro 10129
dne 10130
mp 104 2499 10131
intro 10132
spec 8888 1 8889
mp 1765 10134 2499
mp 1869 10135 2499
subst 7109 1 0 10136 7111
subst 8644 0 1 10137 8892
mp 104 2499 10138
intro 10139
mp 8009 10133 10140
intro 10141
dne 10142
intro 10143
intro 10144
gen 10145
gen 10146
gen 10147
gen 10148
mp 1875 9255 10149
intro 10150
mp 1732 2499 2499
intro 10152
intro 10153
mp 1755 2499 10154
intro 10155
dne 10156
mp 1731 10157 2499
intro 10158
intro 10159
gen 10160
gen 10161
gen 10162
mp 1761 10151 10163
intro 10164
imp 1368 315
all 10166
imp 1726 10167
all 10168
imp 1341 315
all 10170
ind 1726
spec 1343 1 2499
mp 1341 10173 2499
subst 7109 1 51 10174 7111
spec 306 0 2499
subst 315 51 1 10175 10176
intro 10177
gen 10178
mp 10171 10172 10179
= 169 938
imp 10181 89
all 10182
imp 10183 89
imp 10184 286
all 10185
all 10186
* 1643 5
s 10188
= 736 10189
imp 10190 89
all 10191
imp 10192 89
* 1 10189
+ 10194 112
= 17 10195
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 10193 10200
imp 10201 89
imp 10202 89
imp 10187 10203
imp 10204 89
imp 10205 89
imp 247 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
= 5 374
imp 10215 89
imp 999 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10214 10221
spec 1412 5 2499
spec 10222 1 10223
mp 1368 10224 2499
subst 8596 5 1403 2499 8796
= 302 369
imp 10227 89
all 10228
imp 10229 89
= 302 632
imp 10231 89
all 10232
imp 10233 89
= 302 639
imp 10235 89
all 10236
imp 10237 89
imp 315 10238
imp 10234 10239
spec 322 168 2499
spec 10240 1 10241
spec 306 17 2499
mp 10230 10242 10243
imp 999 315
spec 10245 1 2499
mp 1402 10246 2499
mp 315 10244 10247
subst 315 1403 5 10226 10248
intro 10249
mp 1404 2499 2499
intro 10251
intro 10252
mp 1406 2499 10253
intro 10254
dne 10255
mp 1404 10250 10256
intro 10257
mp 1402 2499 2499
intro 10259
intro 10260
mp 1406 2499 10261
intro 10262
dne 10263
mp 1402 10258 10264
intro 10265
mp 1407 10266 2499
mp 311 2499 10267
intro 10268
gen 10269
mp 1409 10225 10270
intro 10271
dne 10272
intro 10273
gen 10274
intro 10275
gen 10276
mp 10169 10180 10277
mp 1727 10165 10278
intro 10279
imp 8183 7473
imp 7691 7486
imp 10282 89
imp 10283 89
imp 7391 10284
imp 10285 89
imp 10286 89
imp 8190 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 8189 10301
imp 10302 89
imp 10281 10303
imp 10304 89
+ 112 17
= 10306 0
imp 8289 10307
+ 590 583
* 59 10309
= 10310 17
imp 10311 89
imp 999 10312
imp 10313 89
imp 10314 89
imp 8261 10315
imp 10316 89
imp 10317 89
imp 7751 10318
imp 10319 89
imp 10320 89
imp 8295 10321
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
imp 8294 10335
imp 10336 89
imp 10308 10337
imp 10338 89
imp 8419 7043
+ 761 590
* 59 10341
= 10342 17
imp 10343 89
imp 999 10344
imp 10345 89
imp 10346 89
imp 8391 10347
imp 10348 89
imp 10349 89
imp 7875 10350
imp 10351 89
imp 10352 89
imp 8425 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 8424 10367
imp 10368 89
imp 10340 10369
imp 10370 89
* 634 1
* 973 10372
* 10373 892
* 938 17
= 10374 10375
* 903 112
s 10377
+ 10378 1
= 10379 2328
imp 10380 89
all 10381
imp 10382 89
+ 2333 10377
= 17 10384
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10383 10389
imp 10390 89
imp 10391 89
imp 2325 10392
imp 10393 89
imp 10394 89
imp 247 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
* 1043 127
s 10404
+ 10405 1
= 10406 1923
imp 10407 89
all 10408
imp 10409 89
+ 1928 10404
= 17 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10410 10416
imp 10417 89
imp 10418 89
imp 1920 10419
imp 10420 89
imp 10421 89
imp 247 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
* 1511 435
s 10431
+ 10432 1
= 10433 1589
imp 10434 89
all 10435
imp 10436 89
+ 1594 10431
= 17 10438
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
imp 10437 10443
imp 10444 89
imp 10445 89
imp 1586 10446
imp 10447 89
imp 10448 89
imp 247 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
+ 844 634
= 10458 938
+ 938 844
= 10460 903
* 1476 583
s 10462
+ 10463 1
= 10464 1660
imp 10465 89
all 10466
imp 10467 89
+ 1665 10462
= 17 10469
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10468 10474
imp 10475 89
imp 10476 89
imp 1657 10477
imp 10478 89
imp 10479 89
imp 247 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
* 10375 1
* 10489 1686
= 10490 10377
= 8518 903
imp 10492 89
all 10493
imp 10494 89
= 1686 0
imp 10495 10496
= 2530 1043
imp 10498 89
all 10499
imp 10500 89
+ 1476 112
= 10502 1157
= 633 3770
imp 10504 89
all 10505
imp 10506 89
+ 3775 127
= 17 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10507 10513
imp 10514 89
imp 10515 89
imp 3767 10516
imp 10517 89
imp 10518 89
imp 247 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
+ 794 761
* 59 10528
= 10529 17
imp 10530 89
imp 999 10531
imp 10532 89
imp 10533 89
imp 10527 10534
imp 10535 89
imp 10536 89
imp 4181 10537
imp 10538 89
imp 10539 89
imp 10503 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10501 10554
imp 10555 89
imp 10497 10556
imp 10557 89
imp 10491 10558
imp 2525 10559
imp 10457 10560
imp 10488 10561
imp 10461 10562
+ 903 938
= 10564 1043
* 1157 590
s 10566
+ 10567 1
= 10568 2761
imp 10569 89
all 10570
imp 10571 89
+ 2766 10566
= 17 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10572 10578
imp 10579 89
imp 10580 89
imp 2758 10581
imp 10582 89
imp 10583 89
imp 247 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
= 736 1589
imp 10593 89
all 10594
imp 10595 89
+ 1594 112
= 17 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10596 10602
imp 10603 89
imp 10604 89
imp 1586 10605
imp 10606 89
imp 10607 89
imp 247 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
= 7481 10404
+ 1587 1
= 10618 1043
imp 10619 89
all 10620
imp 10621 89
= 7480 0
imp 10622 10623
= 2629 1511
imp 10625 89
all 10626
imp 10627 89
+ 1157 112
= 10629 1120
= 633 4156
imp 10631 89
all 10632
imp 10633 89
+ 4161 127
= 17 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10634 10640
imp 10641 89
imp 10642 89
imp 4153 10643
imp 10644 89
imp 10645 89
imp 247 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
+ 894 794
* 59 10655
= 10656 17
imp 10657 89
imp 999 10658
imp 10659 89
imp 10660 89
imp 10654 10661
imp 10662 89
imp 10663 89
imp 4568 10664
imp 10665 89
imp 10666 89
imp 10630 10667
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
imp 10628 10681
imp 10682 89
imp 10624 10683
imp 10684 89
imp 10617 10685
imp 10616 10686
imp 7691 10687
imp 10592 10688
imp 10565 10689
all 10690
+ 1043 903
= 10692 1511
= 736 1660
imp 10694 89
all 10695
imp 10696 89
+ 1665 112
= 17 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 10697 10703
imp 10704 89
imp 10705 89
imp 1657 10706
imp 10707 89
imp 10708 89
imp 247 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
+ 1658 1
= 10718 1511
imp 10719 89
all 10720
imp 10721 89
= 10309 0
imp 10722 10723
= 3215 1476
imp 10725 89
all 10726
imp 10727 89
+ 1120 112
= 10729 2551
= 633 4543
imp 10731 89
all 10732
imp 10733 89
+ 4548 127
= 17 10735
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 10734 10740
imp 10741 89
imp 10742 89
imp 4540 10743
imp 10744 89
imp 10745 89
imp 247 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
+ 1035 894
* 59 10755
= 10756 17
imp 10757 89
imp 999 10758
imp 10759 89
imp 10760 89
imp 10754 10761
imp 10762 89
imp 10763 89
imp 4931 10764
imp 10765 89
imp 10766 89
imp 10730 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10728 10781
imp 10782 89
imp 10724 10783
imp 10784 89
imp 10311 10785
imp 10717 10786
imp 8261 10787
imp 7751 10788
imp 10693 10789
all 10790
all 10791
+ 2759 1
= 10793 1476
imp 10794 89
all 10795
imp 10796 89
= 10341 0
imp 10797 10798
= 2854 1157
imp 10800 89
all 10801
imp 10802 89
+ 2551 112
= 10804 2056
= 902 3258
imp 10806 89
all 10807
imp 10808 89
+ 3263 435
= 17 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10809 10815
imp 10816 89
imp 10817 89
imp 3255 10818
imp 10819 89
imp 10820 89
imp 247 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
= 633 3045
imp 10830 89
all 10831
imp 10832 89
+ 3050 127
= 17 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10833 10839
imp 10840 89
imp 10841 89
imp 3042 10842
imp 10843 89
imp 10844 89
imp 247 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
+ 1156 1035
* 59 10854
= 10855 17
imp 10856 89
imp 999 10857
imp 10858 89
imp 10859 89
imp 10853 10860
imp 10861 89
imp 10862 89
imp 10829 10863
imp 10864 89
imp 10865 89
imp 10805 10866
imp 10867 89
imp 10868 89
all 10869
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
imp 10803 10880
imp 10881 89
imp 10799 10882
imp 10883 89
imp 10343 10884
imp 999 10885
imp 8391 10886
imp 7875 10887
imp 8425 10888
all 10889
all 10890
all 10891
+ 2091 1
= 10893 1157
imp 10894 89
all 10895
imp 10896 89
imp 10897 1102
= 2139 1120
imp 10899 89
all 10900
imp 10901 89
+ 2056 112
= 10903 2898
= 902 3568
imp 10905 89
all 10906
imp 10907 89
+ 3573 435
= 17 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10908 10914
imp 10915 89
imp 10916 89
imp 3565 10917
imp 10918 89
imp 10919 89
imp 247 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
= 633 3258
imp 10929 89
all 10930
imp 10931 89
+ 3263 127
= 17 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10932 10938
imp 10939 89
imp 10940 89
imp 3255 10941
imp 10942 89
imp 10943 89
imp 247 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 1190
imp 10953 89
imp 10954 89
imp 10928 10955
imp 10956 89
imp 10957 89
imp 10904 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10902 10972
imp 10973 89
imp 10898 10974
imp 10975 89
imp 1096 10976
imp 999 10977
imp 10527 10978
imp 4181 10979
imp 10503 10980
all 10981
all 10982
all 10983
all 10984
= 1033 1120
+ 3768 1
= 10987 583
imp 10988 89
all 10989
imp 10990 89
imp 10991 1102
= 1104 2551
imp 10993 89
all 10994
imp 10995 89
= 1109 2197
= 902 3954
imp 10998 89
all 10999
imp 11000 89
+ 3959 435
= 17 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
imp 11001 11007
imp 11008 89
imp 11009 89
imp 3951 11010
imp 11011 89
imp 11012 89
imp 247 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 1193
imp 11022 89
imp 11023 89
imp 10997 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 10996 11038
imp 11039 89
imp 10992 11040
imp 11041 89
imp 1096 11042
imp 999 11043
imp 1094 11044
imp 4568 11045
imp 10986 11046
all 11047
all 11048
all 11049
all 11050
all 11051
spec 1225 938 2499
spec 11052 844 11053
spec 10985 892 11054
spec 10892 634 11055
spec 10792 10375 11056
spec 10691 973 11057
spec 10563 10372 11058
= 10460 1
+ 844 435
s 11061
+ 938 583
s 11063
= 11064 193
refl 11062
law 11066
subst 11065 11061 590 2499 11067
+ 435 583
+ 51 11069
+ 51 11070
= 1 11064
= 11064 1
+ 11070 51
+ 583 590
+ 51 11075
+ 11076 51
= 11077 1
+ 11069 51
+ 51 11079
+ 11075 51
+ 51 11081
= 11082 302
= 11081 1
+ 51 583
+ 435 11085
+ 583 302
+ 51 1104
= 11087 11088
+ 590 8
+ 5 6407
= 11090 11091
all 11092
spec 34 435 2499
spec 11093 51 11094
spec 11089 583 11095
+ 583 51
+ 435 11097
+ 590 51
+ 583 11099
= 11100 1104
+ 1 590
= 6407 11102
spec 15 583 2499
spec 11103 51 11104
refl 11098
law 11106
subst 11101 11097 11085 11105 11107
+ 11075 1
+ 583 6407
= 11109 11110
+ 590 5
+ 11112 1
= 11113 11090
all 11114
spec 23 435 2499
spec 11115 583 11116
spec 11111 51 11117
subst 11084 11098 11086 11108 11118
subst 11084 11086 11070 11096 11119
refl 11080
law 11121
subst 11083 11079 11070 11120 11122
+ 11076 1
+ 51 11109
= 11124 11125
+ 51 5
+ 11127 1
+ 51 8
= 11128 11129
all 11130
spec 23 51 2499
spec 11131 11069 11132
spec 11126 51 11133
subst 11078 11080 11071 11123 11134
s 11070
= 1 11077
+ 11070 0
s 11138
+ 11076 0
s 11140
= 11141 193
add0 11070
law 11143
refl 11139
law 11145
subst 11142 11138 11070 11144 11146
addS 11070 0
law 11148
subst 11078 11139 11136 11147 11149
refl 11074
law 11151
subst 11137 11074 11136 11150 11152
= 11063 1
+ 11085 435
+ 51 590
+ 11156 583
= 11157 1
+ 51 7480
+ 51 10309
= 11160 302
spec 11103 435 11104
refl 11159
law 11163
subst 11161 7480 11069 11162 11164
+ 11156 1
+ 51 6407
= 11166 11167
spec 11131 583 11132
spec 11168 435 11169
subst 11158 11159 11070 11165 11170
+ 1 583
= 11063 11172
= 938 1
= 1 11099
= 11099 1
+ 583 0
s 11177
+ 590 0
s 11179
= 11180 193
add0 583
law 11182
refl 11178
law 11184
subst 11181 11177 583 11183 11185
addS 583 0
law 11187
subst 11176 11178 844 11186 11188
refl 11097
law 11190
subst 11175 11097 844 11189 11191
subst 11174 11097 11085 11105 11192
refl 11061
law 11194
subst 11173 844 11085 11193 11195
subst 11154 11155 11070 11171 11196
subst 11065 11061 11070 11197 11067
subst 11073 11136 11074 11153 11198
subst 11073 11074 11071 11135 11199
subst 11072 11062 11071 11200 11067
+ 51 435
+ 11085 11202
+ 11156 11085
= 11204 1
+ 583 11202
+ 51 11206
+ 590 11085
+ 51 11208
= 11209 302
= 11208 1
+ 590 302
= 11212 11167
+ 761 8
+ 5 2536
= 11214 11215
all 11216
spec 34 583 2499
spec 11217 51 11218
spec 11213 435 11219
subst 11211 11159 11070 11165 11220
refl 11207
law 11222
subst 11210 11206 11070 11221 11223
spec 11168 11202 11169
subst 11205 11207 11071 11224 11225
+ 11085 634
+ 11156 844
= 11228 11166
= 844 1
+ 435 51
= 1104 11172
spec 15 435 2499
spec 11232 51 11233
= 1 11097
= 11097 1
+ 435 0
s 11237
= 11178 193
add0 435
law 11240
refl 11238
law 11242
subst 11239 11237 435 11241 11243
addS 435 0
law 11245
subst 11236 11238 634 11244 11246
refl 11231
law 11248
subst 11235 11231 634 11247 11249
subst 11230 11231 11202 11234 11250
refl 11227
law 11252
subst 11229 634 11202 11251 11253
+ 1 844
= 10460 11255
refl 10458
law 11257
subst 11256 844 11085 11193 11258
subst 11060 11227 11203 11254 11259
subst 11060 11203 11071 11226 11260
subst 11060 11071 11062 11201 11261
subst 11060 11062 938 11068 11262
mp 10459 11059 11263
= 736 1478
imp 11265 89
all 11266
imp 11267 89
+ 1483 112
= 17 11269
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 11268 11274
imp 11275 89
imp 11276 89
imp 1475 11277
imp 11278 89
imp 11279 89
imp 247 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
* 1476 112
s 11289
+ 11290 1
= 11291 1660
imp 11292 89
all 11293
imp 11294 89
+ 1665 11289
= 17 11296
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
imp 11295 11301
imp 11302 89
imp 11303 89
imp 1657 11304
imp 11305 89
imp 11306 89
imp 247 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11288 11315
spec 884 590 2499
spec 11316 17 11317
mp 1796 11318 2499
mp 10457 11264 11319
* 1511 112
s 11321
+ 11322 1
= 11323 1589
imp 11324 89
all 11325
imp 11326 89
+ 1594 11321
= 17 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 11327 11333
imp 11334 89
imp 11335 89
imp 1586 11336
imp 11337 89
imp 11338 89
imp 247 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 9325 11347
spec 884 583 2499
spec 11348 5 11349
mp 1820 11350 2499
mp 10430 11320 11351
* 1043 112
s 11353
+ 11354 1
= 11355 1923
imp 11356 89
all 11357
imp 11358 89
+ 1928 11353
= 17 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11359 11365
imp 11366 89
imp 11367 89
imp 1920 11368
imp 11369 89
imp 11370 89
imp 247 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 9702 11379
spec 884 435 2499
spec 11380 1 11381
mp 9279 11382 2499
mp 10403 11352 11383
* 10375 973
* 11385 1686
= 11386 1
* 5 10372
* 11388 127
* 844 11389
* 973 1
* 11391 112
* 634 11392
+ 11390 11393
* 17 973
* 11395 435
* 938 11396
* 10375 5
* 11398 127
* 844 11399
+ 11397 11400
= 11401 1
* 844 17
* 634 17
+ 11403 11404
* 938 112
* 844 112
+ 11406 11407
* 193 112
= 11408 11409
= 1 761
= 1 11063
subst 11412 11061 590 2499 11195
refl 590
law 11414
subst 11411 590 11061 11413 11415
= 11408 1
+ 5451 9410
+ 17 11418
+ 17 11419
* 11062 17
* 11064 112
= 1 11422
= 11422 1
* 11071 17
+ 51 11076
* 11426 112
= 11427 1
* 51 17
* 11070 17
+ 11429 11430
* 51 112
* 11076 112
+ 11432 11433
= 11434 1
+ 17 11430
+ 112 11433
= 11437 113
= 11433 1
* 11069 17
+ 11429 11440
* 11075 112
+ 11432 11442
= 11443 1
+ 17 11440
+ 112 11442
= 11446 113
= 11442 1
+ 5464 5539
+ 9401 2822
= 11450 1
+ 5451 5539
* 112 583
+ 11453 2822
+ 11453 1
= 11454 11455
refl 11452
law 11457
subst 11456 5539 9410 10066 11458
+ 1 2822
= 11450 11460
refl 11449
law 11462
subst 11461 5464 5451 9404 11463
subst 11451 11452 11418 11459 11464
* 11075 1
+ 6535 5492
= 11466 11467
* 11112 1
+ 5492 59
= 11469 11470
all 11471
spec 80 435 2499
spec 11472 583 11473
spec 11468 17 11474
subst 11448 11449 11418 11465 11475
refl 11445
law 11477
subst 11447 11440 11418 11476 11478
+ 1 11442
= 11443 11480
spec 56 17 2499
refl 11441
law 11483
subst 11481 11429 17 11482 11484
subst 11444 11445 11419 11479 11485
* 11076 1
+ 55 11466
= 11487 11488
* 11127 1
+ 55 59
= 11490 11491
all 11492
spec 80 51 2499
spec 11493 11069 11494
spec 11489 17 11495
subst 11439 11441 11419 11486 11496
refl 11436
law 11498
subst 11438 11430 11419 11497 11499
+ 1 11433
= 11434 11501
refl 11431
law 11503
subst 11502 11429 17 11482 11504
subst 11435 11436 11420 11500 11505
* 11426 1
+ 55 11487
= 11507 11508
spec 11493 11070 11494
spec 11509 17 11510
subst 11428 11431 11420 11506 11511
= 11422 9418
refl 11421
law 11514
subst 11513 11062 11071 11200 11515
subst 11424 11425 11420 11512 11516
subst 11423 11421 11420 11517 11515
+ 17 9410
+ 17 5451
+ 11519 11520
* 112 590
+ 112 11522
+ 112 11453
+ 11523 11524
= 11525 1
+ 9410 11520
+ 17 11527
+ 11522 11524
+ 112 11529
= 11530 113
= 11529 1
+ 9410 5451
+ 17 11533
+ 11522 11453
+ 112 11535
= 11536 113
+ 11522 1
+ 1 11522
= 11538 11539
spec 15 9410 2499
spec 11540 5451 11541
refl 11534
law 11543
subst 11537 11533 11418 11542 11544
+ 11522 113
+ 112 11538
= 11546 11547
* 127 761
+ 11549 8
+ 11549 1
+ 5 11551
= 11550 11552
all 11553
spec 34 9410 2499
spec 11554 17 11555
spec 11548 5451 11556
subst 11532 11534 11419 11545 11557
refl 11528
law 11559
subst 11531 11527 11419 11558 11560
+ 11523 1
= 11562 11547
+ 127 5
+ 11564 1
+ 127 8
= 11565 11566
all 11567
spec 23 17 2499
spec 11568 9410 11569
spec 11563 11520 11570
subst 11526 11528 11420 11561 11571
+ 11519 11404
+ 11523 11407
= 11574 11562
= 11407 1
* 11202 17
* 11085 112
= 11578 1
+ 11429 5464
+ 11432 9401
= 11581 1
+ 17 5464
+ 112 9401
= 11584 113
refl 11583
law 11586
subst 11585 5464 5451 9404 11587
+ 1 9401
= 11581 11589
refl 11580
law 11591
subst 11590 11429 17 11482 11592
subst 11582 11583 11520 11588 11593
* 11085 1
+ 55 6535
= 11595 11596
spec 11493 435 11494
spec 11597 17 11598
subst 11579 11580 11520 11594 11599
= 11407 9418
refl 11404
law 11602
subst 11601 634 11202 11251 11603
subst 11576 11577 11520 11600 11604
refl 11573
law 11606
subst 11575 11404 11520 11605 11607
+ 1 11407
= 11408 11609
= 11406 1
* 11085 17
* 11156 112
= 11613 1
+ 11429 5539
+ 11432 2822
= 11616 1
+ 17 5539
+ 112 2822
= 11619 113
refl 11618
law 11621
subst 11620 5539 9410 10066 11622
= 11616 11460
refl 11615
law 11625
subst 11624 11429 17 11482 11626
subst 11617 11618 11519 11623 11627
* 11156 1
+ 55 5492
= 11629 11630
spec 11493 583 11494
spec 11631 17 11632
subst 11614 11615 11519 11628 11633
= 11406 9418
refl 11403
law 11636
subst 11635 844 11085 11193 11637
subst 11611 11612 11519 11634 11638
refl 11405
law 11640
subst 11610 11403 11519 11639 11641
subst 11417 11573 11521 11608 11642
subst 11417 11521 11420 11572 11643
subst 11417 11420 11421 11518 11644
subst 11410 11061 590 11416 11645
* 938 1
+ 11647 11400
= 11648 11408
= 1 11396
+ 583 634
= 11651 590
imp 8329 1102
imp 2578 9152
imp 11654 89
imp 11655 89
imp 8335 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 8334 11670
imp 11671 89
imp 11653 11672
imp 11673 89
+ 590 844
= 11675 761
* 70 435
= 11677 112
imp 2525 11678
imp 1796 11679
imp 9485 11680
imp 11676 11681
imp 9520 11682
+ 761 938
= 11684 794
= 5577 127
imp 10616 11686
imp 7415 11687
imp 9613 11688
imp 11685 11689
imp 9587 11690
all 11691
+ 794 903
= 11693 894
imp 10717 5789
imp 1184 11695
imp 1147 11696
imp 11694 11697
imp 9652 11698
all 11699
all 11700
imp 999 1186
imp 6437 11702
imp 2578 11703
imp 8335 11704
imp 9741 11705
all 11706
all 11707
all 11708
imp 3800 1102
imp 3866 1190
imp 11711 89
imp 11712 89
imp 3842 11713
imp 11714 89
imp 11715 89
imp 3808 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 3806 11730
imp 11731 89
imp 11710 11732
imp 11733 89
imp 2602 1443
imp 2663 11735
imp 9496 11736
imp 11734 11737
all 11738
all 11739
all 11740
all 11741
= 4182 583
imp 11743 89
all 11744
imp 11745 89
imp 11746 1102
= 1104 1148
imp 11748 89
all 11749
imp 11750 89
= 1109 2048
imp 4228 1193
imp 11753 89
imp 11754 89
imp 11752 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11751 11769
imp 11770 89
imp 11747 11771
imp 11772 89
= 1033 1119
imp 5576 1444
imp 11774 11775
imp 11773 11776
all 11777
all 11778
all 11779
all 11780
all 11781
spec 1453 590 2499
spec 11782 583 11783
spec 11742 127 11784
spec 11709 634 11785
spec 11701 17 11786
spec 11692 5 11787
spec 11683 10372 11788
mp 11674 11789 2499
= 11675 1
subst 11412 11061 11070 11197 11195
= 11675 6407
refl 11651
law 11794
subst 11793 634 11202 11251 11795
subst 11791 11206 11070 11221 11796
subst 11791 11070 11061 11792 11797
subst 11791 11061 590 2499 11798
mp 11652 11790 11799
mp 1796 11800 2499
mp 1820 11801 2499
mp 10403 11802 11383
refl 11389
law 11804
subst 11650 11389 17 11803 11805
* 844 1
+ 11406 11807
= 11808 11408
= 1 11399
= 11061 590
imp 8360 2119
imp 8391 5793
imp 11813 89
imp 11814 89
imp 2578 11815
imp 11816 89
imp 11817 89
imp 8367 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 8365 11832
imp 11833 89
imp 11812 11834
imp 11835 89
= 2629 903
imp 11837 89
all 11838
imp 11839 89
imp 11840 1102
= 2530 794
imp 11842 89
all 11843
imp 11844 89
= 10502 1156
imp 10527 1190
imp 11847 89
imp 11848 89
imp 2663 11849
imp 11850 89
imp 11851 89
imp 11846 11852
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
imp 11845 11866
imp 11867 89
imp 11841 11868
imp 11869 89
= 11063 761
* 10489 127
= 11872 112
imp 9702 11873
imp 10457 11874
imp 9485 11875
imp 11871 11876
imp 11870 11877
= 3215 1043
imp 11879 89
all 11880
imp 11881 89
imp 11882 3475
= 2629 894
imp 11884 89
all 11885
imp 11886 89
= 10629 1119
imp 10654 3482
imp 11889 89
imp 11890 89
imp 5576 11891
imp 11892 89
imp 11893 89
imp 11888 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11887 11908
imp 11909 89
imp 11883 11910
imp 11911 89
+ 903 590
= 11913 794
= 1539 127
imp 9325 11915
imp 7691 11916
imp 9613 11917
imp 11914 11918
imp 11912 11919
all 11920
= 2854 1511
imp 11922 89
all 11923
imp 11924 89
imp 11925 9525
= 3215 1035
imp 11927 89
all 11928
imp 11929 89
= 10729 1148
imp 10754 9563
imp 11932 89
imp 11933 89
imp 2890 11934
imp 11935 89
imp 11936 89
imp 11931 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11930 11951
imp 11952 89
imp 11926 11953
imp 11954 89
+ 1043 761
= 11956 894
imp 11288 5578
imp 8261 11958
imp 1147 11959
imp 11957 11960
imp 11955 11961
all 11962
all 11963
= 2139 1476
imp 11965 89
all 11966
imp 11967 89
imp 11968 9621
= 2854 1156
imp 11970 89
all 11971
imp 11972 89
= 10804 1111
imp 10853 9628
imp 11975 89
imp 11976 89
imp 2188 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11973 11994
imp 11995 89
imp 11969 11996
imp 11997 89
imp 999 5789
imp 8391 11999
imp 2578 12000
imp 8367 12001
imp 11998 12002
all 12003
all 12004
all 12005
= 3796 1157
imp 12007 89
all 12008
imp 12009 89
imp 12010 1102
= 2139 1119
imp 12012 89
all 12013
imp 12014 89
= 10903 2543
imp 3842 10955
imp 12017 89
imp 12018 89
imp 12016 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12015 12033
imp 12034 89
imp 12011 12035
imp 12036 89
imp 10527 1443
imp 2663 12038
imp 11846 12039
imp 12037 12040
all 12041
all 12042
all 12043
all 12044
spec 11782 844 11783
spec 12045 112 12046
spec 12006 435 12047
spec 11964 17 12048
spec 11921 973 12049
spec 11878 1 12050
mp 11836 12051 2499
mp 11811 12052 2499
mp 1796 12053 2499
mp 10430 12054 11351
mp 9279 12055 2499
refl 11392
law 12057
subst 11810 11392 17 12056 12058
subst 11809 17 11392 12059 11641
subst 11649 17 11389 11806 12060
subst 11402 11405 10375 11646 12061
* 5 112
* 1 12063
* 5 6527
* 1 12065
* 112 6563
* 5 12067
* 1 12068
* 5 11453
* 1 12070
* 1 5449
* 5 6524
* 1 12073
* 127 6563
* 5 12075
* 1 12076
* 1 5436
+ 12077 12078
+ 12074 12079
+ 12072 12080
+ 12071 12081
+ 12069 12082
+ 12066 12083
+ 12064 12084
= 1 11401
+ 12069 12071
+ 12066 12087
+ 12064 12088
+ 12081 12089
* 17 6563
* 5 12091
* 583 590
* 435 12093
* 17 12094
* 5 12095
* 17 5441
* 5 12097
+ 12096 12098
+ 12092 12099
+ 9391 12100
* 17 127
* 5 12102
* 17 5435
* 5 12104
* 127 12093
* 17 12106
* 5 12107
* 127 590
* 17 12109
* 5 12110
+ 12108 12111
+ 12105 12112
+ 12103 12113
+ 12101 12114
= 12115 1
+ 12071 12080
+ 12069 12117
+ 12066 12118
+ 12064 12119
+ 12072 12120
+ 12111 12100
+ 12108 12122
+ 12105 12123
+ 12103 12124
+ 9391 12125
= 12126 1
+ 12072 12119
+ 12064 12128
+ 9391 12124
+ 12103 12130
+ 12103 1
= 12131 12132
= 12130 1
+ 12072 12118
+ 12066 12135
+ 9391 12123
+ 12105 12137
+ 12105 1
= 12138 12139
= 12137 1
+ 12072 12117
+ 12069 12142
+ 9391 12122
+ 12108 12144
+ 12108 1
= 12145 12146
+ 12111 1
+ 9391 12148
+ 9391 1
+ 12111 12150
= 12149 12151
* 17 11453
+ 12153 8
+ 12153 1
+ 5 12155
= 12154 12156
all 12157
spec 34 12072 2499
spec 12158 12071 12159
spec 12152 12080 12160
refl 12143
law 12162
subst 12147 12142 12082 12161 12163
+ 9391 12146
+ 12108 12150
= 12165 12166
spec 12158 12069 12159
spec 12167 12117 12168
subst 12141 12143 12083 12164 12169
refl 12136
law 12171
subst 12140 12135 12083 12170 12172
+ 9391 12139
+ 12105 12150
= 12174 12175
spec 12158 12066 12159
spec 12176 12118 12177
subst 12134 12136 12084 12173 12178
refl 12129
law 12180
subst 12133 12128 12084 12179 12181
+ 9391 12132
+ 12103 12150
= 12183 12184
spec 12158 12064 12159
spec 12185 12119 12186
subst 12127 12129 12085 12182 12187
+ 12080 12089
+ 12072 12189
+ 12100 12114
+ 9391 12191
= 12192 12150
= 12191 1
+ 12071 12079
+ 12069 12195
+ 12066 12196
+ 12064 12197
+ 12074 12198
+ 12111 12099
+ 12108 12200
+ 12105 12201
+ 12103 12202
+ 12092 12203
= 12204 1
+ 12074 12197
+ 12064 12206
+ 12092 12202
+ 12103 12208
= 12209 12132
= 12208 1
+ 12074 12196
+ 12066 12212
+ 12092 12201
+ 12105 12214
= 12215 12139
= 12214 1
+ 12074 12195
+ 12069 12218
+ 12092 12200
+ 12108 12220
= 12221 12146
+ 12092 12148
+ 12092 1
+ 12111 12224
= 12223 12225
* 112 12093
* 17 12227
+ 12228 8
+ 12228 1
+ 5 12230
= 12229 12231
all 12232
spec 34 12074 2499
spec 12233 12071 12234
spec 12226 12079 12235
refl 12219
law 12237
subst 12222 12218 12117 12236 12238
+ 12092 12146
+ 12108 12224
= 12240 12241
spec 12233 12069 12234
spec 12242 12195 12243
subst 12217 12219 12118 12239 12244
refl 12213
law 12246
subst 12216 12212 12118 12245 12247
+ 12092 12139
+ 12105 12224
= 12249 12250
spec 12233 12066 12234
spec 12251 12196 12252
subst 12211 12213 12119 12248 12253
refl 12207
law 12255
subst 12210 12206 12119 12254 12256
+ 12092 12132
+ 12103 12224
= 12258 12259
spec 12233 12064 12234
spec 12260 12197 12261
subst 12205 12207 12120 12257 12262
+ 12079 12089
+ 12074 12264
+ 12099 12114
+ 12092 12266
= 12267 12224
= 12266 1
+ 12071 12078
+ 12069 12270
+ 12066 12271
+ 12064 12272
+ 12077 12273
+ 12111 12098
+ 12108 12275
+ 12105 12276
+ 12103 12277
+ 12096 12278
= 12279 1
+ 12077 12272
+ 12064 12281
+ 12096 12277
+ 12103 12283
= 12284 12132
= 12283 1
+ 12077 12271
+ 12066 12287
+ 12096 12276
+ 12105 12289
= 12290 12139
= 12289 1
+ 12077 12270
+ 12069 12293
+ 12096 12275
+ 12108 12295
= 12296 12146
+ 12096 12148
+ 12096 1
+ 12111 12299
= 12298 12300
* 590 761
* 583 12302
* 112 12303
* 17 12304
+ 12305 8
+ 12305 1
+ 5 12307
= 12306 12308
all 12309
spec 34 12077 2499
spec 12310 12071 12311
spec 12301 12078 12312
refl 12294
law 12314
subst 12297 12293 12195 12313 12315
+ 12096 12146
+ 12108 12299
= 12317 12318
spec 12310 12069 12311
spec 12319 12270 12320
subst 12292 12294 12196 12316 12321
refl 12288
law 12323
subst 12291 12287 12196 12322 12324
+ 12096 12139
+ 12105 12299
= 12326 12327
spec 12310 12066 12311
spec 12328 12271 12329
subst 12286 12288 12197 12325 12330
refl 12282
law 12332
subst 12285 12281 12197 12331 12333
+ 12096 12132
+ 12103 12299
= 12335 12336
spec 12310 12064 12311
spec 12337 12272 12338
subst 12280 12282 12198 12334 12339
+ 12078 12089
+ 12077 12341
+ 12098 12114
+ 12096 12343
= 12344 12299
= 12343 1
+ 12078 12088
+ 12064 12347
+ 12098 12113
+ 12103 12349
= 12350 12132
= 12349 1
+ 12078 12087
+ 12066 12353
+ 12098 12112
+ 12105 12355
= 12356 12139
= 12355 1
+ 12078 12071
+ 12069 12359
+ 12098 12111
+ 12108 12361
= 12362 12146
+ 12098 1
+ 1 12098
= 12364 12365
spec 15 12078 2499
spec 12366 12071 12367
refl 12360
law 12369
subst 12363 12359 12270 12368 12370
+ 12098 12146
+ 12108 12364
= 12372 12373
* 583 761
* 112 12375
* 17 12376
+ 12377 8
+ 12377 1
+ 5 12379
= 12378 12380
all 12381
spec 34 12078 2499
spec 12382 12069 12383
spec 12374 12071 12384
subst 12358 12360 12271 12371 12385
refl 12354
law 12387
subst 12357 12353 12271 12386 12388
+ 12098 12139
+ 12105 12364
= 12390 12391
spec 12382 12066 12383
spec 12392 12087 12393
subst 12352 12354 12272 12389 12394
refl 12348
law 12396
subst 12351 12347 12272 12395 12397
+ 12098 12132
+ 12103 12364
= 12399 12400
spec 12382 12064 12383
spec 12401 12088 12402
subst 12346 12348 12273 12398 12403
refl 12342
law 12405
subst 12345 12341 12273 12404 12406
+ 12099 1
+ 12096 12364
= 12408 12409
+ 12305 5
+ 12411 1
= 12412 12306
all 12413
spec 23 12077 2499
spec 12414 12078 12415
spec 12410 12089 12416
subst 12269 12342 12274 12407 12417
subst 12269 12274 12198 12340 12418
refl 12265
law 12420
subst 12268 12264 12198 12419 12421
+ 12100 1
+ 12092 12408
= 12423 12424
+ 12228 5
+ 12426 1
= 12427 12229
all 12428
spec 23 12074 2499
spec 12429 12079 12430
spec 12425 12089 12431
subst 12194 12265 12199 12422 12432
subst 12194 12199 12120 12263 12433
refl 12190
law 12435
subst 12193 12189 12120 12434 12436
+ 12101 1
+ 9391 12423
= 12438 12439
+ 12153 5
+ 12441 1
= 12442 12154
all 12443
spec 23 12072 2499
spec 12444 12080 12445
spec 12440 12089 12446
subst 12116 12190 12121 12437 12447
subst 12116 12121 12085 12188 12448
+ 12081 11393
+ 12101 11400
= 12451 12438
= 11400 1
+ 12064 12071
* 11202 12454
+ 12103 12111
* 11085 12456
= 12457 1
+ 12066 12069
+ 12454 12459
+ 12105 12108
+ 12456 12461
= 12462 1
+ 12071 12459
+ 12064 12464
+ 12111 12461
+ 12103 12466
= 12467 12132
= 12466 1
+ 12071 12069
+ 12066 12470
+ 12111 12108
+ 12105 12472
= 12473 12139
+ 1 12111
= 12148 12475
spec 15 12071 2499
spec 12476 12069 12477
refl 12471
law 12479
subst 12474 12470 12087 12478 12480
+ 12111 12139
+ 12105 12148
= 12482 12483
* 435 761
* 112 12485
* 17 12486
+ 12487 8
+ 12487 1
+ 5 12489
= 12488 12490
all 12491
spec 34 12071 2499
spec 12492 12066 12493
spec 12484 12069 12494
subst 12469 12471 12088 12481 12495
refl 12465
law 12497
subst 12468 12464 12088 12496 12498
+ 12456 1
+ 12103 12148
= 12500 12501
* 17 6527
+ 12503 5
+ 12504 1
+ 12503 8
= 12505 12506
all 12507
spec 23 12064 2499
spec 12508 12071 12509
spec 12502 12459 12510
subst 12463 12465 12089 12499 12511
* 51 12454
* 435 12454
+ 12513 12514
* 51 12456
* 583 12456
+ 12516 12517
= 12518 1
+ 12454 12514
+ 12456 12517
= 12521 12500
= 12517 1
* 435 12064
* 435 12071
+ 12524 12525
* 583 12103
* 583 12111
+ 12527 12528
= 12529 1
+ 12066 12525
+ 12105 12528
= 12532 12139
= 12528 1
* 435 12070
* 1 12535
* 583 12110
* 5 12537
= 12538 59
= 12537 1
* 435 11453
* 5 12541
* 583 12109
* 17 12543
= 12544 70
= 12543 1
* 6527 583
spec 6545 583 6552
* 2826 583
* 2828 590
= 12550 5466
refl 12549
law 12552
subst 12551 2826 6527 6556 12553
= 1 12550
* 2828 1
* 583 6533
= 12556 12557
spec 9432 112 9433
spec 12558 583 12559
subst 12555 12549 12541 12560 12553
subst 12546 12549 12547 12554 12561
subst 12546 12547 12067 12548 12562
refl 12542
law 12564
subst 12545 12541 12067 12563 12565
* 9408 11453
spec 9413 11453 9414
* 6546 11453
* 5539 12109
* 1 12109
= 12570 12571
refl 12569
law 12573
subst 12572 6546 9408 9420 12574
= 1 12570
spec 9427 11453 9434
subst 12576 12569 12535 12577 12574
subst 12540 12569 12567 12575 12578
subst 12540 12567 12542 12568 12579
subst 12540 12542 12068 12566 12580
refl 12536
law 12582
subst 12539 12535 12068 12581 12583
* 5468 12070
* 5444 1
* 5 6535
= 12586 12587
spec 86 1 2499
spec 85 435 12589
spec 12588 12070 12590
* 5453 12070
* 2831 12110
* 1 12110
= 12593 12594
spec 6537 1 6538
refl 12592
law 12597
subst 12595 5453 5468 12596 12598
= 1 12593
spec 9432 1 9433
spec 5481 12070 12601
subst 12600 12592 12525 12602 12598
subst 12534 12592 12585 12599 12603
subst 12534 12585 12536 12591 12604
subst 12534 12536 12069 12584 12605
refl 12531
law 12607
subst 12533 12525 12069 12606 12608
+ 1 12528
= 12529 12610
= 12527 1
* 435 12063
* 1 12613
* 583 12102
* 5 12615
= 12616 59
= 12615 1
* 5 2826
* 17 2828
= 12620 70
refl 12619
law 12622
subst 12621 2826 6527 6556 12623
* 9408 112
spec 9413 112 9414
* 6546 112
* 5539 127
= 12628 6605
refl 12627
law 12630
subst 12629 6546 9408 9420 12631
= 1 12628
spec 9427 112 9434
subst 12633 12627 12613 12634 12631
subst 12618 12627 12625 12632 12635
subst 12618 12625 12619 12626 12636
subst 12618 12619 12065 12624 12637
refl 12614
law 12639
subst 12617 12613 12065 12638 12640
* 5468 12063
spec 12588 12063 12590
* 5453 12063
* 2831 12102
* 1 12102
= 12645 12646
refl 12644
law 12648
subst 12647 5453 5468 12596 12649
= 1 12645
spec 5481 12063 12601
subst 12651 12644 12524 12652 12649
subst 12612 12644 12642 12650 12653
subst 12612 12642 12614 12643 12654
subst 12612 12614 12066 12641 12655
refl 12526
law 12657
subst 12611 12524 12066 12656 12658
subst 12530 12531 12459 12609 12659
* 583 12132
+ 12527 6535
= 12661 12662
* 590 8
+ 9428 5492
= 12664 12665
all 12666
spec 74 435 2499
spec 12667 12064 12668
spec 12663 12071 12669
subst 12523 12526 12459 12660 12670
refl 12520
law 12672
subst 12522 12514 12459 12671 12673
+ 1 12517
= 12518 12675
= 12516 1
* 51 12064
* 51 12071
+ 12678 12679
* 51 12103
* 51 12111
+ 12681 12682
= 12683 1
+ 12064 12679
+ 12103 12682
= 12686 12132
spec 56 12071 2499
refl 12685
law 12689
subst 12687 12679 12071 12688 12690
+ 1 12682
= 12683 12692
spec 56 12064 2499
refl 12680
law 12695
subst 12693 12678 12064 12694 12696
subst 12684 12685 12454 12691 12697
* 51 12132
+ 12681 55
= 12699 12700
* 51 8
+ 233 55
= 12702 12703
all 12704
spec 74 51 2499
spec 12705 12064 12706
spec 12701 12071 12707
subst 12677 12680 12454 12698 12708
refl 12515
law 12710
subst 12676 12513 12454 12709 12711
subst 12519 12520 12460 12674 12712
spec 11597 12454 11598
subst 12458 12515 12460 12713 12714
subst 12458 12460 12089 12512 12715
* 11202 11392
* 11085 11399
= 12718 11595
= 11399 1
* 1 5444
+ 64 12721
* 12722 112
* 5 5446
+ 9395 12724
* 12725 127
= 12726 1
* 64 112
* 12721 112
+ 12728 12729
* 9395 127
* 12724 127
+ 12731 12732
= 12733 1
+ 12064 12729
+ 12103 12732
= 12736 12132
= 12732 1
* 5444 112
* 1 12739
* 5446 127
* 5 12741
= 12742 59
= 12741 1
* 5 9401
* 590 127
* 17 12746
= 12747 70
spec 5493 112 5494
refl 12745
law 12750
subst 12748 9401 11453 12749 12751
spec 5525 112 5526
subst 12744 12745 12070 12752 12753
refl 12740
law 12755
subst 12743 12739 12070 12754 12756
* 12724 1
* 5 5523
= 12758 12759
spec 85 5444 12589
spec 12760 112 12761
subst 12738 12740 12071 12757 12762
refl 12735
law 12764
subst 12737 12729 12071 12763 12765
+ 1 12732
= 12733 12767
* 9395 1
* 5 70
= 12769 12770
spec 85 5 12589
spec 12771 112 12772
refl 12730
law 12774
subst 12768 12728 12064 12773 12775
subst 12734 12735 12454 12766 12776
* 12725 1
+ 12769 12758
= 12778 12779
+ 9397 5
* 12781 1
+ 9450 59
= 12782 12783
all 12784
spec 80 64 2499
spec 12785 12721 12786
spec 12780 112 12787
subst 12727 12730 12454 12777 12788
= 11399 6605
= 11398 1
+ 5 5444
* 12792 1
+ 17 5446
* 12794 5
= 12795 1
+ 59 12586
* 5446 5
+ 69 12798
= 12799 1
+ 64 12586
+ 9395 12798
+ 9395 1
= 12802 12803
= 12798 1
* 5 6536
* 5 590
* 17 12807
= 12808 1
* 64 583
spec 12771 583 12772
* 69 590
= 12812 5466
= 70 5506
spec 66 5 2499
spec 12814 1 12815
refl 5577
law 12817
subst 12813 59 64 12816 12818
= 1 12812
spec 5458 1 5459
spec 84 583 12821
subst 12820 5577 12806 12822 12818
subst 12809 5577 12810 12819 12823
subst 12809 12810 12721 12811 12824
* 17 9428
= 12826 70
spec 5493 1 5494
refl 12587
law 12829
subst 12827 6535 6536 12828 12830
spec 5525 1 5526
subst 12805 12587 12806 12831 12832
subst 12805 12806 12721 12825 12833
refl 12801
law 12835
subst 12804 12586 12721 12834 12836
+ 1 12798
= 12799 12838
refl 12797
law 12840
subst 12839 59 64 12816 12841
subst 12800 12801 12722 12837 12842
* 12794 1
+ 70 5523
= 12844 12845
* 135 1
+ 324 59
= 12847 12848
all 12849
spec 80 5 2499
spec 12850 5444 12851
spec 12846 1 12852
subst 12796 12797 12722 12843 12853
= 11398 64
= 10375 1
* 11085 5
* 11156 17
= 12858 1
+ 233 2831
+ 11429 2833
= 12861 1
+ 5 2831
+ 17 2833
= 12864 25
refl 12863
law 12866
subst 12865 2831 5444 5495 12867
+ 1 2833
= 12861 12869
spec 56 5 2499
refl 12860
law 12872
subst 12870 233 5 12871 12873
subst 12862 12863 12792 12868 12874
spec 11631 5 11632
subst 12859 12860 12792 12875 12876
= 10375 5506
refl 973
law 12879
subst 12878 844 11085 11193 12880
subst 12856 12857 12792 12877 12881
refl 11391
law 12883
subst 12855 973 12792 12882 12884
subst 12791 12793 12722 12854 12885
subst 12790 11391 12722 12886 12058
subst 12720 12723 12454 12789 12887
refl 12717
law 12889
subst 12719 11392 12454 12888 12890
* 1 11399
= 11400 12892
refl 11393
law 12894
subst 12893 634 11202 11251 12895
subst 12453 12717 12455 12891 12896
subst 12453 12455 12089 12716 12897
refl 12450
law 12899
subst 12452 11393 12089 12898 12900
+ 1 11400
= 11401 12902
= 11397 1
+ 12072 12074
* 11085 12905
+ 9391 12092
* 11156 12907
= 12908 1
+ 12905 12079
+ 12907 1
+ 9391 12224
= 12911 12912
spec 12444 12074 12445
spec 12913 12079 12914
* 51 12905
* 583 12905
+ 12916 12917
* 51 12907
* 590 12907
+ 12919 12920
= 12921 1
+ 12905 12917
+ 12907 12920
= 12924 12911
= 12920 1
+ 12078 12077
spec 12366 12077 12367
* 583 12072
* 583 12074
+ 12929 12930
* 590 9391
* 590 12092
+ 12932 12933
= 12934 1
+ 12078 12930
+ 12098 12933
= 12937 12364
= 12933 1
* 583 12073
* 1 12940
* 590 12091
* 5 12942
= 12943 59
= 12942 1
* 583 6524
* 5 12946
* 590 6563
* 17 12948
= 12949 70
= 12948 1
* 590 583
* 435 12952
= 12953 5453
spec 5493 435 5494
refl 6532
law 12956
subst 12954 2823 6563 12955 12957
spec 5501 435 5502
* 3522 583
= 12960 6536
refl 2829
law 12962
subst 12961 2828 5435 5508 12963
= 1 12960
* 590 5453
= 3523 12966
spec 10084 127 10085
spec 12967 435 12968
subst 12965 2829 12946 12969 12963
subst 12951 2829 6529 12964 12970
subst 12951 6529 6532 12959 12971
subst 12951 6532 12075 12958 12972
refl 12947
law 12974
subst 12950 12946 12075 12973 12975
* 5444 6524
spec 5525 6524 5526
* 2831 6524
* 2833 6563
* 1 6563
= 12980 12981
refl 12979
law 12983
subst 12982 2831 5444 5495 12984
= 1 12980
spec 10081 6524 10086
subst 12986 12979 12940 12987 12984
subst 12945 12979 12977 12985 12988
subst 12945 12977 12947 12978 12989
subst 12945 12947 12076 12976 12990
refl 12941
law 12992
subst 12944 12940 12076 12991 12993
* 6536 12073
* 12807 1
* 5 5492
= 12996 12997
spec 85 583 12589
spec 12998 12073 12999
* 6535 12073
* 9428 12091
* 1 12091
= 13002 13003
refl 13001
law 13005
subst 13004 6535 6536 12828 13006
= 1 13002
spec 10084 1 10085
spec 9431 12073 13009
subst 13008 13001 12930 13010 13006
subst 12939 13001 12995 13007 13011
subst 12939 12995 12941 13000 13012
subst 12939 12941 12077 12994 13013
refl 12936
law 13015
subst 12938 12930 12077 13014 13016
+ 1 12933
= 12934 13018
= 12932 1
* 583 5449
* 1 13021
* 590 5451
* 5 13023
= 13024 59
= 13023 1
= 1 2834
spec 10081 127 10086
subst 13027 2832 13021 13028 5531
subst 13026 2832 5514 5532 13029
subst 13026 5514 5517 5527 13030
subst 13026 5517 5436 5522 13031
refl 13022
law 13033
subst 13025 13021 5436 13032 13034
* 6536 5449
spec 12998 5449 12999
* 6535 5449
* 9428 5451
* 1 5451
= 13039 13040
refl 13038
law 13042
subst 13041 6535 6536 12828 13043
= 1 13039
spec 9431 5449 13009
subst 13045 13038 12929 13046 13043
subst 13020 13038 13036 13044 13047
subst 13020 13036 13022 13037 13048
subst 13020 13022 12078 13035 13049
refl 12931
law 13051
subst 13019 12929 12078 13050 13052
subst 12935 12936 12927 13017 13053
* 590 12150
+ 12932 5492
= 13055 13056
* 761 8
+ 3907 2816
= 13058 13059
all 13060
spec 74 583 2499
spec 13061 12072 13062
spec 13057 12074 13063
subst 12926 12931 12927 13054 13064
subst 12926 12927 12079 12928 13065
refl 12923
law 13067
subst 12925 12917 12079 13066 13068
+ 1 12920
= 12921 13070
= 12919 1
* 51 12072
* 51 12074
+ 13073 13074
* 51 9391
* 51 12092
+ 13076 13077
= 13078 1
+ 12072 13074
+ 9391 13077
= 13081 12150
spec 56 12074 2499
refl 13080
law 13084
subst 13082 13074 12074 13083 13085
+ 1 13077
= 13078 13087
spec 56 12072 2499
refl 13075
law 13090
subst 13088 13073 12072 13089 13091
subst 13079 13080 12905 13086 13092
* 51 12150
+ 13076 55
= 13094 13095
spec 12705 12072 12706
spec 13096 12074 13097
subst 13072 13075 12905 13093 13098
refl 12918
law 13100
subst 13071 12916 12905 13099 13101
subst 12922 12923 12910 13069 13102
spec 11631 12905 11632
subst 12909 12918 12910 13103 13104
subst 12909 12910 12081 12915 13105
* 11085 11389
* 11156 11396
= 13108 11629
= 11396 1
* 1 9408
+ 64 13111
* 13112 127
+ 9395 10050
* 13114 435
= 13115 1
* 64 127
* 13111 127
+ 13117 13118
* 10050 435
+ 9449 13120
= 13121 1
+ 12072 13118
+ 9391 13120
= 13124 12150
= 13120 1
* 9408 127
* 1 13127
* 9410 435
* 5 13129
= 13130 59
= 13129 1
* 5 2820
* 17 2823
= 13134 70
refl 13133
law 13136
subst 13135 2820 6524 6539 13137
spec 9413 127 9414
subst 13132 13133 12073 13138 13139
refl 13128
law 13141
subst 13131 13127 12073 13140 13142
* 10050 1
* 5 9411
= 13144 13145
spec 85 9408 12589
spec 13146 127 13147
subst 13126 13128 12074 13143 13148
refl 13123
law 13150
subst 13125 13118 12074 13149 13151
+ 1 13120
= 13121 13153
spec 12771 127 12772
refl 13119
law 13156
subst 13154 13117 12072 13155 13157
subst 13122 13123 12905 13152 13158
* 13114 1
+ 12769 13144
= 13160 13161
spec 12785 13111 12786
spec 13162 127 13163
subst 13116 13119 12905 13159 13164
= 11396 5468
= 11395 1
+ 1 5468
* 5 13168
* 17 12792
= 13170 1
* 5 5468
+ 59 13172
* 17 5444
+ 69 13174
= 13175 1
+ 64 13172
+ 9395 13174
= 13178 12803
= 13174 1
* 64 435
spec 12771 435 12772
= 9383 6536
refl 1539
law 13184
subst 13183 59 64 12816 13185
= 1 9383
spec 84 435 12821
subst 13187 1539 13172 13188 13185
subst 13180 1539 13181 13186 13189
subst 13180 13181 13111 13182 13190
refl 13177
law 13192
subst 13179 13172 13111 13191 13193
+ 1 13174
= 13175 13195
refl 13173
law 13197
subst 13196 59 64 12816 13198
subst 13176 13177 13112 13194 13199
* 112 8
+ 148 324
= 13201 13202
all 13203
spec 74 5 2499
spec 13204 1 13205
spec 72 5468 13206
subst 13171 13173 13112 13200 13207
= 11395 70
= 973 1
* 11202 1
= 12857 1
+ 55 5453
= 12860 1
+ 1 5453
= 12863 8
refl 13215
law 13217
subst 13216 5453 5468 12596 13218
+ 1 2831
= 12860 13220
spec 56 1 2499
refl 13213
law 13223
subst 13221 55 1 13222 13224
subst 13214 13215 13168 13219 13225
spec 11597 1 11598
subst 13212 13213 13168 13226 13227
= 973 64
refl 10372
law 13230
subst 13229 634 11202 11251 13231
subst 13210 13211 13168 13228 13232
refl 11388
law 13234
subst 13209 10372 13168 13233 13235
subst 13167 13169 13112 13208 13236
subst 13166 11388 13112 13237 11805
subst 13110 13113 12905 13165 13238
refl 13107
law 13240
subst 13109 11389 12905 13239 13241
* 1 11396
= 11397 13243
refl 11390
law 13245
subst 13244 844 11085 11193 13246
subst 12904 13107 12906 13242 13247
subst 12904 12906 12081 13106 13248
refl 11394
law 13250
subst 12903 11390 12081 13249 13251
subst 11402 12450 12090 12901 13252
subst 11402 12090 12085 12449 13253
subst 12086 11394 12085 13254 13251
* 5 6563
* 1 13256
+ 13257 12721
+ 13111 13258
+ 64 13259
+ 112 127
* 13260 13261
* 17 12093
* 5 13263
+ 13264 12724
+ 10050 13265
+ 9395 13266
+ 127 435
* 13267 13268
= 13269 1
+ 12064 12072
+ 13271 12119
+ 12103 9391
+ 13273 12124
= 13274 1
+ 13273 1
= 13276 12184
spec 12508 12072 12509
spec 13277 12119 13278
subst 13275 12129 12085 12182 13279
* 64 13261
* 13259 13261
+ 13281 13282
* 9395 13268
* 13266 13268
+ 13284 13285
= 13286 1
+ 13271 13282
+ 13273 13285
= 13289 13276
= 13285 1
+ 12066 12074
+ 13292 12196
+ 12105 12092
+ 13294 12201
= 13295 1
+ 13294 1
= 13297 12250
* 112 5441
* 17 13299
+ 13300 5
+ 13301 1
+ 13300 8
= 13302 13303
all 13304
spec 23 12066 2499
spec 13305 12074 13306
spec 13298 12196 13307
subst 13296 12213 12119 12248 13308
* 13111 13261
* 13258 13261
+ 13310 13311
* 10050 13268
* 13265 13268
+ 13313 13314
= 13315 1
+ 13292 13311
+ 13294 13314
= 13318 13297
= 13314 1
+ 12069 12077
+ 13321 12270
+ 12108 12096
+ 13323 12275
= 13324 1
+ 13323 1
= 13326 12318
* 435 12302
* 112 13328
* 17 13329
+ 13330 5
+ 13331 1
+ 13330 8
= 13332 13333
all 13334
spec 23 12069 2499
spec 13335 12077 13336
spec 13327 12270 13337
subst 13325 12294 12196 12316 13338
* 13257 13261
* 12721 13261
+ 13340 13341
* 13264 13268
* 12724 13268
+ 13343 13344
= 13345 1
+ 13321 13341
+ 13323 13344
= 13348 13326
= 13344 1
* 12721 127
+ 12729 13351
* 12724 435
+ 12732 13353
= 13354 1
+ 12071 13351
+ 12111 13353
= 13357 12148
= 13353 1
* 1 5514
* 5 5515
= 13361 59
refl 13360
law 13363
subst 13362 5514 5436 5528 13364
spec 12760 127 12761
subst 13359 13360 12078 13365 13366
refl 13356
law 13368
subst 13358 13351 12078 13367 13369
+ 1 13353
= 13354 13371
refl 13352
law 13373
subst 13372 12729 12071 12763 13374
subst 13355 13356 12270 13370 13375
* 12724 128
+ 12732 12758
= 13377 13378
* 112 761
* 17 13380
* 13381 8
* 13381 5
* 13381 1
+ 13383 13384
= 13382 13385
all 13386
spec 74 12721 2499
spec 13387 112 13388
spec 13379 127 13389
subst 13350 13352 12270 13376 13390
refl 13347
law 13392
subst 13349 13341 12270 13391 13393
+ 1 13344
= 13345 13395
= 13343 1
* 13257 112
* 13257 127
+ 13398 13399
* 13264 127
* 13264 435
+ 13401 13402
= 13403 1
+ 12069 13399
+ 12108 13402
= 13406 12146
= 13402 1
* 13256 127
* 1 13409
* 13263 435
* 5 13411
= 13412 59
= 13411 1
* 5 6564
* 12093 435
* 17 13416
= 13417 70
= 13416 1
* 583 5441
= 13420 1
* 6524 583
spec 6600 583 6601
* 2823 590
= 13424 5466
refl 6577
law 13426
subst 13425 2820 6524 6539 13427
= 1 13424
* 2823 1
* 583 5453
= 13430 13431
spec 9432 127 9433
spec 13432 583 13433
subst 13429 6577 6567 13434 13427
subst 13421 6577 13422 13428 13435
subst 13421 13422 12075 13423 13436
* 583 3522
= 13438 6535
refl 6593
law 13440
subst 13439 2828 5435 5508 13441
* 12093 1
* 583 5492
= 13443 13444
spec 9432 583 9433
spec 13445 127 13446
subst 13419 6593 6567 13442 13447
subst 13419 6567 12075 13437 13448
refl 13415
law 13450
subst 13418 6564 12075 13449 13451
* 13263 1
* 17 13443
= 13453 13454
spec 5458 6563 5459
spec 13455 127 13456
subst 13414 13415 12076 13452 13457
refl 13410
law 13459
subst 13413 13409 12076 13458 13460
* 13264 1
* 5 13453
= 13462 13463
spec 85 13256 12589
spec 13464 127 13465
subst 13408 13410 12077 13461 13466
refl 13405
law 13468
subst 13407 13399 12077 13467 13469
+ 1 13402
= 13403 13471
= 13401 1
* 13256 112
* 1 13474
* 13263 127
* 5 13476
= 13477 59
= 13476 1
* 6563 112
* 5 13480
* 12093 127
* 17 13482
= 13483 70
= 13482 1
* 435 9401
* 583 12746
= 13487 6535
refl 13486
law 13489
subst 13488 9401 11453 12749 13490
spec 13445 112 13446
subst 13485 13486 12541 13491 13492
subst 13485 12541 12067 12563 13493
refl 13481
law 13495
subst 13484 13480 12067 13494 13496
spec 13455 112 13456
subst 13479 13481 12068 13497 13498
refl 13475
law 13500
subst 13478 13474 12068 13499 13501
spec 13464 112 13465
subst 13473 13475 12069 13502 13503
refl 13400
law 13505
subst 13472 13398 12069 13504 13506
subst 13404 13405 13321 13470 13507
* 13264 128
+ 13401 13462
= 13509 13510
* 112 12302
* 17 13512
* 13513 8
* 13513 5
* 13513 1
+ 13515 13516
= 13514 13517
all 13518
spec 74 13257 2499
spec 13519 112 13520
spec 13511 127 13521
subst 13397 13400 13321 13508 13522
refl 13342
law 13524
subst 13396 13340 13321 13523 13525
subst 13346 13347 13322 13394 13526
* 13265 1
+ 13462 12758
= 13528 13529
+ 13513 5
* 13531 1
+ 13516 59
= 13532 13533
all 13534
spec 80 13257 2499
spec 13535 12721 13536
spec 13530 13261 13537
subst 13320 13342 13322 13527 13538
subst 13320 13322 12196 13339 13539
refl 13317
law 13541
subst 13319 13311 12196 13540 13542
+ 1 13314
= 13315 13544
= 13313 1
* 13111 112
+ 13547 13118
* 10050 127
+ 13549 13120
= 13550 1
+ 12066 13118
+ 12105 13120
= 13553 12139
refl 13552
law 13555
subst 13554 13118 12074 13149 13556
= 13550 13153
= 13549 1
* 1 12625
* 9410 127
* 5 13561
= 13562 59
= 13561 1
subst 13564 12619 12065 12624 12626
refl 13560
law 13566
subst 13563 12625 12065 13565 13567
spec 13146 112 13147
subst 13559 13560 12066 13568 13569
refl 13548
law 13571
subst 13558 13547 12066 13570 13572
subst 13551 13552 13292 13557 13573
* 10050 128
+ 13549 13144
= 13575 13576
* 17 11522
* 13578 8
* 13578 5
* 13578 1
+ 13580 13581
= 13579 13582
all 13583
spec 74 13111 2499
spec 13584 112 13585
spec 13577 127 13586
subst 13546 13548 13292 13574 13587
refl 13312
law 13589
subst 13545 13310 13292 13588 13590
subst 13316 13317 13293 13543 13591
* 13266 1
+ 13144 13528
= 13593 13594
+ 13578 5
* 13596 1
+ 13581 59
= 13597 13598
all 13599
spec 80 13111 2499
spec 13600 13258 13601
spec 13595 13261 13602
subst 13291 13312 13293 13592 13603
subst 13291 13293 12119 13309 13604
refl 13288
law 13606
subst 13290 13282 12119 13605 13607
+ 1 13285
= 13286 13609
= 13284 1
+ 12728 13117
+ 12731 9449
= 13613 1
+ 12064 13117
+ 12103 9449
= 13616 12132
refl 13615
law 13618
subst 13617 13117 12072 13155 13619
+ 1 9449
= 13613 13621
refl 13612
law 13623
subst 13622 12728 12064 12773 13624
subst 13614 13615 13271 13620 13625
* 9395 128
+ 12731 12769
= 13627 13628
* 9397 8
* 9397 5
+ 13631 9450
= 13630 13632
all 13633
spec 74 64 2499
spec 13634 112 13635
spec 13629 127 13636
subst 13611 13612 13271 13626 13637
refl 13283
law 13639
subst 13610 13281 13271 13638 13640
subst 13287 13288 13272 13608 13641
* 13267 1
+ 12769 13593
= 13643 13644
spec 12785 13259 12786
spec 13645 13261 13646
subst 13270 13283 13272 13642 13647
subst 13270 13272 12085 13280 13648
* 13260 892
* 13267 1686
= 13651 13643
+ 1 435
= 7361 13653
spec 15 127 2499
spec 13654 112 13655
refl 13650
law 13657
subst 13652 892 13261 13656 13658
* 1 1686
= 11386 13660
= 11385 1
* 12792 13168
* 12794 12792
= 13664 1
+ 13112 13258
+ 13114 1
+ 10050 1
+ 9395 13668
= 13667 13669
+ 12781 1
+ 9397 8
= 13671 13672
all 13673
spec 23 64 2499
spec 13674 13111 13675
spec 13670 13258 13676
* 5444 13168
+ 13169 13678
* 5446 12792
+ 13170 13680
= 13681 1
+ 13112 13678
+ 13114 13680
= 13684 13667
= 13680 1
+ 12721 13257
+ 12724 1
+ 1 12724
= 13688 13689
spec 15 12721 2499
spec 13690 13257 13691
* 5444 5468
+ 12586 13693
* 5446 5444
+ 12798 13695
= 13696 1
+ 12721 13693
+ 12724 13695
= 13699 13688
= 13695 1
* 5 12981
* 5 12093
* 17 13703
= 13704 1
* 64 6563
spec 12771 6563 12772
* 59 6563
* 69 12093
* 1 12093
= 13709 13710
refl 13708
law 13712
subst 13711 59 64 12816 13713
= 1 13709
spec 84 6563 12821
subst 13715 13708 13702 13716 13713
subst 13705 13708 13706 13714 13717
subst 13705 13706 13257 13707 13718
* 583 5468
* 5 13720
* 590 5444
* 17 13722
= 13723 70
= 13722 1
* 1 2823
* 5 12952
= 13727 59
refl 13726
law 13729
subst 13728 2823 6563 12955 13730
* 6536 435
spec 12998 435 12999
* 6535 435
* 9428 583
= 13735 6536
refl 13734
law 13737
subst 13736 6535 6536 12828 13738
= 1 13735
spec 9431 435 13009
subst 13740 13734 13720 13741 13738
subst 13725 13734 13732 13739 13742
subst 13725 13732 13726 13733 13743
subst 13725 13726 12981 13731 13744
refl 13721
law 13746
subst 13724 13720 12981 13745 13747
spec 5525 5468 5526
subst 13701 13721 13702 13748 13749
subst 13701 13702 13257 13719 13750
refl 13698
law 13752
subst 13700 13693 13257 13751 13753
+ 1 13695
= 13696 13755
refl 13694
law 13757
subst 13756 12586 12721 12834 13758
subst 13697 13698 13687 13754 13759
* 5446 8
+ 12798 5523
= 13761 13762
* 13380 8
* 13380 5
* 13380 1
+ 13765 13766
= 13764 13767
all 13768
spec 74 5444 2499
spec 13769 1 13770
spec 13763 5468 13771
subst 13686 13694 13687 13760 13772
subst 13686 13687 13258 13692 13773
refl 13683
law 13775
subst 13685 13678 13258 13774 13776
+ 1 13680
= 13681 13778
refl 13679
law 13780
subst 13779 13169 13112 13208 13781
subst 13682 13683 13666 13777 13782
spec 12846 13168 12852
subst 13665 13679 13666 13783 13784
subst 13665 13666 13260 13677 13785
* 12792 10372
* 12794 973
= 13788 12844
refl 13787
law 13790
subst 13789 10372 13168 13233 13791
* 1 973
= 11385 13793
refl 10373
law 13795
subst 13794 973 12792 12882 13796
subst 13662 13787 13663 13792 13797
subst 13662 13663 13260 13786 13798
refl 10374
law 13800
subst 13661 10373 13260 13799 13801
subst 11387 13650 13262 13659 13802
subst 11387 13262 12085 13649 13803
subst 11387 12085 11394 13255 13804
subst 11387 11394 10375 12062 13805
mp 10376 11384 13806
mp 10371 2499 13807
intro 13808
gen 13809
mp 9281 9282 13810
intro 13811
dne 13812
mp 10339 2499 13813
intro 13814
gen 13815
mp 9281 9282 13816
intro 13817
dne 13818
mp 10305 2499 13819
intro 13820
gen 13821
mp 9281 9282 13822
intro 13823
dne 13824
intro 13825
intro 13826
intro 13827
gen 13828
gen 13829
gen 13830
gen 13831
gen 13832
mp 1724 10280 13833
intro 13834
mp 1211 2499 2499
intro 13836
intro 13837
mp 1213 2499 13838
intro 13839
dne 13840
spec 1106 112 2499
mp 1034 13842 2499
intro 13843
mp 1108 13841 13844
= 9388 112
= 9389 127
* 2126 590
= 13848 435
* 2820 761
= 13850 583
* 2823 794
= 13852 1
= 1 590
= 2629 1122
imp 13855 89
all 13856
imp 13857 89
+ 1127 794
= 17 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13858 13864
imp 13865 89
imp 13866 89
imp 1118 13867
imp 13868 89
imp 13869 89
imp 247 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
= 3215 2553
imp 13879 89
all 13880
imp 13881 89
+ 2558 894
= 17 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13882 13888
imp 13889 89
imp 13890 89
imp 2550 13891
imp 13892 89
imp 13893 89
imp 247 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
= 736 2553
imp 13903 89
all 13904
imp 13905 89
+ 2558 112
= 17 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 13914 89
imp 2550 13915
imp 13916 89
imp 13917 89
imp 247 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
= 590 1
imp 13926 13927
imp 13902 13928
= 736 2058
imp 13930 89
all 13931
imp 13932 89
+ 2063 112
= 17 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13933 13939
imp 13940 89
imp 13941 89
imp 2055 13942
imp 13943 89
imp 13944 89
imp 247 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13953 104
imp 9557 13954
all 13955
spec 1441 894 2499
spec 13956 583 13957
spec 13929 17 13958
mp 13878 13959 2499
mp 1147 13960 2499
refl 583
law 13962
subst 13854 583 17 13961 13963
* 5468 794
= 13965 112
= 1 583
= 2530 1159
imp 13968 89
all 13969
imp 13970 89
+ 1164 761
= 17 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13971 13977
imp 13978 89
imp 13979 89
imp 1155 13980
imp 13981 89
imp 13982 89
imp 247 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
= 736 1122
imp 13992 89
all 13993
imp 13994 89
+ 1127 112
= 17 13996
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
imp 13995 14001
imp 14002 89
imp 14003 89
imp 1118 14004
imp 14005 89
imp 14006 89
imp 247 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
= 583 1
imp 14015 14016
imp 13878 14017
imp 13926 104
imp 2602 14019
all 14020
spec 1441 794 2499
spec 14021 435 14022
spec 14018 5 14023
mp 13991 14024 2499
mp 1184 14025 2499
refl 435
law 14027
subst 13967 435 5 14026 14028
* 70 794
= 14030 112
= 1 435
= 1097 1513
imp 14033 89
all 14034
imp 14035 89
+ 1518 590
= 17 14037
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14036 14042
imp 14043 89
imp 14044 89
imp 1510 14045
imp 14046 89
imp 14047 89
imp 247 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
= 2530 1478
imp 14057 89
all 14058
imp 14059 89
+ 1483 761
= 17 14061
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 14060 14066
imp 14067 89
imp 14068 89
imp 1475 14069
imp 14070 89
imp 14071 89
imp 247 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
= 435 1
imp 11288 14081
imp 14080 14082
= 736 1159
imp 14084 89
all 14085
imp 14086 89
+ 1164 112
= 17 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14087 14093
imp 14094 89
imp 14095 89
imp 1155 14096
imp 14097 89
imp 14098 89
imp 247 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14107 104
imp 1184 14108
all 14109
spec 1441 590 2499
spec 14110 127 14111
spec 14083 1 14112
mp 14056 14113 2499
imp 582 286
all 14115
all 14116
* 369 5
s 14118
= 633 14119
imp 14120 89
all 14121
imp 14122 89
* 1 14119
+ 14124 127
= 17 14125
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 14123 14130
imp 14131 89
imp 14132 89
imp 14117 14133
imp 14134 89
imp 14135 89
imp 247 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
+ 794 590
= 1109 14145
+ 1 127
+ 1 761
= 14147 14148
= 127 761
imp 14149 14150
= 13653 13
= 435 5
imp 14152 14153
all 14154
spec 46 112 2499
spec 14155 590 14156
spec 14151 794 14157
+ 894 127
= 14159 1
+ 894 761
= 1 14161
refl 14145
law 14163
subst 14162 14145 894 2499 14164
subst 14160 894 14145 14165 2499
mp 14146 14158 14166
subst 14144 112 590 14167 2499
mp 9325 14114 14168
refl 127
law 14170
subst 14032 127 1 14169 14171
subst 14031 1 127 14172 2499
subst 13966 5 435 14029 14173
subst 13853 17 583 13964 14174
intro 14175
mp 1186 2499 2499
intro 14177
intro 14178
mp 1188 2499 14179
intro 14180
dne 14181
mp 1186 14176 14182
intro 14183
mp 999 2499 2499
intro 14185
intro 14186
mp 1188 2499 14187
intro 14188
dne 14189
mp 999 14184 14190
intro 14191
mp 1189 2499 2499
intro 14193
intro 14194
mp 1191 2499 14195
intro 14196
dne 14197
mp 1189 14192 14198
intro 14199
mp 1184 2499 2499
intro 14201
intro 14202
mp 1191 2499 14203
intro 14204
dne 14205
mp 1184 14200 14206
intro 14207
mp 1192 2499 2499
intro 14209
intro 14210
mp 1194 2499 14211
intro 14212
dne 14213
mp 1192 14208 14214
intro 14215
mp 1147 2499 2499
intro 14217
intro 14218
mp 1194 2499 14219
intro 14220
dne 14221
mp 1147 14216 14222
intro 14223
mp 1195 2499 2499
intro 14225
intro 14226
mp 1197 2499 14227
intro 14228
dne 14229
mp 1195 14224 14230
intro 14231
mp 1110 2499 2499
intro 14233
intro 14234
mp 1197 2499 14235
intro 14236
dne 14237
mp 1110 14232 14238
intro 14239
mp 1198 14240 2499
mp 13851 2499 14241
intro 14242
gen 14243
mp 1200 2499 14244
intro 14245
dne 14246
mp 13849 2499 14247
intro 14248
gen 14249
mp 1203 2499 14250
intro 14251
dne 14252
mp 13847 2499 14253
intro 14254
gen 14255
mp 1206 2499 14256
intro 14257
dne 14258
mp 13846 2499 14259
intro 14260
gen 14261
mp 1209 13845 14262
intro 14263
dne 14264
intro 14265
intro 14266
intro 14267
intro 14268
intro 14269
gen 14270
gen 14271
gen 14272
gen 14273
gen 14274
gen 14275
gen 14276
mp 1454 13835 14277
intro 14278
= 633 10189
imp 14280 89
all 14281
imp 14282 89
+ 10194 127
= 17 14284
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
imp 14283 14289
imp 14290 89
imp 14291 89
imp 10187 14292
imp 14293 89
imp 14294 89
imp 247 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 10214 104
imp 14303 14304
all 14305
all 14306
imp 1441 14307
all 14308
imp 1341 104
imp 1282 14310
all 14311
all 14312
ind 1441
spec 1343 5 2499
mp 1282 14315 2499
subst 8644 51 1 10175 14316
intro 14317
intro 14318
gen 14319
gen 14320
mp 14313 14314 14321
= 17 374
imp 14323 89
imp 999 14324
imp 14325 89
imp 14326 89
all 14327
= 169 903
imp 14329 89
all 14330
imp 14331 89
imp 14332 286
all 14333
all 14334
* 7354 5
s 14336
= 736 14337
imp 14338 89
all 14339
imp 14340 89
* 1 14337
+ 14342 112
= 17 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14341 14348
imp 14349 89
imp 14350 89
imp 14335 14351
imp 14352 89
imp 14353 89
imp 247 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
= 5 642
imp 14363 89
imp 9354 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14362 14369
spec 1412 17 2499
spec 14370 5 14371
mp 14303 14372 2499
= 17 642
imp 14374 89
imp 9354 14375
imp 14376 89
imp 14377 89
all 14378
= 633 14337
imp 14380 89
all 14381
imp 14382 89
+ 14342 127
= 17 14384
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 14383 14389
imp 14390 89
imp 14391 89
imp 14335 14392
imp 14393 89
imp 14394 89
imp 247 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
= 169 1043
imp 14404 89
all 14405
imp 14406 89
imp 14407 286
all 14408
all 14409
* 7716 5
s 14411
= 736 14412
imp 14413 89
all 14414
imp 14415 89
* 1 14412
+ 14417 112
= 17 14418
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 14416 14423
imp 14424 89
imp 14425 89
imp 14410 14426
imp 14427 89
imp 14428 89
imp 247 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
= 5 10372
imp 14438 89
imp 9279 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14437 14444
spec 1412 112 2499
spec 14445 5 14446
mp 14403 14447 2499
= 11404 1
mp 14374 2499 2499
intro 14450
intro 14451
mp 14376 2499 14452
intro 14453
dne 14454
subst 2792 17 642 14455 2794
= 11404 10372
imp 9279 8644
imp 930 14458
imp 9702 104
imp 1820 14460
all 14461
spec 14462 5 2499
spec 14459 1 14463
= 112 639
imp 14465 89
imp 965 14466
mp 965 2499 2499
intro 14468
intro 14469
mp 14467 2499 14470
intro 14471
dne 14472
mp 965 14464 14473
mp 9354 2499 2499
intro 14475
intro 14476
mp 14376 2499 14477
intro 14478
dne 14479
mp 9354 14474 14480
refl 639
law 14482
subst 14457 5 1 14481 14483
subst 14449 642 17 14456 14484
mp 14465 2499 2499
intro 14486
intro 14487
mp 14467 2499 14488
intro 14489
dne 14490
subst 9387 639 17 14485 14491
mp 2500 2499 14492
intro 14493
gen 14494
mp 14379 14448 14495
intro 14496
dne 14497
mp 37 2499 14498
intro 14499
gen 14500
mp 14328 14373 14501
intro 14502
dne 14503
intro 14504
intro 14505
gen 14506
gen 14507
intro 14508
gen 14509
mp 14309 14322 14510
mp 1442 14279 14511
intro 14512
imp 14328 89
= 112 642
imp 14515 89
imp 9354 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
s 11404
= 7 14522
imp 14523 89
all 14524
imp 14525 89
* 1 14522
+ 14527 5
= 112 14528
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 14526 14533
imp 14534 89
imp 14535 89
all 14536
= 435 259
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 257 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
all 14547
spec 406 5 2499
spec 14548 1 14549
spec 404 112 14550
= 127 10372
imp 14552 89
imp 9279 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
spec 14556 1 2499
= 127 240
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 238 14564
imp 14565 89
= 583 259
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 257 14571
imp 14572 89
= 583 278
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 276 14578
imp 14579 89
imp 14573 14580
imp 969 14581
all 14582
all 14583
= 169 974
imp 14585 89
all 14586
imp 14587 89
+ 979 17
= 127 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 14588 14594
imp 14595 89
imp 14596 89
imp 14584 14597
imp 14598 89
imp 14599 89
imp 14566 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
spec 9352 17 2499
s 11429
= 232 14607
imp 14608 89
all 14609
imp 14610 89
* 1 14607
+ 14612 51
= 112 14613
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 14611 14618
imp 14619 89
* 270 127
s 14621
= 269 14622
imp 14623 89
all 14624
imp 14625 89
* 1 14622
+ 14627 267
= 435 14628
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 14626 14633
imp 14634 89
imp 818 14635
imp 1372 14636
all 14637
all 14638
imp 14639 14536
imp 14640 89
imp 14641 89
imp 14620 14642
imp 14643 89
spec 14603 5 2499
mp 14620 2499 2499
= 7 455
imp 14647 89
all 14648
imp 14649 89
* 1 455
+ 14651 5
= 583 14652
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 14650 14657
imp 14658 89
+ 14119 1
* 6920 435
s 14661
= 14660 14662
imp 14663 89
all 14664
imp 14665 89
* 1 14662
+ 14667 14118
= 583 14668
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
imp 14666 14673
imp 14674 89
imp 14659 14675
imp 7850 14676
* 270 583
s 14678
= 269 14679
imp 14680 89
all 14681
imp 14682 89
* 1 14679
+ 14684 267
= 590 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 14683 14690
imp 14691 89
imp 599 14692
imp 14407 14693
all 14694
spec 14695 5 2499
spec 14677 1 14696
= 6407 938
imp 14698 89
all 14699
imp 14700 89
= 2536 5
imp 14702 89
all 14703
imp 14704 89
= 736 5
imp 14706 89
all 14707
imp 14708 89
imp 14705 14709
imp 7818 14710
imp 108 8018
imp 7163 14712
all 14713
spec 125 6 2499
spec 14714 583 14715
spec 14711 844 14716
mp 1372 14717 2499
spec 102 583 2499
mp 14701 14718 14719
mp 10184 14697 14720
mp 818 14721 2499
intro 14722
intro 14723
gen 14724
gen 14725
mp 14639 2499 14726
mp 14535 14727 2499
intro 14728
mp 14641 14646 14729
intro 14730
mp 14644 14645 14731
intro 14732
mp 14605 14606 14733
intro 14734
mp 9354 2499 14735
+ 1377 1
* 1643 17
s 14738
= 14737 14739
imp 14740 89
all 14741
imp 14742 89
* 1 14739
+ 14744 1376
= 112 14745
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 14743 14750
imp 14751 89
= 633 14739
imp 14753 89
all 14754
imp 14755 89
+ 14744 127
= 112 14757
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 14756 14762
imp 14763 89
* 7354 112
s 14765
= 902 14766
imp 14767 89
all 14768
imp 14769 89
* 1 14766
+ 14771 435
= 127 14772
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 14770 14777
imp 14778 89
= 7 14766
imp 14780 89
all 14781
imp 14782 89
+ 14771 5
= 127 14784
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 14783 14789
imp 14790 89
imp 14791 9387
imp 14779 14792
* 7716 127
s 14794
= 169 14795
imp 14796 89
all 14797
imp 14798 89
* 1 14795
+ 14800 17
= 435 14801
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 14799 14806
imp 14807 89
= 7 14795
imp 14809 89
all 14810
imp 14811 89
+ 14800 5
= 435 14813
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
imp 14812 14818
imp 14819 89
imp 14820 104
imp 14808 14821
all 14822
= 169 455
imp 14824 89
all 14825
imp 14826 89
+ 14651 17
= 583 14828
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 14827 14833
imp 14834 89
imp 14659 104
imp 14835 14836
all 14837
all 14838
= 590 533
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 531 14844
imp 14845 89
= 590 688
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
imp 687 14851
imp 14852 89
imp 14853 104
imp 14846 14854
all 14855
all 14856
all 14857
spec 701 17 2499
spec 14858 5 14859
spec 14839 632 14860
spec 14823 112 14861
spec 14793 642 14862
mp 14764 14863 2499
= 902 634
imp 14865 89
all 14866
imp 14867 89
= 2043 844
imp 14869 89
all 14870
imp 14871 89
s 11407
= 7 14873
imp 14874 89
all 14875
imp 14876 89
* 1 14873
+ 14878 5
= 127 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14877 14884
imp 14885 89
+ 974 1
= 14887 14766
imp 14888 89
all 14889
imp 14890 89
+ 14771 973
= 127 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14891 14897
imp 14898 89
imp 14886 14899
imp 14872 14900
imp 10184 14636
all 14902
spec 14903 127 2499
spec 14901 1 14904
spec 92 632 2499
mp 14868 14905 14906
mp 14535 14907 2499
mp 14752 14864 14908
mp 14515 14736 14909
intro 14910
mp 14518 14559 14911
intro 14912
mp 14558 2499 14913
intro 14914
gen 14915
mp 14537 14551 14916
intro 14917
dne 14918
intro 14919
mp 1356 2499 2499
intro 14921
intro 14922
mp 1358 2499 14923
intro 14924
dne 14925
mp 1356 14920 14926
intro 14927
mp 851 2499 2499
intro 14929
intro 14930
mp 1358 2499 14931
intro 14932
dne 14933
mp 851 14928 14934
intro 14935
mp 1359 2499 2499
intro 14937
intro 14938
mp 1361 2499 14939
intro 14940
dne 14941
mp 1359 14936 14942
intro 14943
mp 247 2499 2499
intro 14945
intro 14946
mp 1361 2499 14947
intro 14948
dne 14949
mp 247 14944 14950
intro 14951
mp 1362 14952 2499
mp 14521 2499 14953
intro 14954
gen 14955
mp 1364 2499 14956
intro 14957
dne 14958
mp 14514 2499 14959
intro 14960
gen 14961
mp 1367 2499 14962
intro 14963
dne 14964
intro 14965
gen 14966
gen 14967
mp 1413 14513 14968
intro 14969
= 5 51
= 17 51
= 633 14607
imp 14973 89
all 14974
imp 14975 89
+ 14612 127
= 112 14977
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 14976 14982
imp 14983 89
= 7 14607
imp 14985 89
all 14986
imp 14987 89
+ 14612 5
= 112 14989
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
imp 14988 14994
imp 14995 89
imp 14996 8013
imp 14984 14997
s 11432
= 169 14999
imp 15000 89
all 15001
imp 15002 89
* 1 14999
+ 15004 17
= 127 15005
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 15003 15010
imp 15011 89
= 7 14999
imp 15013 89
all 15014
imp 15015 89
+ 15004 5
= 127 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 15016 15022
imp 15023 89
imp 15024 104
imp 15012 15025
all 15026
= 583 533
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 531 15032
imp 15033 89
= 583 688
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 687 15039
imp 15040 89
imp 15041 104
imp 15034 15042
all 15043
all 15044
all 15045
spec 701 5 2499
spec 15046 1 15047
spec 699 0 15048
spec 15027 17 15049
spec 14998 51 15050
mp 1329 15051 2499
mp 247 15052 2499
intro 15053
mp 1329 2499 2499
intro 15055
intro 15056
mp 1331 2499 15057
intro 15058
dne 15059
mp 1329 15054 15060
intro 15061
mp 289 2499 2499
intro 15063
intro 15064
mp 1331 2499 15065
intro 15066
dne 15067
mp 289 15062 15068
intro 15069
mp 1332 2499 2499
intro 15071
intro 15072
mp 1334 2499 15073
intro 15074
dne 15075
mp 1332 15070 15076
intro 15077
mp 1334 2499 14947
intro 15079
dne 15080
mp 247 15078 15081
intro 15082
mp 1335 15083 2499
mp 14972 2499 15084
intro 15085
gen 15086
mp 1337 2499 15087
intro 15088
dne 15089
mp 14971 2499 15090
intro 15091
gen 15092
mp 1340 2499 15093
intro 15094
dne 15095
intro 15096
gen 15097
mp 1344 14970 15098
intro 15099
imp 204 89
spec 630 1 2499
spec 629 5 15102
mp 15101 15103 2499
mp 186 2499 15104
intro 15105
dne 15106
intro 15107
gen 15108
gen 15109
mp 1317 15100 15110
intro 15111
imp 251 1231
= 2 17
imp 15114 89
all 15115
imp 15116 89
= 1233 435
imp 930 1291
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
* 55 51
= 15140 1
+ 0 5
= 15142 5
+ 0 17
= 15144 17
= 15140 5
= 736 0
imp 15147 89
all 15148
imp 15149 89
imp 15150 1231
= 2 112
imp 15152 89
all 15153
imp 15154 89
= 1233 583
imp 1070 1291
imp 15157 89
imp 15158 89
imp 15156 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15155 15173
imp 15174 89
imp 15151 15175
imp 15176 89
imp 15146 15177
imp 1402 15178
imp 301 15179
imp 1437 15180
imp 15145 15181
= 1233 112
= 633 0
imp 15184 89
all 15185
imp 15186 89
imp 15187 1231
= 2 127
imp 15189 89
all 15190
imp 15191 89
= 1233 590
imp 1796 1291
imp 15194 89
imp 15195 89
imp 15193 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15192 15210
imp 15211 89
imp 15188 15212
imp 15213 89
imp 1284 15214
imp 999 15215
imp 1282 15216
imp 9017 15217
imp 15183 15218
all 15219
+ 0 127
= 15221 127
= 902 0
imp 15223 89
all 15224
imp 15225 89
imp 15226 1231
= 2 435
imp 15228 89
all 15229
imp 15230 89
= 1233 761
imp 1503 1291
imp 15233 89
imp 15234 89
imp 15232 15235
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
imp 15231 15249
imp 15250 89
imp 15227 15251
imp 15252 89
imp 1284 15253
imp 9354 15254
imp 1282 15255
imp 1258 15256
imp 15222 15257
all 15258
all 15259
= 2043 0
imp 15261 89
all 15262
imp 15263 89
imp 15264 1231
= 2 583
imp 15266 89
all 15267
imp 15268 89
= 1233 794
imp 7328 1291
imp 15271 89
imp 15272 89
imp 15270 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 15269 15287
imp 15288 89
imp 15265 15289
imp 15290 89
imp 1284 15291
imp 999 15292
imp 1282 15293
imp 930 15294
imp 15118 15295
all 15296
all 15297
all 15298
= 1097 0
imp 15300 89
all 15301
imp 15302 89
imp 15303 1102
= 2 590
imp 15305 89
all 15306
imp 15307 89
= 1233 894
imp 1282 1190
imp 15310 89
imp 15311 89
imp 1147 15312
imp 15313 89
imp 15314 89
imp 15309 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15308 15329
imp 15330 89
imp 15304 15331
imp 15332 89
imp 1096 15333
imp 999 15334
imp 1282 15335
imp 1070 15336
imp 15156 15337
all 15338
all 15339
all 15340
all 15341
spec 9223 0 9224
spec 15342 51 15343
spec 15299 5 15344
spec 15260 1 15345
spec 15220 51 15346
spec 15182 1 15347
spec 3 5 2499
mp 15143 15348 15349
mp 843 15350 2499
mp 301 15351 2499
mp 843 15352 2499
* 233 51
= 15354 1
= 15354 52
refl 15140
law 15357
subst 15356 55 1 13222 15358
subst 15355 52 1 9240 15359
mp 15141 15353 15360
mp 15139 2499 15361
intro 15362
gen 15363
mp 887 8979 15364
intro 15365
dne 15366
gen 15367
mp 1313 15112 15368
intro 15369
spec 181 583 2499
= 6407 5
imp 15372 89
all 15373
imp 15374 89
= 2530 5
imp 15376 89
all 15377
imp 15378 89
imp 15375 15379
imp 8329 15380
= 2629 5
imp 15382 89
all 15383
imp 15384 89
imp 108 15385
imp 2633 15386
all 15387
spec 125 844 2499
spec 15388 435 15389
spec 15381 583 15390
mp 1101 15391 2499
mp 1108 15392 13844
mp 6405 15371 15393
intro 15394
dne 15395
intro 15396
mp 1103 2499 15397
+ 761 583
= 15399 794
imp 9702 5790
imp 15401 89
imp 15402 89
imp 7415 15403
imp 15404 89
imp 15405 89
imp 7328 15406
imp 15407 89
imp 15408 89
imp 15400 15409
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
spec 1208 112 2499
+ 590 435
= 15422 761
= 1097 1478
imp 15424 89
all 15425
imp 15426 89
+ 1483 590
= 17 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 15427 15433
imp 15434 89
imp 15435 89
imp 1475 15436
imp 15437 89
imp 15438 89
imp 247 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 11686 89
imp 9279 15448
imp 15449 89
imp 15450 89
imp 1538 15451
imp 15452 89
imp 15453 89
imp 15447 15454
imp 15455 89
imp 15456 89
imp 15423 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
spec 15418 17 2499
= 7590 590
imp 11678 89
imp 9354 15468
imp 15469 89
imp 15470 89
imp 1070 15471
imp 15472 89
imp 15473 89
imp 2318 15474
imp 15475 89
imp 15476 89
imp 15467 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
spec 15463 5 2499
spec 15480 1 2499
mp 1034 2499 2499
mp 1070 2499 2499
mp 1094 2499 2499
mp 1096 14185 2499
intro 15488
mp 1617 15487 15489
intro 15490
mp 1734 15486 15491
intro 15492
mp 1737 15485 15493
intro 15494
mp 1740 15484 15495
intro 15496
mp 15482 15483 15497
intro 15498
mp 15465 15466 15499
intro 15500
mp 15420 15421 15501
intro 15502
intro 15503
mp 1211 15398 15504
intro 15505
intro 15506
intro 15507
intro 15508
intro 15509
intro 15510
gen 15511
gen 15512
gen 15513
gen 15514
gen 15515
gen 15516
gen 15517
mp 1226 15370 15518
intro 15519
intro 7076
mp 891 2499 15521
spec 181 5 2499
imp 108 14709
imp 1731 15524
spec 14714 1 14715
spec 15525 5 15526
mp 186 15527 2499
mp 204 15528 2499
mp 2416 15523 15529
intro 15530
dne 15531
intro 15532
mp 1026 15522 15533
intro 15534
intro 15535
gen 15536
gen 15537
mp 1032 15520 15538
intro 15539
imp 1368 89
all 15541
imp 15542 89
imp 888 15543
all 15544
imp 1341 89
all 15546
imp 15547 89
ind 888
spec 15546 51 2499
mp 301 15550 2499
intro 15551
mp 15548 15549 15552
imp 10214 89
all 15554
imp 15555 89
spec 15554 58 2499
* 634 112
s 15558
+ 15559 1
= 15560 10189
imp 15561 89
all 15562
imp 15563 89
+ 10194 15558
= 17 15565
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
imp 15564 15570
imp 15571 89
imp 15572 89
imp 10187 15573
imp 15574 89
imp 15575 89
imp 247 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 1402 15584
spec 884 5 2499
spec 15585 1 15586
mp 843 15587 2499
mp 882 15557 15588
intro 15589
mp 15556 2499 15590
intro 15591
gen 15592
mp 887 2499 15593
intro 15594
dne 15595
intro 15596
gen 15597
mp 15545 15553 15598
mp 889 15540 15599
intro 15600
* 634 127
s 15602
+ 15603 1
= 15604 10189
imp 15605 89
all 15606
imp 15607 89
+ 10194 15602
= 17 15609
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 15608 15614
imp 15615 89
imp 15616 89
imp 10187 15617
imp 15618 89
imp 15619 89
imp 247 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
* 844 435
s 15629
+ 15630 1
= 15631 14337
imp 15632 89
all 15633
imp 15634 89
+ 14342 15629
= 17 15636
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 15635 15641
imp 15642 89
imp 15643 89
imp 14335 15644
imp 15645 89
imp 15646 89
imp 247 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
= 7 452
imp 15656 89
all 15657
imp 15658 89
* 1 452
+ 15660 5
= 583 15661
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
imp 15659 15666
imp 15667 89
imp 15668 266
imp 14332 15669
all 15670
all 15671
imp 15672 89
imp 15643 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 599 266
imp 14407 15681
all 15682
all 15683
imp 15684 89
imp 14425 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
* 369 17
= 794 763
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 760 15699
imp 15700 89
imp 15701 266
imp 754 15702
all 15703
all 15704
imp 15705 89
imp 750 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
all 15714
all 15715
spec 786 5 2499
spec 15716 1 15717
spec 784 369 15718
spec 15693 15694 15719
* 938 583
s 15721
+ 15722 1
= 15723 14412
imp 15724 89
all 15725
imp 15726 89
+ 14417 15721
= 17 15728
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
imp 15727 15733
imp 15734 89
imp 15735 89
imp 14410 15736
imp 15737 89
imp 15738 89
imp 247 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
* 903 590
s 15748
+ 15749 1
= 15750 2328
imp 15751 89
all 15752
imp 15753 89
+ 2333 15748
= 17 15755
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 15754 15760
imp 15761 89
imp 15762 89
imp 2325 15763
imp 15764 89
imp 15765 89
imp 247 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
= 112 240
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 238 15779
imp 15780 89
= 435 278
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 276 15786
imp 15787 89
imp 14544 15788
imp 14407 15789
all 15790
all 15791
= 112 15728
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 15727 15797
imp 15798 89
imp 15799 89
imp 15792 15800
imp 15801 89
imp 15802 89
imp 15781 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
spec 15772 5 2499
spec 15806 1 2499
= 232 14999
imp 15811 89
all 15812
imp 15813 89
+ 15004 51
= 127 15815
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 15814 15820
imp 15821 89
= 302 844
imp 15823 89
all 15824
imp 15825 89
= 302 938
imp 15827 89
all 15828
imp 15829 89
* 51 127
s 15831
= 7 15832
imp 15833 89
all 15834
imp 15835 89
* 1 15832
+ 15837 5
= 435 15838
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 15836 15843
imp 15844 89
imp 15845 14996
imp 15830 15846
spec 15671 0 2499
spec 15847 51 15848
spec 306 435 2499
mp 15826 15849 15850
mp 15822 15851 2499
mp 247 2499 15852
= 5 590
imp 15854 89
* 270 435
s 15856
= 269 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 267
= 583 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
= 7930 903
imp 15871 89
all 15872
imp 15873 89
= 6921 1043
imp 15875 89
all 15876
imp 15877 89
* 6920 583
s 15879
= 7 15880
imp 15881 89
all 15882
imp 15883 89
* 1 15880
+ 15885 5
= 590 15886
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 15884 15891
imp 15892 89
* 6920 127
s 15894
= 7 15895
imp 15896 89
all 15897
imp 15898 89
* 1 15895
+ 15900 5
= 435 15901
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15899 15906
imp 15907 89
imp 15893 15908
imp 15878 15909
imp 770 15668
imp 2322 15911
all 15912
spec 15913 6 2499
spec 15910 58 15914
= 6921 6
imp 15916 89
all 15917
imp 15918 89
imp 14709 15919
spec 175 6 2499
spec 15920 590 15921
mp 969 15922 2499
mp 15874 15915 15923
= 736 794
imp 15925 89
all 15926
imp 15927 89
* 369 583
s 15929
= 7 15930
imp 15931 89
all 15932
imp 15933 89
* 1 15930
+ 15935 5
= 590 15936
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 15934 15941
imp 15942 89
= 14660 15880
imp 15944 89
all 15945
imp 15946 89
+ 15885 14118
= 590 15948
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
imp 15947 15953
imp 15954 89
imp 15943 15955
imp 15928 15956
* 270 590
s 15958
= 269 15959
imp 15960 89
all 15961
imp 15962 89
* 1 15959
+ 15964 267
= 761 15965
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 15963 15970
imp 15971 89
imp 770 15972
imp 898 15973
all 15974
spec 15975 5 2499
spec 15957 1 15976
mp 969 15977 2499
all 15913
imp 1917 804
all 15980
all 15981
= 736 1043
imp 15983 89
all 15984
imp 15985 89
imp 695 15943
imp 15986 15987
imp 15982 15988
* 168 794
s 15990
= 7 15991
imp 15992 89
all 15993
imp 15994 89
* 1 15991
+ 15996 5
= 894 15997
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 15995 16002
imp 16003 89
imp 16004 770
imp 1583 16005
all 16006
all 16007
imp 15668 770
imp 2322 16009
imp 16008 16010
all 16011
* 168 894
s 16013
= 7 16014
imp 16015 89
all 16016
imp 16017 89
* 1 16014
+ 16019 5
= 1035 16020
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 16018 16025
imp 16026 89
imp 16027 803
imp 582 16028
all 16029
all 16030
imp 599 803
imp 811 16032
imp 16031 16033
all 16034
all 16035
* 168 1035
s 16037
= 7 16038
imp 16039 89
all 16040
imp 16041 89
* 1 16038
+ 16043 5
= 1156 16044
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
imp 16042 16049
imp 16050 89
= 894 592
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 589 16056
imp 16057 89
imp 16051 16058
imp 582 16059
all 16060
all 16061
= 761 714
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
imp 712 16067
imp 16068 89
imp 16069 16004
imp 811 16070
imp 16062 16071
all 16072
all 16073
all 16074
* 168 1156
s 16076
= 7 16077
imp 16078 89
all 16079
imp 16080 89
* 1 16077
+ 16082 5
= 1119 16083
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 16081 16088
imp 16089 89
imp 16090 599
imp 582 16091
all 16092
all 16093
imp 818 16027
imp 811 16095
imp 16094 16096
all 16097
all 16098
all 16099
all 16100
= 1148 796
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 793 16106
imp 16107 89
imp 16108 599
imp 582 16109
all 16110
all 16111
= 1156 592
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 589 16117
imp 16118 89
imp 818 16119
imp 811 16120
imp 16112 16121
all 16122
all 16123
all 16124
all 16125
all 16126
spec 827 435 2499
spec 16127 127 16128
spec 16101 112 16129
spec 16075 17 16130
spec 16036 938 16131
spec 16012 5 16132
spec 15989 1 16133
mp 15979 16134 2499
mp 14332 16135 2499
mp 266 16136 2499
mp 15668 15978 16137
mp 15870 15924 16138
intro 16139
= 25 761
imp 16141 89
all 16142
imp 16143 89
imp 8644 89
imp 16145 14709
imp 121 16146
spec 210 5 2499
spec 16147 590 16148
= 736 6
imp 16150 89
all 16151
imp 16152 89
imp 16153 121
spec 338 5 2499
spec 16154 590 16155
mp 14332 16156 2499
mp 16144 16149 16157
mp 15855 16158 2499
mp 969 16140 16159
mp 285 2499 16160
intro 16161
* 6 17
s 16163
+ 16164 1
s 6
* 16166 127
s 16167
= 16165 16168
imp 16169 89
all 16170
imp 16171 89
* 1 16168
+ 16173 16163
= 435 16174
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 16172 16179
imp 16180 89
subst 8596 5 590 2499 8796
+ 1045 1
* 1921 127
s 16184
= 16183 16185
imp 16186 89
all 16187
imp 16188 89
* 1 16185
+ 16190 1044
= 435 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16189 16196
imp 16197 89
= 7 10378
imp 16199 89
all 16200
imp 16201 89
* 1 10378
+ 16203 5
= 127 16204
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
imp 16202 16209
imp 16210 89
= 1097 10378
imp 16212 89
all 16213
imp 16214 89
+ 16203 590
= 127 16216
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 16215 16221
imp 16222 89
= 2530 10405
imp 16224 89
all 16225
imp 16226 89
* 1 10405
+ 16228 761
= 435 16229
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
imp 16227 16234
imp 16235 89
= 7 10405
imp 16237 89
all 16238
imp 16239 89
+ 16228 5
= 435 16241
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 16240 16246
imp 16247 89
imp 16248 13927
imp 16236 16249
= 169 10432
imp 16251 89
all 16252
imp 16253 89
* 1 10432
+ 16255 17
= 583 16256
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 16254 16261
imp 16262 89
= 7 10432
imp 16264 89
all 16265
imp 16266 89
+ 16255 5
= 583 16268
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
imp 16267 16273
imp 16274 89
imp 16275 104
imp 16263 16276
all 16277
= 169 15930
imp 16279 89
all 16280
imp 16281 89
+ 15935 17
= 590 16283
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
imp 16282 16288
imp 16289 89
imp 15943 104
imp 16290 16291
all 16292
all 16293
= 761 533
imp 16295 89
all 16296
imp 16297 89
imp 16298 89
imp 531 16299
imp 16300 89
= 761 688
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 687 16306
imp 16307 89
imp 16308 104
imp 16301 16309
all 16310
all 16311
all 16312
spec 701 112 2499
spec 16313 17 16314
spec 16294 590 16315
spec 16278 583 16316
spec 16250 1 16317
* 903 435
s 16319
= 1097 16320
imp 16321 89
all 16322
imp 16323 89
* 1 16320
+ 16325 590
= 583 16326
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
imp 16324 16331
imp 16332 89
= 2530 903
imp 16334 89
all 16335
imp 16336 89
= 2629 1043
imp 16338 89
all 16339
imp 16340 89
* 1043 583
s 16342
= 7 16343
imp 16344 89
all 16345
imp 16346 89
* 1 16343
+ 16348 5
= 590 16349
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
imp 16347 16354
imp 16355 89
imp 16356 16248
imp 16341 16357
spec 15913 590 2499
spec 16358 583 16359
spec 92 938 2499
mp 16337 16360 16361
mp 16333 16362 2499
mp 16223 16318 16363
= 169 496
imp 16365 89
all 16366
imp 16367 89
* 1 496
+ 16369 17
= 435 16370
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 16368 16375
imp 16376 89
subst 16377 5 590 2499 2499
mp 16211 16364 16378
subst 16198 583 1 16379 2499
subst 16181 590 5 16182 16380
mp 285 2499 16381
intro 16382
mp 15855 16162 16383
intro 16384
dne 16385
intro 16386
intro 16387
gen 16388
gen 16389
mp 14335 2499 16390
mp 15643 16391 2499
intro 16392
mp 15646 15853 16393
intro 16394
mp 15649 15810 16395
intro 16396
mp 15808 15809 16397
intro 16398
intro 16399
mp 15672 2499 2499
intro 16401
intro 16402
mp 15674 2499 16403
intro 16404
dne 16405
mp 15672 16400 16406
intro 16407
mp 15643 2499 2499
intro 16409
intro 16410
mp 15674 2499 16411
intro 16412
dne 16413
mp 15643 16408 16414
intro 16415
mp 15675 16416 2499
mp 15774 2499 16417
intro 16418
gen 16419
mp 15677 2499 16420
intro 16421
dne 16422
mp 15747 2499 16423
intro 16424
gen 16425
mp 15680 15720 16426
intro 16427
dne 16428
intro 16429
mp 750 2499 2499
intro 16431
intro 16432
mp 833 2499 16433
intro 16434
dne 16435
mp 750 16430 16436
intro 16437
mp 831 2499 2499
intro 16439
intro 16440
mp 833 2499 16441
intro 16442
dne 16443
mp 831 16438 16444
intro 16445
mp 834 2499 2499
intro 16447
intro 16448
mp 836 2499 16449
intro 16450
dne 16451
mp 834 16446 16452
intro 16453
mp 836 2499 14947
intro 16455
dne 16456
mp 247 16454 16457
intro 16458
mp 837 16459 2499
mp 15655 2499 16460
intro 16461
gen 16462
mp 839 2499 16463
intro 16464
dne 16465
mp 15628 2499 16466
intro 16467
gen 16468
mp 842 2499 16469
intro 16470
dne 16471
intro 16472
gen 16473
gen 16474
mp 885 15601 16475
intro 16476
* 369 590
s 16478
= 7 16479
imp 16480 89
all 16481
imp 16482 89
* 1 16479
+ 16484 5
= 761 16485
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
imp 16483 16490
imp 16491 89
imp 16492 89
all 16493
imp 803 89
all 16495
imp 16496 89
= 894 259
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 257 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
all 16507
spec 406 583 2499
spec 16508 435 16509
spec 16497 5 16510
= 169 16479
imp 16512 89
all 16513
imp 16514 89
+ 16484 17
= 761 16516
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 16515 16521
imp 16522 89
* 632 761
s 16524
= 7 16525
imp 16526 89
all 16527
imp 16528 89
* 1 16525
+ 16530 5
= 794 16531
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16529 16536
imp 16537 89
* 632 583
s 16539
= 169 16540
imp 16541 89
all 16542
imp 16543 89
* 1 16540
+ 16545 17
= 590 16546
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
imp 16544 16551
imp 16552 89
= 7 16540
imp 16554 89
all 16555
imp 16556 89
+ 16545 5
= 590 16558
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
imp 16557 16563
imp 16564 89
imp 16565 104
imp 16553 16566
* 634 590
s 16568
= 169 16569
imp 16570 89
all 16571
imp 16572 89
* 1 16569
+ 16574 17
= 761 16575
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
imp 16573 16580
imp 16581 89
= 7 16569
imp 16583 89
all 16584
imp 16585 89
+ 16574 5
= 761 16587
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 16586 16592
imp 16593 89
imp 16594 104
imp 16582 16595
all 16596
* 369 761
s 16598
= 169 16599
imp 16600 89
all 16601
imp 16602 89
* 1 16599
+ 16604 17
= 794 16605
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 16603 16610
imp 16611 89
= 7 16599
imp 16613 89
all 16614
imp 16615 89
+ 16604 5
= 794 16617
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 16616 16622
imp 16623 89
imp 16624 104
imp 16612 16625
all 16626
all 16627
= 894 533
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 531 16633
imp 16634 89
= 894 688
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
imp 687 16640
imp 16641 89
imp 16642 104
imp 16635 16643
all 16644
all 16645
all 16646
spec 701 435 2499
spec 16647 127 16648
spec 16628 17 16649
spec 16597 1 16650
spec 16567 5 16651
imp 16538 16565
imp 1577 16653
imp 754 16005
all 16655
spec 16656 17 2499
spec 16654 1 16657
mp 1911 16658 2499
mp 16492 16659 2499
mp 14659 16652 16660
mp 14835 16661 2499
subst 16538 1 5 16662 2499
mp 16523 2499 16663
intro 16664
gen 16665
mp 16494 16511 16666
intro 16667
dne 16668
intro 16669
intro 16670
intro 16671
gen 16672
gen 16673
gen 16674
gen 16675
gen 16676
gen 16677
gen 16678
mp 828 16477 16679
intro 16680
imp 434 354
imp 315 16682
all 16683
+ 435 17
+ 16685 1
= 16686 5
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16684 16691
imp 16692 89
imp 16693 89
imp 315 16694
imp 16695 89
imp 16696 89
all 16697
+ 1771 1
= 16699 5
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 357 16704
imp 16705 89
imp 16706 89
imp 315 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
spec 367 113 2499
spec 16712 5 16713
imp 803 266
imp 1372 16715
all 16716
all 16717
imp 16718 89
imp 1425 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
all 16725
imp 16726 89
imp 770 721
imp 754 16728
all 16729
all 16730
imp 16731 89
all 16732
= 7361 5
imp 16734 89
all 16735
imp 16736 89
imp 8031 354
imp 315 16738
all 16739
= 1104 5
imp 16741 89
all 16742
imp 16743 89
imp 803 721
imp 1372 16745
all 16746
all 16747
imp 16748 89
all 16749
imp 16750 89
imp 16744 16751
imp 16740 16752
imp 315 16753
imp 16004 721
imp 582 16755
all 16756
all 16757
imp 16758 89
all 16759
imp 16760 89
imp 15375 16761
imp 357 16762
imp 315 16763
all 16764
= 1035 592
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
imp 589 16770
imp 16771 89
imp 16772 721
imp 582 16773
all 16774
all 16775
imp 16776 89
all 16777
imp 16778 89
imp 14705 16779
imp 357 16780
imp 315 16781
all 16782
all 16783
spec 734 127 2499
spec 16784 112 16785
spec 16765 17 16786
spec 16754 1 16787
mp 315 16788 2499
mp 16684 16789 2499
= 7361 16685
imp 16791 89
all 16792
imp 16793 89
= 1104 1771
imp 16795 89
all 16796
imp 16797 89
imp 16703 16744
imp 16798 16799
= 6407 17
imp 16801 89
all 16802
imp 16803 89
imp 108 15375
imp 16804 16805
all 16806
spec 125 127 2499
spec 16807 11564 16808
spec 16800 1 16809
= 11564 11564
spec 16792 5 2499
refl 11564
law 16813
mp 16811 16812 16814
intro 16815
mp 16794 16810 16816
mp 16690 16817 2499
mp 16737 16790 16818
imp 16004 266
imp 969 16820
all 16821
all 16822
imp 16823 89
imp 9005 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
= 633 15559
imp 16833 89
all 16834
imp 16835 89
* 1 15559
+ 16837 127
= 5 16838
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 16836 16843
imp 16844 89
= 127 15661
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 15659 16850
imp 16851 89
= 112 15661
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 15659 16857
imp 16858 89
imp 16852 16859
imp 1372 16860
all 16861
all 16862
imp 16863 89
imp 16845 16864
imp 16865 89
imp 16866 89
all 16867
imp 8031 487
imp 315 16869
all 16870
= 8 583
imp 16872 89
all 16873
imp 16874 89
imp 16875 568
imp 315 16876
all 16877
* 844 127
s 16879
= 169 16880
imp 16881 89
all 16882
imp 16883 89
* 1 16880
+ 16885 17
= 5 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
imp 16884 16891
imp 16892 89
= 435 592
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
imp 589 16898
imp 16899 89
imp 16900 606
imp 969 16901
all 16902
all 16903
imp 16904 89
imp 16893 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 350 16910
imp 16878 16911
imp 564 16912
imp 350 439
imp 315 16914
all 16915
= 5 14828
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 14827 16921
imp 16922 89
= 583 763
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 760 16928
imp 16929 89
= 112 763
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
imp 760 16935
imp 16936 89
imp 16930 16937
imp 582 16938
all 16939
all 16940
imp 16941 89
imp 16923 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 434 16947
imp 16916 16948
imp 430 16949
all 16950
spec 622 1 2499
spec 621 5 16952
spec 16951 112 16953
spec 16913 17 16954
mp 311 16955 2499
mp 16871 16956 2499
= 16699 17
imp 16958 89
all 16959
imp 16960 89
= 113 1771
imp 16962 89
all 16963
imp 16964 89
= 128 8191
imp 16966 89
all 16967
imp 16968 89
+ 8191 1
= 16970 5
imp 16971 89
all 16972
imp 16973 89
imp 16974 706
imp 16969 16975
= 7361 17
imp 16977 89
all 16978
imp 16979 89
imp 108 16737
imp 16980 16981
all 16982
spec 125 17 2499
spec 16983 16685 16984
spec 16976 5 16985
+ 17 435
= 16987 16685
spec 16963 435 2499
+ 1 112
= 113 16990
spec 15 17 2499
spec 16991 435 16992
mp 16988 16989 16993
intro 16994
mp 16965 16986 16995
mp 16961 16996 2499
mp 117 16957 16997
= 2043 940
imp 16999 89
all 17000
imp 17001 89
+ 945 583
= 17 17003
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
imp 17002 17008
imp 17009 89
imp 16027 266
imp 934 17011
all 17012
all 17013
imp 17014 89
imp 17010 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
spec 17021 1 2499
imp 803 16859
imp 1372 17025
all 17026
all 17027
imp 17028 89
imp 16845 17029
imp 17030 89
spec 16827 17 2499
mp 16845 2499 2499
= 435 15936
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 15934 17038
imp 17039 89
= 127 15936
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 15934 17045
imp 17046 89
imp 17040 17047
imp 7818 17048
= 435 763
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
imp 760 17054
imp 17055 89
imp 16930 17056
imp 934 17057
all 17058
spec 17059 5 2499
spec 17049 1 17060
mp 1372 17061 2499
* 369 794
s 17063
= 7 17064
imp 17065 89
all 17066
imp 17067 89
* 1 17064
+ 17069 5
= 894 17070
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 17068 17075
imp 17076 89
imp 17077 17040
imp 7818 17078
imp 16027 16930
imp 934 17080
all 17081
spec 17082 5 2499
spec 17079 1 17083
mp 1372 17084 2499
mp 803 17085 2499
mp 16852 17062 17086
intro 17087
intro 17088
gen 17089
gen 17090
mp 17028 17033 17091
intro 17092
mp 17031 17032 17093
intro 17094
mp 16829 17024 17095
intro 17096
intro 17097
mp 16863 2499 2499
intro 17099
intro 17100
mp 16865 2499 17101
intro 17102
dne 17103
mp 16863 17098 17104
intro 17105
intro 17033
intro 17107
mp 16865 2499 17108
intro 17109
dne 17110
mp 16845 17106 17111
intro 17112
mp 16866 17113 2499
mp 17023 2499 17114
intro 17115
gen 17116
mp 16868 16998 17117
intro 17118
dne 17119
mp 16832 2499 17120
intro 17121
gen 17122
mp 16733 16819 17123
intro 17124
dne 17125
intro 17126
mp 16690 2499 2499
intro 17128
intro 17129
mp 16692 2499 17130
intro 17131
dne 17132
mp 16690 17127 17133
intro 17134
mp 16684 2499 2499
intro 17136
intro 17137
mp 16692 2499 17138
intro 17139
dne 17140
mp 16684 17135 17141
intro 17142
mp 16693 2499 2499
intro 17144
intro 17145
mp 16695 2499 17146
intro 17147
dne 17148
mp 16693 17143 17149
intro 17150
mp 315 2499 2499
intro 17152
intro 17153
mp 16695 2499 17154
intro 17155
dne 17156
mp 315 17151 17157
intro 17158
mp 16696 17159 2499
mp 16727 2499 17160
intro 17161
gen 17162
mp 16698 16714 17163
intro 17164
dne 17165
gen 17166
gen 17167
gen 17168
gen 17169
mp 787 16681 17170
intro 17171
= 169 127
imp 17173 89
all 17174
imp 17175 89
imp 770 16859
imp 17176 17177
all 17178
all 17179
imp 17180 89
all 17181
imp 17182 89
imp 350 17183
all 17184
spec 17184 5 2499
spec 92 5 2499
mp 2421 17186 17187
intro 17188
= 169 632
imp 17190 89
all 17191
imp 17192 89
imp 17193 17177
all 17194
all 17195
imp 17196 89
all 17197
imp 17198 89
imp 494 17199
imp 17184 17200
all 17201
imp 251 722
all 17203
all 17204
imp 17205 89
all 17206
imp 17207 89
imp 15117 17208
ind 17184
= 0 259
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 257 17215
imp 17216 89
imp 15668 17217
imp 251 17218
all 17219
all 17220
spec 17206 0 2499
imp 97 14709
imp 15150 17223
spec 14714 0 14715
spec 17224 5 17225
mp 251 17226 2499
spec 97 5 2499
mp 15117 17227 17228
mp 2416 15523 17229
intro 17230
dne 17231
intro 17232
intro 17233
gen 17234
gen 17235
mp 17221 17222 17236
intro 17237
intro 17238
mp 17209 17210 17239
mp 350 2499 2499
= 169 634
imp 17242 89
all 17243
imp 17244 89
imp 803 606
imp 17245 17246
all 17247
all 17248
imp 17249 89
all 17250
imp 17251 89
imp 15943 89
all 17253
imp 770 89
all 17255
imp 17256 89
= 794 259
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
imp 257 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
all 17267
spec 406 435 2499
spec 17268 127 17269
spec 17257 5 17270
imp 16004 16937
imp 848 17272
all 17273
all 17274
imp 17275 89
all 17276
imp 17277 89
* 632 435
s 17279
= 169 17280
imp 17281 89
all 17282
imp 17283 89
* 1 17280
+ 17285 17
= 5 17286
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
imp 17284 17291
imp 17292 89
imp 17056 16937
imp 754 17294
all 17295
all 17296
imp 17297 89
imp 17293 17298
imp 17299 89
imp 17300 89
all 17301
= 302 435
imp 17303 89
all 17304
imp 17305 89
= 59 583
imp 17307 89
all 17308
imp 17309 89
imp 8031 17310
imp 315 17311
all 17312
* 634 583
s 17314
= 169 17315
imp 17316 89
all 17317
imp 17318 89
* 1 17315
+ 17320 17
= 5 17321
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 17319 17326
imp 17327 89
= 583 796
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 793 17333
imp 17334 89
= 112 796
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
imp 793 17340
imp 17341 89
imp 17335 17342
imp 1372 17343
all 17344
all 17345
imp 17346 89
imp 17328 17347
imp 17348 89
imp 17349 89
all 17350
imp 17351 89
imp 8031 17352
imp 17313 17353
imp 17306 17354
= 302 583
imp 17356 89
all 17357
imp 17358 89
= 59 590
imp 17360 89
all 17361
imp 17362 89
imp 350 17363
imp 315 17364
all 17365
= 5 16516
imp 17367 89
all 17368
imp 17369 89
imp 17370 89
imp 16515 17371
imp 17372 89
= 590 15997
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
imp 15995 17378
imp 17379 89
= 112 15997
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
imp 15995 17385
imp 17386 89
imp 17380 17387
imp 582 17388
all 17389
all 17390
imp 17391 89
imp 17373 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 16875 17397
imp 17366 17398
imp 17359 17399
all 17400
= 761 592
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
imp 589 17406
imp 17407 89
imp 17408 606
imp 582 17409
all 17410
all 17411
imp 17412 89
imp 578 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 350 17418
imp 571 17419
imp 564 17420
all 17421
all 17422
spec 622 5 2499
spec 17423 112 17424
spec 17401 17 17425
spec 17355 1 17426
mp 430 17427 2499
= 8 590
imp 17429 89
all 17430
imp 17431 89
imp 17432 17310
imp 315 17433
spec 17434 1 2499
mp 315 17435 2499
imp 16737 108
imp 7201 17437
spec 125 1 2499
spec 124 112 17439
spec 17438 435 17440
mp 434 17441 2499
mp 7523 17442 2499
mp 16875 17436 17443
intro 17444
intro 17445
gen 17446
mp 442 17428 17447
= 6407 127
imp 17449 89
all 17450
imp 17451 89
imp 14705 108
imp 16144 17453
spec 124 583 17439
spec 17454 112 17455
* 632 590
s 17457
= 7 17458
imp 17459 89
all 17460
imp 17461 89
* 1 17458
+ 17463 5
= 761 17464
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
imp 17462 17469
imp 17470 89
= 8 761
imp 17472 89
all 17473
imp 17474 89
imp 17471 17475
= 8 794
imp 17477 89
all 17478
imp 17479 89
imp 803 17480
all 17481
= 8 894
imp 17483 89
all 17484
imp 17485 89
imp 16504 17486
all 17487
all 17488
spec 627 583 2499
spec 17489 435 17490
spec 17482 17 17491
spec 17476 1 17492
mp 15943 17493 2499
mp 17432 17456 17494
mp 17452 17495 2499
mp 434 17448 17496
imp 16027 17342
imp 10184 17498
all 17499
all 17500
imp 17501 89
all 17502
imp 17503 89
spec 17502 1 2499
= 5 435
imp 17506 89
= 736 590
imp 17508 89
all 17509
imp 17510 89
= 583 16617
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
imp 16616 17516
imp 17517 89
= 127 16617
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
imp 16616 17523
imp 17524 89
imp 17518 17525
imp 17511 17526
= 435 15997
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
imp 15995 17532
imp 17533 89
imp 17380 17534
imp 969 17535
all 17536
spec 17537 5 2499
spec 17527 1 17538
mp 754 17539 2499
* 369 894
s 17541
= 7 17542
imp 17543 89
all 17544
imp 17545 89
* 1 17542
+ 17547 5
= 1035 17548
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
imp 17546 17553
imp 17554 89
imp 17555 17518
imp 17511 17556
imp 16051 17380
imp 969 17558
all 17559
spec 17560 5 2499
spec 17557 1 17561
mp 754 17562 2499
mp 16004 17563 2499
mp 17056 17540 17564
intro 17565
spec 16147 435 16148
spec 16154 435 16155
mp 848 17568 2499
mp 7303 17567 17569
mp 17507 17570 2499
mp 754 17566 17571
mp 16937 2499 17572
intro 17573
* 6 761
s 17575
= 169 17576
imp 17577 89
all 17578
imp 17579 89
* 1 17576
+ 17581 17
= 127 17582
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
imp 17580 17587
imp 17588 89
subst 8596 5 435 2499 8796
* 938 761
s 17591
= 7 17592
imp 17593 89
all 17594
imp 17595 89
* 1 17592
+ 17597 5
= 127 17598
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 17596 17603
imp 17604 89
= 633 2380
imp 17606 89
all 17607
imp 17608 89
+ 2385 127
= 894 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 17609 17615
imp 17616 89
* 938 894
s 17618
= 902 17619
imp 17620 89
all 17621
imp 17622 89
* 1 17619
+ 17624 435
= 1035 17625
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
imp 17623 17630
imp 17631 89
= 7 17619
imp 17633 89
all 17634
imp 17635 89
+ 17624 5
= 1035 17637
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
imp 17636 17642
imp 17643 89
imp 17644 9387
imp 17632 17645
* 903 1035
s 17647
= 169 17648
imp 17649 89
all 17650
imp 17651 89
* 1 17648
+ 17653 17
= 1156 17654
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 17652 17659
imp 17660 89
= 7 17648
imp 17662 89
all 17663
imp 17664 89
+ 17653 5
= 1156 17666
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17665 17671
imp 17672 89
imp 17673 104
imp 17661 17674
all 17675
* 369 1156
s 17677
= 169 17678
imp 17679 89
all 17680
imp 17681 89
* 1 17678
+ 17683 17
= 1119 17684
imp 17685 89
all 17686
imp 17687 89
imp 17688 89
imp 17682 17689
imp 17690 89
= 7 17678
imp 17692 89
all 17693
imp 17694 89
+ 17683 5
= 1119 17696
imp 17697 89
all 17698
imp 17699 89
imp 17700 89
imp 17695 17701
imp 17702 89
imp 17703 104
imp 17691 17704
all 17705
all 17706
= 1148 533
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
imp 531 17712
imp 17713 89
= 1148 688
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
imp 687 17719
imp 17720 89
imp 17721 104
imp 17714 17722
all 17723
all 17724
all 17725
spec 701 794 2499
spec 17726 761 17727
spec 17707 435 17728
spec 17676 112 17729
spec 17646 1 17730
mp 17617 17731 2499
mp 2393 17732 2499
subst 17605 112 1 17733 2499
intro 17734
* 6 894
s 17736
= 169 17737
imp 17738 89
all 17739
imp 17740 89
* 1 17737
+ 17742 17
= 1035 17743
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
imp 17741 17748
imp 17749 89
subst 13967 435 5 17590 14028
subst 17750 5 435 17751 2499
mp 2393 17735 17752
subst 17589 435 5 17590 17753
mp 16937 2499 17754
intro 17755
mp 17507 17574 17756
intro 17757
dne 17758
intro 17759
intro 17760
gen 17761
gen 17762
mp 17275 17505 17763
intro 17764
intro 17765
mp 17297 2499 2499
intro 17767
intro 17768
mp 17299 2499 17769
intro 17770
dne 17771
mp 17297 17766 17772
intro 17773
mp 17293 2499 2499
intro 17775
intro 17776
mp 17299 2499 17777
intro 17778
dne 17779
mp 17293 17774 17780
intro 17781
mp 17300 17782 2499
mp 17504 2499 17783
intro 17784
gen 17785
mp 17302 17497 17786
intro 17787
dne 17788
mp 17278 2499 17789
intro 17790
gen 17791
mp 17254 17271 17792
intro 17793
dne 17794
mp 17252 2499 17795
intro 17796
gen 17797
mp 17182 17241 17798
intro 17799
dne 17800
intro 17801
= 25 168
imp 17803 89
all 17804
imp 17805 89
imp 186 108
imp 17806 17807
spec 124 193 17439
spec 17808 17 17809
spec 102 1 2499
mp 102 17810 17811
mp 494 17812 2499
mp 350 17802 17813
intro 17814
intro 17815
gen 17816
mp 17202 17240 17817
mp 17185 17189 17818
intro 17819
intro 17820
intro 17821
gen 17822
gen 17823
gen 17824
gen 17825
mp 735 17172 17826
intro 17827
+ 541 5
= 17829 435
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 687 17834
imp 17835 89
+ 541 17
= 17837 435
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
imp 531 17842
imp 17843 89
= 736 17280
imp 17845 89
all 17846
imp 17847 89
* 17280 1
+ 17849 112
= 17850 583
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
imp 17848 17855
imp 17856 89
= 7 17280
imp 17858 89
all 17859
imp 17860 89
+ 17849 5
= 17862 583
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
imp 17861 17867
imp 17868 89
imp 17869 8644
imp 17857 17870
* 17315 1
+ 17872 17
= 17873 590
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
imp 17319 17878
imp 17879 89
= 7 17315
imp 17881 89
all 17882
imp 17883 89
+ 17872 5
= 17885 590
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
imp 17884 17890
imp 17891 89
imp 17892 104
imp 17880 17893
all 17894
= 658 761
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 657 17900
imp 17901 89
= 375 761
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 373 17907
imp 17908 89
imp 17909 104
imp 17902 17910
all 17911
all 17912
spec 677 127 2499
spec 17913 252 17914
spec 17895 5 17915
spec 17871 1 17916
+ 17285 5
= 583 17918
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
imp 17861 17923
imp 17924 89
imp 17925 17869
* 585 1
+ 17927 5
= 17928 590
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
imp 589 17933
imp 17934 89
imp 599 17935
all 17936
= 761 259
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
imp 257 17942
imp 17943 89
= 389 761
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
imp 257 17949
imp 17950 89
imp 17944 17951
all 17952
all 17953
spec 682 127 2499
spec 17954 112 17955
spec 17937 17 17956
spec 17926 5 17957
mp 540 17958 2499
mp 17844 17917 17959
spec 17926 1 17957
mp 695 17961 2499
mp 17836 17960 17962
intro 17963
intro 17964
gen 17965
gen 17966
gen 17967
gen 17968
gen 17969
mp 702 17828 17970
intro 17971
mp 257 2499 2499
intro 17973
intro 17974
mp 265 2499 17975
intro 17976
dne 17977
mp 257 2499 17978
mp 263 2499 2499
intro 17980
intro 17981
mp 265 2499 17982
intro 17983
dne 17984
spec 17839 1 2499
* 499 5
+ 17987 17
= 17988 1
subst 14032 127 259 2499 14171
= 17988 42
= 541 532
spec 66 253 2499
spec 17992 1 17993
refl 389
law 17995
subst 17991 388 258 17994 17996
subst 17989 259 127 17990 17997
mp 390 17986 17998
intro 17999
mp 17841 2499 18000
intro 18001
gen 18002
mp 262 17985 18003
intro 18004
dne 18005
mp 393 17979 18006
intro 18007
intro 18008
gen 18009
gen 18010
gen 18011
gen 18012
mp 683 17972 18013
intro 18014
imp 644 89
all 18016
+ 639 17
= 640 18018
= 14147 16990
imp 18020 2501
spec 14155 17 14156
spec 18021 639 18022
+ 11404 127
= 18024 1
+ 10372 112
+ 11404 112
= 18026 18027
imp 350 8644
imp 121 18029
spec 214 5 2499
spec 18030 1 18031
= 736 634
imp 18033 89
all 18034
imp 18035 89
+ 1376 112
= 18037 583
+ 10372 127
= 18039 583
imp 18040 204
imp 18038 18041
imp 7588 18042
+ 973 127
= 18044 590
+ 11807 435
= 18046 590
imp 18047 204
imp 18045 18048
imp 7726 18049
all 18050
= 2043 903
imp 18052 89
all 18053
imp 18054 89
+ 939 435
= 18056 761
+ 11647 17
= 18058 761
imp 18059 204
imp 18057 18060
imp 18055 18061
all 18062
all 18063
+ 904 112
= 18065 794
* 903 1
+ 18067 17
= 18068 794
imp 18069 204
imp 18066 18070
imp 8527 18071
all 18072
all 18073
all 18074
= 640 894
= 643 894
imp 18077 204
imp 18076 18078
imp 638 18079
all 18080
all 18081
all 18082
all 18083
spec 652 435 2499
spec 18084 127 18085
spec 18075 17 18086
spec 18064 112 18087
spec 18051 1 18088
spec 18043 5 18089
mp 18036 18090 2499
mp 644 18091 2499
mp 641 18092 2499
mp 108 18032 18093
= 18024 583
= 18026 583
imp 18096 350
imp 18095 18097
imp 8189 18098
+ 973 435
= 18100 590
+ 11807 127
= 18102 590
imp 18103 204
imp 18101 18104
imp 8294 18105
all 18106
+ 939 583
= 18108 761
imp 18109 18060
imp 8424 18110
all 18111
all 18112
spec 18075 112 18086
spec 18113 17 18114
spec 18107 5 18115
spec 18099 1 18116
mp 638 18117 2499
mp 641 18118 2499
mp 644 18119 2499
mp 204 18094 18120
subst 8596 5 1 18121 8796
subst 7109 1 5 18122 7111
refl 18018
law 18124
subst 18028 5 1 18123 18125
= 1 18037
refl 643
law 18128
subst 18127 643 435 2499 18129
subst 14016 643 18018 18126 18130
subst 18025 435 18018 18131 2499
mp 18019 18023 18132
mp 2500 2499 18133
intro 18134
gen 18135
mp 18017 2499 18136
intro 18137
dne 18138
mp 37 2499 18139
intro 18140
gen 18141
mp 661 2499 18142
intro 18143
dne 18144
intro 18145
mp 669 2499 2499
intro 18147
intro 18148
mp 671 2499 18149
intro 18150
dne 18151
mp 669 18146 18152
intro 18153
mp 373 2499 2499
intro 18155
intro 18156
mp 671 2499 18157
intro 18158
dne 18159
mp 373 18154 18160
intro 18161
mp 672 18162 2499
intro 18163
mp 662 2499 2499
intro 18165
intro 18166
mp 664 2499 18167
intro 18168
dne 18169
mp 662 18164 18170
intro 18171
mp 657 2499 2499
intro 18173
intro 18174
mp 664 2499 18175
intro 18176
dne 18177
mp 657 18172 18178
intro 18179
mp 665 18180 2499
intro 18181
intro 18182
gen 18183
gen 18184
gen 18185
gen 18186
mp 678 18015 18187
intro 18188
s 18024
+ 18190 1
= 18191 18024
imp 18192 89
all 18193
imp 18194 89
spec 181 640 2499
+ 18037 1
= 18197 18024
imp 18198 89
all 18199
imp 18200 89
= 18191 18037
imp 18202 89
all 18203
imp 18204 89
+ 11407 435
s 18206
+ 18207 1
+ 11403 127
= 18208 18209
imp 18210 89
all 18211
imp 18212 89
+ 18209 1
= 18214 5
imp 18215 89
all 18216
imp 18217 89
= 18208 5
imp 18219 89
all 18220
imp 18221 89
imp 18218 18222
imp 18213 18223
* 938 127
+ 18225 583
s 18226
+ 18227 1
= 18228 17
imp 18229 89
all 18230
imp 18231 89
= 18228 5
imp 18233 89
all 18234
imp 18235 89
imp 108 18236
imp 18232 18237
all 18238
s 640
spec 125 18240 2499
spec 18239 643 18241
spec 18224 640 18242
+ 11404 634
+ 18244 1
= 18245 18037
imp 18246 89
all 18247
imp 18248 89
= 18191 18244
imp 18250 89
all 18251
imp 18252 89
+ 11407 844
= 18208 18254
imp 18255 89
all 18256
imp 18257 89
+ 18254 1
= 18259 5
imp 18260 89
all 18261
imp 18262 89
imp 18263 18222
imp 18258 18264
+ 639 632
spec 18239 18266 18241
spec 18265 643 18267
+ 11404 632
+ 18269 1
= 18270 18244
imp 18271 89
all 18272
imp 18273 89
= 18191 18269
imp 18275 89
all 18276
imp 18277 89
+ 11407 634
= 18208 18279
imp 18280 89
all 18281
imp 18282 89
+ 18279 1
= 18284 5
imp 18285 89
all 18286
imp 18287 89
imp 18288 18222
imp 18283 18289
+ 639 369
spec 18239 18291 18241
spec 18290 18266 18292
= 18240 18291
= 18190 1
imp 18295 18222
spec 110 18240 2499
spec 18296 18291 18297
= 1 18269
addS 639 112
law 18300
refl 18291
law 18302
subst 18299 18291 18240 18301 18303
mp 18294 18298 18304
mp 18278 18293 18305
+ 11404 1
= 18307 11404
imp 18308 89
all 18309
imp 18310 89
+ 11407 1
= 18312 11407
imp 18313 89
all 18314
imp 18315 89
+ 11407 5
= 18284 18317
imp 18318 89
all 18319
imp 18320 89
imp 8026 18321
imp 18316 18322
+ 18225 1
= 18324 18225
imp 18325 89
all 18326
imp 18327 89
+ 18225 17
+ 18329 1
+ 18225 5
= 18330 18331
imp 18332 89
all 18333
imp 18334 89
imp 108 18335
imp 18328 18336
all 18337
+ 16319 1
= 18339 112
imp 18340 89
all 18341
imp 18342 89
+ 16319 17
+ 18344 1
= 18345 135
imp 18346 89
all 18347
imp 18348 89
imp 108 18349
imp 18343 18350
all 18351
all 18352
spec 144 639 2499
spec 18353 639 18354
spec 18338 369 18355
spec 18323 632 18356
spec 92 639 2499
mp 18311 18357 18358
mp 638 18359 2499
mp 18274 18306 18360
mp 18253 18268 18361
+ 1376 1
= 18363 18037
imp 18364 89
all 18365
imp 18366 89
= 18245 1376
imp 18368 89
all 18369
imp 18370 89
= 18259 11403
imp 18372 89
all 18373
imp 18374 89
+ 11403 1
= 18376 5
imp 18377 89
all 18378
imp 18379 89
imp 18380 18263
imp 18375 18381
+ 18225 938
+ 18383 1
= 18384 17
imp 18385 89
all 18386
imp 18387 89
= 18384 5
imp 18389 89
all 18390
imp 18391 89
imp 108 18392
imp 18388 18393
all 18394
spec 125 18266 2499
spec 18395 642 18396
spec 18382 643 18397
* 634 168
+ 18399 1
= 18400 1376
imp 18401 89
all 18402
imp 18403 89
= 18245 18399
imp 18405 89
all 18406
imp 18407 89
* 844 369
= 18259 18409
imp 18410 89
all 18411
imp 18412 89
+ 18409 1
= 18414 5
imp 18415 89
all 18416
imp 18417 89
imp 18418 18263
imp 18413 18419
* 632 6
spec 18395 18421 18396
spec 18420 642 18422
= 18266 18421
= 18244 1
imp 18425 18263
spec 110 18266 2499
spec 18426 18421 18427
= 1 18399
mulS 632 5
law 18430
refl 18421
law 18432
subst 18429 18421 18266 18431 18433
mp 18424 18428 18434
mp 18408 18423 18435
= 18414 973
imp 18437 89
all 18438
imp 18439 89
imp 14709 18440
imp 14872 18441
= 1097 938
imp 18443 89
all 18444
imp 18445 89
+ 10375 1
= 18447 939
imp 18448 89
all 18449
imp 18450 89
imp 108 18451
imp 18446 18452
all 18453
* 903 17
+ 18455 1
= 18456 148
imp 18457 89
all 18458
imp 18459 89
imp 108 18460
imp 7782 18461
all 18462
all 18463
spec 157 632 2499
spec 18464 632 18465
spec 18454 6 18466
spec 18442 1 18467
mp 14868 18468 14906
mp 186 18469 2499
mp 18404 18436 18470
mp 18371 18398 18471
= 643 643
spec 18365 17 2499
mp 18473 18474 18129
intro 18475
mp 18367 18472 18476
mp 18249 18362 18477
mp 18205 18243 18478
= 643 640
= 18037 1
imp 18481 18218
spec 110 643 2499
spec 18482 640 18483
= 1 18024
refl 640
law 18486
subst 18485 640 435 2499 18487
subst 18481 435 640 18488 2499
mp 18480 18484 18489
mp 18201 18479 18490
mp 18195 18196 18491
intro 18492
mp 186 18493 15104
intro 18494
dne 18495
intro 18496
intro 18497
intro 18498
gen 18499
gen 18500
gen 18501
gen 18502
gen 18503
gen 18504
mp 653 18189 18505
intro 18506
imp 7109 89
spec 210 1 2499
spec 209 5 18509
imp 358 350
spec 206 5 2499
spec 18511 1 18512
mp 200 18513 2499
mp 204 18510 18514
imp 8644 121
spec 110 5 2499
spec 18516 1 18517
subst 7109 1 5 2499 7111
mp 104 18518 18519
mp 108 2499 18520
intro 18521
mp 18508 18515 18522
intro 18523
gen 18524
gen 18525
mp 631 18507 18526
intro 18527
+ 5 258
= 18529 127
spec 7199 258 2499
* 5 499
+ 17 18532
= 18533 1
= 25 42
spec 15 5 2499
spec 18535 258 18536
subst 18534 259 127 17990 18537
mp 18530 18531 18538
intro 18539
mp 7201 2499 18540
intro 18541
gen 18542
mp 262 17985 18543
intro 18544
dne 18545
intro 18546
gen 18547
gen 18548
gen 18549
gen 18550
mp 628 18528 18551
intro 18552
* 6 435
s 18554
* 18555 1
* 17280 17
s 18557
= 18556 18558
imp 18559 89
all 18560
imp 18561 89
imp 8767 18562
all 18563
imp 18564 89
all 18565
imp 204 439
imp 315 18567
all 18568
* 6 583
s 18570
* 18571 1
* 15930 17
s 18573
= 18572 18574
imp 18575 89
all 18576
imp 18577 89
imp 494 18578
all 18579
imp 18580 89
all 18581
imp 18582 89
imp 18569 18583
imp 430 18584
spec 513 17 2499
spec 18585 5 18586
mp 564 18587 2499
mp 571 18588 2499
+ 17285 112
= 5 18590
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
imp 17848 18595
imp 18596 89
imp 770 16937
imp 754 18598
all 18599
all 18600
imp 18601 89
imp 18597 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
s 17987
* 498 435
+ 18609 17
* 18608 18610
+ 435 18611
= 18612 533
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
imp 531 18617
imp 18618 89
* 17315 112
s 18620
* 17314 590
+ 18622 127
* 18621 18623
+ 590 18624
= 18625 592
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
imp 589 18630
imp 18631 89
imp 599 18632
imp 582 18633
all 18634
all 18635
imp 18636 89
imp 18619 18637
imp 18638 89
s 388
* 252 127
+ 18641 5
* 18640 18642
+ 127 18643
spec 18605 18644 2499
= 25 498
imp 18646 89
all 18647
imp 18648 89
imp 121 16153
spec 175 5 2499
spec 18650 252 18651
= 128 498
imp 18653 89
all 18654
imp 18655 89
imp 16737 121
imp 6856 18657
= 128 17
imp 18659 89
all 18660
imp 18661 89
imp 108 706
imp 18662 18663
all 18664
spec 125 5 2499
spec 18665 112 18666
spec 18658 252 18667
mp 7168 18668 2499
+ 15831 1
= 18670 498
imp 18671 89
all 18672
imp 18673 89
= 128 15831
imp 18675 89
all 18676
imp 18677 89
* 51 435
= 7361 18679
imp 18680 89
all 18681
imp 18682 89
+ 18679 1
= 18684 5
imp 18685 89
all 18686
imp 18687 89
imp 18688 16737
imp 18683 18689
= 1104 17
imp 18691 89
all 18692
imp 18693 89
imp 108 16744
imp 18694 18695
all 18696
spec 125 112 2499
spec 18697 11432 18698
spec 18690 252 18699
= 112 11432
imp 9387 16737
spec 110 112 2499
spec 18702 11432 18703
= 1 15831
spec 56 112 2499
refl 11432
law 18707
subst 18705 11432 112 18706 18708
mp 18701 18704 18709
mp 18678 18700 18710
= 18684 639
imp 18712 89
all 18713
imp 18714 89
imp 16737 18715
imp 10234 18716
= 302 634
imp 18718 89
all 18719
imp 18720 89
+ 11429 1
= 18722 1376
imp 18723 89
all 18724
imp 18725 89
imp 108 18726
imp 18721 18727
all 18728
= 18722 148
imp 18730 89
all 18731
imp 18732 89
imp 108 18733
imp 564 18734
all 18735
all 18736
spec 157 51 2499
spec 18737 168 18738
spec 18729 112 18739
spec 18717 112 18740
mp 10230 18741 10243
spec 92 112 2499
mp 6797 18742 18743
mp 18674 18711 18744
mp 18656 18669 18745
mp 18649 18652 18746
mp 531 2499 18747
* 1 18642
+ 18749 127
* 18750 253
+ 18751 5
= 18644 18752
spec 18614 18750 2499
s 541
* 18755 18610
+ 435 18756
* 1 18610
+ 18758 435
* 18759 499
+ 18760 17
= 18757 18761
s 17849
* 17279 583
+ 18764 5
* 18763 18765
+ 583 18766
* 1 18765
+ 18768 583
* 18769 17280
+ 18770 5
= 18767 18771
all 18772
s 17872
* 17314 17
+ 18775 5
* 18774 18776
+ 17 18777
* 1 18776
+ 18779 17
* 18780 17315
+ 18781 5
= 18778 18782
all 18783
all 18784
spec 526 252 2499
spec 18785 127 18786
spec 18773 5 18787
spec 18762 1 18788
mp 18753 18754 18789
intro 18790
mp 18616 18748 18791
intro 18792
mp 18619 2499 18793
= 17927 18624
imp 18795 89
all 18796
imp 18797 89
* 16479 1
= 18799 5
imp 18800 89
all 18801
imp 18802 89
+ 761 5
= 18804 16516
imp 18805 89
all 18806
imp 18807 89
imp 18808 89
imp 16515 18809
imp 18810 89
imp 18803 18811
imp 16523 18812
+ 18764 112
* 18558 18814
= 169 16525
imp 18816 89
all 18817
imp 18818 89
+ 16530 17
= 794 18820
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
imp 18819 18825
imp 18826 89
* 16525 1
= 18828 5
imp 18829 89
all 18830
imp 18831 89
+ 794 5
= 18833 18820
imp 18834 89
all 18835
imp 18836 89
imp 18837 89
imp 18819 18838
imp 18839 89
imp 18832 18840
imp 18827 18841
all 18842
= 169 17064
imp 18844 89
all 18845
imp 18846 89
+ 17069 17
= 894 18848
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
imp 18847 18853
imp 18854 89
* 17064 1
= 18856 5
imp 18857 89
all 18858
imp 18859 89
+ 894 5
= 18861 18848
imp 18862 89
all 18863
imp 18864 89
imp 18865 89
imp 18847 18866
imp 18867 89
imp 18860 18868
imp 18855 18869
all 18870
all 18871
= 1035 533
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
imp 531 18877
imp 18878 89
+ 1035 5
= 18880 533
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
imp 531 18885
imp 18886 89
imp 545 18887
imp 18879 18888
all 18889
all 18890
all 18891
spec 559 583 2499
spec 18892 435 18893
spec 18872 5 18894
spec 18843 1 18895
spec 18813 18815 18896
mp 599 18897 2499
= 17927 18621
imp 18899 89
all 18900
imp 18901 89
* 844 590
s 18903
* 18904 127
s 18905
= 18799 18906
imp 18907 89
all 18908
imp 18909 89
* 18906 5
= 18799 18911
imp 18912 89
all 18913
imp 18914 89
imp 18910 18915
= 18828 17
imp 18917 89
all 18918
imp 18919 89
= 18828 69
imp 18921 89
all 18922
imp 18923 89
imp 18920 18924
all 18925
spec 335 18555 2499
spec 18926 18558 18927
spec 18916 18814 18928
= 7 583
imp 18930 89
all 18931
imp 18932 89
* 6 590
s 18934
* 18935 1
= 18936 18906
imp 18937 89
all 18938
imp 18939 89
imp 18933 18940
spec 18941 5 2499
mp 582 18942 2499
mp 18902 18929 18943
mp 18798 18898 18944
intro 18945
intro 18946
gen 18947
gen 18948
mp 18636 18794 18949
intro 18950
mp 18639 18645 18951
intro 18952
mp 18607 2499 18953
intro 18954
gen 18955
mp 18566 18589 18956
intro 18957
dne 18958
intro 18959
intro 18960
intro 18961
gen 18962
gen 18963
gen 18964
gen 18965
mp 623 18553 18966
intro 18967
mp 531 2499 2499
intro 18969
intro 18970
mp 539 2499 18971
intro 18972
dne 18973
mp 531 2499 18974
mp 537 2499 2499
intro 18976
intro 18977
mp 539 2499 18978
intro 18979
dne 18980
+ 583 17
= 18982 18590
imp 18983 89
all 18984
imp 18985 89
= 17849 17
imp 18987 89
all 18988
+ 17320 127
= 1467 18990
imp 18991 89
all 18992
imp 18993 89
* 8 17280
+ 18995 112
= 18982 18996
spec 18992 8 2499
* 18 17315
+ 18999 127
= 16990 19000
* 5 17280
+ 19002 112
subst 13854 583 19003 2499 13963
* 17 17315
+ 19005 127
+ 19006 1
= 19007 19000
* 17315 5
= 1 19009
refl 17849
law 19011
subst 19010 17849 17 2499 19012
subst 2792 17 17849 19013 2794
+ 19006 19009
= 19015 1
* 1 6524
+ 9408 112
+ 12073 19018
+ 5 19019
+ 5468 19020
+ 19017 19021
+ 1 19022
= 1 19000
= 19000 1
+ 12073 9408
+ 5 19026
+ 5468 19027
+ 19017 19028
+ 1 19029
+ 19030 112
+ 12091 9410
+ 17 19032
+ 5444 19033
+ 13256 19034
+ 5 19035
+ 19036 127
= 19037 1
+ 19029 112
+ 1 19039
+ 19035 127
+ 5 19041
= 19042 8
= 19041 1
+ 19028 112
+ 19017 19045
+ 19034 127
+ 13256 19047
+ 13256 1
= 19048 19049
= 19047 1
+ 19027 112
+ 5468 19052
+ 19033 127
+ 5444 19054
+ 5444 1
= 19055 19056
= 19054 1
+ 19026 112
+ 5 19059
+ 19032 127
+ 17 19061
= 19062 25
+ 19032 1
+ 9410 1
+ 12091 19065
= 19064 19066
+ 12227 5
+ 19068 1
+ 12227 8
= 19069 19070
all 19071
spec 23 12073 2499
spec 19072 9408 19073
spec 19067 112 19074
refl 19060
law 19076
subst 19063 19059 19019 19075 19077
+ 19033 1
+ 17 19064
= 19079 19080
+ 112 8
= 159 19082
all 19083
spec 23 5 2499
spec 19084 19026 19085
spec 19081 112 19086
subst 19058 19060 19020 19078 19087
refl 19053
law 19089
subst 19057 19052 19020 19088 19090
+ 19034 1
+ 5444 19079
= 19092 19093
+ 5446 5
+ 19095 1
+ 5446 8
= 19096 19097
all 19098
spec 23 5468 2499
spec 19099 19027 19100
spec 19094 112 19101
subst 19051 19053 19021 19091 19102
refl 19046
law 19104
subst 19050 19045 19021 19103 19105
+ 19035 1
+ 13256 19092
= 19107 19108
+ 13263 5
+ 19110 1
+ 13263 8
= 19111 19112
all 19113
spec 23 19017 2499
spec 19114 19028 19115
spec 19109 112 19116
subst 19044 19046 19022 19106 19117
refl 19040
law 19119
subst 19043 19039 19022 19118 19120
+ 19036 1
+ 5 19107
= 19122 19123
spec 23 1 2499
spec 22 19029 19125
spec 19124 112 19126
subst 19038 19040 19023 19121 19127
= 19000 14147
= 18999 1
+ 6524 435
+ 51 19131
* 13 19132
+ 5 17
+ 6563 583
+ 51 19135
* 19134 19136
= 19137 1
+ 19017 5468
+ 1 19139
+ 19140 19027
+ 13256 5444
+ 5 19142
+ 19143 19033
= 19144 1
+ 19139 19027
+ 1 19146
+ 19142 19033
+ 5 19148
= 19149 8
+ 19142 1
+ 13256 19056
= 19151 19152
spec 19114 5468 19115
spec 19153 19027 19154
refl 19147
law 19156
subst 19150 19146 19029 19155 19157
+ 19143 1
+ 5 19151
= 19159 19160
spec 22 19139 19125
spec 19161 19027 19162
subst 19145 19147 19030 19158 19163
* 1 19132
* 5 19132
+ 19165 19166
* 5 19136
* 17 19136
+ 19168 19169
= 19170 1
+ 19140 19166
+ 19143 19169
= 19173 19159
= 19169 1
* 5 19131
+ 9237 19176
* 17 51
* 17 19135
+ 19178 19179
= 19180 1
+ 5 19176
+ 17 19179
= 19183 25
+ 6563 1
* 17 19185
+ 12091 70
= 19186 19187
spec 13204 6524 13205
spec 19188 435 19189
refl 19182
law 19191
subst 19184 19176 19026 19190 19192
+ 1 19179
= 19180 19194
spec 53 5 2499
refl 19177
law 19197
subst 19195 9237 5 19196 19198
subst 19181 19182 19027 19193 19199
* 17 302
+ 19178 70
= 19201 19202
spec 13204 51 13205
spec 19203 19131 19204
subst 19175 19177 19027 19200 19205
refl 19172
law 19207
subst 19174 19166 19027 19206 19208
+ 1 19169
= 19170 19210
= 19168 1
* 1 19131
+ 52 19213
* 5 19135
+ 9237 19215
= 19216 1
+ 1 19213
+ 5 19215
= 19219 8
* 5 19185
+ 13256 59
= 19221 19222
spec 74 1 2499
spec 73 6524 19224
spec 19223 435 19225
refl 19218
law 19227
subst 19220 19213 19139 19226 19228
+ 1 19215
= 19216 19230
refl 19214
law 19232
subst 19231 52 1 9240 19233
subst 19217 19218 19140 19229 19234
* 5 302
+ 9237 59
= 19236 19237
spec 73 51 19224
spec 19238 19131 19239
subst 19212 19214 19140 19235 19240
refl 19167
law 19242
subst 19211 19165 19140 19241 19243
subst 19171 19172 19141 19209 19244
* 19134 1
+ 59 70
= 19246 19247
spec 80 1 2499
spec 79 5 19249
spec 19248 19132 19250
subst 19138 19167 19141 19245 19251
subst 19138 19141 19030 19164 19252
* 13 17280
* 19134 17315
= 19255 19246
= 17315 1
+ 19131 51
+ 19135 51
= 19259 1
+ 6524 11202
+ 6563 302
+ 51 19185
= 19262 19263
+ 12093 8
+ 12093 1
+ 5 19266
= 19265 19267
all 19268
spec 34 6524 2499
spec 19269 51 19270
spec 19264 435 19271
+ 6524 11231
+ 6563 11097
= 19274 19185
refl 19273
law 19276
subst 19275 11231 11202 11234 19277
+ 19135 1
+ 6563 1104
= 19279 19280
+ 12093 5
+ 19282 1
= 19283 19265
all 19284
spec 23 6524 2499
spec 19285 435 19286
spec 19281 51 19287
subst 19260 19273 19261 19278 19288
subst 19260 19261 19132 19272 19289
s 19131
= 1 19259
+ 19131 0
s 19293
+ 19135 0
s 19295
= 19296 193
add0 19131
law 19298
refl 19294
law 19300
subst 19297 19293 19131 19299 19301
addS 19131 0
law 19303
subst 19260 19294 19291 19302 19304
refl 19258
law 19306
subst 19292 19258 19291 19305 19307
= 17315 193
= 17314 1
+ 51 127
* 19311 435
* 11202 583
= 19313 1
+ 435 6524
spec 11232 6524 11233
+ 18679 6524
* 51 583
+ 19318 6563
+ 1 6563
= 19319 19320
spec 56 435 2499
refl 19317
law 19323
subst 19321 18679 435 19322 19324
= 13211 13213
spec 11493 127 11494
spec 19326 435 19327
subst 19314 19317 19315 19325 19328
subst 19314 19315 19131 19316 19329
= 17314 6536
= 634 1
+ 127 51
spec 13654 51 13655
= 1 11231
= 11231 1
s 9073
= 11238 193
add0 127
law 19339
refl 19337
law 19341
subst 19338 9073 127 19340 19342
addS 127 0
law 19344
subst 19336 19337 632 19343 19345
refl 19333
law 19347
subst 19335 19333 632 19346 19348
subst 19332 19333 19311 19334 19349
refl 17279
law 19351
subst 19331 632 19311 19350 19352
subst 19310 19312 19131 19330 19353
refl 17280
law 19355
subst 19309 17279 19131 19354 19356
subst 19257 19291 19258 19308 19357
subst 19257 19258 19132 19290 19358
refl 19254
law 19360
subst 19256 17280 19132 19359 19361
= 18999 17320
spec 18535 1 18536
refl 18995
law 19365
subst 19363 8 13 19364 19366
subst 19130 19254 19133 19362 19367
subst 19130 19133 19030 19253 19368
refl 18996
law 19370
subst 19129 18995 19030 19369 19371
subst 19025 19031 19023 19128 19372
subst 19024 18996 19023 19373 19371
+ 19020 19140
+ 9410 127
+ 12091 19376
+ 17 19377
+ 19378 19143
= 19379 1
+ 5468 19019
+ 19017 19381
+ 1 19382
+ 5 19383
+ 5444 19377
+ 13256 19385
+ 5 19386
+ 17 19387
= 19388 1
+ 5 19382
+ 1 19390
+ 17 19386
+ 5 19392
= 19393 8
= 19392 1
+ 5 19381
+ 19017 19396
+ 17 19385
+ 13256 19398
= 19399 19049
+ 17 19056
+ 5444 25
= 19401 19402
+ 5 113
= 19082 19404
all 19405
spec 34 5 2499
spec 19406 5468 19407
spec 19403 19019 19408
refl 19397
law 19410
subst 19400 19396 19021 19409 19411
+ 17 19049
+ 13256 25
= 19413 19414
spec 19406 19017 19407
spec 19415 19381 19416
subst 19395 19397 19022 19412 19417
refl 19391
law 19419
subst 19394 19390 19022 19418 19420
spec 19406 1 19407
spec 32 19382 19422
subst 19389 19391 19023 19421 19423
+ 19019 19140
+ 5 19425
+ 19377 19143
+ 17 19427
= 19428 25
= 19427 1
+ 5468 19018
+ 19017 19431
+ 1 19432
+ 12073 19433
+ 5444 19376
+ 13256 19435
+ 5 19436
+ 12091 19437
= 19438 1
+ 12073 19432
+ 1 19440
+ 12091 19436
+ 5 19442
= 19443 8
= 19442 1
+ 12073 19431
+ 19017 19446
+ 12091 19435
+ 13256 19448
= 19449 19049
+ 12091 19056
+ 12091 1
+ 5444 19452
= 19451 19453
+ 12227 1
+ 5 19455
= 19070 19456
all 19457
spec 34 12073 2499
spec 19458 5468 19459
spec 19454 19018 19460
refl 19447
law 19462
subst 19450 19446 19381 19461 19463
+ 12091 19049
+ 13256 19452
= 19465 19466
spec 19458 19017 19459
spec 19467 19431 19468
subst 19445 19447 19382 19464 19469
refl 19441
law 19471
subst 19444 19440 19382 19470 19472
+ 12091 8
+ 5 19452
= 19474 19475
spec 19458 1 19459
spec 19476 19432 19477
subst 19439 19441 19383 19473 19478
+ 19018 19140
+ 12073 19480
+ 19376 19143
+ 12091 19482
= 19483 19452
= 19482 1
+ 5468 112
+ 19017 19486
+ 1 19487
+ 9408 19488
+ 5444 127
+ 13256 19490
+ 5 19491
+ 9410 19492
= 19493 1
+ 9408 19487
+ 1 19495
+ 9410 19491
+ 5 19497
= 19498 8
= 19497 1
+ 9408 19486
+ 19017 19501
+ 9410 19490
+ 13256 19503
= 19504 19049
+ 9410 19056
+ 5444 19065
= 19506 19507
+ 11522 8
+ 5 11538
= 19509 19510
all 19511
spec 34 9408 2499
spec 19512 5468 19513
spec 19508 112 19514
refl 19502
law 19516
subst 19505 19501 19431 19515 19517
+ 9410 19049
+ 13256 19065
= 19519 19520
spec 19512 19017 19513
spec 19521 19486 19522
subst 19500 19502 19432 19518 19523
refl 19496
law 19525
subst 19499 19495 19432 19524 19526
+ 9410 8
+ 5 19065
= 19528 19529
spec 19512 1 19513
spec 19530 19487 19531
subst 19494 19496 19433 19527 19532
+ 112 19140
+ 9408 19534
+ 127 19143
+ 9410 19536
= 19537 19065
= 19536 1
+ 112 19139
+ 1 19540
+ 127 19142
+ 5 19542
= 19543 8
= 19542 1
+ 112 5468
+ 19017 19546
+ 127 5444
+ 13256 19548
= 19549 19049
= 128 14147
spec 15 112 2499
spec 19551 5468 19552
refl 19547
law 19554
subst 19550 19546 19486 19553 19555
+ 127 19049
+ 13256 128
= 19557 19558
+ 435 8
+ 5 7361
= 19560 19561
all 19562
spec 34 112 2499
spec 19563 19017 19564
spec 19559 5468 19565
subst 19545 19547 19487 19556 19566
refl 19541
law 19568
subst 19544 19540 19487 19567 19569
+ 5 128
= 11566 19571
spec 19563 1 19564
spec 19572 19139 19573
subst 19539 19541 19488 19570 19574
refl 19535
law 19576
subst 19538 19534 19488 19575 19577
+ 19376 1
+ 9410 128
= 19579 19580
+ 11522 5
+ 19582 1
= 19583 19509
all 19584
spec 23 9408 2499
spec 19585 112 19586
spec 19581 19140 19587
subst 19485 19535 19489 19578 19588
subst 19485 19489 19433 19533 19589
refl 19481
law 19591
subst 19484 19480 19433 19590 19592
+ 19377 1
+ 12091 19579
= 19594 19595
spec 19072 19018 19073
spec 19596 19140 19597
subst 19430 19481 19434 19593 19598
subst 19430 19434 19383 19479 19599
refl 19426
law 19601
subst 19429 19425 19383 19600 19602
+ 19378 1
+ 17 19594
= 19604 19605
spec 19084 19019 19085
spec 19606 19140 19607
subst 19380 19426 19384 19603 19608
subst 19380 19384 19023 19424 19609
+ 19020 17849
+ 19378 19009
= 19612 19604
= 19009 1
* 19132 1
* 19136 5
= 19616 1
* 19131 1
+ 55 19618
* 19135 5
+ 233 19620
= 19621 1
+ 1 19618
+ 5 19620
= 19624 8
= 19620 1
+ 6571 5453
* 6563 5
+ 19628 2831
= 19629 1
+ 19017 5453
+ 13256 2831
= 19632 19049
refl 19631
law 19634
subst 19633 5453 5468 12596 19635
= 19629 13220
= 19628 1
* 127 5468
* 435 5444
= 19640 1
* 6605 435
* 9408 1
* 5 5453
= 19643 19644
spec 85 127 12589
spec 19645 435 19646
* 6533 435
* 6546 583
= 19649 6536
spec 5469 1 5470
refl 19648
law 19652
subst 19650 6533 6605 19651 19653
= 1 19649
spec 5482 1 5483
spec 6549 435 19656
subst 19655 19648 19639 19657 19653
subst 19641 19648 19642 19654 19658
subst 19641 19642 19017 19647 19659
* 435 2831
= 19661 5453
refl 6572
law 19663
subst 19662 5453 5468 12596 19664
spec 6600 1 6601
subst 19638 6572 19639 19665 19666
subst 19638 19639 19017 19660 19667
refl 19627
law 19669
subst 19637 6571 19017 19668 19670
subst 19630 19631 19139 19636 19671
* 19135 1
+ 6598 6535
= 19673 19674
* 19282 1
+ 13443 59
= 19676 19677
all 19678
spec 80 6524 2499
spec 19679 435 19680
spec 19675 1 19681
subst 19626 19627 19139 19672 19682
refl 19623
law 19684
subst 19625 19618 19139 19683 19685
+ 1 19620
= 19621 19687
refl 19619
law 19689
subst 19688 55 1 13222 19690
subst 19622 19623 19140 19686 19691
* 19136 1
+ 55 19673
= 19693 19694
spec 11493 19131 11494
spec 19695 1 19696
subst 19617 19619 19140 19692 19697
= 19009 64
subst 19699 17280 19132 19359 19012
subst 19614 19615 19140 19698 19700
refl 19611
law 19702
subst 19613 17849 19140 19701 19703
+ 1 19009
= 19015 19705
= 19006 1
= 19006 14147
= 19005 1
= 19005 70
refl 19002
law 19711
subst 19710 17280 19132 19359 19712
subst 19709 19166 19027 19206 19713
refl 19003
law 19715
subst 19708 19002 19027 19714 19716
subst 19707 19052 19020 19088 19717
+ 19003 17849
refl 19719
law 19720
subst 19706 19003 19020 19718 19721
subst 19016 19611 19375 19704 19722
subst 19016 19375 19023 19610 19723
subst 19016 19023 18996 19374 19724
subst 19008 17849 17 19014 19725
subst 19001 19003 583 19004 19726
mp 18997 18998 19727
intro 19728
mp 18994 2499 19729
intro 19730
gen 19731
mp 18989 2499 19732
intro 19733
dne 19734
mp 18986 2499 19735
intro 19736
gen 19737
mp 536 18981 19738
intro 19739
dne 19740
mp 550 18975 19741
intro 19742
intro 19743
intro 19744
gen 19745
gen 19746
gen 19747
gen 19748
gen 19749
mp 560 18968 19750
intro 19751
+ 2126 17
* 737 19753
+ 112 19754
= 19755 1
* 1 9397
* 112 112
* 17 19758
* 1 19759
+ 17 9397
+ 5 19761
+ 19760 19762
+ 19757 19763
+ 12064 19764
+ 64 19765
* 5 19753
+ 19767 112
* 19768 632
+ 19769 17
= 1 19770
= 19770 1
+ 19760 19761
+ 19757 19773
+ 12064 19774
+ 64 19775
+ 19776 5
* 5 6569
* 127 127
* 112 19779
* 5 19780
+ 112 6569
+ 19781 19782
+ 19778 19783
+ 12103 19784
+ 9395 19785
+ 19786 17
= 19787 1
+ 19775 5
+ 64 19789
+ 19785 17
+ 9395 19791
= 19792 12803
= 19791 1
+ 19774 5
+ 12064 19795
+ 19784 17
+ 12103 19797
= 19798 12132
= 19797 1
+ 19773 5
+ 19757 19801
+ 19783 17
+ 19778 19803
+ 19778 1
= 19804 19805
= 19803 1
+ 19761 5
+ 19760 19808
+ 19782 17
+ 19781 19810
+ 19781 1
= 19811 19812
= 19810 1
+ 5 9397
+ 17 19815
+ 112 25
+ 17 113
= 19817 19818
all 19572
spec 34 17 2499
spec 19820 5 19821
spec 19819 9397 19822
+ 17 12781
+ 6569 17
+ 112 19825
= 19826 113
+ 6569 1
+ 1 6569
= 19828 19829
spec 15 9397 2499
spec 19830 5 19831
refl 19824
law 19833
subst 19827 12781 19815 19832 19834
+ 19782 1
+ 112 19828
= 19836 19837
spec 11568 9397 11569
spec 19838 5 19839
subst 19814 19824 19816 19835 19840
subst 19814 19816 19762 19823 19841
refl 19809
law 19843
subst 19813 19808 19762 19842 19844
+ 19783 1
+ 19781 19836
= 19846 19847
* 435 435
* 127 19849
* 17 19850
+ 19851 5
+ 19852 1
+ 19851 8
= 19853 19854
all 19855
spec 23 19760 2499
spec 19856 19761 19857
spec 19848 5 19858
subst 19807 19809 19763 19845 19859
refl 19802
law 19861
subst 19806 19801 19763 19860 19862
+ 19784 1
+ 19778 19846
= 19864 19865
* 17 6524
+ 19867 5
+ 19868 1
+ 19867 8
= 19869 19870
all 19871
spec 23 19757 2499
spec 19872 19773 19873
spec 19866 5 19874
subst 19800 19802 19764 19863 19875
refl 19796
law 19877
subst 19799 19795 19764 19876 19878
+ 19785 1
+ 12103 19864
= 19880 19881
spec 12508 19774 12509
spec 19882 5 19883
subst 19794 19796 19765 19879 19884
refl 19790
law 19886
subst 19793 19789 19765 19885 19887
+ 19786 1
+ 9395 19880
= 19889 19890
spec 13674 19775 13675
spec 19891 5 19892
subst 19788 19790 19766 19888 19893
= 19770 42
= 19769 1
+ 19757 17
+ 64 19897
+ 51 112
* 19898 19899
+ 19778 112
+ 9395 19901
* 19902 19311
= 19903 1
+ 64 12064
+ 19905 19774
+ 9395 12103
+ 19907 1
+ 9395 12132
= 19908 19909
spec 13674 12064 13675
spec 19910 19774 19911
* 64 19899
* 19897 19899
+ 19913 19914
* 9395 19311
* 19901 19311
+ 19916 19917
= 19918 1
+ 19905 19914
+ 19907 19917
= 19921 19908
= 19917 1
+ 19757 19760
+ 19924 19761
+ 19778 19781
+ 19926 1
+ 19778 19812
= 19927 19928
spec 19872 19760 19873
spec 19929 19761 19930
* 19757 19899
* 17 19899
+ 19932 19933
* 19778 19311
* 112 19311
+ 19935 19936
= 19937 1
+ 19924 19933
+ 19926 19936
= 19940 19927
= 19936 1
+ 19178 9397
* 112 51
+ 19944 6569
= 19945 19829
spec 53 17 2499
refl 19943
law 19948
subst 19946 19178 17 19947 19949
* 112 302
+ 19944 324
= 19951 19952
* 127 8
+ 5462 6533
= 19954 19955
all 19956
spec 74 17 2499
spec 19957 51 19958
spec 19953 112 19959
subst 19942 19943 19761 19950 19960
refl 19939
law 19962
subst 19941 19933 19761 19961 19963
+ 1 19936
= 19937 19965
= 19935 1
* 19757 51
* 19757 112
+ 19968 19969
* 19778 51
* 19778 127
+ 19971 19972
= 19973 1
+ 19757 19969
+ 19778 19972
= 19976 19805
= 19972 1
* 9397 112
* 1 19979
* 6569 127
* 5 19981
= 19982 59
* 6569 1
* 112 6533
= 19984 19985
* 5462 1
* 127 59
= 19987 19988
all 19989
spec 86 17 2499
spec 19990 112 19991
spec 19986 112 19992
refl 19980
law 19994
subst 19983 19979 19759 19993 19995
* 19778 1
* 5 19984
= 19997 19998
spec 85 9397 12589
spec 19999 112 20000
subst 19978 19980 19760 19996 20001
refl 19975
law 20003
subst 19977 19969 19760 20002 20004
+ 1 19972
= 19973 20006
spec 53 19757 2499
refl 19970
law 20009
subst 20007 19968 19757 20008 20010
subst 19974 19975 19924 20005 20011
* 19778 302
+ 19971 19997
= 20013 20014
* 19867 8
* 19867 5
* 19867 1
+ 20017 20018
= 20016 20019
all 20020
spec 74 19757 2499
spec 20021 51 20022
spec 20015 112 20023
subst 19967 19970 19924 20012 20024
refl 19934
law 20026
subst 19966 19932 19924 20025 20027
subst 19938 19939 19925 19964 20028
* 19901 1
+ 19997 324
= 20030 20031
* 19868 1
+ 20018 59
= 20033 20034
all 20035
spec 80 19757 2499
spec 20036 17 20037
spec 20032 19899 20038
subst 19923 19934 19925 20029 20039
subst 19923 19925 19774 19931 20040
refl 19920
law 20042
subst 19922 19914 19774 20041 20043
+ 1 19917
= 19918 20045
= 19916 1
* 64 51
+ 20048 12728
* 9395 51
+ 20050 12731
= 20051 1
+ 64 12728
+ 9395 12731
= 20054 12803
refl 20053
law 20056
subst 20055 12728 12064 12773 20057
+ 1 12731
= 20051 20059
spec 53 64 2499
refl 20049
law 20062
subst 20060 20048 64 20061 20063
subst 20052 20053 19905 20058 20064
* 9395 302
+ 20050 12769
= 20066 20067
spec 13634 51 13635
spec 20068 112 20069
subst 20047 20049 19905 20065 20070
refl 19915
law 20072
subst 20046 19913 19905 20071 20073
subst 19919 19920 19906 20044 20074
* 19902 1
+ 12769 20030
= 20076 20077
spec 12785 19897 12786
spec 20078 19899 20079
subst 19904 19915 19906 20075 20080
subst 19904 19906 19776 19912 20081
* 19898 369
* 19902 632
= 20084 20076
= 632 1
+ 112 51
spec 19551 51 19552
= 1 19333
= 19333 1
s 8992
= 19337 193
add0 112
law 20093
refl 20091
law 20095
subst 20092 8992 112 20094 20096
addS 112 0
law 20098
subst 20090 20091 369 20097 20099
refl 20087
law 20101
subst 20089 20087 369 20100 20102
subst 20086 20087 19899 20088 20103
refl 20083
law 20105
subst 20085 369 19899 20104 20106
* 1 632
= 19769 20108
= 19768 1
+ 64 19757
+ 20111 17
+ 9395 19778
+ 20113 1
+ 9395 19805
= 20114 20115
spec 13674 19757 13675
spec 20116 17 20117
= 19768 16990
= 19767 1
* 1 19815
* 5 25
+ 9395 59
= 20122 20123
spec 73 5 19224
spec 20124 9397 20125
= 19767 59
= 19753 1
= 19753 42
= 6533 6605
spec 66 112 2499
spec 20130 17 20131
refl 516
law 20133
subst 20129 419 9397 20132 20134
subst 20128 12781 19815 19832 20135
refl 519
law 20137
subst 20127 516 19815 20136 20138
subst 20120 20121 20111 20126 20139
refl 520
law 20141
subst 20119 519 20111 20140 20142
subst 20110 20112 19898 20118 20143
refl 521
law 20145
subst 20109 520 19898 20144 20146
subst 19896 20083 19900 20107 20147
subst 19896 19900 19776 20082 20148
refl 522
law 20150
subst 19895 521 19776 20149 20151
subst 19772 19777 19766 19894 20152
subst 19771 522 19766 20153 20151
+ 19760 19815
+ 19757 20155
+ 12064 20156
+ 64 20157
+ 17 20158
+ 17 6569
+ 19781 20160
+ 19778 20161
+ 12103 20162
+ 9395 20163
+ 112 20164
= 20165 1
+ 17 20157
+ 64 20167
+ 112 20163
+ 9395 20169
= 20170 12803
= 20169 1
+ 17 20156
+ 12064 20173
+ 112 20162
+ 12103 20175
= 20176 12132
= 20175 1
+ 17 20155
+ 19757 20179
+ 112 20161
+ 19778 20181
= 20182 19805
= 20181 1
+ 19760 19816
+ 112 20160
+ 19781 20186
= 20187 19812
refl 20185
law 20189
subst 20188 19816 19762 19823 20190
+ 112 19812
+ 19781 113
= 20192 20193
spec 19820 19760 19821
spec 20194 19815 20195
subst 20184 20185 19763 20191 20196
refl 20180
law 20198
subst 20183 20179 19763 20197 20199
+ 112 19805
+ 19778 113
= 20201 20202
spec 19820 19757 19821
spec 20203 20155 20204
subst 20178 20180 19764 20200 20205
refl 20174
law 20207
subst 20177 20173 19764 20206 20208
+ 112 12132
+ 12103 113
= 20210 20211
spec 19820 12064 19821
spec 20212 20156 20213
subst 20172 20174 19765 20209 20214
refl 20168
law 20216
subst 20171 20167 19765 20215 20217
+ 112 12803
+ 9395 113
= 20219 20220
spec 19820 64 19821
spec 20221 20157 20222
subst 20166 20168 19766 20218 20223
= 19755 113
= 19754 1
+ 1 9418
+ 51 20227
* 20228 19815
+ 5 5449
+ 51 20230
* 20231 20160
= 20232 1
+ 12064 19924
+ 64 20234
+ 19815 20235
+ 12103 19926
+ 9395 20237
+ 20160 20238
= 20239 1
+ 19760 9397
+ 19757 20241
+ 12064 20242
+ 64 20243
+ 5 20244
+ 19781 6569
+ 19778 20246
+ 12103 20247
+ 9395 20248
+ 17 20249
= 20250 1
+ 5 20243
+ 64 20252
+ 17 20248
+ 9395 20254
= 20255 12803
= 20254 1
+ 5 20242
+ 12064 20258
+ 17 20247
+ 12103 20260
= 20261 12132
= 20260 1
+ 5 20241
+ 19757 20264
+ 17 20246
+ 19778 20266
= 20267 19805
+ 17 19812
+ 19781 25
= 20269 20270
spec 19406 19760 19407
spec 20271 9397 20272
refl 20265
law 20274
subst 20268 20264 20155 20273 20275
+ 17 19805
+ 19778 25
= 20277 20278
spec 19406 19757 19407
spec 20279 20241 20280
subst 20263 20265 20156 20276 20281
refl 20259
law 20283
subst 20262 20258 20156 20282 20284
+ 17 12132
+ 12103 25
= 20286 20287
spec 19406 12064 19407
spec 20288 20242 20289
subst 20257 20259 20157 20285 20290
refl 20253
law 20292
subst 20256 20252 20157 20291 20293
+ 17 12803
+ 9395 25
= 20295 20296
spec 19406 64 19407
spec 20297 20243 20298
subst 20251 20253 20158 20294 20299
+ 9397 20235
+ 5 20301
+ 6569 20238
+ 17 20303
= 20304 25
= 20303 1
+ 9397 20234
+ 64 20307
+ 6569 20237
+ 9395 20309
= 20310 12803
= 20309 1
+ 9397 19924
+ 12064 20313
+ 6569 19926
+ 12103 20315
= 20316 12132
= 20315 1
+ 9397 19760
+ 19757 20319
+ 6569 19781
+ 19778 20321
= 20322 19805
spec 19830 19760 19831
refl 20320
law 20325
subst 20323 20319 20241 20324 20326
+ 6569 19805
+ 19778 19828
= 20328 20329
+ 6524 8
+ 6524 1
+ 5 20332
= 20331 20333
all 20334
spec 34 9397 2499
spec 20335 19757 20336
spec 20330 19760 20337
subst 20318 20320 20242 20327 20338
refl 20314
law 20340
subst 20317 20313 20242 20339 20341
+ 6569 12132
+ 12103 19828
= 20343 20344
spec 20335 12064 20336
spec 20345 19924 20346
subst 20312 20314 20243 20342 20347
refl 20308
law 20349
subst 20311 20307 20243 20348 20350
+ 6569 12803
+ 9395 19828
= 20352 20353
spec 20335 64 20336
spec 20354 20234 20355
subst 20306 20308 20244 20351 20356
refl 20302
law 20358
subst 20305 20301 20244 20357 20359
+ 20160 1
+ 17 19828
= 20361 20362
spec 19084 9397 19085
spec 20363 20235 20364
subst 20240 20302 20245 20360 20365
subst 20240 20245 20158 20300 20366
* 51 19815
* 20227 19815
+ 20368 20369
* 51 20160
* 20230 20160
+ 20371 20372
= 20373 1
+ 19815 20369
+ 20160 20372
= 20376 20361
= 20372 1
+ 12064 19760
+ 20111 20379
+ 12103 19781
+ 20113 20381
= 20382 1
+ 19757 20379
+ 64 20384
+ 19778 20381
+ 9395 20386
= 20387 12803
+ 19778 12132
+ 12103 19805
= 20389 20390
+ 19867 1
+ 5 20392
= 19870 20393
all 20394
spec 34 19757 2499
spec 20395 12064 20396
spec 20391 19760 20397
refl 20385
law 20399
subst 20388 20384 20234 20398 20400
spec 20116 20379 20117
subst 20383 20385 20235 20401 20402
* 9418 19815
+ 20121 20404
* 5 20160
* 5449 20160
+ 20406 20407
= 20408 1
+ 20111 20404
+ 20113 20407
= 20411 20114
= 20407 1
* 9418 5
* 9418 9397
+ 20414 20415
* 5449 17
* 5449 6569
+ 20417 20418
= 20419 1
+ 12064 20415
+ 12103 20418
= 20422 12132
= 20418 1
* 112 9397
* 1 20425
* 127 6569
* 5 20427
= 20428 59
= 20427 1
* 419 112
* 2126 127
= 20432 6605
refl 20431
law 20434
subst 20433 419 9397 20132 20435
= 1 20432
* 2126 1
* 127 324
= 20438 20439
spec 6550 17 6551
spec 20440 112 20441
subst 20437 20431 20425 20442 20435
subst 20430 20431 19979 20436 20443
subst 20430 19979 19759 19993 20444
refl 20426
law 20446
subst 20429 20425 19759 20445 20447
* 5449 1
* 5 6533
= 20449 20450
spec 85 112 12589
spec 20451 9397 20452
subst 20424 20426 19760 20448 20453
refl 20421
law 20455
subst 20423 20415 19760 20454 20456
+ 1 20418
= 20419 20458
= 20417 1
* 1 148
* 5 146
= 20462 59
spec 20130 5 20131
refl 20461
law 20465
subst 20463 148 12063 20464 20466
spec 20451 5 20452
subst 20460 20461 12064 20467 20468
refl 20416
law 20470
subst 20459 20414 12064 20469 20471
subst 20420 20421 20379 20457 20472
* 5449 25
+ 20417 20449
= 20474 20475
* 5451 8
* 5451 5
+ 20478 5452
= 20477 20479
all 20480
spec 74 9418 2499
spec 20481 5 20482
spec 20476 9397 20483
subst 20413 20416 20379 20473 20484
refl 20410
law 20486
subst 20412 20404 20379 20485 20487
+ 1 20407
= 20408 20489
refl 20405
law 20491
subst 20490 20121 20111 20126 20492
subst 20409 20410 20380 20488 20493
* 20230 1
+ 59 20449
= 20495 20496
spec 79 9418 19249
spec 20497 19815 20498
subst 20378 20405 20380 20494 20499
subst 20378 20380 20235 20403 20500
refl 20375
law 20502
subst 20377 20369 20235 20501 20503
+ 1 20372
= 20373 20505
= 20371 1
* 51 9397
+ 233 20508
* 51 6569
+ 11429 20510
= 20511 1
+ 5 20508
+ 17 20510
= 20514 25
spec 56 9397 2499
refl 20513
law 20517
subst 20515 20508 9397 20516 20518
+ 1 20510
= 20511 20520
refl 20509
law 20522
subst 20521 233 5 12871 20523
subst 20512 20513 19815 20519 20524
* 51 25
+ 11429 55
= 20526 20527
spec 12705 5 12706
spec 20528 9397 20529
subst 20507 20509 19815 20525 20530
refl 20370
law 20532
subst 20506 20368 19815 20531 20533
subst 20374 20375 20236 20504 20534
* 20231 1
+ 55 20495
= 20536 20537
spec 11493 20227 11494
spec 20538 19815 20539
subst 20233 20370 20236 20535 20540
subst 20233 20236 20158 20367 20541
* 20228 516
* 20231 19753
= 20544 20536
refl 20543
law 20546
subst 20545 516 19815 20136 20547
* 1 19753
= 19754 20549
= 737 1
+ 20227 51
+ 20230 51
= 20553 1
+ 51 9418
+ 1 20555
+ 5 302
= 20557 11129
spec 34 1 2499
spec 33 51 20559
spec 20558 9418 20560
+ 9418 51
+ 1 20562
+ 5449 51
+ 5 20564
= 20565 8
+ 5449 1
+ 1 5449
= 20567 20568
spec 15 9418 2499
spec 20569 51 20570
refl 20563
law 20572
subst 20566 20562 20555 20571 20573
+ 20230 1
+ 5 20567
= 20575 20576
spec 22 9418 19125
spec 20577 51 20578
subst 20554 20563 20556 20574 20579
subst 20554 20556 20228 20561 20580
s 20227
= 1 20553
+ 20227 0
s 20584
+ 20230 0
s 20586
= 20587 193
add0 20227
law 20589
refl 20585
law 20591
subst 20588 20584 20227 20590 20592
addS 20227 0
law 20594
subst 20554 20585 20582 20593 20595
refl 20552
law 20597
subst 20583 20552 20582 20596 20598
= 737 193
= 639 1
* 19899 1
* 19311 5
= 20603 1
+ 55 324
+ 233 5462
= 20606 1
+ 1 324
+ 5 5462
= 20609 8
spec 20130 1 20131
refl 20608
law 20612
subst 20610 324 9418 20611 20613
+ 1 5462
= 20606 20615
refl 20605
law 20617
subst 20616 55 1 13222 20618
subst 20607 20608 20227 20614 20619
* 19311 1
+ 55 6533
= 20621 20622
spec 11493 112 11494
spec 20623 1 20624
subst 20604 20605 20227 20620 20625
= 639 64
refl 374
law 20628
subst 20627 369 19899 20104 20629
subst 20601 20602 20227 20626 20630
refl 515
law 20632
subst 20600 374 20227 20631 20633
subst 20551 20582 20552 20599 20634
subst 20551 20552 20228 20581 20635
refl 517
law 20637
subst 20550 515 20228 20636 20638
subst 20226 20543 20229 20548 20639
subst 20226 20229 20158 20542 20640
refl 518
law 20642
subst 20225 517 20158 20641 20643
subst 19756 20159 19766 20224 20644
subst 19756 19766 522 20154 20645
gen 20646
gen 20647
gen 20648
gen 20649
mp 527 19752 20650
intro 20651
imp 494 18562
all 20653
imp 20654 89
all 20655
imp 20656 89
imp 204 20657
all 20658
spec 20658 1 2499
spec 92 1 2499
mp 92 20660 20661
intro 20662
imp 373 18562
all 20664
imp 20665 89
all 20666
imp 20667 89
imp 450 20668
imp 20658 20669
all 20670
imp 1230 505
all 20672
imp 20673 89
all 20674
imp 20675 89
imp 97 20676
ind 20658
* 6 112
s 20679
* 20680 1
* 253 0
s 20682
= 20681 20683
imp 20684 89
all 20685
imp 20686 89
imp 1230 20687
all 20688
spec 20674 0 2499
spec 181 1 2499
imp 97 186
imp 251 20692
all 15525
spec 125 193 2499
spec 20694 0 20695
spec 20693 1 20696
mp 1230 20697 2499
mp 97 20698 7073
mp 180 20691 20699
intro 20700
dne 20701
intro 20702
gen 20703
mp 20689 20690 20704
intro 20705
intro 20706
mp 20677 20678 20707
spec 17808 5 17809
mp 102 20709 17811
mp 450 20710 2499
mp 204 2499 20711
* 17315 17
s 20713
= 18572 20714
imp 20715 89
all 20716
imp 20717 89
imp 8810 20718
all 20719
imp 20720 89
all 20721
imp 20722 89
* 455 5
= 20724 18763
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
all 20729
* 585 5
= 20731 18774
imp 20732 89
all 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 8767 20738
imp 6797 20739
imp 17313 20740
imp 17306 20741
imp 16875 17363
imp 315 20743
all 20744
* 756 5
s 18799
= 20746 20747
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
imp 450 20754
imp 7201 20755
imp 20745 20756
imp 17359 20757
all 20758
= 302 590
imp 20760 89
all 20761
imp 20762 89
= 59 761
imp 20764 89
all 20765
imp 20766 89
imp 434 20767
imp 315 20768
all 20769
* 789 5
* 16599 1
s 20772
= 20771 20773
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
imp 450 20780
imp 446 20781
imp 20770 20782
imp 20763 20783
all 20784
all 20785
spec 471 112 2499
spec 20786 17 20787
spec 20759 17 20788
spec 20742 5 20789
mp 430 20790 2499
mp 442 20791 2499
spec 92 17 2499
mp 6742 20792 20793
mp 811 20794 2499
= 7 634
imp 20796 89
all 20797
imp 20798 89
* 18904 17
s 20800
= 18936 20801
imp 20802 89
all 20803
imp 20804 89
imp 20799 20805
all 20806
imp 20807 89
all 20808
imp 20809 89
= 7 844
imp 20811 89
all 20812
imp 20813 89
* 17576 1
* 17592 17
s 20816
= 20815 20817
imp 20818 89
all 20819
imp 20820 89
imp 20814 20821
all 20822
imp 20823 89
all 20824
imp 20825 89
* 127 20801
+ 20827 17
* 18904 20828
s 20829
= 18936 20830
imp 20831 89
all 20832
imp 20833 89
imp 20799 20834
all 20835
* 17 18763
+ 20837 1
spec 20824 20838 2499
* 789 1
= 20840 5
imp 20841 89
all 20842
imp 20843 89
s 19009
* 18621 20845
* 112 20845
+ 20847 5
* 17315 20848
s 20849
= 1 20830
* 18904 1
s 20852
* 127 20853
+ 20854 1
* 18904 20855
s 20856
* 18906 20853
= 20857 20858
* 17592 1
s 20860
* 5 20861
+ 20862 1
* 17592 20863
s 20864
* 17592 5
s 20866
* 20867 20861
= 20865 20868
all 20869
spec 482 17315 2499
spec 20870 112 20871
spec 20859 5 20872
refl 20850
law 20874
subst 20851 20850 20846 20873 20875
imp 7511 89
* 18906 20801
= 18936 20878
imp 20879 89
all 20880
imp 20881 89
* 17592 435
s 20883
= 20840 20884
imp 20885 89
all 20886
imp 20887 89
* 20884 5
= 20840 20889
imp 20890 89
all 20891
imp 20892 89
imp 20888 20893
= 18856 17
imp 20895 89
all 20896
imp 20897 89
= 18856 69
imp 20899 89
all 20900
imp 20901 89
imp 20898 20902
all 20903
* 193 583
s 20905
spec 335 20906 2499
spec 20904 18621 20907
spec 20894 20845 20908
= 20815 20884
imp 20910 89
all 20911
imp 20912 89
imp 18933 20913
spec 20914 1 2499
spec 209 127 18509
spec 338 1 2499
spec 337 127 20917
mp 20799 20918 2499
mp 8031 20916 20919
mp 20877 20920 2499
mp 2125 20915 20921
mp 18940 20909 20922
mp 20882 2499 20923
intro 20924
* 17592 112
s 20926
* 20884 20927
= 20815 20928
imp 20929 89
all 20930
imp 20931 89
subst 7109 1 127 2499 7111
* 2448 1
= 20934 5
imp 20935 89
all 20936
imp 20937 89
* 20845 18621
= 1 20878
* 18906 1
* 1 18906
= 20941 20942
spec 66 18621 2499
spec 20943 20845 20944
refl 20846
law 20946
subst 20940 20846 20939 20945 20947
* 16569 1
= 20949 20801
imp 20950 89
all 20951
imp 20952 89
= 20934 20927
imp 20954 89
all 20955
imp 20956 89
* 20927 5
= 20934 20958
imp 20959 89
all 20960
imp 20961 89
imp 20957 20962
* 938 794
s 20964
* 20965 1
= 20966 17
imp 20967 89
all 20968
imp 20969 89
= 20966 69
imp 20971 89
all 20972
imp 20973 89
imp 20970 20974
all 20975
spec 335 16540 2499
spec 20976 20845 20977
spec 20963 18621 20978
* 16540 17
= 20980 20845
spec 20951 17 2499
mp 20981 20982 2499
intro 20983
mp 20953 20979 20984
subst 20938 20939 20846 20948 20985
subst 20932 127 1 20933 20986
mp 20882 2499 20987
intro 20988
mp 20877 20925 20989
intro 20990
dne 20991
subst 20844 20846 20850 20876 20992
intro 20993
gen 20994
mp 20836 20839 20995
intro 20996
mp 20826 2499 20997
intro 20998
gen 20999
mp 20727 2499 21000
intro 21001
dne 21002
mp 20810 2499 21003
intro 21004
gen 21005
mp 20730 20795 21006
intro 21007
dne 21008
mp 20723 2499 21009
intro 21010
gen 21011
mp 20656 20712 21012
intro 21013
dne 21014
intro 21015
intro 21016
gen 21017
mp 20671 20708 21018
mp 20659 20663 21019
intro 21020
intro 21021
gen 21022
gen 21023
mp 514 20652 21024
intro 21025
s 148
* 17 21027
+ 21028 5
* 112 21029
s 21030
= 21031 1
* 17 17
* 5 21033
* 1 21034
+ 5506 9395
+ 21035 21036
+ 51 21037
s 419
* 21039 21027
= 1 21040
= 21040 1
+ 51 9395
+ 51 5506
* 21043 21044
+ 51 9397
+ 51 12063
* 21046 21047
= 21048 1
+ 21035 9395
+ 21044 21050
* 5 19759
+ 21052 9397
+ 21047 21053
= 21054 1
+ 5506 21050
+ 51 21056
+ 12063 21053
+ 51 21058
= 21059 302
+ 21052 1
+ 12063 21061
+ 12063 1
+ 21052 21063
= 21062 21064
+ 12102 8
+ 12102 1
+ 5 21067
= 21066 21068
all 21069
spec 34 5506 2499
spec 21070 21035 21071
spec 21065 9395 21072
refl 21057
law 21074
subst 21060 21056 21037 21073 21075
+ 21047 1
+ 51 21063
= 21077 21078
spec 11131 5506 11132
spec 21079 21050 21080
subst 21055 21057 21038 21076 21081
* 51 21044
* 9395 21044
+ 21083 21084
* 51 21047
* 9397 21047
+ 21086 21087
= 21088 1
+ 21044 21084
+ 21047 21087
= 21091 21077
= 21087 1
+ 9395 21035
+ 9397 1
+ 1 9397
= 21095 21096
spec 15 9395 2499
spec 21097 21035 21098
* 9395 5506
+ 20050 21100
* 9397 51
* 9397 12063
+ 21102 21103
= 21104 1
+ 9395 21100
+ 9397 21103
= 21107 21095
= 21103 1
* 1 21033
* 5 21110
* 5 19758
* 17 21112
= 21113 1
* 64 21033
spec 12771 21033 12772
* 59 21033
* 69 19758
* 1 19758
= 21118 21119
refl 21117
law 21121
subst 21120 59 64 12816 21122
= 1 21118
spec 84 21033 12821
subst 21124 21117 21111 21125 21122
subst 21114 21117 21115 21123 21126
subst 21114 21115 21035 21116 21127
* 17 5506
* 5 21129
* 112 12063
* 17 21131
= 21132 70
= 21131 1
* 5506 17
* 12063 1
* 5 324
= 21136 21137
spec 85 17 12589
spec 21138 17 21139
* 70 17
* 148 112
= 21142 9418
spec 9441 1 9442
refl 21141
law 21145
subst 21143 70 5506 21144 21146
= 1 21142
spec 19990 1 19991
spec 5457 17 21149
subst 21148 21141 21129 21150 21146
subst 21134 21141 21135 21147 21151
subst 21134 21135 21110 21140 21152
refl 21130
law 21154
subst 21133 21129 21110 21153 21155
spec 9452 5506 9453
subst 21109 21130 21111 21156 21157
subst 21109 21111 21035 21128 21158
refl 21106
law 21160
subst 21108 21100 21035 21159 21161
+ 1 21103
= 21104 21163
spec 53 9395 2499
refl 21101
law 21166
subst 21164 20050 9395 21165 21167
subst 21105 21106 21094 21162 21168
* 9397 302
+ 21102 9450
= 21170 21171
* 6569 8
* 6569 5
+ 21174 19984
= 21173 21175
all 21176
spec 74 9395 2499
spec 21177 51 21178
spec 21172 5506 21179
subst 21093 21101 21094 21169 21180
subst 21093 21094 21050 21099 21181
refl 21090
law 21183
subst 21092 21084 21050 21182 21184
+ 1 21087
= 21088 21186
= 21086 1
* 51 51
* 51 5506
+ 21189 21190
* 51 12063
+ 21189 21192
= 21193 1
+ 51 21190
+ 51 21192
= 21196 302
spec 56 5506 2499
refl 21195
law 21199
subst 21197 21190 5506 21198 21200
+ 1 21192
= 21193 21202
spec 56 51 2499
refl 21191
law 21205
subst 21203 21189 51 21204 21206
subst 21194 21195 21044 21201 21207
* 51 302
+ 21189 55
= 21209 21210
spec 12705 51 12706
spec 21211 5506 21212
subst 21188 21191 21044 21208 21213
refl 21085
law 21215
subst 21187 21083 21044 21214 21216
subst 21089 21090 21051 21185 21217
* 21046 1
+ 55 9450
= 21219 21220
spec 11493 9395 11494
spec 21221 21044 21222
subst 21049 21085 21051 21218 21223
subst 21049 21051 21038 21082 21224
* 21043 473
* 21046 21027
= 21227 21219
= 21027 1
+ 5506 51
+ 1 12063
= 21063 21231
spec 15 5506 2499
spec 21232 51 21233
s 5506
+ 12063 51
= 1 21236
= 21236 1
+ 5506 0
s 21239
+ 12063 0
s 21241
= 21242 193
add0 5506
law 21244
refl 21240
law 21246
subst 21243 21239 5506 21245 21247
addS 5506 0
law 21249
subst 21238 21240 21235 21248 21250
refl 21230
law 21252
subst 21237 21230 21235 21251 21253
= 21027 193
refl 473
law 21256
subst 21255 70 5506 21144 21257
subst 21229 21235 21230 21254 21258
subst 21229 21230 21044 21234 21259
refl 21226
law 21261
subst 21228 473 21044 21260 21262
* 1 21027
= 21040 21264
= 21039 1
+ 9395 51
spec 21097 51 21098
s 9395
+ 9397 51
= 1 21270
= 21270 1
+ 9395 0
s 21273
+ 9397 0
s 21275
= 21276 193
add0 9395
law 21278
refl 21274
law 21280
subst 21277 21273 9395 21279 21281
addS 9395 0
law 21283
subst 21272 21274 21269 21282 21284
refl 21267
law 21286
subst 21271 21267 21269 21285 21287
= 21039 193
refl 478
law 21290
subst 21289 69 9395 9443 21291
subst 21266 21269 21267 21288 21292
subst 21266 21267 21043 21268 21293
refl 479
law 21295
subst 21265 478 21043 21294 21296
subst 21042 21226 21045 21263 21297
subst 21042 21045 21038 21225 21298
subst 21041 479 21038 21299 21296
+ 21037 51
+ 12063 9397
+ 21052 21302
+ 21303 51
= 21304 1
+ 51 21036
+ 21035 21306
+ 21052 302
+ 51 21061
= 21308 21309
* 17 19780
+ 21311 8
+ 21311 1
+ 5 21313
= 21312 21314
all 21315
spec 34 21035 2499
spec 21316 51 21317
spec 21310 21036 21318
+ 21036 51
+ 21035 21320
+ 21302 51
+ 21052 21322
= 21323 21061
= 21322 1
+ 5506 21043
+ 12063 302
= 21327 21078
spec 21070 51 21071
spec 21328 9395 21329
+ 5506 21267
+ 12063 21270
= 21332 21063
refl 21331
law 21334
subst 21333 21267 21043 21268 21335
+ 21302 1
+ 12063 21095
= 21337 21338
+ 12102 5
+ 21340 1
= 21341 21066
all 21342
spec 23 5506 2499
spec 21343 9395 21344
spec 21339 51 21345
subst 21325 21331 21326 21336 21346
subst 21325 21326 21306 21330 21347
refl 21321
law 21349
subst 21324 21320 21306 21348 21350
+ 21303 1
+ 21052 21337
= 21352 21353
+ 21311 5
+ 21355 1
= 21356 21312
all 21357
spec 23 21035 2499
spec 21358 21036 21359
spec 21354 51 21360
subst 21305 21321 21307 21351 21361
subst 21305 21307 21038 21319 21362
s 21037
= 1 21304
+ 21037 0
s 21366
+ 21303 0
s 21368
= 21369 193
add0 21037
law 21371
refl 21367
law 21373
subst 21370 21366 21037 21372 21374
addS 21037 0
law 21376
subst 21305 21367 21364 21375 21377
refl 21301
law 21379
subst 21365 21301 21364 21378 21380
= 21031 193
= 21030 1
* 1 9395
+ 21384 5
+ 1 21385
* 17 21386
* 5 9397
+ 21388 17
+ 5 21389
* 112 21390
= 21391 1
* 17 21385
+ 70 21393
* 112 21389
+ 148 21395
= 21396 1
+ 5506 21393
+ 12063 21395
= 21399 21063
= 21395 1
* 17 21384
+ 21402 69
* 112 21388
+ 21404 419
= 21405 1
+ 21035 69
+ 21052 419
= 21408 21061
refl 21407
law 21410
subst 21409 69 9395 9443 21411
+ 1 419
= 21405 21413
= 21404 1
* 17 9395
* 1 21416
* 5 20425
= 21418 59
= 20425 1
* 9395 17
spec 9452 17 9453
* 69 17
= 20431 9418
refl 21423
law 21425
subst 21424 69 9395 9443 21426
= 1 20431
* 419 1
* 112 70
= 21429 21430
spec 19990 5 19991
spec 21431 17 21432
subst 21428 21423 21416 21433 21426
subst 21420 21423 21421 21427 21434
subst 21420 21421 21034 21422 21435
refl 21417
law 21437
subst 21419 21416 21034 21436 21438
* 5506 9395
spec 21138 9395 21139
* 70 9395
* 148 9397
= 21443 19757
refl 21442
law 21445
subst 21444 70 5506 21144 21446
= 1 21443
spec 5457 9395 21149
subst 21448 21442 21402 21449 21446
subst 21415 21442 21440 21447 21450
subst 21415 21440 21417 21441 21451
subst 21415 21417 21035 21439 21452
refl 21403
law 21454
subst 21414 21402 21035 21453 21455
subst 21406 21407 21050 21412 21456
+ 21388 1
* 112 21458
+ 21404 324
= 21459 21460
spec 19957 21384 19958
spec 21461 5 21462
subst 21401 21403 21050 21457 21463
refl 21398
law 21465
subst 21400 21393 21050 21464 21466
+ 1 21395
= 21396 21468
refl 21394
law 21470
subst 21469 70 5506 21144 21471
subst 21397 21398 21056 21467 21472
spec 19957 1 19958
spec 13203 21385 21474
subst 21392 21394 21056 21473 21475
subst 21392 21056 21037 21073 21476
= 21030 324
= 21029 1
+ 21385 1
+ 21389 5
= 21481 1
+ 21384 13
+ 21388 8
+ 5 21458
= 21484 21485
* 17 6569
+ 21487 8
+ 21487 1
+ 5 21489
= 21488 21490
all 21491
spec 34 21384 2499
spec 21492 1 21493
spec 21486 5 21494
+ 21384 8
+ 21388 18
= 21497 21458
refl 21496
law 21499
subst 21498 8 13 19364 21500
+ 21389 1
+ 21388 25
= 21502 21503
+ 21487 5
+ 21505 1
= 21506 21488
all 21507
spec 23 21384 2499
spec 21508 5 21509
spec 21504 1 21510
subst 21482 21496 21483 21501 21511
subst 21482 21483 21386 21495 21512
= 21029 13
= 21028 1
* 5 21044
* 17 21047
= 21517 1
+ 5 21384
spec 18535 21384 18536
* 5 5506
+ 9237 21521
* 17 12063
+ 19178 21523
= 21524 1
+ 5 21521
+ 17 21523
= 21527 25
= 21523 1
* 64 17
spec 12771 17 12772
* 59 17
* 69 112
= 21533 9418
refl 21532
law 21535
subst 21534 59 64 12816 21536
= 1 21533
spec 84 17 12821
subst 21538 21532 21521 21539 21536
subst 21529 21532 21530 21537 21540
subst 21529 21530 21384 21531 21541
refl 21526
law 21543
subst 21528 21521 21384 21542 21544
+ 1 21523
= 21524 21546
refl 21522
law 21548
subst 21547 9237 5 19196 21549
subst 21525 21526 21519 21545 21550
spec 19203 5506 19204
subst 21518 21522 21519 21551 21552
subst 21518 21519 21385 21520 21553
= 21028 70
refl 474
law 21556
subst 21555 473 21044 21260 21557
subst 21515 21516 21385 21554 21558
refl 475
law 21560
subst 21514 474 21385 21559 21561
subst 21479 21480 21386 21513 21562
refl 476
law 21564
subst 21478 475 21386 21563 21565
subst 21383 21387 21037 21477 21566
refl 477
law 21568
subst 21382 476 21037 21567 21569
subst 21032 21364 21301 21381 21570
subst 21032 21301 21038 21363 21571
subst 21032 21038 479 21300 21572
gen 21573
gen 21574
gen 21575
mp 483 21026 21576
intro 21577
* 15930 5
* 16540 1
s 21580
= 21579 21581
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
= 58 435
imp 21589 89
all 21590
spec 17312 193 2499
spec 306 1 2499
mp 306 21592 21593
imp 706 186
imp 17176 21595
spec 20694 17 20695
spec 21596 112 21597
+ 193 5
= 21599 17
spec 492 5 2499
+ 6 17
= 21602 1
+ 51 13
+ 168 5
= 1 21605
= 21605 1
+ 51 17
+ 21608 5
= 21609 1
+ 51 18
= 21611 302
refl 11129
law 21613
subst 21612 8 13 19364 21614
+ 21608 1
+ 51 25
= 21616 21617
spec 11131 5 11132
spec 21618 1 21619
subst 21610 11129 21604 21615 21620
= 21605 13
= 168 1
+ 5 51
spec 18535 51 18536
+ 17 51
= 1 21626
= 21626 1
s 8982
s 8984
= 21630 193
refl 21629
law 21632
subst 21631 8982 5 9232 21633
addS 5 0
law 21635
subst 21628 21629 6 21634 21636
refl 21624
law 21638
subst 21627 21624 6 21637 21639
subst 21623 21624 11127 21625 21640
refl 7
law 21642
subst 21622 6 11127 21641 21643
subst 21607 11128 21604 21621 21644
subst 21606 7 21604 21645 21643
+ 302 5
spec 11131 1 11132
spec 11130 5 21648
= 21602 42
= 6 1
+ 1 51
spec 15 1 2499
spec 14 51 21653
= 1 21624
= 21624 1
+ 1 0
s 21657
= 21629 193
add0 1
law 21660
refl 21658
law 21662
subst 21659 21657 1 21661 21663
addS 1 0
law 21665
subst 21656 21658 193 21664 21666
refl 21652
law 21668
subst 21655 21652 193 21667 21669
subst 21651 21652 302 21654 21670
refl 21599
law 21672
subst 21650 193 302 21671 21673
subst 21603 21647 21604 21649 21674
subst 21603 21604 7 21646 21675
subst 21603 7 17 2499 21676
mp 21600 21601 21677
intro 21678
mp 494 21598 21679
mp 1770 21680 2499
mp 8767 21594 21681
* 17458 5
s 20949
= 21683 21684
imp 21685 89
all 21686
imp 21687 89
imp 21688 89
all 21689
imp 21690 89
* 15930 1
* 15929 15929
* 15929 21693
s 21694
= 21692 21695
imp 21696 89
all 21697
= 302 15929
imp 21699 89
all 21700
imp 21701 89
spec 417 451 2499
spec 10240 435 10241
mp 10230 21704 10243
mp 17359 21705 2499
mp 21702 21703 21706
* 634 761
s 21708
* 21709 5
s 20934
= 21710 21711
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
* 632 17
* 632 17457
* 21719 21720
+ 21721 5
* 17458 21722
= 21723 21684
imp 21724 89
all 21725
imp 21726 89
* 369 15929
* 14118 21728
+ 21729 1
spec 21716 21730 2499
* 15930 21730
* 16540 21729
s 21733
= 21732 21734
spec 21725 21729 2499
= 21723 1
* 15930 21729
+ 21738 21692
* 17458 21721
+ 21740 21683
= 21741 1
+ 21738 21695
* 17457 17457
* 17457 21744
s 21745
+ 21740 21746
= 21747 1
* 584 21729
s 21749
+ 21738 21750
* 16478 21721
s 21752
+ 21740 21753
= 21754 1
+ 15930 584
* 21756 21729
s 21757
+ 17458 16478
* 21759 21721
s 21760
* 1 21721
s 21762
= 21761 21763
= 1 16569
= 16569 1
+ 369 168
* 21767 583
s 21768
+ 632 369
* 21770 590
s 21771
= 21772 1
+ 15929 584
s 21774
= 1 21759
+ 17458 1
+ 17457 1
s 21778
= 21777 21779
spec 11 15929 2499
spec 21780 584 21781
refl 21756
law 21783
subst 21776 21756 21775 21782 21784
= 21772 193
* 21770 1
+ 642 374
= 21787 21788
+ 634 5
* 21790 1
+ 10372 59
= 21791 21792
all 21793
spec 80 369 2499
spec 21794 168 21795
spec 21789 583 21796
refl 21769
law 21798
subst 21786 21768 21774 21797 21799
subst 21773 21775 21756 21785 21800
s 5466
= 16569 21802
s 1455
= 1 21770
addS 369 17
law 21806
refl 21767
law 21808
subst 21805 21767 21804 21807 21809
= 634 193
+ 632 112
= 1 21812
refl 1455
law 21814
subst 21813 1455 127 2499 21815
refl 632
law 21817
subst 21811 127 1455 21816 21818
subst 19332 21804 21767 21810 21819
refl 16540
law 21821
subst 21803 632 21767 21820 21822
subst 21766 21769 21756 21801 21823
subst 21765 16540 21756 21824 21822
refl 21758
law 21826
subst 21764 21756 16540 21825 21827
+ 21738 21749
s 21829
+ 21740 21752
s 21831
= 21832 193
= 1 21760
* 21759 1
* 17458 1
* 16478 1
+ 21836 21837
= 21835 21838
+ 21709 5
* 21840 1
* 21709 1
+ 21842 59
= 21841 21843
all 21844
spec 80 15930 2499
spec 21845 584 21846
spec 21839 21729 21847
refl 21757
law 21849
subst 21834 21757 21829 21848 21850
refl 21830
law 21852
subst 21833 21829 21757 21851 21853
addS 21738 21749
law 21855
subst 21755 21830 21758 21854 21856
subst 21755 21758 21734 21828 21857
+ 21740 193
= 21747 21859
= 1 21752
= 21752 1
* 168 14118
* 583 21728
* 21863 21864
* 590 21720
* 1 21866
= 21867 21745
* 369 21719
= 1 21869
= 21869 1
* 369 267
* 632 15694
= 21873 642
refl 21872
law 21875
subst 21874 267 583 2499 21876
+ 21388 12063
+ 9395 21878
+ 5 21879
= 1 21873
= 21873 1
+ 5 9395
* 19899 21883
* 19311 19761
= 21885 1
+ 21883 21878
+ 19761 1
+ 17 21095
= 21888 21889
spec 19084 9395 19085
spec 21890 21878 21891
* 51 21883
* 112 21883
+ 21893 21894
* 51 19761
* 127 19761
+ 21896 21897
= 21898 1
+ 21883 21894
+ 19761 21897
= 21901 21888
= 21897 1
+ 12063 21388
+ 1 12102
= 21067 21905
spec 15 12063 2499
spec 21906 21388 21907
* 112 9395
+ 148 21909
* 127 9397
+ 146 21911
= 21912 1
+ 12063 21909
+ 12102 21911
= 21915 21067
= 21911 1
* 5 419
* 17 2126
= 21919 70
refl 21918
law 21921
subst 21920 419 9397 20132 21922
* 12063 17
* 12102 1
* 17 6533
= 21925 21926
spec 5458 112 5459
spec 21927 17 21928
* 148 17
* 146 112
= 21931 9418
refl 21930
law 21933
subst 21932 148 12063 20464 21934
= 1 21931
* 146 1
* 127 70
= 21937 21938
spec 6550 5 6551
spec 21939 17 21940
subst 21936 21930 21909 21941 21934
subst 21917 21930 21924 21935 21942
subst 21917 21924 21918 21929 21943
subst 21917 21918 21388 21923 21944
refl 21914
law 21946
subst 21916 21909 21388 21945 21947
+ 1 21911
= 21912 21949
refl 21910
law 21951
subst 21950 148 12063 20464 21952
subst 21913 21914 21904 21948 21953
* 127 25
+ 146 6533
= 21955 21956
* 435 8
+ 6546 5453
= 21958 21959
all 21960
spec 74 112 2499
spec 21961 5 21962
spec 21957 9395 21963
subst 21903 21910 21904 21954 21964
subst 21903 21904 21878 21908 21965
refl 21900
law 21967
subst 21902 21894 21878 21966 21968
+ 1 21897
= 21898 21970
= 21896 1
* 51 9395
+ 233 21973
+ 11429 20508
= 21975 1
+ 5 21973
+ 17 20508
= 21978 25
spec 56 9395 2499
refl 21977
law 21981
subst 21979 21973 9395 21980 21982
+ 1 20508
= 21975 21984
refl 21974
law 21986
subst 21985 233 5 12871 21987
subst 21976 21977 21883 21983 21988
spec 20528 9395 20529
subst 21972 21974 21883 21989 21990
refl 21895
law 21992
subst 21971 21893 21883 21991 21993
subst 21899 21900 21887 21969 21994
spec 20623 21883 20624
subst 21886 21895 21887 21995 21996
subst 21886 21887 21880 21892 21997
* 19899 267
* 19311 15694
= 22000 20621
= 15694 1
* 21608 5
* 19899 17
= 22004 1
+ 233 69
+ 11429 419
= 22007 1
+ 5 69
+ 17 419
= 22010 25
refl 22009
law 22012
subst 22011 69 9395 9443 22013
= 22007 21413
refl 22006
law 22016
subst 22015 233 5 12871 22017
subst 22008 22009 21883 22014 22018
= 20602 20605
spec 11493 17 11494
spec 22020 5 22021
subst 22005 22006 21883 22019 22022
= 15694 5506
= 369 1
spec 16991 51 16992
= 1 20087
= 20087 1
= 20091 193
add0 17
law 22030
refl 21630
law 22032
subst 22029 8984 17 22031 22033
addS 17 0
law 22035
subst 22028 21630 168 22034 22036
refl 21626
law 22038
subst 22027 21626 168 22037 22039
subst 22025 21626 21608 22026 22040
refl 267
law 22042
subst 22024 168 21608 22041 22043
subst 22002 22003 21883 22023 22044
refl 21999
law 22046
subst 22001 267 21883 22045 22047
* 1 15694
= 21873 22049
subst 22050 369 19899 20104 21876
subst 21882 21999 21884 22048 22051
subst 21882 21884 21880 21998 22052
subst 21881 21872 21880 22053 21876
+ 5 12063
* 21608 22055
+ 17 12102
* 19899 22057
= 22058 1
+ 9395 21388
+ 22055 22060
+ 9397 21487
+ 22057 22062
= 22063 1
+ 12063 22060
+ 5 22065
+ 12102 22062
+ 17 22067
= 22068 25
= 22067 1
+ 9395 21904
+ 12102 21487
+ 9397 22072
= 22073 21095
refl 22071
law 22075
subst 22074 21904 21878 21908 22076
+ 12102 21095
+ 9397 21067
= 22078 22079
+ 6527 8
+ 6527 1
+ 5 22082
= 22081 22083
all 22084
spec 34 12063 2499
spec 22085 9395 22086
spec 22080 21388 22087
subst 22070 22071 21879 22077 22088
refl 22066
law 22090
subst 22069 22065 21879 22089 22091
+ 22057 1
+ 17 21067
= 22093 22094
spec 19084 12063 19085
spec 22095 22060 22096
subst 22064 22066 21880 22092 22097
* 51 22055
* 17 22055
+ 22099 22100
* 51 22057
* 112 22057
+ 22102 22103
= 22104 1
+ 22055 22100
+ 22057 22103
= 22107 22093
= 22103 1
+ 69 21523
* 112 12102
+ 419 22111
= 22112 1
+ 9395 21523
+ 9397 22111
= 22115 21095
= 22111 1
* 9395 112
spec 9452 112 9453
* 419 127
= 22120 6605
refl 21533
law 22122
subst 22121 69 9395 9443 22123
= 1 22120
spec 21431 112 21432
subst 22125 21533 21523 22126 22123
subst 22117 21533 22118 22124 22127
subst 22117 22118 21388 22119 22128
refl 22114
law 22130
subst 22116 21523 21388 22129 22131
+ 1 22111
= 22112 22133
refl 22110
law 22135
subst 22134 69 9395 9443 22136
subst 22113 22114 22060 22132 22137
* 112 25
+ 419 324
= 22139 22140
spec 19957 5 19958
spec 22141 12063 22142
subst 22109 22110 22060 22138 22143
refl 22106
law 22145
subst 22108 22100 22060 22144 22146
+ 1 22103
= 22104 22148
= 22102 1
+ 233 21192
* 51 12102
+ 11429 22152
= 22153 1
+ 5 21192
+ 17 22152
= 22156 25
spec 56 12063 2499
refl 22155
law 22159
subst 22157 21192 12063 22158 22160
+ 1 22152
= 22153 22162
refl 22151
law 22164
subst 22163 233 5 12871 22165
subst 22154 22155 22055 22161 22166
spec 20528 12063 20529
subst 22150 22151 22055 22167 22168
refl 22101
law 22170
subst 22149 22099 22055 22169 22171
subst 22105 22106 22061 22147 22172
spec 22020 22055 22021
subst 22059 22101 22061 22173 22174
subst 22059 22061 21880 22098 22175
* 21608 14118
* 19899 21719
= 22178 20602
= 21719 1
* 19899 5
* 19311 17
= 22182 1
+ 233 148
+ 11429 146
= 22185 1
+ 5 148
+ 17 146
= 22188 25
refl 22187
law 22190
subst 22189 148 12063 20464 22191
+ 1 146
= 22185 22193
refl 22184
law 22195
subst 22194 233 5 12871 22196
subst 22186 22187 22055 22192 22197
spec 20623 5 20624
subst 22183 22184 22055 22198 22199
= 21719 5506
refl 14118
law 22202
subst 22201 369 19899 20104 22203
subst 22180 22181 22055 22200 22204
refl 22177
law 22206
subst 22179 14118 22055 22205 22207
* 1 21719
= 21869 22209
refl 21863
law 22211
subst 22210 168 21608 22041 22212
subst 21871 22177 22056 22208 22213
subst 21871 22056 21880 22176 22214
subst 21871 21880 21872 22054 22215
subst 21871 21872 15929 21877 22216
subst 21870 21863 15929 22217 22212
* 17457 1
= 22219 21745
= 1 21866
= 21866 1
* 583 369
* 22223 15929
* 590 632
* 22225 17457
* 1 17457
= 22226 22227
spec 5493 369 5494
refl 22224
law 22230
subst 22228 22223 15929 22229 22231
= 1 22226
* 22225 1
* 590 642
= 22234 22235
spec 10084 369 10085
spec 22236 15929 22237
subst 22233 22224 21864 22238 22231
subst 22222 22224 21693 22232 22239
refl 21864
law 22241
subst 22221 21864 21693 22240 22242
refl 21694
law 22244
subst 22220 21693 21864 22243 22245
subst 21868 15929 21863 22218 22246
* 21719 1
* 16478 22248
* 21869 5492
= 22249 22250
* 16524 59
* 639 2816
= 22252 22253
all 22254
* 11404 59
* 1376 70
= 22256 22257
all 22258
all 22259
spec 425 168 2499
spec 22260 583 22261
spec 22255 14118 22262
spec 22251 21728 22263
subst 21862 21865 21694 22247 22264
refl 21749
law 22266
subst 21861 21749 21694 22265 22267
refl 21743
law 22269
subst 21860 21694 21749 22268 22270
subst 21748 21751 21734 21858 22271
+ 21740 1
= 21741 22273
refl 21739
law 22275
subst 22274 21692 21695 2499 22276
subst 21742 21743 21734 22272 22277
+ 21721 1
* 17458 22279
+ 21740 21836
= 22280 22281
* 21709 8
+ 21710 21842
= 22283 22284
all 22285
spec 74 15930 2499
spec 22286 21729 22287
spec 22282 1 22288
subst 21737 21739 21734 22278 22289
mp 21735 21736 22290
intro 22291
mp 21727 21731 22292
intro 22293
mp 21718 2499 22294
intro 22295
gen 22296
mp 21698 21707 22297
intro 22298
dne 22299
mp 21691 2499 22300
intro 22301
gen 22302
mp 21591 21682 22303
intro 22304
dne 22305
mp 21588 2499 22306
intro 22307
gen 22308
mp 449 2499 22309
intro 22310
dne 22311
intro 22312
intro 22313
intro 22314
intro 22315
gen 22316
gen 22317
gen 22318
gen 22319
mp 472 21578 22320
intro 22321
* 2126 69
= 22323 1
* 112 83
* 112 69
* 127 22326
= 22327 1
* 112 12770
* 146 148
= 1 22330
spec 21939 70 21940
refl 421
law 22333
subst 22331 421 22329 22332 22334
= 22327 6533
= 22326 1
* 17 148
= 1 22338
= 22338 1
= 22338 70
refl 12770
law 22342
subst 22341 70 5506 21144 22343
subst 22340 21521 21384 21542 22344
subst 22339 12770 21384 22345 22343
* 17 64
= 21909 1
* 1 69
= 21918 59
refl 22349
law 22351
subst 22350 69 9395 9443 22352
* 5506 5
spec 21138 5 21139
* 70 5
= 21930 5506
refl 22356
law 22358
subst 22357 70 5506 21144 22359
= 1 21930
spec 5457 5 21149
subst 22361 22356 22347 22362 22359
subst 22348 22356 22354 22360 22363
subst 22348 22354 22349 22355 22364
subst 22348 22349 21384 22353 22365
= 22326 324
refl 83
law 22368
subst 22367 59 64 12816 22369
subst 22337 22347 21384 22366 22370
subst 22337 21384 12770 22346 22371
refl 22325
law 22373
subst 22336 83 12770 22372 22374
subst 22328 22329 421 22335 22375
spec 20440 59 20441
subst 22324 22325 421 22376 22377
gen 22378
gen 22379
gen 22380
gen 22381
mp 426 22322 22382
intro 22383
spec 408 1 2499
mp 315 22385 2499
* 17 21033
s 22387
= 1403 22388
imp 22389 89
all 22390
imp 22391 89
s 59
* 6 22393
= 22394 412
spec 22390 22393 2499
s 64
* 193 22397
* 1 1
* 1 22399
s 22400
= 22398 22401
subst 8596 5 193 2499 8796
* 6 5
s 22404
* 16166 22405
= 22406 1
+ 22399 22400
+ 22399 22408
+ 22399 22409
+ 1 22410
+ 1 22411
+ 1 22412
+ 51 22413
+ 51 22414
* 193 193
* 193 22416
s 22417
* 6 6
* 6 22419
s 22420
= 1 22421
= 22421 1
+ 22414 51
+ 410 411
+ 410 22425
+ 410 22426
+ 5 22427
+ 5 22428
+ 5 22429
+ 51 22430
+ 22431 51
= 22432 1
+ 22413 51
+ 51 22434
+ 22430 51
+ 51 22436
= 22437 302
= 22436 1
+ 51 22412
+ 1 22440
spec 20558 22412 20560
+ 22412 51
+ 1 22443
+ 22429 51
+ 5 22445
= 22446 8
= 22445 1
+ 51 22411
+ 1 22449
spec 20558 22411 20560
+ 22411 51
+ 1 22452
+ 22428 51
+ 5 22454
= 22455 8
= 22454 1
+ 51 22410
+ 1 22458
spec 20558 22410 20560
+ 22410 51
+ 1 22461
+ 22427 51
+ 5 22463
= 22464 8
= 22463 1
+ 51 22409
+ 22399 22467
+ 410 302
+ 410 1
+ 51 22470
= 22469 22471
+ 21033 8
+ 21033 1
+ 5 22474
= 22473 22475
all 22476
spec 34 22399 2499
spec 22477 51 22478
spec 22472 22409 22479
+ 22409 51
+ 22399 22481
+ 22426 51
+ 410 22483
= 22484 22470
= 22483 1
+ 51 22408
+ 22399 22487
spec 22472 22408 22479
+ 22408 51
+ 22399 22490
+ 22425 51
+ 410 22492
= 22493 22470
= 22492 1
+ 51 22400
+ 22399 22496
spec 22472 22400 22479
+ 22400 51
+ 22399 22499
+ 411 51
+ 410 22501
= 22502 22470
+ 411 1
+ 1 411
= 22504 22505
spec 15 22400 2499
spec 22506 51 22507
refl 22500
law 22509
subst 22503 22499 22496 22508 22510
+ 22425 1
+ 410 22504
= 22512 22513
+ 21033 5
+ 22515 1
= 22516 22473
all 22517
spec 23 22399 2499
spec 22518 22400 22519
spec 22514 51 22520
subst 22495 22500 22497 22511 22521
subst 22495 22497 22487 22498 22522
refl 22491
law 22524
subst 22494 22490 22487 22523 22525
+ 22426 1
+ 410 22512
= 22527 22528
spec 22518 22408 22519
spec 22529 51 22530
subst 22486 22491 22488 22526 22531
subst 22486 22488 22467 22489 22532
refl 22482
law 22534
subst 22485 22481 22467 22533 22535
+ 22427 1
+ 410 22527
= 22537 22538
spec 22518 22409 22519
spec 22539 51 22540
subst 22466 22482 22468 22536 22541
subst 22466 22468 22458 22480 22542
refl 22462
law 22544
subst 22465 22461 22458 22543 22545
+ 22428 1
+ 5 22537
= 22547 22548
spec 22 22410 19125
spec 22549 51 22550
subst 22457 22462 22459 22546 22551
subst 22457 22459 22449 22460 22552
refl 22453
law 22554
subst 22456 22452 22449 22553 22555
+ 22429 1
+ 5 22547
= 22557 22558
spec 22 22411 19125
spec 22559 51 22560
subst 22448 22453 22450 22556 22561
subst 22448 22450 22440 22451 22562
refl 22444
law 22564
subst 22447 22443 22440 22563 22565
+ 22430 1
+ 5 22557
= 22567 22568
spec 22 22412 19125
spec 22569 51 22570
subst 22439 22444 22441 22566 22571
subst 22439 22441 22414 22442 22572
refl 22435
law 22574
subst 22438 22434 22414 22573 22575
+ 22431 1
+ 51 22567
= 22577 22578
spec 11131 22413 11132
spec 22579 51 22580
subst 22433 22435 22415 22576 22581
s 22414
= 1 22432
+ 22414 0
s 22585
+ 22431 0
s 22587
= 22588 193
add0 22414
law 22590
refl 22586
law 22592
subst 22589 22585 22414 22591 22593
addS 22414 0
law 22595
subst 22433 22586 22583 22594 22596
refl 22424
law 22598
subst 22584 22424 22583 22597 22599
= 22421 193
= 22420 1
+ 1 22399
+ 1 22603
+ 51 22604
* 302 22605
+ 5 410
+ 5 22607
+ 51 22608
* 11127 22609
= 22610 1
+ 1 22409
+ 22605 22612
+ 5 22426
+ 22609 22614
= 22615 1
+ 22604 22612
+ 51 22617
+ 22608 22614
+ 51 22619
= 22620 302
= 22619 1
+ 22603 22612
+ 1 22623
+ 22607 22614
+ 5 22625
= 22626 8
= 22625 1
+ 22399 22612
+ 1 22629
+ 410 22614
+ 5 22631
= 22632 8
+ 410 8
+ 5 22470
= 22634 22635
spec 22477 1 22478
spec 22636 22409 22637
refl 22630
law 22639
subst 22633 22629 22411 22638 22640
+ 22607 1
= 22642 22635
spec 22 22399 19125
spec 22643 22612 22644
subst 22628 22630 22412 22641 22645
refl 22624
law 22647
subst 22627 22623 22412 22646 22648
+ 22608 1
+ 5 22642
= 22650 22651
spec 22 22603 19125
spec 22652 22612 22653
subst 22622 22624 22413 22649 22654
refl 22618
law 22656
subst 22621 22617 22413 22655 22657
+ 22609 1
+ 51 22650
= 22659 22660
spec 11131 22604 11132
spec 22661 22612 22662
subst 22616 22618 22414 22658 22663
* 51 22605
* 1 22605
+ 22665 22666
* 51 22609
* 5 22609
+ 22668 22669
= 22670 1
+ 22605 22666
+ 22609 22669
= 22673 22659
= 22669 1
* 1 22604
+ 52 22676
* 5 22608
+ 9237 22678
= 22679 1
+ 1 22676
+ 5 22678
= 22682 8
= 22678 1
* 1 22603
+ 22399 22685
* 5 22607
+ 410 22687
= 22688 22470
* 5 8
+ 410 59
= 22690 22691
spec 73 1 19224
spec 22692 22399 22693
refl 22686
law 22695
subst 22689 22685 22408 22694 22696
spec 22692 22603 22693
subst 22684 22686 22409 22697 22698
refl 22681
law 22700
subst 22683 22676 22409 22699 22701
+ 1 22678
= 22679 22703
refl 22677
law 22705
subst 22704 52 1 9240 22706
subst 22680 22681 22612 22702 22707
spec 19238 22604 19239
subst 22675 22677 22612 22708 22709
refl 22672
law 22711
subst 22674 22666 22612 22710 22712
+ 1 22669
= 22670 22714
= 22668 1
* 51 22604
+ 21189 22717
* 51 22608
+ 21189 22719
= 22720 1
+ 51 22717
+ 51 22719
= 22723 302
= 22719 1
* 51 22603
+ 55 22726
* 51 22607
+ 233 22728
= 22729 1
+ 1 22726
+ 5 22728
= 22732 8
= 22728 1
* 51 22399
+ 55 22735
* 51 410
+ 233 22737
= 22738 1
+ 1 22735
+ 5 22737
= 22741 8
spec 56 22399 2499
refl 22740
law 22744
subst 22742 22735 22399 22743 22745
+ 1 22737
= 22738 22747
refl 22736
law 22749
subst 22748 55 1 13222 22750
subst 22739 22740 22603 22746 22751
spec 12705 1 12706
spec 12704 22399 22753
subst 22734 22736 22603 22752 22754
refl 22731
law 22756
subst 22733 22726 22603 22755 22757
+ 1 22728
= 22729 22759
refl 22727
law 22761
subst 22760 55 1 13222 22762
subst 22730 22731 22604 22758 22763
spec 12704 22603 22753
subst 22725 22727 22604 22764 22765
refl 22722
law 22767
subst 22724 22717 22604 22766 22768
+ 1 22719
= 22720 22770
refl 22718
law 22772
subst 22771 21189 51 21204 22773
subst 22721 22722 22605 22769 22774
spec 21211 22604 21212
subst 22716 22718 22605 22775 22776
refl 22667
law 22778
subst 22715 22665 22605 22777 22779
subst 22671 22672 22613 22713 22780
spec 11493 1 11494
spec 11492 22605 22782
subst 22611 22667 22613 22781 22783
subst 22611 22613 22414 22664 22784
* 302 22416
* 11127 22419
= 22787 11490
= 22419 1
* 302 302
* 11127 11127
= 22791 1
+ 302 22603
spec 11130 22603 21648
* 1 302
+ 21209 22795
* 51 11127
* 5 11127
+ 22797 22798
= 22799 1
+ 302 22795
+ 11127 22798
= 22802 11128
= 22798 1
+ 52 22399
+ 9237 410
+ 1 410
= 22806 22807
refl 22805
law 22809
subst 22808 52 1 9240 22810
spec 19238 1 19239
subst 22804 22805 22603 22811 22812
refl 22801
law 22814
subst 22803 22795 22603 22813 22815
+ 1 22798
= 22799 22817
= 22797 1
+ 21189 233
= 22820 1
+ 51 55
+ 51 233
= 22823 302
refl 22822
law 22825
subst 22824 55 1 13222 22826
+ 1 233
= 22820 22828
refl 21210
law 22830
subst 22829 21189 51 21204 22831
subst 22821 22822 302 22827 22832
spec 21211 1 21212
subst 22819 21210 302 22833 22834
refl 22796
law 22836
subst 22818 21209 302 22835 22837
subst 22800 22801 22793 22816 22838
spec 11492 302 22782
subst 22792 22796 22793 22839 22840
subst 22792 22793 22605 22794 22841
* 302 193
* 11127 6
= 22844 11490
refl 22843
law 22846
subst 22845 193 302 21671 22847
* 1 6
= 22419 22849
refl 22416
law 22851
subst 22850 193 302 21671 22852
subst 22789 22843 22790 22848 22853
subst 22789 22790 22605 22842 22854
refl 22786
law 22856
subst 22788 22416 22605 22855 22857
* 1 22419
= 22420 22859
refl 22417
law 22861
subst 22860 193 302 21671 22862
subst 22602 22786 22606 22858 22863
subst 22602 22606 22414 22785 22864
refl 22418
law 22866
subst 22601 22417 22414 22865 22867
subst 22423 22583 22424 22600 22868
subst 22423 22424 22415 22582 22869
subst 22422 22418 22415 22870 22867
+ 51 302
+ 51 22603
* 22872 22873
+ 51 11127
+ 51 22607
* 22875 22876
= 22877 1
+ 1 22612
+ 51 22879
+ 22873 22880
+ 5 22614
+ 51 22882
+ 22876 22883
= 22884 1
+ 22603 22880
+ 51 22886
+ 22607 22883
+ 51 22888
= 22889 302
= 22888 1
+ 22399 22880
+ 1 22892
+ 410 22883
+ 5 22894
= 22895 8
= 22894 1
+ 22399 22879
+ 51 22898
+ 410 22882
+ 51 22900
= 22901 302
= 22900 1
spec 22636 22612 22637
subst 22903 22630 22412 22641 22904
refl 22899
law 22906
subst 22902 22898 22412 22905 22907
spec 22472 22879 22479
subst 22897 22899 22440 22908 22909
refl 22893
law 22911
subst 22896 22892 22440 22910 22912
spec 22643 22880 22644
subst 22891 22893 22441 22913 22914
subst 22891 22441 22414 22442 22915
refl 22887
law 22917
subst 22890 22886 22414 22916 22918
+ 22876 1
+ 51 22642
= 22920 22921
spec 11131 22603 11132
spec 22922 22880 22923
subst 22885 22887 22415 22919 22924
* 51 22873
* 302 22873
+ 22926 22927
* 51 22876
* 11127 22876
+ 22929 22930
= 22931 1
+ 22873 22927
+ 22876 22930
= 22934 22920
= 22930 1
+ 1 22408
+ 22873 22937
+ 5 22425
+ 22876 22939
= 22940 1
+ 22603 22937
+ 51 22942
+ 22607 22939
+ 51 22944
= 22945 302
= 22944 1
+ 22399 22937
+ 1 22948
+ 410 22939
+ 5 22950
= 22951 8
spec 22636 22408 22637
refl 22949
law 22954
subst 22952 22948 22612 22953 22955
spec 22643 22937 22644
subst 22947 22949 22879 22956 22957
refl 22943
law 22959
subst 22946 22942 22879 22958 22960
spec 22922 22937 22923
subst 22941 22943 22880 22961 22962
* 1 22873
+ 22926 22964
* 5 22876
+ 22929 22966
= 22967 1
+ 22873 22964
+ 22876 22966
= 22970 22920
= 22966 1
+ 52 22685
+ 9237 22687
= 22974 1
+ 1 22685
+ 5 22687
= 22977 8
refl 22976
law 22979
subst 22978 22685 22408 22694 22980
+ 1 22687
= 22974 22982
refl 22973
law 22984
subst 22983 52 1 9240 22985
subst 22975 22976 22937 22981 22986
spec 19238 22603 19239
subst 22972 22973 22937 22987 22988
refl 22969
law 22990
subst 22971 22964 22937 22989 22991
+ 1 22966
= 22967 22993
= 22929 1
+ 21189 22726
+ 21189 22728
= 22997 1
+ 51 22726
+ 51 22728
= 23000 302
refl 22999
law 23002
subst 23001 22726 22603 22755 23003
= 22997 22759
refl 22996
law 23006
subst 23005 21189 51 21204 23007
subst 22998 22999 22873 23004 23008
spec 21211 22603 21212
subst 22995 22996 22873 23009 23010
refl 22965
law 23012
subst 22994 22926 22873 23011 23013
subst 22968 22969 22938 22992 23014
spec 11492 22873 22782
subst 22936 22965 22938 23015 23016
subst 22936 22938 22880 22963 23017
refl 22933
law 23019
subst 22935 22927 22880 23018 23020
+ 1 22930
= 22931 23022
refl 22928
law 23024
subst 23023 22926 22873 23011 23025
subst 22932 22933 22881 23021 23026
* 22875 1
+ 55 11490
= 23028 23029
spec 11493 302 11494
spec 23030 22873 23031
subst 22878 22928 22881 23027 23032
subst 22878 22881 22415 22925 23033
* 193 1
s 23035
* 22872 23036
* 22875 22405
= 23038 23028
= 22405 1
+ 22603 51
+ 22607 51
= 23042 1
+ 51 22399
+ 1 23044
spec 20558 22399 20560
+ 22399 51
+ 1 23047
+ 410 51
+ 5 23049
= 23050 8
= 22470 22807
spec 15 22399 2499
spec 23052 51 23053
refl 23048
law 23055
subst 23051 23047 23044 23054 23056
spec 22643 51 22644
subst 23043 23048 23045 23057 23058
subst 23043 23045 22873 23046 23059
s 22603
= 1 23042
+ 22603 0
s 23063
+ 22607 0
s 23065
= 23066 193
add0 22603
law 23068
refl 23064
law 23070
subst 23067 23063 22603 23069 23071
addS 22603 0
law 23073
subst 23043 23064 23061 23072 23074
refl 23041
law 23076
subst 23062 23041 23061 23075 23077
= 22405 193
= 22404 1
* 302 1
* 11127 5
= 23082 1
+ 55 22399
+ 233 410
= 23085 22807
refl 23084
law 23087
subst 23086 55 1 13222 23088
spec 11492 1 22782
subst 23083 23084 22603 23089 23090
= 22404 64
refl 23035
law 23093
subst 23092 193 302 21671 23094
subst 23080 23081 22603 23091 23095
refl 23036
law 23097
subst 23079 23035 22603 23096 23098
subst 23040 23061 23041 23078 23099
subst 23040 23041 22873 23060 23100
refl 23037
law 23102
subst 23039 23036 22873 23101 23103
* 1 22405
= 22406 23105
s 193
= 16166 1
+ 302 51
+ 11127 51
= 23110 1
+ 51 21652
+ 51 21624
= 23113 302
refl 23112
law 23115
subst 23114 21652 302 21654 23116
spec 11130 51 21648
subst 23111 23112 22872 23117 23118
s 302
= 1 23110
+ 302 0
s 23122
+ 11127 0
s 23124
= 23125 193
add0 302
law 23127
refl 23123
law 23129
subst 23126 23122 302 23128 23130
addS 302 0
law 23132
subst 23111 23123 23120 23131 23133
refl 23109
law 23135
subst 23121 23109 23120 23134 23136
= 16166 193
refl 23107
law 23139
subst 23138 193 302 21671 23140
subst 23108 23120 23109 23137 23141
subst 23108 23109 22872 23119 23142
* 23107 23036
refl 23144
law 23145
subst 23106 23107 22872 23143 23146
subst 22407 23037 22874 23104 23147
subst 22407 22874 22415 23034 23148
subst 22407 22415 22418 22871 23149
subst 22402 193 5 22403 23150
mp 22395 22396 23151
intro 23152
mp 22392 2499 23153
intro 23154
gen 23155
mp 196 22386 23156
intro 23157
dne 23158
intro 23159
gen 23160
mp 418 22384 23161
intro 23162
spec 2749 1 2750
mp 315 23164 2499
mp 2747 23165 7112
intro 23166
mp 192 7124 23167
intro 23168
gen 23169
mp 409 23163 23170
intro 23171
imp 396 89
all 23173
= 17829 17
imp 23175 89
all 23176
imp 23177 89
imp 23178 89
imp 687 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
* 193 5
spec 386 23185 2499
spec 23184 17 23186
imp 695 89
all 23188
imp 23189 89
spec 23188 1 2499
imp 17836 695
* 452 1
+ 23193 5
= 23194 583
imp 23195 89
all 23196
imp 23197 89
imp 23198 89
imp 15659 23199
imp 23200 89
imp 23201 15668
all 23202
= 389 590
imp 23204 89
all 23205
imp 23206 89
imp 23207 89
imp 257 23208
imp 23209 89
= 590 259
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 257 23215
imp 23216 89
imp 23210 23217
all 23218
all 23219
spec 400 112 2499
spec 23220 17 23221
spec 23203 5 23222
spec 23192 1 23223
mp 396 23224 2499
mp 266 23191 23225
intro 23226
mp 23190 2499 23227
intro 23228
gen 23229
mp 23174 23187 23230
intro 23231
dne 23232
gen 23233
gen 23234
gen 23235
mp 407 23172 23236
intro 23237
mp 395 2499 17975
intro 23239
dne 23240
mp 257 2499 23241
mp 393 2499 2499
intro 23243
intro 23244
mp 395 2499 23245
intro 23246
dne 23247
spec 535 1 2499
= 1 17988
subst 23250 389 127 2499 17996
subst 14081 389 259 17997 23251
mp 260 23249 23252
intro 23253
mp 537 2499 23254
intro 23255
gen 23256
mp 392 23248 23257
intro 23258
dne 23259
mp 263 23242 23260
intro 23261
intro 23262
gen 23263
gen 23264
gen 23265
gen 23266
mp 401 23238 23267
intro 23268
= 375 168
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
imp 373 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
imp 385 23279
all 23280
= 7 168
imp 23282 89
all 23283
imp 23284 89
+ 1403 5
= 23286 0
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
imp 23285 23291
imp 23292 89
imp 23293 89
all 23294
imp 23295 89
ind 385
+ 58 0
= 23298 0
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
imp 306 23303
imp 23304 89
spec 23294 0 2499
mp 306 2499 21593
* 193 0
+ 23308 0
= 23309 0
spec 23300 0 2499
* 6 0
+ 23312 0
= 23313 1
mul0 193
law 23315
add0 23308
law 23317
subst 23314 23308 0 23316 23318
mp 23310 23311 23319
intro 23320
mp 23302 23307 23321
intro 23322
mp 23305 23306 23323
intro 23324
mp 23296 23297 23325
+ 642 5
= 23327 369
imp 23328 89
all 23329
imp 23330 89
imp 23331 89
imp 8810 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
mp 379 2499 2499
intro 23338
intro 23339
mp 381 2499 23340
intro 23341
dne 23342
+ 10372 5
= 23344 632
imp 23345 89
all 23346
imp 23347 89
imp 23348 89
imp 20799 23349
imp 23350 89
imp 23351 89
all 23352
imp 23353 89
= 6 369
imp 23355 89
= 7930 632
imp 23357 89
all 23358
imp 23359 89
+ 642 168
= 23361 369
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
imp 23360 23366
imp 23367 89
spec 23352 6 2499
imp 21623 89
imp 23370 7966
imp 14709 23371
spec 210 6 2499
spec 23372 369 23373
mp 17193 23374 2499
mp 23356 23375 2499
mp 23360 2499 23376
+ 374 6
= 23378 168
spec 23363 1 2499
+ 639 168
= 23381 1
s 375
s 18018
= 23384 193
refl 23383
law 23386
subst 23385 375 17 2499 23387
addS 374 5
law 23389
subst 23382 23383 168 23388 23390
mp 23379 23380 23391
intro 23392
mp 23365 23377 23393
intro 23394
mp 23368 23369 23395
intro 23396
mp 23354 2499 23397
intro 23398
+ 642 0
= 23400 369
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
imp 10234 23405
imp 23406 89
spec 23352 0 2499
spec 306 112 2499
mp 10234 2499 23409
* 369 193
+ 23411 0
= 23412 168
spec 23402 193 2499
+ 18421 0
= 23415 1
+ 374 369
= 18266 1
+ 64 1
+ 64 168
= 23419 23420
= 1 632
= 1 168
refl 6
law 23424
subst 23423 6 369 2499 23425
refl 369
law 23427
subst 23422 369 6 23426 23428
+ 58 6
refl 23430
law 23431
subst 23421 6 369 23429 23432
subst 23418 23378 168 23391 23433
mulS 369 1
law 23435
add0 23411
law 23437
subst 23416 23411 23417 23436 23438
subst 23416 23417 168 23434 23439
mp 23413 23414 23440
intro 23441
mp 23404 23410 23442
intro 23443
mp 23407 23408 23444
intro 23445
mp 23354 2499 23446
intro 23447
mp 23356 23399 23448
intro 23449
dne 23450
mp 23354 2499 23451
intro 23452
gen 23453
mp 378 23343 23454
intro 23455
dne 23456
intro 23457
mp 381 2499 18157
intro 23459
dne 23460
mp 373 23458 23461
mp 23337 2499 23462
intro 23463
gen 23464
mp 384 2499 23465
intro 23466
dne 23467
intro 23468
gen 23469
mp 23281 23326 23470
gen 23471
mp 387 23269 23472
intro 23473
imp 7971 354
imp 315 23475
all 23476
imp 23477 358
imp 23478 89
imp 23479 89
imp 315 23480
imp 23481 89
imp 23482 89
all 23483
imp 23484 89
imp 366 23485
all 23486
imp 7042 354
imp 315 23488
all 23489
imp 23490 200
imp 23491 89
imp 23492 89
imp 315 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
ind 366
= 59 168
imp 23500 89
all 23501
imp 23502 89
imp 7042 23503
imp 315 23504
all 23505
imp 102 89
imp 23506 23507
imp 23508 89
imp 23509 89
imp 306 23510
imp 23511 89
spec 23496 193 2499
= 302 0
imp 23514 89
all 23515
imp 23516 89
spec 181 0 2499
imp 108 315
imp 311 23519
all 23520
spec 125 51 2499
spec 23521 1 23522
spec 23520 0 23523
mp 315 23524 2499
mp 7042 23525 2499
mp 23517 23518 23526
intro 23527
dne 23528
intro 23529
intro 23530
gen 23531
mp 23506 2499 23532
mp 102 23533 17811
intro 23534
mp 23509 23307 23535
intro 23536
mp 23512 23513 23537
intro 23538
mp 23498 23499 23539
= 8 632
imp 23541 89
all 23542
imp 23543 89
imp 23544 354
imp 315 23545
all 23546
imp 706 89
imp 23547 23548
imp 23549 89
imp 23550 89
imp 315 23551
imp 23552 89
imp 23553 89
all 23554
imp 23555 89
* 5 168
= 302 23557
imp 23558 89
all 23559
imp 23560 89
* 17 369
= 59 23562
imp 23563 89
all 23564
imp 23565 89
imp 7971 23566
imp 315 23567
all 23568
= 113 23557
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
imp 23569 23574
imp 23575 89
imp 23576 89
imp 23561 23577
imp 23578 89
spec 23554 22849 2499
= 302 168
imp 23581 89
all 23582
imp 23583 89
spec 322 1 2499
spec 321 6 23585
mp 315 23586 2499
spec 306 5 2499
mp 23584 23587 23588
mp 23561 2499 23589
imp 23423 89
= 70 112
imp 23592 89
all 23593
imp 23594 89
= 70 148
imp 23596 89
all 23597
imp 23598 89
imp 23595 23599
spec 335 1 2499
spec 334 5 23601
spec 23600 168 23602
imp 434 487
imp 315 23604
spec 23605 1 2499
mp 315 23606 2499
spec 337 17 20917
spec 209 168 18509
mp 7971 23609 2499
mp 23591 23610 2499
mp 373 23608 23611
mp 350 23607 23612
mp 354 23603 23613
mp 23566 2499 23614
intro 23615
= 64 23557
spec 23564 5 2499
= 5506 23562
subst 7109 1 168 2499 7111
* 1 369
= 374 23621
spec 66 168 2499
spec 23622 5 23623
subst 23619 168 1 23620 23624
mp 23617 23618 23625
intro 23626
mp 23566 2499 23627
intro 23628
mp 23591 23616 23629
intro 23630
dne 23631
intro 23632
intro 23633
gen 23634
mp 23569 2499 23635
= 8 23557
imp 23637 89
all 23638
imp 23639 89
spec 16983 1 16984
spec 18664 22849 23641
mp 121 23642 2499
spec 345 1 2499
spec 344 6 23644
mp 23584 23645 23588
mp 23640 23643 23646
mp 23573 23636 23647
intro 23648
mp 23576 23590 23649
intro 23650
mp 23579 23580 23651
intro 23652
intro 23653
mp 121 2499 2499
intro 23655
intro 23656
mp 359 2499 23657
intro 23658
dne 23659
mp 121 23654 23660
intro 23661
mp 357 2499 2499
intro 23663
intro 23664
mp 359 2499 23665
intro 23666
dne 23667
mp 357 23662 23668
intro 23669
mp 360 2499 2499
intro 23671
intro 23672
mp 362 2499 23673
intro 23674
dne 23675
mp 360 23670 23676
intro 23677
mp 362 2499 17154
intro 23679
dne 23680
mp 315 23678 23681
intro 23682
mp 363 23683 2499
mp 23556 2499 23684
intro 23685
gen 23686
mp 365 2499 23687
intro 23688
dne 23689
intro 23690
gen 23691
mp 23487 23540 23692
gen 23693
mp 368 23474 23694
intro 23695
+ 19178 1
= 23697 69
imp 23698 89
all 23699
imp 23700 89
= 25 19178
imp 23702 89
all 23703
imp 23704 89
= 113 19944
imp 23706 89
all 23707
imp 23708 89
+ 19944 1
= 23710 5
imp 23711 89
all 23712
imp 23713 89
imp 23714 121
imp 23709 23715
spec 18665 9237 18666
spec 23716 59 23717
= 5 9237
spec 18516 9237 18517
= 1 19178
refl 9237
law 23722
subst 23721 9237 5 19196 23723
mp 23719 23720 23724
mp 23705 23718 23725
= 23710 148
imp 23727 89
all 23728
imp 23729 89
imp 315 23730
imp 6742 23731
= 147 5462
imp 23733 89
all 23734
imp 23735 89
imp 108 23736
imp 6797 23737
all 23738
= 7361 112
imp 23740 89
all 23741
imp 23742 89
+ 5464 1
= 23744 148
imp 23745 89
all 23746
imp 23747 89
imp 108 23748
imp 23743 23749
all 23750
all 23751
spec 157 5 2499
spec 23752 5 23753
spec 23739 51 23754
spec 23732 1 23755
mp 2421 23756 17187
mp 315 23757 2499
mp 23701 23726 23758
intro 23759
gen 23760
gen 23761
mp 346 23696 23762
intro 23763
+ 21626 1
= 23765 21624
imp 23766 89
all 23767
imp 23768 89
= 11565 18
imp 23770 89
all 23771
imp 23772 89
imp 23773 18662
all 23774
spec 166 5 2499
spec 23775 1 23776
spec 164 51 23777
= 169 21624
imp 23779 89
all 23780
imp 23781 89
= 23765 168
imp 23783 89
all 23784
imp 23785 89
+ 20087 1
= 23787 369
imp 23788 89
all 23789
imp 23790 89
= 23787 5
imp 23792 89
all 23793
imp 23794 89
imp 14709 23795
imp 23791 23796
+ 19333 1
= 23798 17
imp 23799 89
all 23800
imp 23801 89
= 23798 5
imp 23803 89
all 23804
imp 23805 89
imp 108 23806
imp 23802 23807
all 23808
spec 125 21624 2499
spec 23809 6 23810
spec 23797 21652 23811
= 21624 6
imp 21628 23795
spec 110 21624 2499
spec 23814 6 23815
subst 23423 6 11127 21641 23425
subst 21628 11127 6 23817 21625
mp 23813 23816 23818
mp 23786 23812 23819
= 7 21624
imp 23821 89
all 23822
imp 23823 89
= 736 168
imp 23825 89
all 23826
imp 23827 89
imp 186 14709
imp 23828 23829
spec 14714 193 14715
spec 23830 21652 23831
mp 173 23832 2499
= 193 21652
imp 21651 186
spec 110 193 2499
spec 23835 21652 23836
subst 21655 21652 302 21654 21669
subst 21651 302 21652 23838 21671
mp 23834 23837 23839
mp 23824 23833 23840
mp 23782 23820 23841
mp 23769 23778 23842
intro 23843
gen 23844
gen 23845
mp 339 23764 23846
intro 23847
= 6533 419
imp 23849 89
all 23850
imp 23851 89
* 112 64
= 23853 69
spec 23850 64 2499
* 127 9395
= 23856 1
* 324 5
* 5462 17
= 23859 5506
refl 23858
law 23861
subst 23860 324 17 2499 23862
= 1 23859
spec 6550 1 6551
spec 19989 5 23865
subst 23864 23858 23853 23866 23862
subst 23857 23858 69 23863 23867
mp 23854 23855 23868
intro 23869
mp 23852 2499 23870
intro 23871
gen 23872
mp 327 2499 23873
intro 23874
dne 23875
intro 23876
gen 23877
gen 23878
gen 23879
mp 336 23848 23880
intro 23881
+ 21189 1
= 23883 69
imp 23884 89
all 23885
imp 23886 89
= 302 21189
imp 23888 89
all 23889
imp 23890 89
= 23883 5
imp 23892 89
all 23893
imp 23894 89
imp 23895 315
imp 23891 23896
spec 23521 21189 23522
spec 23897 59 23898
= 51 21189
= 51 1
imp 23901 315
spec 110 51 2499
spec 23902 21189 23903
= 1 21189
refl 21189
law 23906
subst 23905 21189 51 21204 23907
mp 23900 23904 23908
mp 23891 23899 23909
= 23883 148
imp 23911 89
all 23912
imp 23913 89
imp 315 23914
imp 564 23915
= 18722 5462
imp 23917 89
all 23918
imp 23919 89
imp 108 23920
imp 430 23921
all 23922
spec 18737 5 18738
spec 23923 51 23924
spec 23916 1 23925
mp 311 23926 2499
mp 315 23927 2499
mp 23887 23910 23928
intro 23929
intro 23930
gen 23931
gen 23932
mp 323 23882 23933
intro 23934
imp 97 306
spec 175 0 2499
spec 23936 1 23937
mp 97 23938 7073
gen 23939
mp 307 23935 23940
intro 23941
= 51 240
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
imp 238 23947
imp 23948 89
= 51 259
imp 23950 89
all 23951
imp 23952 89
imp 23953 89
imp 257 23954
imp 23955 89
= 51 278
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
imp 276 23961
imp 23962 89
imp 23956 23963
imp 251 23964
all 23965
all 23966
imp 23949 89
imp 23967 23968
imp 23969 89
imp 23970 89
imp 23949 23971
imp 23972 89
imp 23973 89
all 23974
imp 23975 89
spec 299 51 2499
s 21189
= 232 23978
imp 23979 89
all 23980
imp 23981 89
* 1 23978
+ 23983 51
= 51 23984
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
imp 23982 23989
imp 23990 89
* 168 51
s 23992
= 7 23993
imp 23994 89
all 23995
imp 23996 89
* 1 23993
+ 23998 5
= 51 23999
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
imp 23997 24004
imp 24005 89
* 270 51
s 24007
= 269 24008
imp 24009 89
all 24010
imp 24011 89
* 1 24008
+ 24013 267
= 51 24014
imp 24015 89
all 24016
imp 24017 89
imp 24018 89
imp 24012 24019
imp 24020 89
imp 24006 24021
imp 251 24022
all 24023
all 24024
imp 23991 89
imp 24025 24026
imp 24027 89
imp 24028 89
imp 23991 24029
imp 24030 89
spec 23974 51 2499
+ 231 0
= 24033 23978
spec 23980 0 2499
= 24033 1
+ 51 51
= 1 23978
= 23978 1
= 1 24037
= 24037 1
+ 51 0
s 24042
= 24043 193
refl 24043
law 24045
subst 24044 24042 51 8818 24046
addS 51 0
law 24048
subst 24041 24043 231 24047 24049
refl 24037
law 24051
subst 24040 24037 231 24050 24052
= 23978 193
refl 23978
law 24055
subst 24054 21189 51 21204 24056
subst 24039 231 24037 24053 24057
subst 24038 23978 24037 24058 24056
+ 24037 0
add0 24037
law 24061
= 24033 21657
refl 24033
law 24064
subst 24063 231 24037 24053 24065
subst 24036 24060 24037 24062 24066
subst 24036 24037 23978 24059 24067
mp 24034 24035 24068
intro 24069
mp 23982 2499 24070
* 0 23978
+ 24072 51
= 51 24073
spec 23986 0 2499
= 1 24073
= 24073 1
+ 0 51
spec 3 51 2499
= 24073 21652
= 24072 1
* 0 24037
spec 49 24037 2499
= 24072 48
refl 24072
law 24085
subst 24084 23978 24037 24058 24086
subst 24081 24082 0 24083 24087
refl 24073
law 24089
subst 24080 24072 0 24088 24090
subst 24077 24078 51 24079 24091
subst 24076 24073 51 24092 24090
mp 24074 24075 24093
intro 24094
mp 23988 24071 24095
intro 24096
mp 23991 2499 24097
mp 24025 2499 17236
mp 23991 24099 24097
intro 24100
mp 24028 24098 24101
intro 24102
mp 24031 24032 24103
intro 24104
mp 23976 23977 24105
intro 24106
mp 301 23942 24107
intro 24108
imp 117 89
= 221 220
* 112 193
= 220 24112
imp 24113 8011
imp 1770 24114
= 24112 221
= 112 5
imp 24116 24117
imp 18662 24118
all 24119
spec 226 5 2499
spec 24120 17 24121
spec 24115 1 24122
imp 23548 434
spec 206 17 2499
spec 24124 5 24125
mp 24110 24126 2499
mp 446 24123 24127
* 112 6
= 1 24129
refl 220
law 24131
subst 24130 220 221 2499 24132
mp 24111 24128 24133
subst 8596 5 17 24134 8796
mp 37 2499 24135
intro 24136
= 24112 220
imp 24138 2500
imp 132 24139
* 127 193
= 24141 221
= 127 5
imp 24142 24143
imp 16980 24144
all 24145
spec 226 17 2499
spec 24146 5 24147
spec 24140 1 24148
mp 117 24149 2499
mp 222 24150 2499
mp 37 2499 24151
intro 24152
mp 24110 24137 24153
intro 24154
dne 24155
intro 24156
gen 24157
gen 24158
gen 24159
mp 230 24109 24160
intro 24161
= 22849 0
= 127 128
= 1 9073
refl 8992
law 24166
subst 24165 8992 112 20094 24167
subst 24164 0 1 7112 24168
subst 9387 113 17 2499 24169
intro 24170
= 23419 0
= 12803 0
imp 24173 191
spec 218 64 2499
spec 24174 1 24175
+ 9395 5
= 24177 1
= 1 23557
mulS 1 5
law 24180
refl 22849
law 24182
subst 24179 22849 23419 24181 24183
subst 24178 22849 0 2499 24184
mp 24172 24176 24185
mp 191 24171 24186
intro 24187
+ 24129 22849
+ 24129 0
= 24189 24190
+ 1 23557
= 24192 21657
= 23557 0
imp 24193 24194
+ 1 23562
= 24196 13
= 23562 5
imp 24197 24198
all 24199
spec 46 22849 2499
spec 24200 0 24201
spec 24195 24129 24202
* 127 168
+ 24204 23557
= 24205 1
* 113 6
* 11564 168
= 24208 1
* 17 6
* 112 168
= 24211 1
+ 24204 0
= 1 24213
add0 24129
law 24215
refl 24190
law 24217
subst 24214 24190 24129 24216 24218
= 1 24204
refl 24129
law 24221
subst 24220 24129 24210 2499 24222
subst 24212 24129 24190 24219 24223
* 1 168
= 24208 24225
refl 24207
law 24227
subst 24226 113 17 2499 24228
subst 24209 24210 24190 24224 24229
+ 12063 112
+ 64 24231
+ 1 24232
= 1 24208
* 16990 11127
+ 5 127
* 24236 21608
= 24237 1
+ 1 64
+ 24239 24231
+ 21883 1
+ 5 12803
= 24241 24242
spec 22 64 19125
spec 24243 24231 24244
* 1 11127
* 112 11127
+ 24246 24247
* 5 21608
* 127 21608
+ 24249 24250
= 24251 1
+ 24239 24247
+ 21883 24250
= 24254 24241
= 24250 1
+ 112 12063
spec 19551 12063 19552
+ 19944 148
* 127 51
+ 24260 146
= 24261 1
+ 112 148
+ 127 146
= 24264 128
refl 24263
law 24266
subst 24265 148 12063 20464 24267
= 24261 22193
spec 53 112 2499
refl 24259
law 24271
subst 24269 19944 112 24270 24272
subst 24262 24263 24257 24268 24273
* 127 302
+ 24260 6533
= 24275 24276
spec 21961 51 21962
spec 24277 5 24278
subst 24256 24259 24257 24274 24279
subst 24256 24257 24231 24258 24280
refl 24253
law 24282
subst 24255 24247 24231 24281 24283
+ 1 24250
= 24251 24285
= 24249 1
+ 52 64
+ 9237 9395
+ 1 9395
= 24289 24290
refl 24288
law 24292
subst 24291 52 1 9240 24293
spec 19238 5 19239
subst 24287 24288 24239 24294 24295
refl 24248
law 24297
subst 24286 24246 24239 24296 24298
subst 24252 24253 24240 24284 24299
* 24236 1
+ 59 6533
= 24301 24302
spec 79 112 19249
spec 24303 11127 24304
subst 24238 24248 24240 24300 24305
subst 24238 24240 24233 24245 24306
* 16990 6
* 24236 168
= 24309 24301
refl 24308
law 24311
subst 24310 6 11127 21641 24312
spec 19551 1 19552
subst 24226 113 16990 24314 24228
subst 24209 24308 24235 24313 24315
subst 24209 24235 24233 24307 24316
subst 24234 24207 24233 24317 24228
+ 24231 24239
+ 12102 127
+ 24320 21883
= 24321 1
+ 64 112
+ 1 24323
+ 12063 24324
+ 9395 127
+ 5 24326
+ 12102 24327
= 24328 1
+ 12063 24323
+ 1 24330
+ 12102 24326
+ 5 24332
= 24333 8
+ 12102 12803
+ 9395 21067
= 24335 24336
spec 22085 64 22086
spec 24337 112 24338
refl 24331
law 24340
subst 24334 24330 24232 24339 24341
spec 22085 1 22086
spec 21069 24323 24343
subst 24329 24331 24233 24342 24344
+ 112 24239
+ 12063 24346
+ 127 21883
+ 12102 24348
= 24349 21067
= 24348 1
+ 112 64
+ 1 24352
+ 127 9395
+ 5 24354
= 24355 8
spec 19551 64 19552
refl 24353
law 24358
subst 24356 24352 24323 24357 24359
spec 19572 64 19573
subst 24351 24353 24324 24360 24361
refl 24347
law 24363
subst 24350 24346 24324 24362 24364
+ 24320 1
+ 12102 128
= 24366 24367
+ 6527 5
+ 24369 1
= 24370 22081
all 24371
spec 23 12063 2499
spec 24372 112 24373
spec 24368 24239 24374
subst 24322 24347 24325 24365 24375
subst 24322 24325 24233 24345 24376
+ 24231 22849
+ 24320 23557
= 24379 24366
= 23557 1
= 23557 59
subst 24382 6 11127 21641 24183
subst 24381 24246 24239 24296 24383
refl 24378
law 24385
subst 24380 22849 24239 24384 24386
= 24205 24192
= 24204 1
= 24204 6533
subst 24390 6 11127 21641 24222
subst 24389 24247 24231 24281 24391
refl 24189
law 24393
subst 24388 24129 24231 24392 24394
subst 24206 24378 24319 24387 24395
subst 24206 24319 24233 24377 24396
subst 24206 24233 24207 24318 24397
subst 24206 24207 24190 24230 24398
mp 24191 24203 24399
mp 24163 24188 24400
mp 2500 2499 24401
intro 24402
gen 24403
mp 116 2499 24404
intro 24405
dne 24406
intro 24407
intro 24408
gen 24409
gen 24410
gen 24411
mp 227 24162 24412
intro 24413
+ 5 193
= 24415 0
= 193 0
imp 24416 24417
imp 217 24418
all 24419
= 21657 0
imp 24421 890
ind 217
mp 24422 24423 15521
= 9 0
nz 8
law 24426
s 18
= 24428 1
+ 17 6
= 1 24430
addS 5 1
law 24432
refl 24415
law 24434
subst 24431 24415 9 24433 24435
subst 24429 24415 0 2499 24436
mp 24425 24427 24437
intro 24438
dne 24439
intro 24440
intro 24441
gen 24442
mp 24420 24424 24443
gen 24444
mp 219 24414 24445
intro 24446
spec 16147 1 16148
mp 108 24448 2499
mp 187 24449 2499
mp 186 15527 24450
mp 204 24451 2499
mp 2416 15523 24452
intro 24453
dne 24454
intro 24455
intro 24456
gen 24457
gen 24458
mp 215 24447 24459
intro 24460
spec 1763 1 2499
= 8113 1
= 1 133
refl 135
law 24465
subst 24464 135 17 2499 24466
subst 2792 17 135 24467 2794
= 8113 128
+ 51 16990
+ 112 193
+ 127 6
= 1 24472
= 24472 1
+ 112 302
+ 127 11127
= 24476 1
+ 51 113
+ 51 11564
= 24479 302
refl 24478
law 24481
subst 24480 113 16990 24314 24482
+ 127 302
+ 51 128
= 24484 24485
spec 19563 51 19564
spec 24486 1 24487
subst 24477 24478 24470 24483 24488
= 24472 128
refl 24471
law 24491
subst 24490 193 302 21671 24492
subst 24474 24475 24470 24489 24493
subst 24473 24471 24470 24494 24492
+ 19899 1
+ 19311 5
= 24497 1
+ 19311 1
= 24499 24485
spec 11131 112 11132
spec 24500 1 24501
subst 24498 24478 24470 24483 24502
= 8113 13
refl 736
law 24505
subst 24504 369 19899 20104 24506
subst 24463 24496 24470 24503 24507
subst 24463 24470 24471 24495 24508
subst 24469 193 5 22403 24509
subst 24463 135 17 24468 24510
mp 1728 24462 24511
intro 24512
mp 1765 2499 24513
intro 24514
gen 24515
mp 196 7125 24516
intro 24517
dne 24518
mp 1731 2499 24519
intro 24520
= 112 113
= 1 8992
refl 8984
law 24524
subst 24523 8984 17 22031 24525
subst 24522 0 1 7112 24526
subst 8013 25 5 2499 24527
mp 37 2499 24528
intro 24529
dne 24530
mp 1731 2499 24531
intro 24532
mp 192 24521 24533
intro 24534
dne 24535
mp 1731 2499 24536
intro 24537
gen 24538
mp 107 2499 24539
intro 24540
dne 24541
intro 24542
intro 24543
gen 24544
gen 24545
mp 211 24461 24546
intro 24547
imp 1314 7939
all 24549
imp 206 24550
all 24551
imp 97 89
imp 24553 7042
all 24554
ind 206
mp 97 2499 7073
intro 24557
dne 24558
intro 24559
gen 24560
mp 24555 24556 24561
spec 175 1 2499
spec 174 17 24563
spec 24124 1 2499
= 633 6
imp 24566 89
all 24567
imp 24568 89
imp 706 24569
spec 175 17 2499
spec 24570 1 24571
mp 121 24572 2499
subst 8018 193 5 22403 24573
mp 1731 2499 24574
intro 24575
mp 358 24565 24576
mp 350 24564 24577
subst 23544 193 5 22403 24578
mp 6930 2499 24579
intro 24580
gen 24581
mp 196 7125 24582
intro 24583
dne 24584
mp 7939 2499 24585
intro 24586
spec 97 6 2499
subst 7971 0 1 7112 24588
mp 7939 2499 24589
intro 24590
mp 192 24587 24591
intro 24592
dne 24593
intro 24594
gen 24595
intro 24596
gen 24597
mp 24552 24562 24598
mp 207 24548 24599
intro 24600
imp 24417 89
= 6 193
imp 24603 89
all 24604
imp 24605 89
imp 24602 24606
imp 198 24607
all 24608
imp 890 89
= 0 193
imp 24611 89
all 24612
imp 24613 89
imp 24610 24614
ind 198
mp 890 2499 7076
intro 24617
dne 24618
intro 24619
mp 24615 24616 24620
= 193 193
spec 24604 1 2499
refl 193
law 24624
mp 24622 24623 24625
intro 24626
intro 24627
intro 24628
gen 24629
mp 24609 24621 24630
mp 199 24601 24631
intro 24632
spec 110 1 2499
spec 109 5 24634
subst 8596 5 1 2499 8796
mp 7109 24635 24636
mp 204 15528 24637
mp 2416 15523 24638
intro 24639
intro 24640
gen 24641
gen 24642
mp 190 24633 24643
intro 24644
nz 1
law 24646
= 24415 8982
+ 1 6
= 24649 21657
= 6 0
imp 24650 24651
+ 1 168
= 24653 13
= 168 5
imp 24654 24655
all 24656
spec 46 193 2499
spec 24657 0 24658
spec 24652 5 24659
= 24430 1
= 1 8984
refl 8982
law 24663
subst 24662 8982 5 9232 24664
subst 21607 5 8982 24665 2499
+ 17 11127
= 24667 1
+ 17 302
= 24669 21617
spec 19406 51 19407
spec 24670 1 24671
subst 24668 11129 21604 21615 24672
= 24430 25
subst 24674 193 302 21671 24435
subst 24661 20557 21604 24673 24675
subst 24661 21604 7 21646 24676
subst 24661 7 8982 24666 24677
mp 24648 24660 24678
mp 24417 24647 24679
mp 89 2499 24680
intro 24681
gen 24682
mp 179 2499 24683
intro 24684
dne 24685
intro 24686
gen 24687
mp 182 24645 24688
intro 24689
spec 23826 1 2499
+ 369 5
= 24692 193
= 1 135
refl 25
law 24695
subst 24694 25 5 2499 24696
subst 8596 5 25 24697 8796
= 24692 1
+ 51 42
s 25
s 135
= 1 24702
= 24702 1
+ 42 51
+ 5 112
+ 24706 51
= 24707 1
+ 1 21608
spec 20558 17 20560
+ 1 21626
+ 5 20087
= 24712 8
refl 24711
law 24714
subst 24713 21626 21608 22026 24715
+ 24706 1
= 24717 19404
spec 22 17 19125
spec 24718 51 24719
subst 24708 24711 24709 24716 24720
subst 24708 24709 24700 24710 24721
s 42
= 1 24707
+ 42 0
s 24725
+ 24706 0
s 24727
= 24728 193
add0 42
law 24730
refl 24726
law 24732
subst 24729 24725 42 24731 24733
addS 42 0
law 24735
subst 24708 24726 24723 24734 24736
refl 24705
law 24738
subst 24724 24705 24723 24737 24739
= 24702 193
spec 16991 1 16992
refl 24701
law 24743
subst 24741 25 42 24742 24744
subst 24704 24723 24705 24740 24745
subst 24704 24705 24700 24722 24746
subst 24703 24701 24700 24747 24744
+ 19899 5
= 24749 1
+ 51 135
= 24751 302
refl 21617
law 24753
subst 24752 25 42 24742 24754
= 24496 24478
spec 11131 17 11132
spec 24756 1 24757
subst 24750 21617 24700 24755 24758
= 24692 13
refl 169
law 24761
subst 24760 168 21608 22041 24762
subst 24699 21616 24700 24759 24763
subst 24699 24700 24701 24748 24764
subst 24693 25 5 24698 24765
mp 170 24691 24766
intro 24767
mp 23828 2499 24768
intro 24769
gen 24770
mp 107 2499 24771
intro 24772
dne 24773
intro 24774
gen 24775
gen 24776
mp 176 24690 24777
intro 24778
spec 130 1 2499
+ 113 5
= 24781 18
= 11565 113
= 11564 112
imp 24783 24784
= 16686 8
= 16685 5
imp 24786 24787
all 24788
spec 40 113 2499
spec 24789 17 24790
spec 24785 5 24791
+ 11564 17
= 24793 1
+ 1 24706
+ 133 5
= 1 24796
= 24796 1
+ 17 127
+ 24799 5
= 24800 1
+ 5 16990
spec 32 112 19422
+ 17 11564
= 24804 25
refl 19404
law 24806
subst 24805 113 16990 24314 24807
+ 24799 1
+ 17 128
= 24809 24810
spec 19084 112 19085
spec 24811 1 24812
subst 24801 19404 24802 24808 24813
subst 24801 24802 24795 24803 24814
= 24796 13
spec 19551 5 19552
refl 159
law 24818
subst 24816 135 24706 24817 24819
subst 24798 24717 24795 24815 24820
subst 24797 159 24795 24821 24819
+ 16990 5
+ 24236 17
= 24824 1
+ 1 135
+ 5 133
= 24827 8
refl 24826
law 24829
subst 24828 135 24706 24817 24830
+ 24236 1
= 24832 19571
spec 22 112 19125
spec 24833 5 24834
subst 24825 24826 24795 24831 24835
= 24793 42
refl 24781
law 24838
subst 24837 113 16990 24314 24839
subst 24794 24823 24795 24836 24840
subst 24794 24795 159 24822 24841
subst 24794 159 18 2499 24842
mp 24782 24792 24843
mp 114 24780 24844
intro 24845
mp 132 2499 24846
intro 24847
gen 24848
mp 162 2499 24849
intro 24850
dne 24851
intro 24852
gen 24853
gen 24854
gen 24855
mp 167 24779 24856
intro 24857
+ 2826 1
= 24859 146
imp 24860 89
all 24861
imp 24862 89
+ 2828 1
= 24864 2826
imp 24865 89
all 24866
imp 24867 89
+ 12063 6533
+ 2826 24869
= 24870 146
spec 24866 24869 2499
+ 12102 64
+ 2828 24873
= 24874 9418
= 1 18982
refl 546
law 24877
subst 24876 546 127 2499 24878
subst 14032 127 546 24879 14171
* 18982 5
+ 12102 24881
+ 2828 24882
* 18982 1
= 24883 24884
= 1 11564
refl 113
law 24887
subst 24886 113 17 2499 24888
subst 2792 17 113 24889 2794
= 24883 1
+ 12063 6527
+ 5468 24892
+ 64 24893
* 546 113
* 18982 11564
= 1 24896
= 24896 1
+ 5 435
* 24899 16990
+ 17 583
* 24901 24236
= 24902 1
+ 64 12063
+ 5468 6527
+ 24904 24905
+ 9395 12102
+ 5444 5435
+ 24907 24908
= 24909 1
+ 12063 24905
+ 64 24911
+ 12102 24908
+ 9395 24913
= 24914 12803
+ 12102 19056
+ 5444 21067
= 24916 24917
spec 22085 5468 22086
spec 24918 6527 24919
refl 24912
law 24921
subst 24915 24911 24893 24920 24922
+ 24907 1
= 24924 24336
spec 13674 12063 13675
spec 24925 24905 24926
subst 24910 24912 24894 24923 24927
* 5 16990
* 435 16990
+ 24929 24930
* 17 24236
* 583 24236
+ 24932 24933
= 24934 1
+ 24904 24930
+ 24907 24933
= 24937 24924
= 24933 1
+ 5453 2826
+ 2831 2828
= 24941 1
+ 5468 2826
+ 5444 2828
= 24944 19056
refl 24943
law 24946
subst 24945 2826 6527 6556 24947
+ 1 2828
= 24941 24949
refl 24940
law 24951
subst 24950 5453 5468 12596 24952
subst 24942 24943 24905 24948 24953
* 583 8
+ 2831 6535
= 24955 24956
spec 12667 1 12668
spec 24957 112 24958
subst 24939 24940 24905 24954 24959
refl 24936
law 24961
subst 24938 24930 24905 24960 24962
+ 1 24933
= 24934 24964
= 24932 1
+ 59 12063
+ 69 12102
= 24968 21905
refl 24967
law 24970
subst 24969 59 64 12816 24971
spec 72 112 13206
subst 24966 24967 24904 24972 24973
refl 24931
law 24975
subst 24965 24929 24904 24974 24976
subst 24935 24936 24906 24963 24977
* 24901 1
+ 70 6535
= 24979 24980
spec 12850 435 12851
spec 24981 16990 24982
subst 24903 24931 24906 24978 24983
subst 24903 24906 24894 24928 24984
* 24899 113
* 24901 11564
= 24987 24979
refl 24986
law 24989
subst 24988 113 16990 24314 24990
* 1 11564
= 24896 24992
spec 11232 5 11233
refl 24895
law 24995
subst 24993 546 24899 24994 24996
subst 24898 24986 24900 24991 24997
subst 24898 24900 24894 24985 24998
subst 24897 24895 24894 24999 24996
+ 5468 12063
+ 64 25001
+ 6527 25002
+ 5444 12102
+ 9395 25004
+ 5435 25005
= 25006 1
+ 6527 25001
+ 64 25008
+ 5435 25004
+ 9395 25010
= 25011 12803
= 25010 1
+ 6527 12063
+ 5468 25014
+ 5435 12102
+ 5444 25016
= 25017 19056
+ 5435 1
+ 1 5435
= 25019 25020
spec 15 6527 2499
spec 25021 12063 25022
refl 25015
law 25024
subst 25018 25014 24892 25023 25025
+ 5435 19056
+ 5444 25019
= 25027 25028
+ 5441 8
+ 5441 1
+ 5 25031
= 25030 25032
all 25033
spec 34 6527 2499
spec 25034 5468 25035
spec 25029 12063 25036
subst 25013 25015 24893 25026 25037
refl 25009
law 25039
subst 25012 25008 24893 25038 25040
+ 5435 12803
+ 9395 25019
= 25042 25043
spec 25034 64 25035
spec 25044 25001 25045
subst 25007 25009 24894 25041 25046
* 546 1
+ 12063 25048
+ 6527 25049
+ 5435 24882
= 25051 25019
= 24882 1
+ 64 5468
+ 12063 25054
+ 9395 5444
+ 12102 25056
= 25057 1
+ 12063 5468
+ 64 25059
+ 12102 5444
+ 9395 25061
= 25062 12803
spec 21906 5468 21907
refl 25060
law 25065
subst 25063 25059 25001 25064 25066
spec 24337 5468 24338
subst 25058 25060 25002 25067 25068
= 24882 21067
= 24881 1
* 24899 1
* 24901 5
= 25073 1
+ 59 5453
+ 69 2831
= 25076 1
+ 64 5453
+ 9395 2831
= 25079 12803
refl 25078
law 25081
subst 25080 5453 5468 12596 25082
= 25076 13220
refl 25075
law 25085
subst 25084 59 64 12816 25086
subst 25077 25078 25054 25083 25087
spec 24981 1 24982
subst 25074 25075 25054 25088 25089
= 24881 64
refl 25048
law 25092
subst 25091 546 24899 24994 25093
subst 25071 25072 25054 25090 25094
refl 25049
law 25096
subst 25070 25048 25054 25095 25097
subst 25053 25055 25002 25069 25098
refl 25050
law 25100
subst 25052 25049 25002 25099 25101
+ 1 24882
= 24883 25103
+ 2826 25049
refl 25105
law 25106
subst 25104 2826 6527 6556 25107
subst 24891 25050 25003 25102 25108
subst 24891 25003 24894 25047 25109
subst 24891 24894 24895 25000 25110
subst 24885 113 17 24890 25111
subst 24875 546 127 24880 25112
mp 24871 24872 25113
intro 25114
mp 24868 2499 25115
intro 25116
gen 25117
mp 116 2499 25118
intro 25119
dne 25120
mp 24863 2499 25121
intro 25122
gen 25123
mp 131 2499 25124
intro 25125
dne 25126
intro 25127
intro 25128
gen 25129
gen 25130
gen 25131
gen 25132
mp 158 24858 25133
intro 25134
+ 1033 1
= 25136 133
imp 25137 89
all 25138
imp 25139 89
+ 7590 1
= 25141 1033
imp 25142 89
all 25143
imp 25144 89
+ 1033 8
= 25146 133
spec 25143 8 2499
+ 7590 18
= 25149 16990
+ 18982 1
= 25149 25151
= 25149 1
+ 112 435
+ 5 25154
+ 1 25155
+ 546 113
+ 18982 11564
= 1 25158
= 25158 1
+ 24899 16990
+ 24901 24236
= 25162 1
+ 1 25154
+ 5 25164
spec 32 25154 19422
+ 435 16990
+ 5 25167
+ 583 24236
+ 17 25169
= 25170 25
= 25169 1
+ 1 1033
+ 5 7590
= 25174 8
spec 11232 112 11233
refl 25173
law 25177
subst 25175 1033 25154 25176 25178
+ 583 8
+ 5 1104
= 25180 25181
spec 11093 1 11094
spec 25182 112 25183
subst 25172 25173 25164 25179 25184
refl 25168
law 25186
subst 25171 25167 25164 25185 25187
+ 24901 1
+ 17 1104
= 25189 25190
spec 19084 435 19085
spec 25191 16990 25192
subst 25163 25168 25165 25188 25193
subst 25163 25165 25156 25166 25194
+ 24899 113
+ 24901 11564
= 25197 25189
refl 25196
law 25199
subst 25198 113 16990 24314 25200
+ 1 11564
= 25158 25202
refl 25157
law 25204
subst 25203 546 24899 24994 25205
subst 25160 25196 25161 25201 25206
subst 25160 25161 25156 25195 25207
subst 25159 25157 25156 25208 25205
+ 25154 13
+ 127 583
+ 25211 19134
= 25212 1
+ 1 24899
+ 112 25214
+ 5 24901
+ 127 25216
= 25217 1
+ 112 24899
+ 1 25219
+ 127 24901
+ 5 25221
= 25222 8
+ 127 25
= 25224 24810
spec 19563 5 19564
spec 25225 435 25226
refl 25220
law 25228
subst 25223 25219 25155 25227 25229
spec 19572 24899 19573
subst 25218 25220 25156 25230 25231
+ 435 13
+ 112 25233
+ 583 19134
+ 127 25235
= 25236 128
= 25235 1
+ 1 546
+ 5 18982
= 25240 8
refl 25239
law 25242
subst 25241 546 24899 24994 25243
spec 25182 5 25183
subst 25238 25239 25214 25244 25245
refl 25234
law 25247
subst 25237 25233 25214 25246 25248
+ 25211 1
+ 127 1104
= 25250 25251
+ 546 1
= 25253 19560
all 25254
spec 23 112 2499
spec 25255 435 25256
spec 25252 13 25257
subst 25213 25234 25215 25249 25258
subst 25213 25215 25156 25232 25259
+ 25154 8
+ 25211 18
= 25262 25250
refl 25261
law 25264
subst 25263 8 13 19364 25265
+ 1 18
= 25149 25267
refl 25146
law 25269
subst 25268 1033 25154 25176 25270
subst 25153 25261 25210 25266 25271
subst 25153 25210 25156 25260 25272
subst 25153 25156 25157 25209 25273
subst 25152 113 17 24890 25274
subst 25150 546 127 24880 25275
mp 25147 25148 25276
intro 25277
mp 25145 2499 25278
intro 25279
gen 25280
mp 116 2499 25281
intro 25282
dne 25283
mp 25140 2499 25284
intro 25285
gen 25286
mp 131 2499 25287
intro 25288
dne 25289
intro 25290
intro 25291
gen 25292
gen 25293
gen 25294
gen 25295
mp 145 25135 25296
intro 25297
= 11566 17
spec 23741 8 2499
+ 435 18
= 25301 1
= 25301 13
= 1 16685
subst 25304 11564 112 2499 16814
subst 7511 112 11564 25305 7513
+ 1 24236
+ 16685 5
= 1 25308
= 25308 1
+ 16987 5
= 25311 1
+ 5 14147
spec 32 127 19422
+ 17 546
= 25315 25
spec 13654 1 13655
refl 19571
law 25318
subst 25316 128 14147 25317 25319
+ 16987 1
+ 17 7361
= 25321 25322
spec 19084 127 19085
spec 25323 1 25324
subst 25312 19571 25313 25320 25325
subst 25312 25313 25307 25314 25326
= 25308 13
spec 13654 5 13655
refl 11565
law 25330
subst 25328 11564 24236 25329 25331
subst 25310 24832 25307 25327 25332
subst 25309 11565 25307 25333 25331
+ 127 13
+ 435 19134
= 25336 1
+ 5 16685
= 25338 8
refl 25202
law 25340
subst 25339 11564 24236 25329 25341
all 25182
spec 34 127 2499
spec 25343 1 25344
spec 19562 5 25345
subst 25337 25202 25307 25342 25346
= 25301 7361
refl 11566
law 25349
subst 25348 8 13 19364 25350
subst 25302 25335 25307 25347 25351
subst 25302 25307 11565 25334 25352
subst 25303 11564 112 25306 25353
subst 25302 113 17 24890 25354
mp 25299 25300 25355
intro 25356
mp 23743 2499 25357
intro 25358
gen 25359
mp 116 2499 25360
intro 25361
dne 25362
mp 18662 2499 25363
intro 25364
gen 25365
mp 116 2499 25366
intro 25367
dne 25368
intro 25369
intro 25370
gen 25371
gen 25372
gen 25373
mp 126 25298 25374
intro 25375
= 8982 1
spec 106 0 2499
= 8984 1
subst 25379 5 1 2499 9232
mp 25377 25378 25380
intro 25381
intro 25382
gen 25383
gen 25384
mp 111 25376 25385
intro 25386
= 21652 193
spec 100 51 2499
= 1 6
subst 25390 193 302 21671 24625
subst 21656 302 193 25391 21654
mp 25388 25389 25392
intro 25393
gen 25394
mp 103 25387 25395
intro 25396
spec 95 1 2499
spec 3 1 2499
mp 3 25398 25399
intro 25400
gen 25401
mp 98 25397 25402
intro 25403
= 21657 1
spec 90 0 2499
mp 25405 25406 21661
intro 25407
gen 25408
mp 93 25404 25409
intro 25410
* 69 193
* 17 221
= 25412 25413
imp 84 25414
all 25415
* 1 0
* 5 25417
= 1000 25418
ind 84
* 69 0
= 25421 1
* 5 0
* 17 0
= 25424 70
= 1 25423
mul0 1
law 25427
refl 25417
law 25429
subst 25426 25417 0 25428 25430
refl 25423
law 25432
subst 25425 0 25417 25431 25433
= 1 25424
mul0 5
law 25436
subst 25435 25423 0 25437 25433
subst 2747 25423 25418 25434 25438
mul0 59
law 25440
subst 25422 0 25418 25439 25441
mp 25419 25420 25442
* 419 6
= 25444 1
+ 82 69
* 419 5
+ 25447 419
= 25448 1
+ 83 69
+ 22326 419
= 25451 1
+ 59 5
* 17 25453
+ 69 17
* 112 25455
= 25456 324
= 1 24210
mulS 5 1
law 25459
refl 221
law 25461
subst 25458 221 25453 25460 25462
refl 25454
law 25464
subst 25457 25453 221 25463 25465
= 1 25456
+ 69 1
* 112 25468
+ 22326 324
= 25469 25470
spec 19957 59 19958
spec 25471 5 25472
subst 25467 25454 25450 25473 25465
subst 25452 25454 25413 25466 25474
= 25448 21413
refl 25446
law 25477
subst 25476 82 83 2499 25478
subst 25449 25450 25413 25475 25479
mulS 69 1
law 25481
subst 25445 25446 25413 25480 25482
intro 25483
gen 25484
mp 25416 25443 25485
gen 25486
gen 25487
mp 87 25411 25488
intro 25489
* 10306 5
= 25491 1
* 1 18
* 5 10306
= 25494 1
+ 5506 64
+ 12063 9395
= 25497 1
+ 70 64
+ 148 9395
+ 148 1
= 25500 25501
spec 66 1 2499
spec 65 5 25503
refl 25499
law 25505
subst 25502 64 59 25504 25506
= 25497 24290
spec 65 17 25503
refl 25496
law 25510
subst 25508 5506 70 25509 25511
subst 25498 25499 77 25507 25512
* 5 113
+ 12063 59
= 25514 25515
spec 73 17 19224
spec 25516 5 25517
subst 25495 25496 77 25513 25518
* 10306 1
* 1 10306
= 25520 25521
spec 66 18 2499
spec 25522 1 25523
subst 25492 25493 77 25519 25524
gen 25525
gen 25526
gen 25527
mp 81 25490 25528
intro 25529
* 17 24415
+ 69 220
= 25531 25532
imp 72 25533
all 25534
* 5 21657
+ 59 25423
= 25536 25537
ind 72
* 17 8982
= 25540 1
= 69 1
+ 59 0
+ 69 0
= 25544 25468
refl 25543
law 25546
subst 25545 0 25423 25438 25547
= 1 25544
add0 59
law 25550
subst 25549 25543 59 25551 25547
subst 25542 25543 25537 25548 25552
= 25540 70
refl 25536
law 25555
subst 25554 21657 1 21661 25556
subst 25541 59 25537 25553 25557
mp 25538 25539 25558
* 112 24430
= 25560 1
* 17 9
* 112 24428
= 25563 1
+ 68 17
* 112 18
+ 25566 112
= 25567 1
+ 71 17
+ 419 148
+ 25570 112
= 25571 1
+ 70 17
+ 69 25573
+ 148 112
+ 419 25575
+ 419 1
= 25576 25577
mulS 17 1
law 25579
subst 24130 220 25573 25580 24132
refl 25574
law 25582
subst 25578 25573 220 25581 25583
+ 25570 1
+ 419 25501
= 25585 25586
+ 2126 5
+ 25588 1
+ 2126 8
= 25589 25590
all 25591
spec 23 69 2499
spec 25592 70 25593
spec 25587 17 25594
subst 25572 25574 25532 25584 25595
= 25567 16990
refl 25565
law 25598
subst 25597 68 71 2499 25599
subst 25568 25569 25532 25596 25600
mulS 17 8
law 25602
subst 25564 25565 25532 25601 25603
= 25560 324
refl 25531
law 25606
subst 25605 24415 9 24433 25607
subst 25561 25562 25532 25604 25608
intro 25609
gen 25610
mp 25535 25559 25611
gen 25612
gen 25613
mp 75 25530 25614
intro 25615
= 221 23185
imp 65 25617
all 25618
= 25417 48
ind 65
= 25423 1
* 0 5
= 1 25623
spec 49 1 2499
refl 48
law 25626
subst 25624 48 0 25625 25627
subst 25622 0 48 25628 25428
mp 25620 25621 25629
= 24210 1
= 25455 1
+ 64 5
= 1 16163
spec 62 1 2499
spec 61 5 25635
refl 23185
law 25637
subst 25634 23185 25633 25636 25638
= 25455 42
refl 25453
law 25641
subst 25640 59 64 2499 25642
subst 25632 25633 23185 25639 25643
subst 25631 25453 23185 25644 25460
intro 25645
gen 25646
mp 25619 25630 25647
gen 25648
mp 67 25616 25649
intro 25650
* 6 193
+ 221 193
= 25652 25653
imp 61 25654
all 25655
+ 25417 0
= 23308 25657
ind 61
= 23312 1
+ 25423 0
= 1 25661
add0 25417
law 25663
refl 25657
law 25665
subst 25662 25657 25417 25664 25666
subst 2747 25417 25657 25667 25431
subst 25660 0 25657 25668 23316
mp 25658 25659 25669
* 168 6
= 25671 1
+ 267 168
= 25673 1
+ 60 6
+ 69 5
+ 25676 168
= 25677 1
+ 60 5
s 25679
+ 25676 17
s 25681
= 25682 1
+ 25453 1
s 25684
+ 25455 5
s 25686
= 25687 1
+ 25453 193
+ 25455 6
= 25690 24649
refl 25689
law 25692
subst 25691 25453 221 25463 25693
= 1 25690
addS 25453 1
law 25696
subst 25695 25689 25685 25697 25693
subst 25688 25689 25653 25694 25698
= 25682 193
+ 25676 1
+ 25468 5
= 25701 25702
+ 516 1
+ 25577 5
= 25704 25705
all 25706
spec 29 59 2499
spec 25707 1 25708
spec 25703 5 25709
refl 25680
law 25711
subst 25700 25679 25684 25710 25712
subst 25683 25685 25653 25699 25713
addS 60 5
law 25715
subst 25678 25680 25653 25714 25716
= 25673 24653
subst 25718 58 60 2499 23432
subst 25674 25675 25653 25717 25719
mulS 6 1
law 25721
subst 25672 23430 25653 25720 25722
intro 25723
gen 25724
mp 25656 25670 25725
gen 25726
mp 63 25651 25727
intro 25728
* 51 193
= 25730 193
imp 56 25731
all 25732
* 51 0
= 25734 0
ind 56
mul0 51
law 25737
mp 25735 25736 25738
* 51 6
= 25740 1
+ 55 51
+ 233 51
= 25743 1
+ 55 0
s 25745
+ 233 0
s 25747
= 25748 1
s 55
= 234 193
refl 25750
law 25752
subst 25751 55 1 2499 25753
= 25748 193
add0 55
law 25756
refl 25746
law 25758
subst 25755 25745 55 25757 25759
subst 25749 25750 193 25754 25760
addS 55 0
law 25762
subst 25744 25746 193 25761 25763
mulS 51 1
law 25765
subst 25741 25742 193 25764 25766
intro 25767
gen 25768
mp 25733 25739 25769
mp 57 25729 25770
intro 25771
= 9237 1
+ 25417 1
+ 25423 5
= 25775 1
= 25775 13
refl 25774
law 25778
subst 25777 25417 0 25428 25779
subst 25776 2 1 25399 25780
mulS 1 0
law 25782
subst 25773 25774 1 25781 25783
gen 25784
mp 54 25772 25785
intro 25786
* 0 193
= 25788 0
imp 49 25789
all 25790
* 0 0
= 25792 0
ind 49
mul0 0
law 25795
mp 25793 25794 25796
* 0 6
= 25798 1
+ 48 0
+ 25623 0
= 25801 1
add0 48
law 25803
subst 25802 48 0 2499 25804
mulS 0 1
law 25806
subst 25799 25800 0 25805 25807
intro 25808
gen 25809
mp 25791 25797 25810
mp 50 25787 25811
intro 25812
= 113 25
imp 25814 2500
= 128 8
imp 25816 24143
all 25817
spec 40 17 2499
spec 25818 5 25819
spec 25815 1 25820
= 135 1
= 24706 1
spec 14 5 21653
subst 25823 13 8 25824 2499
subst 25822 42 8 25825 24742
mp 36 25821 25826
intro 25827
gen 25828
gen 25829
gen 25830
mp 47 25813 25831
intro 25832
+ 17 193
= 25834 24415
imp 25835 37
imp 38 25836
all 25837
= 8982 21657
imp 25839 104
ind 38
subst 25379 21657 1 21661 2499
subst 8644 8982 1 25842 24665
intro 25843
mp 25840 25841 25844
= 24701 9
inj 25 8
law 25847
+ 112 6
= 25849 1
subst 25850 24415 9 24433 2499
= 1 25849
addS 17 1
law 25853
refl 25834
law 25855
subst 25852 25834 24701 25854 25856
subst 24704 25834 9 25851 25857
mp 25846 25848 25858
mp 36 2499 25859
intro 25860
intro 25861
gen 25862
mp 25838 25845 25863
gen 25864
gen 25865
mp 41 25833 25866
intro 25867
+ 112 18
= 25869 1
+ 10306 5
= 25871 1
+ 19134 1
+ 17 112
+ 25874 1
= 25875 19818
spec 19084 17 19085
spec 25876 1 25877
= 25871 13
spec 16991 5 16992
refl 19
law 25881
subst 25879 18 19134 25880 25882
subst 25872 25873 31 25878 25883
= 1 25871
+ 10306 1
= 25886 19817
spec 11568 5 11569
spec 25887 1 25888
subst 25885 19 20 25889 25882
subst 25870 19 31 25884 25890
gen 25891
gen 25892
gen 25893
mp 35 25868 25894
intro 25895
+ 17 13
+ 135 17
= 1 25898
spec 11568 1 11569
spec 19083 5 25900
refl 26
law 25902
subst 25899 26 25897 25901 25903
= 25869 113
refl 20
law 25906
subst 25905 8 13 19364 25907
subst 25870 25897 26 25904 25908
subst 25872 20 26 25909 25889
gen 25910
gen 25911
gen 25912
mp 30 25896 25913
intro 25914
+ 18 193
+ 17 24415
= 25916 25917
imp 21 25918
all 25919
+ 8 0
+ 5 21657
= 25921 25922
ind 21
+ 18 0
= 25925 1
= 18 25
= 1 8982
refl 21657
law 25929
subst 25928 21657 1 21661 25930
subst 25927 1 21657 25931 8822
add0 8
law 25933
subst 25926 8 25922 25932 25934
mp 25923 25924 25935
+ 10306 6
= 25937 1
s 19
s 25871
= 25940 1
s 20
s 25869
= 25943 1
+ 17 9
+ 112 24428
= 25946 113
refl 25945
law 25948
subst 25947 9 24415 24436 25949
= 1 25946
addS 17 8
law 25952
subst 25951 25945 25942 25953 25949
subst 25944 25945 25917 25950 25954
= 25940 193
refl 25939
law 25957
subst 25956 19 20 2499 25958
subst 25941 25942 25917 25955 25959
addS 18 1
law 25961
subst 25938 25939 25917 25960 25962
intro 25963
gen 25964
mp 25920 25936 25965
gen 25966
gen 25967
mp 24 25915 25968
intro 25969
= 24415 21599
imp 14 25971
all 25972
= 21657 2
ind 14
= 1 15142
refl 2
law 25977
subst 25976 2 1 25399 25978
subst 25377 1 2 25979 21661
mp 25974 25975 25980
s 13
= 1 21602
spec 11 1 2499
spec 10 5 25984
subst 25983 21599 25982 25985 21673
= 24428 193
refl 9
law 25988
subst 25987 8 13 2499 25989
subst 24429 25982 21599 25986 25990
subst 24661 9 21599 25991 24433
intro 25992
gen 25993
mp 25973 25981 25994
gen 25995
mp 16 25970 25996
intro 25997
+ 6 193
s 24415
= 25999 26000
imp 10 26001
all 26002
+ 193 0
= 26004 21658
ind 10
+ 6 0
= 26007 1
subst 24603 1 21657 25931 24625
add0 193
law 26010
subst 26008 193 21658 26009 26011
mp 26005 26006 26012
+ 168 6
= 26014 1
s 7
s 21605
= 26017 1
s 9
s 24428
= 26020 193
refl 26019
law 26022
subst 26021 9 24415 24436 26023
= 26017 193
refl 26016
law 26026
subst 26025 7 9 2499 26027
subst 26018 26019 26000 26024 26028
addS 6 1
law 26030
subst 26015 26016 26000 26029 26031
intro 26032
gen 26033
mp 26003 26013 26034
gen 26035
mp 12 25998 26036
intro 26037
+ 0 193
= 26039 193
imp 3 26040
all 26041
+ 0 0
= 26043 0
ind 3
mp 26044 26045 8918
+ 0 6
= 26047 1
s 2
s 15142
= 26050 193
refl 26049
law 26052
subst 26051 2 1 2499 26053
addS 0 1
law 26055
subst 26048 26049 193 26054 26056
intro 26057
gen 26058
mp 26042 26046 26059
mp 4 26038 26060"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11 bodyOk))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n4) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n4)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n11) → False)) → False) → ((((n11 * n12) + n15) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ n3) + n15) = n4) → False)) → False) → (n13 = 0)) → ((((∀ n15 : Nat, (((n4 + n15) = n3) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n4 + n15) = n3) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n3) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n3) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n13) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)) → False)) → False) → False)) → False) → ((n5 = ((n12 * n13) * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n4) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n3) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n9)) → False)) → False) → False)) → False) → ((n5 * n7) = ((n6 * n8) * n9)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n6) + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n10) * n4))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n12) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n10)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n18))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n13 = 0) → (n14 = 0)) → ((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = n13) → False)) → False) → ((∀ n17 : Nat, (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n13) → False)) → False) → ((((n13 * n14) + n17) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n10) → False)) → False) → (n15 = 0)) → ((((∀ n17 : Nat, (((n10 + n17) = n10) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n10 + n17) = n10) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n15) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n16)) → False)) → False) → False)) → False) → ((n11 = ((n14 * n15) * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n6) * n4))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n6) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n6 + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n6 + n12) = n5) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n5) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n7 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n6)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n11) → False)) → False) → ((((n11 * n12) + n15) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = n6) → False)) → False) → (n13 = 0)) → ((((∀ n15 : Nat, (((n6 + n15) = n5) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n6 + n15) = n5) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n5) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n5) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n6) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n6) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n13) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n6) * n1))) + n14)) → False)) → False) → False)) → False) → ((n8 = ((n12 * n13) * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n7 = n8))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n4) + n10) = n2)) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n4))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n11)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n11)) ∧ (((n11 * n12) + n15) = n10))))) ∧ ((((∃ n15 : Nat, (((Nat.succ n3) + n15) = n4)) → (n13 = 0)) ∧ ((∃ n15 : Nat, ((n4 + n15) = n3)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n4 + n15) = n3) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n3)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n3) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n13) = n16))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)))) ∧ (n5 = ((n12 * n13) * n14)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n4))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)))))))) → ((((∃ n10 : Nat, (((Nat.succ n3) + n10) = n4)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n3) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n9)))) → ((n5 * n7) = ((n6 * n8) * n9)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n6) + n10) = n2)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n10) * n4))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n12) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n12)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n10))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n18))) + n13)))))))) ∧ ((((n13 = 0) → (n14 = 0)) ∧ ((∃ n17 : Nat, (((Nat.succ 0) + n17) = n13)) → (∃ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n13)) ∧ (((n13 * n14) + n17) = n12))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n10) + n17) = n10)) → (n15 = 0)) ∧ ((∃ n17 : Nat, ((n10 + n17) = n10)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n10 + n17) = n10) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n15) = n18))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n16)))) ∧ (n11 = ((n14 * n15) * n16)))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n9)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n6) * n4))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n5) + n12) = n6)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n6 + n12) = n5)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n6 + n12) = n5) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n5)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n7 = (n10 * n11)))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n6))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n11)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n11)) ∧ (((n11 * n12) + n15) = n10))))) ∧ ((((∃ n15 : Nat, (((Nat.succ n5) + n15) = n6)) → (n13 = 0)) ∧ ((∃ n15 : Nat, ((n6 + n15) = n5)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n6 + n15) = n5) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n5)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n5) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n6) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n6) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n13) = n16))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n6) * n1))) + n14)))) ∧ (n8 = ((n12 * n13) * n14)))))))))))) → (n7 = n8))))))))))))))))) :=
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
