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
  peanis_table% "v n4
v n0
+ 0 1
v n8
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
s 9
+ 10 1
v n10
= 11 12
imp 13 5
all 14
imp 15 5
v n1
s 17
+ 18 1
* 10 3
s 20
= 19 21
imp 22 5
all 23
imp 24 5
v n9
* 1 21
+ 27 17
= 26 28
imp 29 5
all 30
imp 31 5
imp 32 5
imp 25 33
imp 34 5
z
s 36
s 37
+ 38 1
* 37 17
s 40
= 39 41
imp 42 5
all 43
imp 44 5
* 1 41
+ 46 37
= 9 47
imp 48 5
all 49
imp 50 5
imp 51 5
imp 45 52
imp 53 5
v n19
= 11 55
imp 56 5
all 57
imp 58 5
v n3
* 10 60
s 61
= 19 62
imp 63 5
all 64
imp 65 5
* 1 62
+ 67 17
= 0 68
imp 69 5
all 70
imp 71 5
imp 72 5
imp 66 73
imp 74 5
* 10 17
s 76
+ 77 1
s 10
* 79 60
s 80
= 78 81
imp 82 5
all 83
imp 84 5
* 1 81
+ 86 76
= 0 87
imp 88 5
all 89
imp 90 5
imp 91 5
imp 85 92
imp 93 5
imp 75 94
imp 59 95
all 96
all 97
v n7
s 99
+ 100 1
v n17
s 102
* 103 17
s 104
= 101 105
imp 106 5
all 107
imp 108 5
* 1 105
+ 110 99
= 9 111
imp 112 5
all 113
imp 114 5
imp 115 5
imp 109 116
imp 117 5
imp 118 5
imp 98 119
imp 120 5
imp 121 5
imp 54 122
imp 123 5
imp 124 5
all 125
imp 126 5
imp 127 5
all 128
imp 129 5
v n11
s 131
= 11 132
imp 133 5
all 134
imp 135 5
imp 136 95
all 137
all 138
v n6
s 140
+ 141 1
s 26
s 143
* 144 17
s 145
= 142 146
imp 147 5
all 148
imp 149 5
* 1 146
+ 151 140
= 9 152
imp 153 5
all 154
imp 155 5
imp 156 5
imp 150 157
imp 158 5
imp 159 5
imp 139 160
imp 161 5
imp 162 5
imp 54 163
imp 164 5
imp 165 5
all 166
imp 167 5
imp 168 5
all 169
imp 170 5
= 60 36
= 9 36
imp 172 173
+ 37 1
= 175 0
imp 176 5
all 177
imp 178 5
v n5
= 19 180
imp 181 5
all 182
imp 183 5
* 0 60
+ 185 1
= 186 180
imp 187 5
imp 184 188
imp 189 5
imp 190 5
all 191
imp 192 5
imp 179 193
imp 194 5
imp 174 195
imp 196 5
= 101 99
imp 198 5
all 199
imp 200 5
= 17 36
imp 201 202
+ 99 1
= 204 99
imp 205 5
all 206
imp 207 5
+ 12 60
= 209 12
v n15
= 11 211
imp 212 5
all 213
imp 214 5
imp 215 95
all 216
all 217
s 180
+ 219 1
v n13
s 221
* 222 17
s 223
= 220 224
imp 225 5
all 226
imp 227 5
* 1 224
+ 229 180
= 9 230
imp 231 5
all 232
imp 233 5
imp 234 5
imp 228 235
imp 236 5
imp 237 5
imp 218 238
imp 239 5
imp 240 5
imp 54 241
imp 242 5
imp 243 5
all 244
imp 245 5
imp 246 5
all 247
imp 248 5
s 0
+ 250 1
= 251 224
imp 252 5
all 253
imp 254 5
+ 229 0
= 9 256
imp 257 5
all 258
imp 259 5
imp 260 5
imp 255 261
imp 262 5
imp 263 5
imp 218 264
imp 265 5
imp 266 5
imp 54 267
imp 268 5
imp 269 5
all 270
imp 271 5
imp 272 5
all 273
imp 274 5
= 11 3
imp 276 5
all 277
imp 278 5
imp 279 95
all 280
all 281
s 60
+ 283 1
* 141 17
s 285
= 284 286
imp 287 5
all 288
imp 289 5
* 1 286
+ 291 60
= 9 292
imp 293 5
all 294
imp 295 5
imp 296 5
imp 290 297
imp 298 5
imp 299 5
imp 282 300
imp 301 5
imp 302 5
imp 54 303
imp 304 5
imp 305 5
all 306
imp 307 5
imp 308 5
all 309
imp 310 5
* 17 1
* 312 180
= 313 9
imp 314 5
imp 311 315
imp 316 5
imp 317 5
imp 275 318
imp 319 5
imp 320 5
imp 249 321
imp 322 5
imp 323 5
imp 210 324
imp 325 5
imp 326 5
all 327
imp 328 5
imp 329 5
all 330
imp 331 5
imp 332 5
all 333
imp 334 5
imp 335 5
all 336
imp 337 5
imp 208 338
imp 339 5
imp 203 340
imp 341 5
v n16
* 100 343
s 344
= 19 345
imp 346 5
all 347
imp 348 5
* 1 345
+ 350 17
= 102 351
imp 352 5
all 353
imp 354 5
imp 355 5
imp 349 356
imp 357 5
* 9 17
* 359 1
= 180 360
imp 361 5
imp 358 362
imp 363 5
imp 364 5
imp 342 365
imp 366 5
imp 367 5
imp 197 368
imp 369 5
imp 370 5
imp 171 371
imp 372 5
imp 373 5
imp 130 374
imp 375 5
imp 376 5
all 377
imp 378 5
imp 379 5
all 380
imp 381 5
imp 382 5
all 383
imp 384 5
imp 385 5
all 386
imp 387 5
imp 388 5
all 389
imp 390 5
imp 35 391
imp 16 392
all 393
all 394
v n12
= 11 396
imp 397 5
all 398
imp 399 5
imp 400 95
all 401
all 402
s 12
* 404 17
s 405
= 284 406
imp 407 5
all 408
imp 409 5
* 1 406
+ 411 60
= 9 412
imp 413 5
all 414
imp 415 5
imp 416 5
imp 410 417
imp 418 5
imp 419 5
imp 403 420
imp 421 5
imp 422 5
imp 54 423
imp 424 5
imp 425 5
all 426
imp 427 5
imp 428 5
all 429
imp 430 5
= 175 41
imp 432 5
all 433
imp 434 5
+ 46 36
= 9 436
imp 437 5
all 438
imp 439 5
imp 440 5
imp 435 441
imp 442 5
= 220 286
imp 444 5
all 445
imp 446 5
+ 291 180
= 9 448
imp 449 5
all 450
imp 451 5
imp 452 5
imp 447 453
imp 454 5
= 19 99
imp 456 5
all 457
imp 458 5
* 283 0
s 460
= 11 461
imp 462 5
all 463
imp 464 5
* 1 461
+ 466 9
= 180 467
imp 468 5
all 469
imp 470 5
imp 471 5
imp 465 472
imp 473 5
* 219 221
s 475
= 11 476
imp 477 5
all 478
imp 479 5
v n14
* 1 476
+ 482 9
= 481 483
imp 484 5
all 485
imp 486 5
imp 487 5
imp 480 488
imp 489 5
s 396
+ 491 1
= 492 180
imp 493 5
all 494
imp 495 5
= 1 36
imp 496 497
+ 180 1
= 499 396
imp 500 5
all 501
imp 502 5
+ 3 60
= 504 211
v n20
= 11 506
imp 507 5
all 508
imp 509 5
imp 510 95
all 511
all 512
v n18
s 514
* 515 17
s 516
= 220 517
imp 518 5
all 519
imp 520 5
* 1 517
+ 522 180
= 9 523
imp 524 5
all 525
imp 526 5
imp 527 5
imp 521 528
imp 529 5
imp 530 5
imp 513 531
imp 532 5
imp 533 5
imp 54 534
imp 535 5
imp 536 5
all 537
imp 538 5
imp 539 5
all 540
imp 541 5
= 11 221
imp 543 5
all 544
imp 545 5
imp 546 95
all 547
all 548
* 132 17
s 550
= 251 551
imp 552 5
all 553
imp 554 5
* 1 551
+ 556 0
= 9 557
imp 558 5
all 559
imp 560 5
imp 561 5
imp 555 562
imp 563 5
imp 564 5
imp 549 565
imp 566 5
imp 567 5
imp 54 568
imp 569 5
imp 570 5
all 571
imp 572 5
imp 573 5
all 574
imp 575 5
* 312 0
= 577 9
imp 578 5
imp 311 579
imp 580 5
imp 581 5
imp 576 582
imp 583 5
imp 584 5
imp 542 585
imp 586 5
imp 587 5
imp 505 588
imp 589 5
imp 590 5
all 591
imp 592 5
imp 593 5
all 594
imp 595 5
imp 596 5
all 597
imp 598 5
imp 599 5
all 600
imp 601 5
imp 503 602
imp 603 5
imp 498 604
imp 605 5
= 9 312
imp 607 5
imp 606 608
imp 609 5
imp 610 5
imp 490 611
imp 612 5
imp 613 5
all 614
imp 615 5
imp 616 5
all 617
imp 618 5
+ 9 17
s 620
+ 621 1
s 283
* 623 0
s 624
= 622 625
imp 626 5
all 627
imp 628 5
* 1 625
+ 630 620
= 180 631
imp 632 5
all 633
imp 634 5
imp 635 5
imp 629 636
imp 637 5
imp 638 5
imp 619 639
imp 640 5
imp 641 5
imp 474 642
imp 643 5
imp 644 5
all 645
imp 646 5
imp 647 5
all 648
imp 649 5
imp 459 650
all 651
imp 652 5
imp 455 653
imp 654 5
imp 655 5
imp 443 656
imp 657 5
imp 658 5
all 659
imp 660 5
imp 661 5
all 662
imp 663 5
= 251 286
imp 665 5
all 666
imp 667 5
+ 291 0
= 9 669
imp 670 5
all 671
imp 672 5
imp 673 5
imp 668 674
imp 675 5
v n22
= 11 677
imp 678 5
all 679
imp 680 5
imp 681 95
all 682
all 683
s 506
* 685 17
s 686
= 101 687
imp 688 5
all 689
imp 690 5
* 1 687
+ 692 99
= 9 693
imp 694 5
all 695
imp 696 5
imp 697 5
imp 691 698
imp 699 5
imp 700 5
imp 684 701
imp 702 5
imp 703 5
imp 54 704
imp 705 5
imp 706 5
all 707
imp 708 5
imp 709 5
all 710
imp 711 5
= 11 491
imp 713 5
all 714
imp 715 5
imp 716 95
all 717
all 718
s 404
* 720 17
s 721
= 142 722
imp 723 5
all 724
imp 725 5
* 1 722
+ 727 140
= 9 728
imp 729 5
all 730
imp 731 5
imp 732 5
imp 726 733
imp 734 5
imp 735 5
imp 719 736
imp 737 5
imp 738 5
imp 54 739
imp 740 5
imp 741 5
all 742
imp 743 5
imp 744 5
all 745
imp 746 5
s 211
+ 748 1
= 749 3
imp 750 5
all 751
imp 752 5
imp 753 202
+ 3 1
= 755 211
imp 756 5
all 757
imp 758 5
+ 131 60
= 760 514
v n23
= 11 762
imp 763 5
all 764
imp 765 5
imp 766 95
all 767
all 768
v n21
s 770
* 771 17
s 772
= 220 773
imp 774 5
all 775
imp 776 5
* 1 773
+ 778 180
= 9 779
imp 780 5
all 781
imp 782 5
imp 783 5
imp 777 784
imp 785 5
imp 786 5
imp 769 787
imp 788 5
imp 789 5
imp 54 790
imp 791 5
imp 792 5
all 793
imp 794 5
imp 795 5
all 796
imp 797 5
= 11 343
imp 799 5
all 800
imp 801 5
imp 802 95
all 803
all 804
s 481
* 806 17
s 807
= 251 808
imp 809 5
all 810
imp 811 5
* 1 808
+ 813 0
= 9 814
imp 815 5
all 816
imp 817 5
imp 818 5
imp 812 819
imp 820 5
imp 821 5
imp 805 822
imp 823 5
imp 824 5
imp 54 825
imp 826 5
imp 827 5
all 828
imp 829 5
imp 830 5
all 831
imp 832 5
imp 833 318
imp 834 5
imp 835 5
imp 798 836
imp 837 5
imp 838 5
imp 761 839
imp 840 5
imp 841 5
all 842
imp 843 5
imp 844 5
all 845
imp 846 5
imp 847 5
all 848
imp 849 5
imp 850 5
all 851
imp 852 5
imp 759 853
imp 854 5
imp 754 855
imp 856 5
s 3
* 858 55
s 859
= 19 860
imp 861 5
all 862
imp 863 5
* 1 860
+ 865 17
= 506 866
imp 867 5
all 868
imp 869 5
imp 870 5
imp 864 871
imp 872 5
imp 873 362
imp 874 5
imp 875 5
imp 857 876
imp 877 5
imp 878 5
imp 197 879
imp 880 5
imp 881 5
imp 747 882
imp 883 5
imp 884 5
imp 712 885
imp 886 5
imp 887 5
all 888
imp 889 5
imp 890 5
all 891
imp 892 5
imp 893 5
all 894
imp 895 5
imp 896 5
all 897
imp 898 5
imp 899 5
all 900
imp 901 5
imp 902 639
imp 903 5
imp 904 5
imp 474 905
imp 906 5
imp 907 5
all 908
imp 909 5
imp 910 5
all 911
imp 912 5
imp 459 913
all 914
imp 915 5
imp 676 916
imp 917 5
imp 918 5
imp 443 919
imp 920 5
imp 921 5
all 922
imp 923 5
imp 924 5
all 925
imp 926 5
= 9 17
imp 927 928
imp 664 929
imp 431 930
imp 395 931
imp 8 932
all 933
all 934
all 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942
= 142 99
imp 944 5
all 945
imp 946 5
= 284 143
imp 948 5
all 949
imp 950 5
* 283 221
s 952
= 11 953
imp 954 5
all 955
imp 956 5
* 1 953
+ 958 9
= 481 959
imp 960 5
all 961
imp 962 5
imp 963 5
imp 957 964
imp 965 5
* 283 131
s 967
= 19 968
imp 969 5
all 970
imp 971 5
* 1 968
+ 973 17
= 396 974
imp 975 5
all 976
imp 977 5
imp 978 5
imp 972 979
imp 980 5
= 312 36
= 11 404
imp 983 5
all 984
imp 985 5
imp 986 95
all 987
all 988
s 858
* 990 17
s 991
= 220 992
imp 993 5
all 994
imp 995 5
* 1 992
+ 997 180
= 9 998
imp 999 5
all 1000
imp 1001 5
imp 1002 5
imp 996 1003
imp 1004 5
imp 1005 5
imp 989 1006
imp 1007 5
imp 1008 5
imp 54 1009
imp 1010 5
imp 1011 5
all 1012
imp 1013 5
imp 1014 5
all 1015
imp 1016 5
* 858 17
s 1018
= 251 1019
imp 1020 5
all 1021
imp 1022 5
* 1 1019
+ 1024 0
= 9 1025
imp 1026 5
all 1027
imp 1028 5
imp 1029 5
imp 1023 1030
imp 1031 5
= 19 26
imp 1033 5
all 1034
imp 1035 5
* 219 762
s 1037
= 11 1038
imp 1039 5
all 1040
imp 1041 5
v n24
* 1 1038
+ 1044 9
= 1043 1045
imp 1046 5
all 1047
imp 1048 5
imp 1049 5
imp 1042 1050
imp 1051 5
= 11 770
imp 1053 5
all 1054
imp 1055 5
imp 1056 95
all 1057
all 1058
s 55
* 1060 17
s 1061
= 142 1062
imp 1063 5
all 1064
imp 1065 5
* 1 1062
+ 1067 140
= 9 1068
imp 1069 5
all 1070
imp 1071 5
imp 1072 5
imp 1066 1073
imp 1074 5
imp 1075 5
imp 1059 1076
imp 1077 5
imp 1078 5
imp 54 1079
imp 1080 5
imp 1081 5
all 1082
imp 1083 5
imp 1084 5
all 1085
imp 1086 5
= 11 222
imp 1088 5
all 1089
imp 1090 5
imp 1091 95
all 1092
all 1093
s 132
* 1095 17
s 1096
= 220 1097
imp 1098 5
all 1099
imp 1100 5
* 1 1097
+ 1102 180
= 9 1103
imp 1104 5
all 1105
imp 1106 5
imp 1107 5
imp 1101 1108
imp 1109 5
imp 1110 5
imp 1094 1111
imp 1112 5
imp 1113 5
imp 54 1114
imp 1115 5
imp 1116 5
all 1117
imp 1118 5
imp 1119 5
all 1120
imp 1121 5
imp 173 202
= 175 60
imp 1124 5
all 1125
imp 1126 5
= 19 0
imp 1128 5
all 1129
imp 1130 5
* 60 9
+ 1132 1
= 1133 0
imp 1134 5
imp 1131 1135
imp 1136 5
imp 1137 5
all 1138
imp 1139 5
imp 1127 1140
imp 1141 5
imp 1123 1142
imp 1143 5
s 103
+ 1145 1
= 1146 26
imp 1147 5
all 1148
imp 1149 5
imp 1150 497
+ 26 1
= 1152 103
imp 1153 5
all 1154
imp 1155 5
+ 396 60
= 1157 685
v n25
s 1159
= 11 1160
imp 1161 5
all 1162
imp 1163 5
imp 1164 95
all 1165
all 1166
s 762
s 1168
* 1169 17
s 1170
= 220 1171
imp 1172 5
all 1173
imp 1174 5
* 1 1171
+ 1176 180
= 9 1177
imp 1178 5
all 1179
imp 1180 5
imp 1181 5
imp 1175 1182
imp 1183 5
imp 1184 5
imp 1167 1185
imp 1186 5
imp 1187 5
imp 54 1188
imp 1189 5
imp 1190 5
all 1191
imp 1192 5
imp 1193 5
all 1194
imp 1195 5
= 11 102
imp 1197 5
all 1198
imp 1199 5
imp 1200 95
all 1201
all 1202
* 748 17
s 1204
= 251 1205
imp 1206 5
all 1207
imp 1208 5
* 1 1205
+ 1210 0
= 9 1211
imp 1212 5
all 1213
imp 1214 5
imp 1215 5
imp 1209 1216
imp 1217 5
imp 1218 5
imp 1203 1219
imp 1220 5
imp 1221 5
imp 54 1222
imp 1223 5
imp 1224 5
all 1225
imp 1226 5
imp 1227 5
all 1228
imp 1229 5
imp 1230 582
imp 1231 5
imp 1232 5
imp 1196 1233
imp 1234 5
imp 1235 5
imp 1158 1236
imp 1237 5
imp 1238 5
all 1239
imp 1240 5
imp 1241 5
all 1242
imp 1243 5
imp 1244 5
all 1245
imp 1246 5
imp 1247 5
all 1248
imp 1249 5
imp 1156 1250
imp 1251 5
imp 1151 1252
imp 1253 5
= 0 312
imp 1255 5
imp 1254 1256
imp 1257 5
imp 1258 5
imp 1144 1259
imp 1260 5
imp 1261 5
imp 1122 1262
imp 1263 5
imp 1264 5
imp 1087 1265
imp 1266 5
imp 1267 5
all 1268
imp 1269 5
imp 1270 5
all 1271
imp 1272 5
imp 1273 5
all 1274
imp 1275 5
imp 1276 5
all 1277
imp 1278 5
* 1 17
= 9 1280
imp 1281 5
imp 1279 1282
imp 1283 5
imp 1284 5
imp 1052 1285
imp 1286 5
imp 1287 5
all 1288
imp 1289 5
imp 1290 5
all 1291
imp 1292 5
imp 1293 639
imp 1294 5
imp 1295 5
imp 474 1296
imp 1297 5
imp 1298 5
all 1299
imp 1300 5
imp 1301 5
all 1302
imp 1303 5
imp 1036 1304
all 1305
imp 1306 5
imp 1032 1307
imp 1308 5
imp 1309 5
imp 443 1310
imp 1311 5
imp 1312 5
all 1313
imp 1314 5
imp 1315 5
all 1316
imp 1317 5
= 284 1019
imp 1319 5
all 1320
imp 1321 5
+ 1024 60
= 9 1323
imp 1324 5
all 1325
imp 1326 5
imp 1327 5
imp 1322 1328
imp 1329 5
* 219 770
s 1331
= 11 1332
imp 1333 5
all 1334
imp 1335 5
* 1 1332
+ 1337 9
= 677 1338
imp 1339 5
all 1340
imp 1341 5
imp 1342 5
imp 1336 1343
imp 1344 5
imp 1345 1285
imp 1346 5
imp 1347 5
all 1348
imp 1349 5
imp 1350 5
all 1351
imp 1352 5
imp 1353 639
imp 1354 5
imp 1355 5
imp 474 1356
imp 1357 5
imp 1358 5
all 1359
imp 1360 5
imp 1361 5
all 1362
imp 1363 5
imp 1036 1364
all 1365
imp 1366 5
imp 1330 1367
imp 1368 5
imp 1369 5
imp 443 1370
imp 1371 5
imp 1372 5
all 1373
imp 1374 5
imp 1375 5
all 1376
imp 1377 5
+ 0 17
+ 9 1
+ 60 1380
= 1379 1381
imp 1382 5
imp 1378 1383
imp 1384 5
imp 1385 5
imp 1318 1386
imp 1387 5
imp 1388 5
imp 1017 1389
imp 1390 5
imp 1391 5
all 1392
imp 1393 5
imp 1394 5
all 1395
imp 1396 5
imp 1397 5
all 1398
imp 1399 5
imp 1400 5
imp 982 1401
imp 1402 5
imp 981 1403
imp 966 1404
imp 951 1405
all 1406
all 1407
all 1408
* 141 12
s 1410
= 220 1411
imp 1412 5
all 1413
imp 1414 5
* 1 1411
+ 1416 180
= 131 1417
imp 1418 5
all 1419
imp 1420 5
imp 1421 5
imp 1415 1422
imp 1423 5
* 141 3
s 1425
= 251 1426
imp 1427 5
all 1428
imp 1429 5
* 1 1426
+ 1431 0
= 26 1432
imp 1433 5
all 1434
imp 1435 5
imp 1436 5
imp 1430 1437
imp 1438 5
= 11 131
imp 1440 5
all 1441
imp 1442 5
imp 1443 95
all 1444
all 1445
* 143 17
s 1447
= 220 1448
imp 1449 5
all 1450
imp 1451 5
* 1 1448
+ 1453 180
= 9 1454
imp 1455 5
all 1456
imp 1457 5
imp 1458 5
imp 1452 1459
imp 1460 5
imp 1461 5
imp 1446 1462
imp 1463 5
imp 1464 5
imp 54 1465
imp 1466 5
imp 1467 5
all 1468
imp 1469 5
imp 1470 5
all 1471
imp 1472 5
= 251 992
imp 1474 5
all 1475
imp 1476 5
+ 997 0
= 9 1478
imp 1479 5
all 1480
imp 1481 5
imp 1482 5
imp 1477 1483
imp 1484 5
= 19 143
imp 1486 5
all 1487
imp 1488 5
= 101 1062
imp 1490 5
all 1491
imp 1492 5
+ 1067 99
= 9 1494
imp 1495 5
all 1496
imp 1497 5
imp 1498 5
imp 1493 1499
imp 1500 5
imp 1501 5
imp 1059 1502
imp 1503 5
imp 1504 5
imp 54 1505
imp 1506 5
imp 1507 5
all 1508
imp 1509 5
imp 1510 5
all 1511
imp 1512 5
s 343
s 1514
+ 1515 1
= 1516 3
imp 1517 5
all 1518
imp 1519 5
imp 1520 202
= 755 1514
imp 1522 5
all 1523
imp 1524 5
= 760 1060
s 1043
= 11 1527
imp 1528 5
all 1529
imp 1530 5
imp 1531 95
all 1532
all 1533
s 677
s 1535
* 1536 17
s 1537
= 220 1538
imp 1539 5
all 1540
imp 1541 5
* 1 1538
+ 1543 180
= 9 1544
imp 1545 5
all 1546
imp 1547 5
imp 1548 5
imp 1542 1549
imp 1550 5
imp 1551 5
imp 1534 1552
imp 1553 5
imp 1554 5
imp 54 1555
imp 1556 5
imp 1557 5
all 1558
imp 1559 5
imp 1560 5
all 1561
imp 1562 5
imp 1563 836
imp 1564 5
imp 1565 5
imp 1526 1566
imp 1567 5
imp 1568 5
all 1569
imp 1570 5
imp 1571 5
all 1572
imp 1573 5
imp 1574 5
all 1575
imp 1576 5
imp 1577 5
all 1578
imp 1579 5
imp 1525 1580
imp 1581 5
imp 1521 1582
imp 1583 5
* 858 506
s 1585
= 19 1586
imp 1587 5
all 1588
imp 1589 5
* 1 1586
+ 1591 17
= 770 1592
imp 1593 5
all 1594
imp 1595 5
imp 1596 5
imp 1590 1597
imp 1598 5
imp 1599 362
imp 1600 5
imp 1601 5
imp 1584 1602
imp 1603 5
imp 1604 5
imp 197 1605
imp 1606 5
imp 1607 5
imp 747 1608
imp 1609 5
imp 1610 5
imp 1513 1611
imp 1612 5
imp 1613 5
all 1614
imp 1615 5
imp 1616 5
all 1617
imp 1618 5
imp 1619 5
all 1620
imp 1621 5
imp 1622 5
all 1623
imp 1624 5
imp 1625 5
all 1626
imp 1627 5
imp 1628 639
imp 1629 5
imp 1630 5
imp 474 1631
imp 1632 5
imp 1633 5
all 1634
imp 1635 5
imp 1636 5
all 1637
imp 1638 5
imp 1489 1639
all 1640
imp 1641 5
imp 1485 1642
imp 1643 5
imp 1644 5
imp 443 1645
imp 1646 5
imp 1647 5
all 1648
imp 1649 5
imp 1650 5
all 1651
imp 1652 5
= 284 992
imp 1654 5
all 1655
imp 1656 5
+ 997 60
= 9 1658
imp 1659 5
all 1660
imp 1661 5
imp 1662 5
imp 1657 1663
imp 1664 5
* 858 514
s 1666
= 19 1667
imp 1668 5
all 1669
imp 1670 5
* 1 1667
+ 1672 17
= 55 1673
imp 1674 5
all 1675
imp 1676 5
imp 1677 5
imp 1671 1678
imp 1679 5
imp 1680 362
imp 1681 5
imp 1682 5
imp 1584 1683
imp 1684 5
imp 1685 5
imp 197 1686
imp 1687 5
imp 1688 5
imp 747 1689
imp 1690 5
imp 1691 5
imp 1513 1692
imp 1693 5
imp 1694 5
all 1695
imp 1696 5
imp 1697 5
all 1698
imp 1699 5
imp 1700 5
all 1701
imp 1702 5
imp 1703 5
all 1704
imp 1705 5
imp 1706 5
all 1707
imp 1708 5
imp 1709 639
imp 1710 5
imp 1711 5
imp 474 1712
imp 1713 5
imp 1714 5
all 1715
imp 1716 5
imp 1717 5
all 1718
imp 1719 5
imp 1489 1720
all 1721
imp 1722 5
imp 1665 1723
imp 1724 5
imp 1725 5
imp 443 1726
imp 1727 5
imp 1728 5
all 1729
imp 1730 5
imp 1731 5
all 1732
imp 1733 5
* 219 9
+ 1 1735
= 17 1736
imp 1734 1737
imp 1653 1738
imp 1473 1739
imp 1439 1740
imp 1424 1741
imp 1409 1742
imp 947 1743
all 1744
all 1745
all 1746
all 1747
all 1748
all 1749
all 1750
all 1751
all 1752
all 1753
all 1754
= 251 26
imp 1756 5
all 1757
imp 1758 5
= 284 396
imp 1760 5
all 1761
imp 1762 5
* 283 211
s 1764
= 11 1765
imp 1766 5
all 1767
imp 1768 5
* 1 1765
+ 1770 9
= 343 1771
imp 1772 5
all 1773
imp 1774 5
imp 1775 5
imp 1769 1776
imp 1777 5
= 19 953
imp 1779 5
all 1780
imp 1781 5
+ 958 17
= 481 1783
imp 1784 5
all 1785
imp 1786 5
imp 1787 5
imp 1782 1788
imp 1789 5
* 219 1159
s 1791
= 11 1792
imp 1793 5
all 1794
imp 1795 5
v n26
* 1 1792
+ 1798 9
= 1797 1799
imp 1800 5
all 1801
imp 1802 5
imp 1803 5
imp 1796 1804
imp 1805 5
imp 1806 1285
imp 1807 5
imp 1808 5
all 1809
imp 1810 5
imp 1811 5
all 1812
imp 1813 5
imp 1814 639
imp 1815 5
imp 1816 5
imp 474 1817
imp 1818 5
imp 1819 5
all 1820
imp 1821 5
imp 1822 5
all 1823
imp 1824 5
imp 1036 1825
all 1826
imp 1827 5
imp 1032 1828
imp 1829 5
imp 1830 5
imp 443 1831
imp 1832 5
imp 1833 5
all 1834
imp 1835 5
imp 1836 5
all 1837
imp 1838 5
imp 1330 1307
imp 1840 5
imp 1841 5
imp 443 1842
imp 1843 5
imp 1844 5
all 1845
imp 1846 5
imp 1847 5
all 1848
imp 1849 5
imp 1850 1383
imp 1851 5
imp 1852 5
imp 1839 1853
imp 1854 5
imp 1855 5
imp 1017 1856
imp 1857 5
imp 1858 5
all 1859
imp 1860 5
imp 1861 5
all 1862
imp 1863 5
imp 1864 5
all 1865
imp 1866 5
imp 1867 5
imp 982 1868
imp 1869 5
imp 1790 1870
imp 1778 1871
imp 1763 1872
all 1873
all 1874
all 1875
* 10 26
s 1877
= 19 1878
imp 1879 5
all 1880
imp 1881 5
* 1 1878
+ 1883 17
= 12 1884
imp 1885 5
all 1886
imp 1887 5
imp 1888 5
imp 1882 1889
imp 1890 5
= 101 517
imp 1892 5
all 1893
imp 1894 5
+ 522 99
= 9 1896
imp 1897 5
all 1898
imp 1899 5
imp 1900 5
imp 1895 1901
imp 1902 5
imp 1903 5
imp 513 1904
imp 1905 5
imp 1906 5
imp 54 1907
imp 1908 5
imp 1909 5
all 1910
imp 1911 5
imp 1912 5
all 1913
imp 1914 5
* 100 55
s 1916
= 19 1917
imp 1918 5
all 1919
imp 1920 5
* 1 1917
+ 1922 17
= 506 1923
imp 1924 5
all 1925
imp 1926 5
imp 1927 5
imp 1921 1928
imp 1929 5
imp 1930 362
imp 1931 5
imp 1932 5
imp 342 1933
imp 1934 5
imp 1935 5
imp 197 1936
imp 1937 5
imp 1938 5
imp 171 1939
imp 1940 5
imp 1941 5
imp 1915 1942
imp 1943 5
imp 1944 5
all 1945
imp 1946 5
imp 1947 5
all 1948
imp 1949 5
imp 1950 5
all 1951
imp 1952 5
imp 1953 5
all 1954
imp 1955 5
imp 1956 5
all 1957
imp 1958 5
imp 1891 1959
imp 1443 1960
all 1961
all 1962
* 10 99
s 1964
= 19 1965
imp 1966 5
all 1967
imp 1968 5
* 1 1965
+ 1970 17
= 3 1971
imp 1972 5
all 1973
imp 1974 5
imp 1975 5
imp 1969 1976
imp 1977 5
* 100 102
s 1979
= 19 1980
imp 1981 5
all 1982
imp 1983 5
* 1 1980
+ 1985 17
= 514 1986
imp 1987 5
all 1988
imp 1989 5
imp 1990 5
imp 1984 1991
imp 1992 5
imp 1993 362
imp 1994 5
imp 1995 5
imp 342 1996
imp 1997 5
imp 1998 5
imp 197 1999
imp 2000 5
imp 2001 5
imp 171 2002
imp 2003 5
imp 2004 5
imp 1915 2005
imp 2006 5
imp 2007 5
all 2008
imp 2009 5
imp 2010 5
all 2011
imp 2012 5
imp 2013 5
all 2014
imp 2015 5
imp 2016 5
all 2017
imp 2018 5
imp 2019 5
all 2020
imp 2021 5
imp 1978 2022
imp 1443 2023
all 2024
all 2025
= 220 551
imp 2027 5
all 2028
imp 2029 5
+ 556 180
= 9 2031
imp 2032 5
all 2033
imp 2034 5
imp 2035 5
imp 2030 2036
imp 2037 5
imp 2038 5
imp 549 2039
imp 2040 5
imp 2041 5
imp 54 2042
imp 2043 5
imp 2044 5
all 2045
imp 2046 5
imp 2047 5
all 2048
imp 2049 5
s 141
* 2051 17
s 2052
= 251 2053
imp 2054 5
all 2055
imp 2056 5
* 1 2053
+ 2058 0
= 9 2059
imp 2060 5
all 2061
imp 2062 5
imp 2063 5
imp 2057 2064
imp 2065 5
= 19 100
imp 2067 5
all 2068
imp 2069 5
* 219 481
s 2071
= 11 2072
imp 2073 5
all 2074
imp 2075 5
* 1 2072
+ 2077 9
= 211 2078
imp 2079 5
all 2080
imp 2081 5
imp 2082 5
imp 2076 2083
imp 2084 5
+ 1095 1
= 2086 180
imp 2087 5
all 2088
imp 2089 5
imp 2090 497
= 499 132
imp 2092 5
all 2093
imp 2094 5
= 504 806
= 11 1060
imp 2097 5
all 2098
imp 2099 5
imp 2100 95
all 2101
all 2102
* 1145 17
s 2104
= 220 2105
imp 2106 5
all 2107
imp 2108 5
* 1 2105
+ 2110 180
= 9 2111
imp 2112 5
all 2113
imp 2114 5
imp 2115 5
imp 2109 2116
imp 2117 5
imp 2118 5
imp 2103 2119
imp 2120 5
imp 2121 5
imp 54 2122
imp 2123 5
imp 2124 5
all 2125
imp 2126 5
imp 2127 5
all 2128
imp 2129 5
imp 2130 585
imp 2131 5
imp 2132 5
imp 2096 2133
imp 2134 5
imp 2135 5
all 2136
imp 2137 5
imp 2138 5
all 2139
imp 2140 5
imp 2141 5
all 2142
imp 2143 5
imp 2144 5
all 2145
imp 2146 5
imp 2095 2147
imp 2148 5
imp 2091 2149
imp 2150 5
imp 2151 608
imp 2152 5
imp 2153 5
imp 2085 2154
imp 2155 5
imp 2156 5
all 2157
imp 2158 5
imp 2159 5
all 2160
imp 2161 5
imp 2162 639
imp 2163 5
imp 2164 5
imp 474 2165
imp 2166 5
imp 2167 5
all 2168
imp 2169 5
imp 2170 5
all 2171
imp 2172 5
imp 2070 2173
all 2174
imp 2175 5
imp 2066 2176
imp 2177 5
imp 2178 5
imp 443 2179
imp 2180 5
imp 2181 5
all 2182
imp 2183 5
imp 2184 5
all 2185
imp 2186 5
= 284 2053
imp 2188 5
all 2189
imp 2190 5
+ 2058 60
= 9 2192
imp 2193 5
all 2194
imp 2195 5
imp 2196 5
imp 2191 2197
imp 2198 5
* 219 396
s 2200
= 11 2201
imp 2202 5
all 2203
imp 2204 5
* 1 2201
+ 2206 9
= 221 2207
imp 2208 5
all 2209
imp 2210 5
imp 2211 5
imp 2205 2212
imp 2213 5
imp 2214 2154
imp 2215 5
imp 2216 5
all 2217
imp 2218 5
imp 2219 5
all 2220
imp 2221 5
imp 2222 639
imp 2223 5
imp 2224 5
imp 474 2225
imp 2226 5
imp 2227 5
all 2228
imp 2229 5
imp 2230 5
all 2231
imp 2232 5
imp 2070 2233
all 2234
imp 2235 5
imp 2199 2236
imp 2237 5
imp 2238 5
imp 443 2239
imp 2240 5
imp 2241 5
all 2242
imp 2243 5
imp 2244 5
all 2245
imp 2246 5
* 283 9
+ 1 2248
= 17 2249
imp 2247 2250
imp 2187 2251
imp 2050 2252
imp 2026 2253
imp 1963 2254
imp 1876 2255
imp 1759 2256
all 2257
all 2258
all 2259
all 2260
all 2261
all 2262
all 2263
all 2264
all 2265
all 2266
all 2267
all 2268
all 2269
imp 1755 2270
imp 943 2271"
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
s 112
= 7 237
imp 238 89
all 239
imp 240 89
* 237 1
+ 242 5
= 243 17
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
imp 250 89
all 251
imp 252 89
all 253
all 254
* 168 112
s 256
= 7 257
imp 258 89
all 259
imp 260 89
* 257 1
+ 262 5
= 263 127
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
* 1 257
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 261 277
imp 278 89
imp 270 279
all 280
all 281
all 282
all 283
imp 279 89
all 285
imp 286 89
all 287
all 288
all 289
* 51 5
s 291
= 231 292
imp 293 89
all 294
imp 295 89
* 1 292
+ 297 0
= 17 298
imp 299 89
all 300
imp 301 89
imp 302 89
imp 296 303
imp 304 89
= 7 0
imp 306 89
all 307
imp 308 89
* 237 127
s 310
= 169 311
imp 312 89
all 313
imp 314 89
v n5
* 1 311
+ 317 17
= 316 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 315 323
imp 324 89
s 51
+ 326 1
= 327 292
imp 328 89
all 329
imp 330 89
+ 297 51
= 17 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 331 337
imp 338 89
v n16
= 169 340
imp 341 89
all 342
imp 343 89
* 168 5
s 345
+ 346 1
s 168
* 348 112
s 349
= 347 350
imp 351 89
all 352
imp 353 89
* 1 350
+ 355 345
= 127 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 279 363
imp 344 364
all 365
all 366
v n7
s 368
+ 369 1
v n14
s 371
* 372 5
s 373
= 370 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 368
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
imp 387 89
imp 367 388
imp 389 89
imp 390 89
imp 339 391
imp 392 89
imp 393 89
all 394
imp 395 89
imp 396 89
all 397
imp 398 89
v n12
s 400
= 169 401
imp 402 89
all 403
imp 404 89
imp 405 364
all 406
all 407
v n6
s 409
+ 410 1
v n10
s 412
s 413
* 414 5
s 415
= 411 416
imp 417 89
all 418
imp 419 89
* 1 416
+ 421 409
= 17 422
imp 423 89
all 424
imp 425 89
imp 426 89
imp 420 427
imp 428 89
imp 429 89
imp 408 430
imp 431 89
imp 432 89
imp 339 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 89
all 439
imp 440 89
= 112 0
= 17 0
imp 442 443
= 231 127
imp 445 89
all 446
imp 447 89
= 7 316
imp 449 89
all 450
imp 451 89
* 127 112
+ 453 1
= 454 316
imp 455 89
imp 452 456
imp 457 89
imp 458 89
all 459
imp 460 89
imp 448 461
imp 462 89
imp 444 463
imp 464 89
v n11
s 466
+ 467 1
v n8
= 468 469
imp 470 89
all 471
imp 472 89
= 5 0
imp 473 474
+ 469 1
= 476 466
imp 477 89
all 478
imp 479 89
+ 466 112
= 481 371
v n19
= 169 483
imp 484 89
all 485
imp 486 89
imp 487 364
all 488
all 489
s 316
+ 491 1
v n17
s 493
* 494 5
s 495
= 492 496
imp 497 89
all 498
imp 499 89
* 1 496
+ 501 316
= 17 502
imp 503 89
all 504
imp 505 89
imp 506 89
imp 500 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 512 89
imp 339 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
s 127
+ 522 1
= 523 374
imp 524 89
all 525
imp 526 89
+ 379 127
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 527 533
imp 534 89
imp 535 89
imp 367 536
imp 537 89
imp 538 89
imp 339 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
= 169 469
imp 548 89
all 549
imp 550 89
imp 551 364
all 552
all 553
+ 237 1
* 410 5
s 556
= 555 557
imp 558 89
all 559
imp 560 89
* 1 557
+ 562 112
= 17 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
imp 570 89
imp 554 571
imp 572 89
imp 573 89
imp 339 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 579 89
all 580
imp 581 89
* 59 316
= 583 17
imp 584 89
imp 582 585
imp 586 89
imp 587 89
imp 547 588
imp 589 89
imp 590 89
imp 521 591
imp 592 89
imp 593 89
imp 482 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 480 608
imp 609 89
imp 475 610
imp 611 89
s 469
v n13
* 613 614
s 615
= 7 616
imp 617 89
all 618
imp 619 89
* 1 616
+ 621 5
= 371 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 620 627
imp 628 89
= 316 82
imp 630 89
imp 629 631
imp 632 89
imp 633 89
imp 612 634
imp 635 89
imp 636 89
imp 465 637
imp 638 89
imp 639 89
imp 441 640
imp 641 89
imp 642 89
imp 399 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 657 89
all 658
imp 659 89
s 18
+ 661 1
s 237
* 663 127
s 664
= 662 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 18
= 316 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
imp 660 679
imp 680 89
imp 681 89
imp 325 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 309 690
all 691
imp 692 89
imp 305 693
imp 694 89
imp 695 89
imp 305 696
imp 697 89
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
all 704
all 705
all 706
all 707
= 169 0
imp 709 89
all 710
imp 711 89
imp 712 364
all 713
all 714
imp 339 89
imp 715 716
imp 717 89
imp 718 89
imp 339 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
= 231 17
imp 728 89
all 729
imp 730 89
= 231 5
imp 732 89
all 733
imp 734 89
= 231 69
imp 736 89
all 737
imp 738 89
imp 735 739
imp 731 740
all 741
all 742
* 112 1
= 744 17
imp 745 89
all 746
imp 747 89
= 744 69
imp 749 89
all 750
imp 751 89
imp 748 752
all 753
all 754
all 755
imp 173 108
all 757
all 758
= 25 69
imp 760 89
all 761
imp 762 89
imp 735 763
all 764
all 765
= 8 112
imp 767 89
all 768
imp 769 89
= 59 17
imp 771 89
all 772
imp 773 89
imp 770 774
imp 735 775
all 776
imp 121 89
imp 777 778
imp 779 89
imp 780 89
imp 735 781
imp 782 89
imp 783 89
all 784
imp 785 89
all 786
all 787
imp 735 197
all 789
* 5 5
* 5 791
s 792
= 58 793
imp 794 89
all 795
imp 796 89
imp 735 797
all 798
* 112 17
* 800 59
* 148 70
= 801 802
all 803
all 804
all 805
all 806
= 8 127
imp 808 89
all 809
imp 810 89
= 59 316
imp 812 89
all 813
imp 814 89
imp 811 815
imp 735 816
all 817
= 25 112
imp 819 89
all 820
imp 821 89
= 7 17
imp 823 89
all 824
imp 825 89
* 168 316
s 827
* 828 5
* 237 316
s 830
* 831 1
s 832
= 829 833
imp 834 89
all 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 826 840
imp 822 841
imp 818 842
imp 448 843
all 844
all 845
all 846
all 847
s 70
* 5 849
+ 850 1
* 17 851
s 852
s 69
* 854 849
= 853 855
all 856
all 857
all 858
= 59 112
imp 860 89
all 861
imp 862 89
imp 204 863
imp 735 864
all 865
= 7 112
imp 867 89
all 868
imp 869 89
* 6 127
s 871
* 872 1
* 311 17
s 874
= 873 875
imp 876 89
all 877
imp 878 89
imp 870 879
all 880
imp 881 89
all 882
imp 883 89
imp 866 884
imp 731 885
all 886
all 887
s 242
+ 800 5
* 889 890
+ 17 891
* 1 890
+ 893 17
* 894 237
+ 895 5
= 892 896
all 897
all 898
all 899
all 900
* 311 1
= 902 5
imp 903 89
all 904
imp 905 89
+ 316 5
= 907 318
imp 908 89
all 909
imp 910 89
imp 911 89
imp 315 912
imp 913 89
imp 906 914
imp 325 915
all 916
all 917
all 918
all 919
all 920
= 231 112
imp 922 89
all 923
imp 924 89
= 59 127
imp 926 89
all 927
imp 928 89
imp 770 929
imp 735 930
all 931
= 5 318
imp 933 89
all 934
imp 935 89
imp 936 89
imp 315 937
imp 938 89
= 169 316
imp 940 89
all 941
imp 942 89
* 168 409
s 944
= 7 945
imp 946 89
all 947
imp 948 89
* 1 945
+ 950 5
= 368 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 949 956
imp 957 89
= 112 951
imp 959 89
all 960
imp 961 89
imp 962 89
imp 949 963
imp 964 89
imp 958 965
imp 943 966
all 967
all 968
imp 969 89
imp 939 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 770 975
imp 932 976
imp 925 977
all 978
all 979
all 980
all 981
imp 279 811
all 983
all 984
all 985
all 986
imp 200 826
all 988
all 989
= 523 491
imp 991 89
all 992
imp 993 89
* 522 5
+ 995 112
= 996 316
* 522 1
+ 998 17
= 999 316
imp 1000 204
imp 997 1001
imp 994 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
= 169 237
imp 1010 89
all 1011
imp 1012 89
+ 242 17
= 1014 127
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1013 1019
imp 1020 89
= 243 127
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 241 1026
imp 1027 89
imp 1028 104
imp 1021 1029
all 1030
all 1031
all 1032
all 1033
imp 279 270
all 1035
all 1036
all 1037
all 1038
= 7 311
imp 1040 89
all 1041
imp 1042 89
+ 317 5
= 316 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1043 1049
imp 1050 89
imp 1051 104
imp 325 1052
all 1053
all 1054
all 1055
all 1056
all 1057
= 128 5
imp 1059 89
all 1060
imp 1061 89
* 168 127
s 1063
= 7 1064
imp 1065 89
all 1066
imp 1067 89
* 1 1064
+ 1069 5
= 112 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
imp 958 1077
imp 943 1078
all 1079
all 1080
imp 1081 89
all 1082
imp 1083 89
imp 1062 1084
imp 777 1085
imp 735 1086
all 1087
all 1088
all 1089
all 1090
s 995
= 555 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 112
= 17 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
= 169 409
imp 1106 89
all 1107
imp 1108 89
* 168 368
s 1110
= 7 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 5
= 469 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1124 279
imp 1109 1125
all 1126
all 1127
imp 1128 89
imp 1105 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
all 1137
all 1138
all 1139
all 1140
* 168 469
s 1142
= 7 1143
imp 1144 89
all 1145
imp 1146 89
v n9
* 1 1143
+ 1149 5
= 1148 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1147 1155
imp 1156 89
imp 1157 958
imp 943 1158
all 1159
all 1160
= 169 112
imp 1162 89
all 1163
imp 1164 89
= 316 1070
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1068 1170
imp 1171 89
imp 1172 958
imp 1165 1173
imp 1161 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
imp 1109 364
all 1183
all 1184
imp 1105 89
imp 1185 1186
imp 1187 89
imp 1188 89
imp 339 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
= 169 410
imp 1198 89
all 1199
imp 1200 89
imp 1201 364
all 1202
all 1203
* 522 112
s 1205
+ 1206 1
s 522
* 1208 5
s 1209
= 1207 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 1205
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
imp 1223 89
imp 1204 1224
imp 1225 89
imp 1226 89
imp 339 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1197 1235
all 1236
all 1237
imp 1197 89
all 1239
imp 1240 89
all 1241
+ 69 1
= 1243 112
imp 1244 89
imp 870 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 735 1253
all 1254
all 1255
imp 443 474
= 7 127
imp 1258 89
all 1259
imp 1260 89
+ 800 1
= 1262 127
imp 1263 89
imp 1261 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 925 1269
imp 1270 89
imp 1257 1271
imp 1272 89
imp 1247 1273
all 1274
all 1275
all 1276
all 1277
imp 474 191
imp 731 1250
imp 1280 89
imp 1279 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
all 1286
all 1287
= 0 0
imp 186 1289
+ 127 112
= 1291 316
= 169 412
imp 1293 89
all 1294
imp 1295 89
imp 1296 364
all 1297
all 1298
* 613 5
s 1300
= 492 1301
imp 1302 89
all 1303
imp 1304 89
* 1 1301
+ 1306 316
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1305 1312
imp 1313 89
imp 1314 89
imp 1299 1315
imp 1316 89
imp 1317 89
imp 339 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
= 169 1148
imp 1327 89
all 1328
imp 1329 89
imp 1330 364
all 1331
all 1332
* 369 5
s 1334
= 523 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 127
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 1348 89
imp 1333 1349
imp 1350 89
imp 1351 89
imp 339 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
* 59 0
= 1361 17
imp 1362 89
imp 582 1363
imp 1364 89
imp 1365 89
imp 1360 1366
imp 1367 89
imp 1368 89
imp 1326 1369
imp 1370 89
imp 1371 89
imp 1292 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 204 1386
imp 1387 89
imp 1290 1388
imp 1389 89
imp 186 1390
all 1391
all 1392
+ 316 112
= 1394 409
= 169 466
imp 1396 89
all 1397
imp 1398 89
imp 1399 364
all 1400
all 1401
s 1148
* 1403 5
s 1404
= 492 1405
imp 1406 89
all 1407
imp 1408 89
* 1 1405
+ 1410 316
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1409 1416
imp 1417 89
imp 1418 89
imp 1402 1419
imp 1420 89
imp 1421 89
imp 339 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
= 523 1301
imp 1431 89
all 1432
imp 1433 89
+ 1306 127
= 17 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1434 1440
imp 1441 89
imp 1442 89
imp 1299 1443
imp 1444 89
imp 1445 89
imp 339 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
* 59 127
= 1455 17
= 370 409
imp 1457 89
all 1458
imp 1459 89
= 127 0
imp 1460 1461
+ 409 1
= 1463 368
imp 1464 89
all 1465
imp 1466 89
+ 1148 112
= 1468 412
v n15
= 169 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 364
all 1475
all 1476
s 614
* 1478 5
s 1479
= 492 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 316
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
imp 339 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
= 169 371
imp 1506 89
all 1507
imp 1508 89
imp 1509 364
all 1510
all 1511
* 401 5
s 1513
= 523 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 127
= 17 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
imp 1527 89
imp 1512 1528
imp 1529 89
imp 1530 89
imp 339 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
* 59 469
= 1540 17
imp 1541 89
imp 582 1542
imp 1543 89
imp 1544 89
imp 1539 1545
imp 1546 89
imp 1547 89
imp 1505 1548
imp 1549 89
imp 1550 89
imp 1469 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1467 1565
imp 1566 89
imp 1462 1567
imp 1568 89
imp 1456 1569
imp 582 1570
imp 1454 1571
imp 1430 1572
imp 1395 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
all 1580
= 51 0
imp 309 1582
+ 0 112
= 1584 127
= 492 1335
imp 1586 89
all 1587
imp 1588 89
+ 1340 316
= 17 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1589 1595
imp 1596 89
imp 1597 89
imp 1333 1598
imp 1599 89
imp 1600 89
imp 339 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
= 523 292
imp 1610 89
all 1611
imp 1612 89
+ 297 127
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1613 1619
imp 1620 89
imp 1621 89
imp 715 1622
imp 1623 89
imp 1624 89
imp 339 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
* 59 51
= 1634 17
imp 1635 89
imp 582 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 1641 89
imp 1609 1642
imp 1643 89
imp 1644 89
imp 1585 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 97 1659
imp 1660 89
imp 1583 1661
imp 1662 89
all 1663
imp 186 89
imp 1665 204
all 1666
all 1667
= 555 292
imp 1669 89
all 1670
imp 1671 89
+ 297 112
= 17 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1672 1678
imp 1679 89
imp 1680 89
imp 715 1681
imp 1682 89
imp 1683 89
imp 339 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
= 1 51
imp 1692 1693
all 1694
= 555 1210
imp 1696 89
all 1697
imp 1698 89
+ 1215 112
= 17 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1699 1705
imp 1706 89
imp 1707 89
imp 1204 1708
imp 1709 89
imp 1710 89
imp 339 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
= 169 368
imp 1720 89
all 1721
imp 1722 89
imp 1723 364
all 1724
all 1725
* 491 5
s 1727
= 555 1728
imp 1729 89
all 1730
imp 1731 89
* 1 1728
+ 1733 112
= 17 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
imp 1741 89
imp 1726 1742
imp 1743 89
imp 1744 89
imp 339 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
* 168 1
= 5 1754
imp 1755 89
imp 1753 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1719 1761
all 1762
all 1763
= 523 1728
imp 1765 89
all 1766
imp 1767 89
+ 1733 127
= 17 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1768 1774
imp 1775 89
imp 1776 89
imp 1726 1777
imp 1778 89
imp 1779 89
imp 339 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1753 104
imp 1788 1789
all 1790
all 1791
all 1792
imp 582 1456
imp 1454 1794
imp 1430 1795
imp 1395 1796
imp 1569 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
all 1804
+ 237 17
= 1806 127
= 492 127
imp 1808 89
all 1809
imp 1810 89
imp 1811 474
= 128 316
imp 1813 89
all 1814
imp 1815 89
+ 368 112
= 1817 469
= 169 614
imp 1819 89
all 1820
imp 1821 89
imp 1822 364
all 1823
all 1824
* 467 5
s 1826
= 492 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 316
= 17 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
imp 1840 89
imp 1825 1841
imp 1842 89
imp 1843 89
imp 339 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
= 169 400
imp 1853 89
all 1854
imp 1855 89
imp 1856 364
all 1857
all 1858
* 413 5
s 1860
= 523 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 127
= 17 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
imp 1874 89
imp 1859 1875
imp 1876 89
imp 1877 89
imp 339 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 588
imp 1887 89
imp 1888 89
imp 1852 1889
imp 1890 89
imp 1891 89
imp 1818 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1816 1906
imp 1907 89
imp 1812 1908
imp 1909 89
= 492 522
imp 1911 89
all 1912
imp 1913 89
imp 1914 191
= 523 316
imp 1916 89
all 1917
imp 1918 89
+ 369 112
= 1920 469
= 523 416
imp 1922 89
all 1923
imp 1924 89
+ 421 127
= 17 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
imp 1933 89
imp 408 1934
imp 1935 89
imp 1936 89
imp 339 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1456 89
imp 582 1946
imp 1947 89
imp 1948 89
imp 1945 1949
imp 1950 89
imp 1951 89
imp 1852 1952
imp 1953 89
imp 1954 89
imp 1921 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1919 1969
imp 1970 89
imp 1915 1971
imp 1972 89
s 491
+ 1974 1
= 1975 522
imp 1976 89
all 1977
imp 1978 89
imp 1979 216
= 1920 613
= 169 1478
imp 1982 89
all 1983
imp 1984 89
imp 1985 364
all 1986
all 1987
s 467
* 1989 5
s 1990
= 492 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 316
= 17 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
imp 2004 89
imp 1988 2005
imp 2006 89
imp 2007 89
imp 339 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
+ 316 127
* 59 2017
= 2018 17
imp 2019 89
imp 582 2020
imp 2021 89
imp 2022 89
imp 1945 2023
imp 2024 89
imp 2025 89
imp 2016 2026
imp 2027 89
imp 2028 89
imp 1981 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 994 2043
imp 2044 89
imp 1980 2045
imp 2046 89
imp 1973 2047
imp 1910 2048
imp 1807 2049
all 2050
all 2051
all 2052
all 2053
all 2054
imp 1197 735
all 2056
all 2057
= 555 17
imp 2059 89
all 2060
imp 2061 89
imp 2062 191
imp 1454 1949
imp 2064 89
imp 2065 89
imp 1430 2066
imp 2067 89
imp 2068 89
imp 1395 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 822 2083
imp 2084 89
imp 2063 2085
imp 2086 89
imp 2087 191
imp 2062 2088
all 2089
all 2090
all 2091
= 523 112
imp 2093 89
all 2094
imp 2095 89
imp 2096 474
= 113 127
imp 2098 89
all 2099
imp 2100 89
+ 409 112
= 2102 368
= 492 1861
imp 2104 89
all 2105
imp 2106 89
+ 1866 316
= 17 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2107 2113
imp 2114 89
imp 2115 89
imp 1859 2116
imp 2117 89
imp 2118 89
imp 339 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
= 523 1405
imp 2128 89
all 2129
imp 2130 89
+ 1410 127
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 2139 89
imp 1402 2140
imp 2141 89
imp 2142 89
imp 339 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 588
imp 2152 89
imp 2153 89
imp 2127 2154
imp 2155 89
imp 2156 89
imp 2103 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2101 2171
imp 2172 89
imp 2097 2173
imp 2174 89
imp 2096 191
imp 2151 1949
imp 2177 89
imp 2178 89
imp 2127 2179
imp 2180 89
imp 2181 89
imp 2103 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2101 2196
imp 2197 89
imp 2176 2198
imp 2199 89
imp 2200 104
imp 2175 2201
all 2202
all 2203
all 2204
all 2205
imp 180 1582
= 1291 127
imp 1360 1639
imp 2209 89
imp 2210 89
imp 1609 2211
imp 2212 89
imp 2213 89
imp 2208 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 92 2228
imp 2229 89
imp 2207 2230
imp 2231 89
all 2232
= 523 237
imp 2234 89
all 2235
imp 2236 89
imp 2237 191
= 555 127
imp 2239 89
all 2240
imp 2241 89
+ 410 112
= 2243 368
= 169 467
imp 2245 89
all 2246
imp 2247 89
imp 2248 364
all 2249
all 2250
s 1403
* 2252 5
s 2253
= 523 2254
imp 2255 89
all 2256
imp 2257 89
* 1 2254
+ 2259 127
= 17 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
imp 2267 89
imp 2251 2268
imp 2269 89
imp 2270 89
imp 339 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 1949
imp 2280 89
imp 2281 89
imp 2127 2282
imp 2283 89
imp 2284 89
imp 2244 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2242 2299
imp 2300 89
imp 2238 2301
imp 2302 89
+ 1208 1
= 2304 237
imp 2305 89
all 2306
imp 2307 89
imp 2308 216
= 555 522
imp 2310 89
all 2311
imp 2312 89
= 2243 369
= 492 416
imp 2315 89
all 2316
imp 2317 89
+ 421 316
= 17 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2318 2324
imp 2325 89
imp 2326 89
imp 408 2327
imp 2328 89
imp 2329 89
imp 339 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2279 2023
imp 2339 89
imp 2340 89
imp 2338 2341
imp 2342 89
imp 2343 89
imp 2314 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2313 2358
imp 2359 89
imp 2309 2360
imp 2361 89
imp 2303 2362
imp 2175 2363
all 2364
all 2365
all 2366
all 2367
imp 2087 89
all 2369
imp 2370 89
all 2371
all 2372
= 370 1827
imp 2374 89
all 2375
imp 2376 89
+ 1832 368
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 89
imp 1825 2386
imp 2387 89
imp 2388 89
imp 339 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
= 411 2254
imp 2398 89
all 2399
imp 2400 89
+ 2259 409
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2408 89
imp 2409 89
imp 2251 2410
imp 2411 89
imp 2412 89
imp 339 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
+ 613 1
= 2422 368
imp 2423 89
all 2424
imp 2425 89
imp 2426 474
+ 368 1
= 2428 469
imp 2429 89
all 2430
imp 2431 89
+ 412 112
= 2433 466
= 492 374
imp 2435 89
all 2436
imp 2437 89
+ 379 316
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 2446 89
imp 367 2447
imp 2448 89
imp 2449 89
imp 339 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
= 523 1480
imp 2459 89
all 2460
imp 2461 89
+ 1485 127
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 89
imp 1477 2471
imp 2472 89
imp 2473 89
imp 339 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 588
imp 2483 89
imp 2484 89
imp 2458 2485
imp 2486 89
imp 2487 89
imp 2434 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2432 2502
imp 2503 89
imp 2427 2504
imp 2505 89
* 369 412
s 2507
= 7 2508
imp 2509 89
all 2510
imp 2511 89
* 1 2508
+ 2513 5
= 466 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2512 2519
imp 2520 89
imp 2521 631
imp 2522 89
imp 2523 89
imp 2506 2524
imp 2525 89
imp 2526 89
imp 465 2527
imp 2528 89
imp 2529 89
imp 2421 2530
imp 2531 89
imp 2532 89
imp 2397 2533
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
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
all 2553
all 2554
all 2555
all 2556
all 2557
= 7 409
imp 2559 89
all 2560
imp 2561 89
= 370 496
imp 2563 89
all 2564
imp 2565 89
+ 501 368
= 17 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2566 2572
imp 2573 89
imp 2574 89
imp 490 2575
imp 2576 89
imp 2577 89
imp 339 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
+ 372 1
= 2587 469
imp 2588 89
all 2589
imp 2590 89
imp 2591 474
= 476 371
imp 2593 89
all 2594
imp 2595 89
= 481 493
v n22
= 169 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 364
all 2603
all 2604
v n20
s 2606
* 2607 5
s 2608
= 492 2609
imp 2610 89
all 2611
imp 2612 89
* 1 2609
+ 2614 316
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
imp 2622 89
imp 2605 2623
imp 2624 89
imp 2625 89
imp 339 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 591
imp 2635 89
imp 2636 89
imp 2597 2637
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
imp 2648 89
all 2649
imp 2650 89
imp 2596 2651
imp 2652 89
imp 2592 2653
imp 2654 89
* 613 340
s 2656
= 7 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 5
= 493 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
imp 2670 631
imp 2671 89
imp 2672 89
imp 2655 2673
imp 2674 89
imp 2675 89
imp 465 2676
imp 2677 89
imp 2678 89
imp 441 2679
imp 2680 89
imp 2681 89
imp 2586 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 679
imp 2700 89
imp 2701 89
imp 325 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2562 2710
all 2711
imp 2712 89
imp 1776 2713
imp 2714 89
imp 2715 89
imp 305 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
= 370 1514
imp 2725 89
all 2726
imp 2727 89
+ 1519 368
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2728 2734
imp 2735 89
imp 2736 89
imp 1512 2737
imp 2738 89
imp 2739 89
imp 339 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
+ 1403 1
= 2749 469
imp 2750 89
all 2751
imp 2752 89
imp 2753 474
= 476 1148
imp 2755 89
all 2756
imp 2757 89
= 481 400
= 169 493
imp 2760 89
all 2761
imp 2762 89
imp 2763 364
all 2764
all 2765
s 1470
* 2767 5
s 2768
= 492 2769
imp 2770 89
all 2771
imp 2772 89
* 1 2769
+ 2774 316
= 17 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2773 2780
imp 2781 89
imp 2782 89
imp 2766 2783
imp 2784 89
imp 2785 89
imp 339 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 591
imp 2795 89
imp 2796 89
imp 2759 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2758 2811
imp 2812 89
imp 2754 2813
imp 2814 89
* 613 466
s 2816
= 7 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 5
= 400 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 631
imp 2831 89
imp 2832 89
imp 2815 2833
imp 2834 89
imp 2835 89
imp 465 2836
imp 2837 89
imp 2838 89
imp 441 2839
imp 2840 89
imp 2841 89
imp 2748 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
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
s 1291
+ 2860 1
* 1974 5
s 2862
= 2861 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 1291
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
= 7 410
imp 2877 89
all 2878
imp 2879 89
imp 2880 2710
all 2881
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 89
imp 305 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2859 2894
imp 2724 2895
all 2896
all 2897
all 2898
all 2899
all 2900
all 2901
all 2902
v n18
= 169 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 364
all 2909
all 2910
s 340
* 2912 5
s 2913
= 370 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 368
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2911 2928
imp 2929 89
imp 2930 89
imp 339 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
+ 1478 1
= 2940 469
imp 2941 89
all 2942
imp 2943 89
imp 2944 474
= 476 614
imp 2946 89
all 2947
imp 2948 89
= 481 340
v n21
= 169 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 364
all 2956
all 2957
s 483
* 2959 5
s 2960
= 492 2961
imp 2962 89
all 2963
imp 2964 89
* 1 2961
+ 2966 316
= 17 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2965 2972
imp 2973 89
imp 2974 89
imp 2958 2975
imp 2976 89
imp 2977 89
imp 339 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 591
imp 2987 89
imp 2988 89
imp 2950 2989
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
imp 2949 3003
imp 3004 89
imp 2945 3005
imp 3006 89
* 613 1470
s 3008
= 7 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 5
= 340 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
imp 3022 631
imp 3023 89
imp 3024 89
imp 3007 3025
imp 3026 89
imp 3027 89
imp 465 3028
imp 3029 89
imp 3030 89
imp 441 3031
imp 3032 89
imp 3033 89
imp 2939 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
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
imp 3051 679
imp 3052 89
imp 3053 89
imp 325 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 452 3062
all 3063
imp 3064 89
imp 1105 3065
imp 3066 89
imp 3067 89
imp 305 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
all 3079
all 3080
all 3081
all 3082
all 3083
= 128 469
imp 3085 89
all 3086
imp 3087 89
= 370 368
imp 3089 89
all 3090
imp 3091 89
imp 3092 474
= 2428 368
imp 3094 89
all 3095
imp 3096 89
= 2433 412
imp 1505 2485
imp 3099 89
imp 3100 89
imp 3098 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3097 3115
imp 3116 89
imp 3093 3117
imp 3118 89
* 369 340
s 3120
= 7 3121
imp 3122 89
all 3123
imp 3124 89
* 1 3121
+ 3126 5
= 493 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3125 3132
imp 3133 89
imp 3134 631
imp 3135 89
imp 3136 89
imp 3119 3137
imp 3138 89
imp 3139 89
imp 465 3140
imp 3141 89
imp 3142 89
imp 2421 3143
imp 3144 89
imp 3145 89
imp 2586 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 1157 3163
imp 1296 3164
all 3165
all 3166
= 555 1861
imp 3168 89
all 3169
imp 3170 89
+ 1866 112
= 17 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 3179 89
imp 1859 3180
imp 3181 89
imp 3182 89
imp 339 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
= 492 557
imp 3192 89
all 3193
imp 3194 89
+ 562 316
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
= 7 368
imp 3204 89
all 3205
imp 3206 89
* 491 614
s 3208
= 169 3209
imp 3210 89
all 3211
imp 3212 89
* 1 3209
+ 3214 17
= 371 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3213 3220
imp 3221 89
+ 401 1
= 3223 316
imp 3224 89
all 3225
imp 3226 89
imp 3227 191
+ 316 1
= 3229 400
imp 3230 89
all 3231
imp 3232 89
+ 469 112
= 3234 1470
= 169 2606
imp 3236 89
all 3237
imp 3238 89
imp 3239 364
all 3240
all 3241
s 2904
* 3243 5
s 3244
= 492 3245
imp 3246 89
all 3247
imp 3248 89
* 1 3245
+ 3250 316
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 89
imp 3242 3259
imp 3260 89
imp 3261 89
imp 339 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
= 523 1827
imp 3271 89
all 3272
imp 3273 89
+ 1832 127
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 1825 3283
imp 3284 89
imp 3285 89
imp 339 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 1949
imp 3295 89
imp 3296 89
imp 3270 3297
imp 3298 89
imp 3299 89
imp 3235 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3233 3314
imp 3315 89
imp 3228 3316
imp 3317 89
= 17 59
imp 3319 89
imp 3318 3320
imp 3321 89
imp 3322 89
imp 3222 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 679
imp 3332 89
imp 3333 89
imp 325 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3207 3342
all 3343
imp 3344 89
imp 3203 3345
imp 3346 89
imp 3347 89
imp 305 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
= 523 557
imp 3357 89
all 3358
imp 3359 89
+ 562 127
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3360 3366
imp 3367 89
= 370 2609
imp 3369 89
all 3370
imp 3371 89
+ 2614 368
= 17 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3372 3378
imp 3379 89
imp 3380 89
imp 2605 3381
imp 3382 89
imp 3383 89
imp 339 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
+ 2767 1
= 3393 469
imp 3394 89
all 3395
imp 3396 89
imp 3397 474
= 476 1470
imp 3399 89
all 3400
imp 3401 89
= 481 2904
v n23
= 169 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 364
all 3409
all 3410
s 2951
* 3412 5
s 3413
= 492 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 316
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
imp 3427 89
imp 3411 3428
imp 3429 89
imp 3430 89
imp 339 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 591
imp 3440 89
imp 3441 89
imp 3403 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3402 3456
imp 3457 89
imp 3398 3458
imp 3459 89
* 613 483
s 3461
= 7 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 5
= 2606 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3475 631
imp 3476 89
imp 3477 89
imp 3460 3478
imp 3479 89
imp 3480 89
imp 465 3481
imp 3482 89
imp 3483 89
imp 441 3484
imp 3485 89
imp 3486 89
imp 3392 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 679
imp 3505 89
imp 3506 89
imp 325 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3207 3515
all 3516
imp 3517 89
imp 3368 3518
imp 3519 89
imp 3520 89
imp 305 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 37
imp 3356 3530
imp 3191 3531
imp 3167 3532
imp 3088 3533
all 3534
all 3535
all 3536
all 3537
all 3538
all 3539
all 3540
all 3541
all 3542
all 3543
imp 3544 3544
= 411 368
imp 3546 89
all 3547
imp 3548 89
= 555 1403
imp 3550 89
all 3551
imp 3552 89
* 237 614
s 3554
= 169 3555
imp 3556 89
all 3557
imp 3558 89
* 1 3555
+ 3560 17
= 371 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3559 3566
imp 3567 89
* 237 466
s 3569
= 7 3570
imp 3571 89
all 3572
imp 3573 89
* 1 3570
+ 3575 5
= 400 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3574 3581
imp 3582 89
= 59 0
= 169 413
imp 3585 89
all 3586
imp 3587 89
imp 3588 364
all 3589
all 3590
s 613
* 3592 5
s 3593
= 492 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 316
= 17 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 3607 89
imp 3591 3608
imp 3609 89
imp 3610 89
imp 339 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
= 7 1148
imp 3620 89
all 3621
imp 3622 89
* 491 3404
s 3624
= 169 3625
imp 3626 89
all 3627
imp 3628 89
v n24
* 1 3625
+ 3631 17
= 3630 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3629 3637
imp 3638 89
= 411 2961
imp 3640 89
all 3641
imp 3642 89
+ 2966 409
= 17 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3643 3649
imp 3650 89
imp 3651 89
imp 2958 3652
imp 3653 89
imp 3654 89
imp 339 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
s 494
+ 3664 1
= 3665 1148
imp 3666 89
all 3667
imp 3668 89
imp 3669 191
+ 1148 1
= 3671 494
imp 3672 89
all 3673
imp 3674 89
+ 400 112
= 3676 2607
v n25
s 3678
= 169 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 364
all 3684
all 3685
s 3404
s 3687
* 3688 5
s 3689
= 492 3690
imp 3691 89
all 3692
imp 3693 89
* 1 3690
+ 3695 316
= 17 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3694 3701
imp 3702 89
imp 3703 89
imp 3686 3704
imp 3705 89
imp 3706 89
imp 339 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
= 523 2769
imp 3716 89
all 3717
imp 3718 89
+ 2774 127
= 17 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3719 3725
imp 3726 89
imp 3727 89
imp 2766 3728
imp 3729 89
imp 3730 89
imp 339 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 1949
imp 3740 89
imp 3741 89
imp 3715 3742
imp 3743 89
imp 3744 89
imp 3677 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3675 3759
imp 3760 89
imp 3670 3761
imp 3762 89
= 127 59
imp 3764 89
imp 3763 3765
imp 3766 89
imp 3767 89
imp 1273 3768
imp 3769 89
imp 3770 89
imp 2016 3771
imp 3772 89
imp 3773 89
imp 3663 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
= 17 64
imp 3789 89
imp 3788 3790
imp 3791 89
imp 3792 89
imp 3639 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 679
imp 3802 89
imp 3803 89
imp 325 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3623 3812
all 3813
imp 3814 89
imp 1442 3815
imp 3816 89
imp 3817 89
imp 305 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
= 555 1301
imp 3827 89
all 3828
imp 3829 89
+ 1306 112
= 17 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
* 491 2951
s 3839
= 169 3840
imp 3841 89
all 3842
imp 3843 89
* 1 3840
+ 3845 17
= 2598 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3844 3851
imp 3852 89
imp 3853 3793
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 679
imp 3862 89
imp 3863 89
imp 325 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3623 3872
all 3873
imp 3874 89
imp 3838 3875
imp 3876 89
imp 3877 89
imp 305 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
+ 127 5
+ 112 25
= 3887 3888
imp 3889 89
imp 3886 3890
imp 3891 89
imp 3892 89
imp 3826 3893
imp 3894 89
imp 3895 89
imp 3619 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3584 3908
imp 3909 89
imp 3583 3910
imp 3568 3911
imp 3553 3912
all 3913
all 3914
all 3915
* 410 412
s 3917
= 492 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 316
= 466 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
* 410 469
s 3932
= 523 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 127
= 1148 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
= 523 3594
imp 3947 89
all 3948
imp 3949 89
+ 3599 127
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
= 7 1403
imp 3959 89
all 3960
imp 3961 89
= 370 2961
imp 3963 89
all 3964
imp 3965 89
+ 2966 368
= 17 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3966 3972
imp 3973 89
imp 3974 89
imp 2958 3975
imp 3976 89
imp 3977 89
imp 339 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
s 2912
+ 3987 1
= 3988 469
imp 3989 89
all 3990
imp 3991 89
imp 3992 474
= 476 2912
imp 3994 89
all 3995
imp 3996 89
= 481 2959
s 3630
= 169 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 364
all 4004
all 4005
s 2598
s 4007
* 4008 5
s 4009
= 492 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 316
= 17 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
imp 4023 89
imp 4006 4024
imp 4025 89
imp 4026 89
imp 339 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 591
imp 4036 89
imp 4037 89
imp 3998 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 3997 4052
imp 4053 89
imp 3993 4054
imp 4055 89
* 613 2606
s 4057
= 7 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 5
= 2951 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
imp 4071 631
imp 4072 89
imp 4073 89
imp 4056 4074
imp 4075 89
imp 4076 89
imp 465 4077
imp 4078 89
imp 4079 89
imp 441 4080
imp 4081 89
imp 4082 89
imp 3986 4083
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
imp 4097 89
all 4098
imp 4099 89
imp 4100 679
imp 4101 89
imp 4102 89
imp 325 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 3962 4111
all 4112
imp 4113 89
imp 3958 4114
imp 4115 89
imp 4116 89
imp 305 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
= 555 3594
imp 4126 89
all 4127
imp 4128 89
+ 3599 112
= 17 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
* 613 2904
s 4138
= 7 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 5
= 483 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
imp 4152 631
imp 4153 89
imp 4154 89
imp 4056 4155
imp 4156 89
imp 4157 89
imp 465 4158
imp 4159 89
imp 4160 89
imp 441 4161
imp 4162 89
imp 4163 89
imp 3986 4164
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
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 679
imp 4182 89
imp 4183 89
imp 325 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 3962 4192
all 4193
imp 4194 89
imp 4137 4195
imp 4196 89
imp 4197 89
imp 305 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
* 491 17
+ 1 4207
= 5 4208
imp 4206 4209
imp 4125 4210
imp 1430 4211
imp 3946 4212
imp 3931 4213
imp 3916 4214
imp 3549 4215
all 4216
all 4217
all 4218
all 4219
all 4220
all 4221
all 4222
all 4223
all 4224
all 4225
all 4226
imp 4227 4227
= 7 3209
imp 4229 89
all 4230
imp 4231 89
+ 3214 5
= 371 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
all 4241
* 168 371
s 4243
= 7 4244
imp 4245 89
all 4246
imp 4247 89
* 1 4244
+ 4249 5
= 1470 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 340 272
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 261 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
all 4270
hyp
spec 289 400 4272
spec 4271 466 4273
spec 4260 112 4274
+ 5 1205
= 17 4276
* 410 400
s 4278
= 7 4279
imp 4280 89
all 4281
imp 4282 89
* 1 4279
+ 4284 5
= 614 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4283 4290
imp 4291 89
imp 4292 89
all 4293
* 168 614
s 4295
= 7 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 5
= 371 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
= 1470 272
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 261 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
all 4322
spec 289 466 4272
spec 4323 412 4324
spec 4312 127 4325
* 491 127
+ 17 4327
= 112 4328
= 555 2254
imp 4330 89
all 4331
imp 4332 89
+ 2259 112
= 17 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4333 4339
imp 4340 89
= 7 413
imp 4342 89
all 4343
imp 4344 89
v n26
= 169 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 364
all 4351
all 4352
* 3999 5
s 4354
= 370 4355
imp 4356 89
all 4357
imp 4358 89
* 1 4355
+ 4360 368
= 17 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4359 4366
imp 4367 89
imp 4368 89
imp 4353 4369
imp 4370 89
imp 4371 89
imp 339 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
= 3665 469
imp 4381 89
all 4382
imp 4383 89
imp 4384 474
= 476 494
imp 4386 89
all 4387
imp 4388 89
= 481 2607
imp 3715 591
imp 4391 89
imp 4392 89
imp 4390 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4389 4407
imp 4408 89
imp 4385 4409
imp 4410 89
* 613 3678
s 4412
= 7 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 5
= 4346 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
imp 4426 631
imp 4427 89
imp 4428 89
imp 4411 4429
imp 4430 89
imp 4431 89
imp 465 4432
imp 4433 89
imp 4434 89
imp 441 4435
imp 4436 89
imp 4437 89
imp 4380 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 679
imp 4456 89
imp 4457 89
imp 325 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4345 4466
all 4467
imp 4468 89
imp 4341 4469
imp 4470 89
imp 4471 89
imp 305 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
v n27
= 169 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 364
all 4488
all 4489
* 3679 5
s 4491
= 370 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 368
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 4505 89
imp 4490 4506
imp 4507 89
imp 4508 89
imp 339 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
s 3243
+ 4518 1
= 4519 469
imp 4520 89
all 4521
imp 4522 89
imp 4523 474
= 476 3243
imp 4525 89
all 4526
imp 4527 89
= 481 3412
s 4346
= 169 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 364
all 4535
all 4536
s 3999
* 4538 5
s 4539
= 492 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 316
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
imp 4553 89
imp 4537 4554
imp 4555 89
imp 4556 89
imp 339 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 591
imp 4566 89
imp 4567 89
imp 4529 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4528 4582
imp 4583 89
imp 4524 4584
imp 4585 89
* 613 4346
s 4587
= 7 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 5
= 4483 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
imp 4601 631
imp 4602 89
imp 4603 89
imp 4586 4604
imp 4605 89
imp 4606 89
imp 465 4607
imp 4608 89
imp 4609 89
imp 441 4610
imp 4611 89
imp 4612 89
imp 4517 4613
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
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 679
imp 4631 89
imp 4632 89
imp 325 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 452 4641
all 4642
imp 4643 89
imp 1105 4644
imp 4645 89
imp 4646 89
imp 305 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
v n28
= 169 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 364
all 4664
all 4665
* 4530 5
s 4667
= 370 4668
imp 4669 89
all 4670
imp 4671 89
* 1 4668
+ 4673 368
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
imp 4681 89
imp 4666 4682
imp 4683 89
imp 4684 89
imp 339 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
* 613 4483
s 4694
= 7 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 5
= 4659 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
imp 4708 631
imp 4709 89
imp 4710 89
imp 3007 4711
imp 4712 89
imp 4713 89
imp 465 4714
imp 4715 89
imp 4716 89
imp 441 4717
imp 4718 89
imp 4719 89
imp 4693 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 679
imp 4738 89
imp 4739 89
imp 325 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 452 4748
all 4749
imp 4750 89
imp 1105 4751
imp 4752 89
imp 4753 89
imp 305 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
all 4765
* 613 4659
s 4767
= 7 4768
imp 4769 89
all 4770
imp 4771 89
v n29
* 1 4768
+ 4774 5
= 4773 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4772 4780
imp 4781 89
imp 4782 631
imp 4783 89
imp 4784 89
imp 3007 4785
imp 4786 89
imp 4787 89
imp 465 4788
imp 4789 89
imp 4790 89
imp 441 4791
imp 4792 89
imp 4793 89
imp 2939 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 679
imp 4812 89
imp 4813 89
imp 325 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 452 4822
all 4823
imp 4824 89
imp 1105 4825
imp 4826 89
imp 4827 89
imp 305 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
all 4839
all 4840
v n30
= 4842 3015
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 3013 4847
imp 4848 89
imp 4849 631
imp 4850 89
imp 4851 89
imp 3007 4852
imp 4853 89
imp 4854 89
imp 465 4855
imp 4856 89
imp 4857 89
imp 441 4858
imp 4859 89
imp 4860 89
imp 2939 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 679
imp 4879 89
imp 4880 89
imp 325 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 452 4889
all 4890
imp 4891 89
imp 1105 4892
imp 4893 89
imp 4894 89
imp 305 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
all 4906
all 4907
all 4908
spec 3083 371 4272
spec 4909 614 4910
spec 4841 412 4911
spec 4766 491 4912
spec 4658 491 4913
* 410 316
+ 112 4915
= 127 4916
= 555 416
imp 4918 89
all 4919
imp 4920 89
+ 421 112
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
= 7 467
imp 4930 89
all 4931
imp 4932 89
* 613 3630
s 4934
= 7 4935
imp 4936 89
all 4937
imp 4938 89
* 1 4935
+ 4940 5
= 3678 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4939 4946
imp 4947 89
imp 4948 631
imp 4949 89
imp 4950 89
imp 4586 4951
imp 4952 89
imp 4953 89
imp 465 4954
imp 4955 89
imp 4956 89
imp 441 4957
imp 4958 89
imp 4959 89
imp 4517 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 679
imp 4978 89
imp 4979 89
imp 325 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4933 4988
all 4989
imp 4990 89
imp 4929 4991
imp 4992 89
imp 4993 89
imp 305 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
s 2959
+ 5005 1
= 5006 469
imp 5007 89
all 5008
imp 5009 89
imp 5010 474
= 476 2959
imp 5012 89
all 5013
imp 5014 89
= 481 4007
s 4483
= 169 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 364
all 5022
all 5023
s 3679
* 5025 5
s 5026
= 492 5027
imp 5028 89
all 5029
imp 5030 89
* 1 5027
+ 5032 316
= 17 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5031 5038
imp 5039 89
imp 5040 89
imp 5024 5041
imp 5042 89
imp 5043 89
imp 339 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 591
imp 5053 89
imp 5054 89
imp 5016 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5015 5069
imp 5070 89
imp 5011 5071
imp 5072 89
imp 5073 4429
imp 5074 89
imp 5075 89
imp 465 5076
imp 5077 89
imp 5078 89
imp 441 5079
imp 5080 89
imp 5081 89
imp 4693 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 679
imp 5100 89
imp 5101 89
imp 325 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 452 5110
all 5111
imp 5112 89
imp 1105 5113
imp 5114 89
imp 5115 89
imp 305 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
= 169 4773
imp 5128 89
all 5129
imp 5130 89
imp 5131 364
all 5132
all 5133
* 5017 5
s 5135
= 370 5136
imp 5137 89
all 5138
imp 5139 89
* 1 5136
+ 5141 368
= 17 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 5140 5147
imp 5148 89
imp 5149 89
imp 5134 5150
imp 5151 89
imp 5152 89
imp 339 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 3007 4604
imp 5162 89
imp 5163 89
imp 465 5164
imp 5165 89
imp 5166 89
imp 441 5167
imp 5168 89
imp 5169 89
imp 5161 5170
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
imp 5184 89
all 5185
imp 5186 89
imp 5187 679
imp 5188 89
imp 5189 89
imp 325 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 452 5198
all 5199
imp 5200 89
imp 1105 5201
imp 5202 89
imp 5203 89
imp 305 5204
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
imp 2939 4720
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
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 679
imp 5234 89
imp 5235 89
imp 325 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 452 5244
all 5245
imp 5246 89
imp 1105 5247
imp 5248 89
imp 5249 89
imp 305 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
all 5261
all 5262
= 4773 3015
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 3013 5268
imp 5269 89
imp 5270 631
imp 5271 89
imp 5272 89
imp 3007 5273
imp 5274 89
imp 5275 89
imp 465 5276
imp 5277 89
imp 5278 89
imp 441 5279
imp 5280 89
imp 5281 89
imp 2939 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 679
imp 5300 89
imp 5301 89
imp 325 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 452 5310
all 5311
imp 5312 89
imp 1105 5313
imp 5314 89
imp 5315 89
imp 305 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
all 5327
all 5328
all 5329
spec 3083 614 4272
spec 5330 400 5331
spec 5263 466 5332
spec 5216 410 5333
spec 5127 410 5334
* 369 409
+ 127 5336
= 316 5337
= 409 1
= 17 1
+ 1 5336
* 613 368
+ 1 5342
+ 316 5342
= 5343 5344
= 1 5
= 1 316
= 370 416
imp 5348 89
all 5349
imp 5350 89
+ 421 368
= 17 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
* 491 340
s 5360
= 169 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 17
= 493 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
s 2767
+ 5375 1
= 5376 316
imp 5377 89
all 5378
imp 5379 89
imp 5380 191
= 3229 2767
imp 5382 89
all 5383
imp 5384 89
= 3234 3243
= 169 3687
imp 5387 89
all 5388
imp 5389 89
imp 5390 364
all 5391
all 5392
s 3412
* 5394 5
s 5395
= 492 5396
imp 5397 89
all 5398
imp 5399 89
* 1 5396
+ 5401 316
= 17 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5400 5407
imp 5408 89
imp 5409 89
imp 5393 5410
imp 5411 89
imp 5412 89
imp 339 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 3297
imp 5422 89
imp 5423 89
imp 5386 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5385 5438
imp 5439 89
imp 5381 5440
imp 5441 89
imp 5442 3320
imp 5443 89
imp 5444 89
imp 5374 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 679
imp 5454 89
imp 5455 89
imp 325 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 4933 5464
all 5465
imp 5466 89
imp 5359 5467
imp 5468 89
imp 5469 89
imp 305 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
= 2749 2769
imp 5479 89
all 5480
imp 5481 89
+ 2774 1148
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 89
imp 2766 5491
imp 5492 89
imp 5493 89
imp 339 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
* 168 466
s 5503
= 7 5504
imp 5505 89
all 5506
imp 5507 89
* 1 5504
+ 5509 5
= 400 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
= 169 3630
imp 5518 89
all 5519
imp 5520 89
imp 5521 364
all 5522
all 5523
* 4007 5
s 5525
= 370 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 368
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
imp 5539 89
imp 5524 5540
imp 5541 89
imp 5542 89
imp 339 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
* 369 2951
s 5552
= 7 5553
imp 5554 89
all 5555
imp 5556 89
* 1 5553
+ 5558 5
= 2598 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
imp 5566 631
imp 5567 89
imp 5568 89
imp 3119 5569
imp 5570 89
imp 5571 89
imp 465 5572
imp 5573 89
imp 5574 89
imp 2421 5575
imp 5576 89
imp 5577 89
imp 5551 5578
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
imp 5592 89
all 5593
imp 5594 89
imp 5517 5595
imp 1474 5596
all 5597
all 5598
= 2422 614
imp 5600 89
all 5601
imp 5602 89
= 2749 371
imp 5604 89
all 5605
imp 5606 89
* 168 400
s 5608
= 7 5609
imp 5610 89
all 5611
imp 5612 89
* 1 5609
+ 5614 5
= 614 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
= 169 3678
imp 5623 89
all 5624
imp 5625 89
imp 5626 364
all 5627
all 5628
* 3687 5
s 5630
= 370 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 368
= 17 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
imp 5644 89
imp 5629 5645
imp 5646 89
imp 5647 89
imp 339 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
* 369 2598
s 5657
= 7 5658
imp 5659 89
all 5660
imp 5661 89
* 1 5658
+ 5663 5
= 3404 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5662 5669
imp 5670 89
imp 5671 631
imp 5672 89
imp 5673 89
imp 3119 5674
imp 5675 89
imp 5676 89
imp 465 5677
imp 5678 89
imp 5679 89
imp 2421 5680
imp 5681 89
imp 5682 89
imp 5656 5683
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
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5622 5700
imp 344 5701
all 5702
all 5703
= 555 2914
imp 5705 89
all 5706
imp 5707 89
+ 2919 112
= 17 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5708 5714
imp 5715 89
imp 5716 89
imp 2911 5717
imp 5718 89
imp 5719 89
imp 339 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
= 2422 1991
imp 5729 89
all 5730
imp 5731 89
+ 1996 469
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5732 5738
imp 5739 89
= 7 401
imp 5741 89
all 5742
imp 5743 89
* 491 493
s 5745
= 169 5746
imp 5747 89
all 5748
imp 5749 89
* 1 5746
+ 5751 17
= 2904 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5750 5757
imp 5758 89
= 3988 316
imp 5760 89
all 5761
imp 5762 89
imp 5763 191
= 3229 2912
imp 5765 89
all 5766
imp 5767 89
= 3234 2959
imp 4035 3297
imp 5770 89
imp 5771 89
imp 5769 5772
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
imp 5768 5786
imp 5787 89
imp 5764 5788
imp 5789 89
imp 5790 3320
imp 5791 89
imp 5792 89
imp 5759 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 679
imp 5802 89
imp 5803 89
imp 325 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5744 5812
all 5813
imp 5814 89
imp 5740 5815
imp 5816 89
imp 5817 89
imp 305 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
= 523 1991
imp 5827 89
all 5828
imp 5829 89
+ 1996 127
= 17 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5830 5836
imp 5837 89
imp 5744 5110
all 5839
imp 5840 89
imp 5838 5841
imp 5842 89
imp 5843 89
imp 305 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
= 316 5
imp 5852 5853
imp 5826 5854
imp 5728 5855
imp 5704 5856
imp 5607 5857
+ 413 1
= 5859 1470
imp 5860 89
all 5861
imp 5862 89
* 369 3404
s 5864
= 7 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 5
= 3630 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
imp 5878 631
imp 5879 89
imp 5880 89
imp 3119 5881
imp 5882 89
imp 5883 89
imp 465 5884
imp 5885 89
imp 5886 89
imp 2421 5887
imp 5888 89
imp 5889 89
imp 4380 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 4309 5907
imp 2763 5908
all 5909
all 5910
= 555 496
imp 5912 89
all 5913
imp 5914 89
+ 501 112
= 17 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
imp 5923 89
imp 490 5924
imp 5925 89
imp 5926 89
imp 339 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
s 401
* 5936 5
s 5937
= 2749 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 1148
= 17 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
= 7 1478
imp 5952 89
all 5953
imp 5954 89
* 491 2904
s 5956
= 169 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 17
= 483 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
= 3665 316
imp 5971 89
all 5972
imp 5973 89
imp 5974 191
= 3229 494
imp 5976 89
all 5977
imp 5978 89
= 3234 2607
imp 3715 3297
imp 5981 89
imp 5982 89
imp 5980 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5979 5997
imp 5998 89
imp 5975 5999
imp 6000 89
imp 6001 3320
imp 6002 89
imp 6003 89
imp 5970 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 679
imp 6013 89
imp 6014 89
imp 325 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 5955 6023
all 6024
imp 6025 89
imp 5951 6026
imp 6027 89
imp 6028 89
imp 305 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
= 523 5938
imp 6038 89
all 6039
imp 6040 89
+ 5943 127
= 17 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6041 6047
imp 6048 89
s 2607
+ 6050 1
= 6051 469
imp 6052 89
all 6053
imp 6054 89
imp 6055 474
= 476 2607
imp 6057 89
all 6058
imp 6059 89
= 481 3687
s 4659
= 169 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 364
all 6067
all 6068
s 4530
* 6070 5
s 6071
= 492 6072
imp 6073 89
all 6074
imp 6075 89
* 1 6072
+ 6077 316
= 17 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6076 6083
imp 6084 89
imp 6085 89
imp 6069 6086
imp 6087 89
imp 6088 89
imp 339 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 591
imp 6098 89
imp 6099 89
imp 6061 6100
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
imp 6060 6114
imp 6115 89
imp 6056 6116
imp 6117 89
imp 6118 4604
imp 6119 89
imp 6120 89
imp 465 6121
imp 6122 89
imp 6123 89
imp 441 6124
imp 6125 89
imp 6126 89
imp 5161 6127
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
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 679
imp 6145 89
imp 6146 89
imp 325 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 5955 6155
all 6156
imp 6157 89
imp 6049 6158
imp 6159 89
imp 6160 89
imp 305 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
= 409 5
imp 6169 6170
imp 6037 6171
imp 5935 6172
imp 5911 6173
imp 5863 6174
all 6175
= 468 340
imp 6177 89
all 6178
imp 6179 89
* 369 3630
s 6181
= 7 6182
imp 6183 89
all 6184
imp 6185 89
* 1 6182
+ 6187 5
= 3678 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6186 6193
imp 6194 89
imp 6195 631
imp 6196 89
imp 6197 89
imp 3119 6198
imp 6199 89
imp 6200 89
imp 465 6201
imp 6202 89
imp 6203 89
imp 2421 6204
imp 6205 89
imp 6206 89
imp 4517 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 4257 6224
imp 2908 6225
all 6226
all 6227
= 555 3245
imp 6229 89
all 6230
imp 6231 89
+ 3250 112
= 17 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6232 6238
imp 6239 89
imp 6240 89
imp 3242 6241
imp 6242 89
imp 6243 89
imp 339 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
s 1478
* 6253 5
s 6254
= 492 6255
imp 6256 89
all 6257
imp 6258 89
* 1 6255
+ 6260 316
= 17 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6259 6266
imp 6267 89
= 7 372
imp 6269 89
all 6270
imp 6271 89
* 491 483
s 6273
= 169 6274
imp 6275 89
all 6276
imp 6277 89
* 1 6274
+ 6279 17
= 2606 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6278 6285
imp 6286 89
= 4519 316
imp 6288 89
all 6289
imp 6290 89
imp 6291 191
= 3229 3243
imp 6293 89
all 6294
imp 6295 89
= 3234 3412
imp 4565 3297
imp 6298 89
imp 6299 89
imp 6297 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6296 6314
imp 6315 89
imp 6292 6316
imp 6317 89
imp 6318 3320
imp 6319 89
imp 6320 89
imp 6287 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 679
imp 6330 89
imp 6331 89
imp 325 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6272 6340
all 6341
imp 6342 89
imp 6268 6343
imp 6344 89
imp 6345 89
imp 305 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
= 523 6255
imp 6355 89
all 6356
imp 6357 89
+ 6260 127
= 17 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6358 6364
imp 6365 89
= 169 4842
imp 6367 89
all 6368
imp 6369 89
imp 6370 364
all 6371
all 6372
* 6062 5
s 6374
= 370 6375
imp 6376 89
all 6377
imp 6378 89
* 1 6375
+ 6380 368
= 17 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6379 6386
imp 6387 89
imp 6388 89
imp 6373 6389
imp 6390 89
imp 6391 89
imp 339 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
+ 5394 1
= 6401 469
imp 6402 89
all 6403
imp 6404 89
imp 6405 474
= 476 3412
imp 6407 89
all 6408
imp 6409 89
= 481 3999
s 4773
= 169 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 364
all 6417
all 6418
s 5017
* 6420 5
s 6421
= 492 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 316
= 17 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
imp 6435 89
imp 6419 6436
imp 6437 89
imp 6438 89
imp 339 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 591
imp 6448 89
imp 6449 89
imp 6411 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6410 6464
imp 6465 89
imp 6406 6466
imp 6467 89
imp 6468 4711
imp 6469 89
imp 6470 89
imp 465 6471
imp 6472 89
imp 6473 89
imp 441 6474
imp 6475 89
imp 6476 89
imp 6400 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 679
imp 6495 89
imp 6496 89
imp 325 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6272 6505
all 6506
imp 6507 89
imp 6366 6508
imp 6509 89
imp 6510 89
imp 305 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 37
imp 6354 6520
imp 6252 6521
imp 6228 6522
imp 6180 6523
all 6524
all 6525
= 128 493
imp 6527 89
all 6528
imp 6529 89
* 168 1470
s 6531
= 7 6532
imp 6533 89
all 6534
imp 6535 89
* 1 6532
+ 6537 5
= 340 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6536 6543
imp 6544 89
* 369 3678
s 6546
= 7 6547
imp 6548 89
all 6549
imp 6550 89
* 1 6547
+ 6552 5
= 4346 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6551 6558
imp 6559 89
imp 6560 631
imp 6561 89
imp 6562 89
imp 3119 6563
imp 6564 89
imp 6565 89
imp 465 6566
imp 6567 89
imp 6568 89
imp 2421 6569
imp 6570 89
imp 6571 89
imp 4693 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6545 6589
imp 487 6590
all 6591
all 6592
= 555 2961
imp 6594 89
all 6595
imp 6596 89
+ 2966 112
= 17 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
imp 6605 89
imp 2958 6606
imp 6607 89
imp 6608 89
imp 339 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
* 491 2606
s 6618
= 169 6619
imp 6620 89
all 6621
imp 6622 89
* 1 6619
+ 6624 17
= 2951 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6623 6630
imp 6631 89
= 5006 316
imp 6633 89
all 6634
imp 6635 89
imp 6636 191
= 3229 2959
imp 6638 89
all 6639
imp 6640 89
= 3234 4007
imp 5052 3297
imp 6643 89
imp 6644 89
imp 6642 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6641 6659
imp 6660 89
imp 6637 6661
imp 6662 89
imp 6663 3320
imp 6664 89
imp 6665 89
imp 6632 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 679
imp 6675 89
imp 6676 89
imp 325 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 3207 6685
all 6686
imp 6687 89
imp 3203 6688
imp 6689 89
imp 6690 89
imp 305 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
v n31
= 169 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 364
all 6705
all 6706
* 6412 5
s 6708
= 370 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 368
= 17 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
imp 6722 89
imp 6707 6723
imp 6724 89
imp 6725 89
imp 339 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
+ 4008 1
= 6735 469
imp 6736 89
all 6737
imp 6738 89
imp 6739 474
= 476 4007
imp 6741 89
all 6742
imp 6743 89
= 481 3679
s 4842
= 169 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 364
all 6751
all 6752
s 6062
* 6754 5
s 6755
= 492 6756
imp 6757 89
all 6758
imp 6759 89
* 1 6756
+ 6761 316
= 17 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6760 6767
imp 6768 89
imp 6769 89
imp 6753 6770
imp 6771 89
imp 6772 89
imp 339 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 591
imp 6782 89
imp 6783 89
imp 6745 6784
imp 6785 89
imp 6786 89
all 6787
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
imp 6744 6798
imp 6799 89
imp 6740 6800
imp 6801 89
imp 6802 4785
imp 6803 89
imp 6804 89
imp 465 6805
imp 6806 89
imp 6807 89
imp 441 6808
imp 6809 89
imp 6810 89
imp 6734 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 679
imp 6829 89
imp 6830 89
imp 325 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 3207 6839
all 6840
imp 6841 89
imp 3368 6842
imp 6843 89
imp 6844 89
imp 305 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 37
imp 6699 6854
imp 6617 6855
imp 6593 6856
imp 6530 6857
all 6858
all 6859
all 6860
= 128 2904
imp 6862 89
all 6863
imp 6864 89
* 168 340
s 6866
= 7 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 5
= 493 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
* 369 4346
s 6881
= 7 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 5
= 4483 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
imp 6895 631
imp 6896 89
imp 6897 89
imp 3119 6898
imp 6899 89
imp 6900 89
imp 465 6901
imp 6902 89
imp 6903 89
imp 2421 6904
imp 6905 89
imp 6906 89
imp 5161 6907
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
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6880 6924
imp 3239 6925
all 6926
all 6927
= 555 2609
imp 6929 89
all 6930
imp 6931 89
+ 2614 112
= 17 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6940 89
imp 2605 6941
imp 6942 89
imp 6943 89
imp 339 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 3853 3323
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 679
imp 6961 89
imp 6962 89
imp 325 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 3207 6971
all 6972
imp 6973 89
imp 3203 6974
imp 6975 89
imp 6976 89
imp 305 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
v n32
= 169 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 364
all 6991
all 6992
* 6746 5
s 6994
= 370 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 368
= 17 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
imp 7008 89
imp 6993 7009
imp 7010 89
imp 7011 89
imp 339 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
* 613 4773
s 7021
= 7 7022
imp 7023 89
all 7024
imp 7025 89
* 1 7022
+ 7027 5
= 4842 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7026 7033
imp 7034 89
imp 7035 631
imp 7036 89
imp 7037 89
imp 3460 7038
imp 7039 89
imp 7040 89
imp 465 7041
imp 7042 89
imp 7043 89
imp 441 7044
imp 7045 89
imp 7046 89
imp 7020 7047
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
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 679
imp 7065 89
imp 7066 89
imp 325 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 3207 7075
all 7076
imp 7077 89
imp 3368 7078
imp 7079 89
imp 7080 89
imp 305 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 37
imp 6985 7090
imp 6952 7091
imp 6928 7092
imp 6865 7093
all 7094
all 7095
all 7096
all 7097
= 128 483
imp 7099 89
all 7100
imp 7101 89
= 2904 1150
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 1147 7107
imp 7108 89
* 369 4483
s 7110
= 7 7111
imp 7112 89
all 7113
imp 7114 89
* 1 7111
+ 7116 5
= 4659 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7115 7122
imp 7123 89
imp 7124 631
imp 7125 89
imp 7126 89
imp 3119 7127
imp 7128 89
imp 7129 89
imp 465 7130
imp 7131 89
imp 7132 89
imp 2421 7133
imp 7134 89
imp 7135 89
imp 6400 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7109 7153
imp 2955 7154
all 7155
all 7156
= 555 3414
imp 7158 89
all 7159
imp 7160 89
+ 3419 112
= 17 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 7169 89
imp 3411 7170
imp 7171 89
imp 7172 89
imp 339 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
= 3404 3215
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 3213 7186
imp 7187 89
imp 7188 3323
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 679
imp 7197 89
imp 7198 89
imp 325 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 3207 7207
all 7208
imp 7209 89
imp 3203 7210
imp 7211 89
imp 7212 89
imp 305 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
v n33
= 169 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 364
all 7227
all 7228
s 6700
* 7230 5
s 7231
= 370 7232
imp 7233 89
all 7234
imp 7235 89
* 1 7232
+ 7237 368
= 17 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7236 7243
imp 7244 89
imp 7245 89
imp 7229 7246
imp 7247 89
imp 7248 89
imp 339 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
* 613 4842
s 7258
= 7 7259
imp 7260 89
all 7261
imp 7262 89
* 1 7259
+ 7264 5
= 6700 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7263 7270
imp 7271 89
imp 7272 631
imp 7273 89
imp 7274 89
imp 3460 7275
imp 7276 89
imp 7277 89
imp 465 7278
imp 7279 89
imp 7280 89
imp 441 7281
imp 7282 89
imp 7283 89
imp 7257 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 679
imp 7302 89
imp 7303 89
imp 325 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 3207 7312
all 7313
imp 7314 89
imp 3368 7315
imp 7316 89
imp 7317 89
imp 305 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 37
imp 7221 7327
imp 7181 7328
imp 7157 7329
imp 7102 7330
all 7331
all 7332
all 7333
all 7334
all 7335
= 128 2606
imp 7337 89
all 7338
imp 7339 89
* 369 4659
s 7341
= 7 7342
imp 7343 89
all 7344
imp 7345 89
* 1 7342
+ 7347 5
= 4773 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7346 7353
imp 7354 89
imp 7355 631
imp 7356 89
imp 7357 89
imp 3119 7358
imp 7359 89
imp 7360 89
imp 465 7361
imp 7362 89
imp 7363 89
imp 2421 7364
imp 7365 89
imp 7366 89
imp 6734 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 1157 7384
imp 2602 7385
all 7386
all 7387
= 555 5526
imp 7389 89
all 7390
imp 7391 89
+ 5531 112
= 17 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7392 7398
imp 7399 89
imp 7400 89
imp 5524 7401
imp 7402 89
imp 7403 89
imp 339 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
v n34
= 169 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 364
all 7418
all 7419
s 6986
* 7421 5
s 7422
= 370 7423
imp 7424 89
all 7425
imp 7426 89
* 1 7423
+ 7428 368
= 17 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
imp 7436 89
imp 7420 7437
imp 7438 89
imp 7439 89
imp 339 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
* 613 6700
s 7449
= 7 7450
imp 7451 89
all 7452
imp 7453 89
* 1 7450
+ 7455 5
= 6986 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7454 7461
imp 7462 89
imp 7463 631
imp 7464 89
imp 7465 89
imp 3460 7466
imp 7467 89
imp 7468 89
imp 465 7469
imp 7470 89
imp 7471 89
imp 441 7472
imp 7473 89
imp 7474 89
imp 7448 7475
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
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 679
imp 7493 89
imp 7494 89
imp 325 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 3207 7503
all 7504
imp 7505 89
imp 3368 7506
imp 7507 89
imp 7508 89
imp 305 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 37
imp 3356 7518
imp 7412 7519
imp 7388 7520
imp 7340 7521
all 7522
all 7523
all 7524
all 7525
all 7526
all 7527
* 369 4773
s 7529
= 7 7530
imp 7531 89
all 7532
imp 7533 89
* 1 7530
+ 7535 5
= 4842 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7534 7541
imp 7542 89
imp 7543 631
imp 7544 89
imp 7545 89
imp 3119 7546
imp 7547 89
imp 7548 89
imp 465 7549
imp 7550 89
imp 7551 89
imp 2421 7552
imp 7553 89
imp 7554 89
imp 2586 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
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
imp 1157 7572
imp 1296 7573
all 7574
all 7575
* 613 6986
s 7577
= 7 7578
imp 7579 89
all 7580
imp 7581 89
* 1 7578
+ 7583 5
= 7222 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7582 7589
imp 7590 89
imp 7591 631
imp 7592 89
imp 7593 89
imp 3460 7594
imp 7595 89
imp 7596 89
imp 465 7597
imp 7598 89
imp 7599 89
imp 441 7600
imp 7601 89
imp 7602 89
imp 3392 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 679
imp 7621 89
imp 7622 89
imp 325 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 3207 7631
all 7632
imp 7633 89
imp 3368 7634
imp 7635 89
imp 7636 89
imp 305 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 37
imp 3356 7646
imp 3191 7647
imp 7576 7648
imp 3088 7649
all 7650
all 7651
all 7652
all 7653
all 7654
all 7655
all 7656
= 6700 3127
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 3125 7662
imp 7663 89
imp 7664 631
imp 7665 89
imp 7666 89
imp 3119 7667
imp 7668 89
imp 7669 89
imp 465 7670
imp 7671 89
imp 7672 89
imp 2421 7673
imp 7674 89
imp 7675 89
imp 2586 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 1157 7693
imp 1296 7694
all 7695
all 7696
= 7413 3468
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 3466 7702
imp 7703 89
imp 7704 631
imp 7705 89
imp 7706 89
imp 3460 7707
imp 7708 89
imp 7709 89
imp 465 7710
imp 7711 89
imp 7712 89
imp 441 7713
imp 7714 89
imp 7715 89
imp 3392 7716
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
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 679
imp 7734 89
imp 7735 89
imp 325 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 3207 7744
all 7745
imp 7746 89
imp 3368 7747
imp 7748 89
imp 7749 89
imp 305 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 37
imp 3356 7759
imp 3191 7760
imp 7697 7761
imp 3088 7762
all 7763
all 7764
all 7765
all 7766
all 7767
all 7768
all 7769
all 7770
mp 3544 4272 4272
spec 3543 371 7772
spec 7771 614 7773
spec 7657 400 7774
spec 7528 1148 7775
spec 7336 469 7776
spec 7098 369 7777
spec 6861 369 7778
spec 6526 127 7779
spec 6176 1 7780
spec 5858 409 7781
mp 5603 7782 4272
mp 5599 7783 4272
mp 5502 7784 4272
mp 5478 7785 4272
mp 5002 7786 4272
refl 127
law 7788
subst 5347 127 1 7787 7789
refl 1
law 7791
subst 5346 1 127 7790 7792
refl 5337
law 7794
subst 5345 127 1 7793 7795
imp 4933 4641
all 7797
imp 7798 89
imp 1933 7799
imp 7800 89
imp 7801 89
imp 305 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
* 613 371
s 7811
= 555 7812
imp 7813 89
all 7814
imp 7815 89
* 1 7812
+ 7817 112
= 1470 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7816 7823
imp 7824 89
= 523 2657
imp 7826 89
all 7827
imp 7828 89
+ 2662 127
= 493 7830
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7829 7835
imp 7836 89
= 555 467
imp 7838 89
all 7839
imp 7840 89
* 237 483
s 7842
= 169 7843
imp 7844 89
all 7845
imp 7846 89
* 1 7843
+ 7848 17
= 2606 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
* 237 493
s 7857
= 7 7858
imp 7859 89
all 7860
imp 7861 89
* 1 7858
+ 7863 5
= 2904 7864
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 7862 7869
imp 7870 89
* 491 4773
s 7872
= 169 7873
imp 7874 89
all 7875
imp 7876 89
* 1 7873
+ 7878 17
= 4842 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7877 7884
imp 7885 89
imp 7886 3793
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 679
imp 7895 89
imp 7896 89
imp 325 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 3623 7905
all 7906
imp 7907 89
imp 1442 7908
imp 7909 89
imp 7910 89
imp 305 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
* 491 4483
s 7920
= 169 7921
imp 7922 89
all 7923
imp 7924 89
* 1 7921
+ 7926 17
= 4659 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7925 7932
imp 7933 89
imp 7934 3793
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 679
imp 7943 89
imp 7944 89
imp 325 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 3623 7953
all 7954
imp 7955 89
imp 3838 7956
imp 7957 89
imp 7958 89
imp 305 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 3890
imp 7968 89
imp 7969 89
imp 7919 7970
imp 7971 89
imp 7972 89
imp 3619 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 3584 7985
imp 7986 89
imp 7871 7987
imp 7856 7988
imp 7841 7989
all 7990
all 7991
all 7992
= 555 401
imp 7994 89
all 7995
imp 7996 89
* 237 2606
s 7998
= 169 7999
imp 8000 89
all 8001
imp 8002 89
* 1 7999
+ 8004 17
= 2951 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8003 8010
imp 8011 89
* 237 2904
s 8013
= 7 8014
imp 8015 89
all 8016
imp 8017 89
* 1 8014
+ 8019 5
= 483 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8018 8025
imp 8026 89
* 491 4842
s 8028
= 169 8029
imp 8030 89
all 8031
imp 8032 89
* 1 8029
+ 8034 17
= 6700 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
imp 8042 3793
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 679
imp 8051 89
imp 8052 89
imp 325 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 3623 8061
all 8062
imp 8063 89
imp 1442 8064
imp 8065 89
imp 8066 89
imp 305 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
* 491 4659
s 8076
= 169 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 17
= 4773 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
imp 8090 3793
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 679
imp 8099 89
imp 8100 89
imp 325 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 3623 8109
all 8110
imp 8111 89
imp 3838 8112
imp 8113 89
imp 8114 89
imp 305 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 3890
imp 8124 89
imp 8125 89
imp 8075 8126
imp 8127 89
imp 8128 89
imp 3619 8129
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
imp 8140 89
imp 3584 8141
imp 8142 89
imp 8027 8143
imp 8012 8144
imp 7997 8145
all 8146
all 8147
all 8148
* 1403 493
s 8150
= 492 8151
imp 8152 89
all 8153
imp 8154 89
* 1 8151
+ 8156 316
= 2904 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8155 8162
imp 8163 89
* 1403 1470
s 8165
= 523 8166
imp 8167 89
all 8168
imp 8169 89
* 1 8166
+ 8171 127
= 340 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8170 8177
imp 8178 89
= 5859 2914
imp 8180 89
all 8181
imp 8182 89
+ 2919 412
= 17 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 8183 8189
imp 8190 89
imp 8191 89
imp 2911 8192
imp 8193 89
imp 8194 89
imp 339 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 5073 4711
imp 8204 89
imp 8205 89
imp 465 8206
imp 8207 89
imp 8208 89
imp 441 8209
imp 8210 89
imp 8211 89
imp 4693 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 679
imp 8230 89
imp 8231 89
imp 325 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 5744 8240
all 8241
imp 8242 89
imp 2004 8243
imp 8244 89
imp 8245 89
imp 305 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
= 555 1991
imp 8255 89
all 8256
imp 8257 89
+ 1996 112
= 17 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
imp 8266 5841
imp 8267 89
imp 8268 89
imp 305 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
= 17 5343
imp 8277 8278
imp 8254 8279
imp 8203 8280
imp 8179 8281
imp 8164 8282
imp 8149 8283
imp 5607 8284
= 555 1478
imp 8286 89
all 8287
imp 8288 89
* 237 2951
s 8290
= 169 8291
imp 8292 89
all 8293
imp 8294 89
* 1 8291
+ 8296 17
= 2598 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8295 8302
imp 8303 89
= 7 7843
imp 8305 89
all 8306
imp 8307 89
+ 7848 5
= 2606 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8308 8314
imp 8315 89
* 491 6700
s 8317
= 169 8318
imp 8319 89
all 8320
imp 8321 89
* 1 8318
+ 8323 17
= 6986 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8322 8329
imp 8330 89
imp 8331 3793
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 679
imp 8340 89
imp 8341 89
imp 325 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 3623 8350
all 8351
imp 8352 89
imp 1442 8353
imp 8354 89
imp 8355 89
imp 305 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 3838 7908
imp 8365 89
imp 8366 89
imp 305 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 3890
imp 8376 89
imp 8377 89
imp 8364 8378
imp 8379 89
imp 8380 89
imp 3619 8381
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
imp 3584 8393
imp 8394 89
imp 8316 8395
imp 8304 8396
imp 8289 8397
all 8398
all 8399
all 8400
* 413 2904
s 8402
= 411 8403
imp 8404 89
all 8405
imp 8406 89
* 1 8403
+ 8408 409
= 483 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8407 8414
imp 8415 89
* 413 340
s 8417
= 492 8418
imp 8419 89
all 8420
imp 8421 89
* 1 8418
+ 8423 316
= 493 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8422 8429
imp 8430 89
= 468 496
imp 8432 89
all 8433
imp 8434 89
+ 501 466
= 17 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8435 8441
imp 8442 89
imp 8443 89
imp 490 8444
imp 8445 89
imp 8446 89
imp 339 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 6118 4785
imp 8456 89
imp 8457 89
imp 465 8458
imp 8459 89
imp 8460 89
imp 441 8461
imp 8462 89
imp 8463 89
imp 5161 8464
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
imp 8481 679
imp 8482 89
imp 8483 89
imp 325 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 5955 8492
all 8493
imp 8494 89
imp 6049 8495
imp 8496 89
imp 8497 89
imp 305 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
= 555 5938
imp 8507 89
all 8508
imp 8509 89
+ 5943 112
= 17 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 8510 8516
imp 8517 89
imp 8518 6158
imp 8519 89
imp 8520 89
imp 305 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
* 1403 469
+ 1 8530
= 5 8531
imp 8529 8532
imp 8506 8533
imp 8455 8534
imp 8431 8535
imp 8416 8536
imp 8401 8537
imp 5863 8538
all 8539
= 555 372
imp 8541 89
all 8542
imp 8543 89
* 237 2598
s 8545
= 169 8546
imp 8547 89
all 8548
imp 8549 89
* 1 8546
+ 8551 17
= 3404 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8550 8557
imp 8558 89
= 7 7999
imp 8560 89
all 8561
imp 8562 89
+ 8004 5
= 2951 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8563 8569
imp 8570 89
* 491 6986
s 8572
= 169 8573
imp 8574 89
all 8575
imp 8576 89
* 1 8573
+ 8578 17
= 7222 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8577 8584
imp 8585 89
imp 8586 3793
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 679
imp 8595 89
imp 8596 89
imp 325 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 3623 8605
all 8606
imp 8607 89
imp 1442 8608
imp 8609 89
imp 8610 89
imp 305 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 3838 8064
imp 8620 89
imp 8621 89
imp 305 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 3890
imp 8631 89
imp 8632 89
imp 8619 8633
imp 8634 89
imp 8635 89
imp 3619 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 3584 8648
imp 8649 89
imp 8571 8650
imp 8559 8651
imp 8544 8652
all 8653
all 8654
all 8655
* 467 483
s 8657
= 370 8658
imp 8659 89
all 8660
imp 8661 89
* 1 8658
+ 8663 368
= 2606 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8662 8669
imp 8670 89
* 467 493
s 8672
= 411 8673
imp 8674 89
all 8675
imp 8676 89
* 1 8673
+ 8678 409
= 2904 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8677 8684
imp 8685 89
imp 6468 7038
imp 8687 89
imp 8688 89
imp 465 8689
imp 8690 89
imp 8691 89
imp 441 8692
imp 8693 89
imp 8694 89
imp 6400 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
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
imp 8712 679
imp 8713 89
imp 8714 89
imp 325 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 6272 8723
all 8724
imp 8725 89
imp 6366 8726
imp 8727 89
imp 8728 89
imp 305 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
= 555 6255
imp 8738 89
all 8739
imp 8740 89
+ 6260 112
= 17 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8741 8747
imp 8748 89
imp 8749 6508
imp 8750 89
imp 8751 89
imp 305 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
* 413 17
+ 1 8761
= 5 8762
imp 8760 8763
imp 8737 8764
imp 3270 8765
imp 8686 8766
imp 8671 8767
imp 8656 8768
imp 6180 8769
all 8770
all 8771
= 3223 493
imp 8773 89
all 8774
imp 8775 89
= 555 2767
imp 8777 89
all 8778
imp 8779 89
* 237 3404
s 8781
= 169 8782
imp 8783 89
all 8784
imp 8785 89
* 1 8782
+ 8787 17
= 3630 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8786 8793
imp 8794 89
= 7 8291
imp 8796 89
all 8797
imp 8798 89
+ 8296 5
= 2598 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8799 8805
imp 8806 89
* 491 7222
s 8808
= 169 8809
imp 8810 89
all 8811
imp 8812 89
* 1 8809
+ 8814 17
= 7413 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8813 8820
imp 8821 89
imp 8822 3793
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 679
imp 8831 89
imp 8832 89
imp 325 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 3623 8841
all 8842
imp 8843 89
imp 1442 8844
imp 8845 89
imp 8846 89
imp 305 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 3838 8353
imp 8856 89
imp 8857 89
imp 305 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 3890
imp 8867 89
imp 8868 89
imp 8855 8869
imp 8870 89
imp 8871 89
imp 3619 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 3584 8884
imp 8885 89
imp 8807 8886
imp 8795 8887
imp 8780 8888
all 8889
all 8890
all 8891
* 401 2606
s 8893
= 2422 8894
imp 8895 89
all 8896
imp 8897 89
* 1 8894
+ 8899 469
= 2951 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8898 8905
imp 8906 89
* 401 2904
s 8908
= 523 8909
imp 8910 89
all 8911
imp 8912 89
* 1 8909
+ 8914 127
= 483 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8913 8920
imp 8921 89
s 372
* 8923 5
s 8924
= 523 8925
imp 8926 89
all 8927
imp 8928 89
* 1 8925
+ 8930 127
= 17 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8929 8936
imp 8937 89
= 7 2767
imp 8939 89
all 8940
imp 8941 89
imp 6802 7275
imp 8943 89
imp 8944 89
imp 465 8945
imp 8946 89
imp 8947 89
imp 441 8948
imp 8949 89
imp 8950 89
imp 6734 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 679
imp 8969 89
imp 8970 89
imp 325 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8942 8979
all 8980
imp 8981 89
imp 8938 8982
imp 8983 89
imp 8984 89
imp 305 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
= 555 8925
imp 8994 89
all 8995
imp 8996 89
+ 8930 112
= 17 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8997 9003
imp 9004 89
imp 8942 6839
all 9006
imp 9007 89
imp 9005 9008
imp 9009 89
imp 9010 89
imp 305 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
* 467 17
+ 1 9020
= 5 9021
imp 9019 9022
imp 8993 9023
imp 2986 9024
imp 8922 9025
imp 8907 9026
imp 8892 9027
imp 8776 9028
all 9029
all 9030
all 9031
= 2940 2904
imp 9033 89
all 9034
imp 9035 89
= 555 2912
imp 9037 89
all 9038
imp 9039 89
* 237 3630
s 9041
= 169 9042
imp 9043 89
all 9044
imp 9045 89
* 1 9042
+ 9047 17
= 3678 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9046 9053
imp 9054 89
= 7 8546
imp 9056 89
all 9057
imp 9058 89
+ 8551 5
= 3404 9060
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9059 9065
imp 9066 89
* 491 7413
s 9068
= 169 9069
imp 9070 89
all 9071
imp 9072 89
v n35
* 1 9069
+ 9075 17
= 9074 9076
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 9073 9081
imp 9082 89
imp 9083 3793
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 679
imp 9092 89
imp 9093 89
imp 325 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 3623 9102
all 9103
imp 9104 89
imp 1442 9105
imp 9106 89
imp 9107 89
imp 305 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 3838 8608
imp 9117 89
imp 9118 89
imp 305 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 3890
imp 9128 89
imp 9129 89
imp 9116 9130
imp 9131 89
imp 9132 89
imp 3619 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 3584 9145
imp 9146 89
imp 9067 9147
imp 9055 9148
imp 9040 9149
all 9150
all 9151
all 9152
* 1478 2951
s 9154
= 492 9155
imp 9156 89
all 9157
imp 9158 89
* 1 9155
+ 9160 316
= 2598 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 9159 9166
imp 9167 89
* 1478 483
s 9169
= 523 9170
imp 9171 89
all 9172
imp 9173 89
* 1 9170
+ 9175 127
= 2606 9176
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9174 9181
imp 9182 89
* 5375 5
s 9184
= 523 9185
imp 9186 89
all 9187
imp 9188 89
* 1 9185
+ 9190 127
= 17 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9189 9196
imp 9197 89
= 7 2912
imp 9199 89
all 9200
imp 9201 89
+ 3688 1
= 9203 469
imp 9204 89
all 9205
imp 9206 89
imp 9207 474
= 476 3687
imp 9209 89
all 9210
imp 9211 89
= 481 4530
= 169 7230
imp 9214 89
all 9215
imp 9216 89
imp 9217 364
all 9218
all 9219
s 6412
* 9221 5
s 9222
= 492 9223
imp 9224 89
all 9225
imp 9226 89
* 1 9223
+ 9228 316
= 17 9229
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 9227 9234
imp 9235 89
imp 9236 89
imp 9220 9237
imp 9238 89
imp 9239 89
imp 339 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 591
imp 9249 89
imp 9250 89
imp 9213 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9212 9265
imp 9266 89
imp 9208 9267
imp 9268 89
imp 9269 7466
imp 9270 89
imp 9271 89
imp 465 9272
imp 9273 89
imp 9274 89
imp 441 9275
imp 9276 89
imp 9277 89
imp 7020 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 679
imp 9296 89
imp 9297 89
imp 325 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9202 9306
all 9307
imp 9308 89
imp 9198 9309
imp 9310 89
imp 9311 89
imp 305 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
= 555 9185
imp 9321 89
all 9322
imp 9323 89
+ 9190 112
= 17 9325
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 9324 9330
imp 9331 89
imp 9269 7038
imp 9333 89
imp 9334 89
imp 465 9335
imp 9336 89
imp 9337 89
imp 441 9338
imp 9339 89
imp 9340 89
imp 7020 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 679
imp 9359 89
imp 9360 89
imp 325 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9202 9369
all 9370
imp 9371 89
imp 9332 9372
imp 9373 89
imp 9374 89
imp 305 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
* 401 17
+ 1 9384
= 5 9385
imp 9383 9386
imp 9320 9387
imp 2634 9388
imp 9183 9389
imp 9168 9390
imp 9153 9391
imp 9036 9392
all 9393
all 9394
all 9395
all 9396
= 411 483
imp 9398 89
all 9399
imp 9400 89
* 237 3678
s 9402
= 169 9403
imp 9404 89
all 9405
imp 9406 89
* 1 9403
+ 9408 17
= 4346 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 9407 9414
imp 9415 89
= 7 8782
imp 9417 89
all 9418
imp 9419 89
+ 8787 5
= 3630 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9420 9426
imp 9427 89
* 491 9074
s 9429
= 169 9430
imp 9431 89
all 9432
imp 9433 89
v n36
* 1 9430
+ 9436 17
= 9435 9437
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 9434 9442
imp 9443 89
imp 9444 3793
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 679
imp 9453 89
imp 9454 89
imp 325 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 3623 9463
all 9464
imp 9465 89
imp 1442 9466
imp 9467 89
imp 9468 89
imp 305 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 3838 8844
imp 9478 89
imp 9479 89
imp 305 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 3890
imp 9489 89
imp 9490 89
imp 9477 9491
imp 9492 89
imp 9493 89
imp 3619 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 3584 9506
imp 9507 89
imp 9428 9508
imp 9416 9509
imp 3553 9510
all 9511
all 9512
all 9513
* 410 2598
s 9515
= 492 9516
imp 9517 89
all 9518
imp 9519 89
* 1 9516
+ 9521 316
= 3404 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9520 9527
imp 9528 89
* 410 2606
s 9530
= 523 9531
imp 9532 89
all 9533
imp 9534 89
* 1 9531
+ 9536 127
= 2951 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9535 9542
imp 9543 89
imp 4056 7594
imp 9545 89
imp 9546 89
imp 465 9547
imp 9548 89
imp 9549 89
imp 441 9550
imp 9551 89
imp 9552 89
imp 7257 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 679
imp 9571 89
imp 9572 89
imp 325 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 3962 9581
all 9582
imp 9583 89
imp 3958 9584
imp 9585 89
imp 9586 89
imp 305 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 4056 7275
imp 9596 89
imp 9597 89
imp 465 9598
imp 9599 89
imp 9600 89
imp 441 9601
imp 9602 89
imp 9603 89
imp 7257 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 679
imp 9622 89
imp 9623 89
imp 325 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 3962 9632
all 9633
imp 9634 89
imp 4137 9635
imp 9636 89
imp 9637 89
imp 305 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 4209
imp 9595 9647
imp 3439 9648
imp 9544 9649
imp 9529 9650
imp 9514 9651
imp 9401 9652
all 9653
all 9654
all 9655
all 9656
all 9657
* 237 4346
s 9659
= 169 9660
imp 9661 89
all 9662
imp 9663 89
* 1 9660
+ 9665 17
= 4483 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9664 9671
imp 9672 89
= 7 9042
imp 9674 89
all 9675
imp 9676 89
+ 9047 5
= 3678 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9677 9683
imp 9684 89
* 491 9435
s 9686
= 169 9687
imp 9688 89
all 9689
imp 9690 89
v n37
* 1 9687
+ 9693 17
= 9692 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9691 9699
imp 9700 89
imp 9701 3793
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 679
imp 9710 89
imp 9711 89
imp 325 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 3623 9720
all 9721
imp 9722 89
imp 1442 9723
imp 9724 89
imp 9725 89
imp 305 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 3838 9105
imp 9735 89
imp 9736 89
imp 305 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 3890
imp 9746 89
imp 9747 89
imp 9734 9748
imp 9749 89
imp 9750 89
imp 3619 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 3584 9763
imp 9764 89
imp 9685 9765
imp 9673 9766
imp 3553 9767
all 9768
all 9769
all 9770
* 410 3404
s 9772
= 492 9773
imp 9774 89
all 9775
imp 9776 89
* 1 9773
+ 9778 316
= 3630 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9777 9784
imp 9785 89
* 410 2951
s 9787
= 523 9788
imp 9789 89
all 9790
imp 9791 89
* 1 9788
+ 9793 127
= 2598 9794
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 9792 9799
imp 9800 89
* 613 7222
s 9802
= 7 9803
imp 9804 89
all 9805
imp 9806 89
* 1 9803
+ 9808 5
= 7413 9809
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9807 9814
imp 9815 89
imp 9816 631
imp 9817 89
imp 9818 89
imp 4056 9819
imp 9820 89
imp 9821 89
imp 465 9822
imp 9823 89
imp 9824 89
imp 441 9825
imp 9826 89
imp 9827 89
imp 3986 9828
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
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 679
imp 9846 89
imp 9847 89
imp 325 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 3962 9856
all 9857
imp 9858 89
imp 3958 9859
imp 9860 89
imp 9861 89
imp 305 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 4056 7466
imp 9871 89
imp 9872 89
imp 465 9873
imp 9874 89
imp 9875 89
imp 441 9876
imp 9877 89
imp 9878 89
imp 3986 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 679
imp 9897 89
imp 9898 89
imp 325 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 3962 9907
all 9908
imp 9909 89
imp 4137 9910
imp 9911 89
imp 9912 89
imp 305 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 4209
imp 9870 9922
imp 1430 9923
imp 9801 9924
imp 9786 9925
imp 9771 9926
imp 3549 9927
all 9928
all 9929
all 9930
all 9931
all 9932
all 9933
* 237 4483
s 9935
= 169 9936
imp 9937 89
all 9938
imp 9939 89
* 1 9936
+ 9941 17
= 4659 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9940 9947
imp 9948 89
= 4346 3576
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 3574 9954
imp 9955 89
* 491 9692
s 9957
= 169 9958
imp 9959 89
all 9960
imp 9961 89
v n38
* 1 9958
+ 9964 17
= 9963 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
imp 9962 9970
imp 9971 89
imp 9972 3793
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 679
imp 9981 89
imp 9982 89
imp 325 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 3623 9991
all 9992
imp 9993 89
imp 1442 9994
imp 9995 89
imp 9996 89
imp 305 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
= 9435 3846
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 3844 10010
imp 10011 89
imp 10012 3793
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 679
imp 10021 89
imp 10022 89
imp 325 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 3623 10031
all 10032
imp 10033 89
imp 3838 10034
imp 10035 89
imp 10036 89
imp 305 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 3890
imp 10046 89
imp 10047 89
imp 10005 10048
imp 10049 89
imp 10050 89
imp 3619 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 3584 10063
imp 10064 89
imp 9956 10065
imp 9949 10066
imp 3553 10067
all 10068
all 10069
all 10070
* 410 3630
s 10072
= 492 10073
imp 10074 89
all 10075
imp 10076 89
* 1 10073
+ 10078 316
= 3678 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10077 10084
imp 10085 89
= 3404 3939
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 3937 10091
imp 10092 89
* 613 7413
s 10094
= 7 10095
imp 10096 89
all 10097
imp 10098 89
* 1 10095
+ 10100 5
= 9074 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10099 10106
imp 10107 89
imp 10108 631
imp 10109 89
imp 10110 89
imp 4056 10111
imp 10112 89
imp 10113 89
imp 465 10114
imp 10115 89
imp 10116 89
imp 441 10117
imp 10118 89
imp 10119 89
imp 3986 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 679
imp 10138 89
imp 10139 89
imp 325 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 3962 10148
all 10149
imp 10150 89
imp 3958 10151
imp 10152 89
imp 10153 89
imp 305 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
= 7222 4145
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
imp 4143 10167
imp 10168 89
imp 10169 631
imp 10170 89
imp 10171 89
imp 4056 10172
imp 10173 89
imp 10174 89
imp 465 10175
imp 10176 89
imp 10177 89
imp 441 10178
imp 10179 89
imp 10180 89
imp 3986 10181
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
imp 10198 679
imp 10199 89
imp 10200 89
imp 325 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 3962 10209
all 10210
imp 10211 89
imp 4137 10212
imp 10213 89
imp 10214 89
imp 305 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 4209
imp 10162 10224
imp 1430 10225
imp 10093 10226
imp 10086 10227
imp 10071 10228
imp 3549 10229
all 10230
all 10231
all 10232
all 10233
all 10234
all 10235
all 10236
* 237 4659
s 10238
= 169 10239
imp 10240 89
all 10241
imp 10242 89
* 1 10239
+ 10244 17
= 4773 10245
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
imp 10243 10250
imp 10251 89
* 491 9963
s 10253
= 169 10254
imp 10255 89
all 10256
imp 10257 89
v n39
* 1 10254
+ 10260 17
= 10259 10261
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
imp 10258 10266
imp 10267 89
imp 10268 3793
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 679
imp 10277 89
imp 10278 89
imp 325 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 3623 10287
all 10288
imp 10289 89
imp 1442 10290
imp 10291 89
imp 10292 89
imp 305 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 3893
imp 10302 89
imp 10303 89
imp 3619 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 3584 10316
imp 10317 89
imp 3583 10318
imp 10252 10319
imp 3553 10320
all 10321
all 10322
all 10323
* 410 3678
s 10325
= 492 10326
imp 10327 89
all 10328
imp 10329 89
* 1 10326
+ 10331 316
= 4346 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
imp 10330 10337
imp 10338 89
* 613 9074
s 10340
= 7 10341
imp 10342 89
all 10343
imp 10344 89
* 1 10341
+ 10346 5
= 9435 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 10345 10352
imp 10353 89
imp 10354 631
imp 10355 89
imp 10356 89
imp 4056 10357
imp 10358 89
imp 10359 89
imp 465 10360
imp 10361 89
imp 10362 89
imp 441 10363
imp 10364 89
imp 10365 89
imp 3986 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 679
imp 10384 89
imp 10385 89
imp 325 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 3962 10394
all 10395
imp 10396 89
imp 3958 10397
imp 10398 89
imp 10399 89
imp 305 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 4210
imp 1430 10409
imp 3946 10410
imp 10339 10411
imp 10324 10412
imp 3549 10413
all 10414
all 10415
all 10416
all 10417
all 10418
all 10419
all 10420
all 10421
= 4842 3561
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 3559 10427
imp 10428 89
v n40
= 10430 3632
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 3629 10435
imp 10436 89
imp 10437 3793
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 679
imp 10446 89
imp 10447 89
imp 325 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 3623 10456
all 10457
imp 10458 89
imp 1442 10459
imp 10460 89
imp 10461 89
imp 305 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 3893
imp 10471 89
imp 10472 89
imp 3619 10473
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
imp 3584 10485
imp 10486 89
imp 3583 10487
imp 10429 10488
imp 3553 10489
all 10490
all 10491
all 10492
= 4483 3924
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 3922 10498
imp 10499 89
= 9692 4064
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 4062 10505
imp 10506 89
imp 10507 631
imp 10508 89
imp 10509 89
imp 4056 10510
imp 10511 89
imp 10512 89
imp 465 10513
imp 10514 89
imp 10515 89
imp 441 10516
imp 10517 89
imp 10518 89
imp 3986 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 679
imp 10537 89
imp 10538 89
imp 325 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 3962 10547
all 10548
imp 10549 89
imp 3958 10550
imp 10551 89
imp 10552 89
imp 305 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 4210
imp 1430 10562
imp 3946 10563
imp 10500 10564
imp 10493 10565
imp 3549 10566
all 10567
all 10568
all 10569
all 10570
all 10571
all 10572
all 10573
all 10574
all 10575
mp 4227 4272 4272
spec 4226 340 10577
spec 10576 1470 10578
spec 10422 371 10579
spec 10237 614 10580
spec 9934 400 10581
spec 9658 368 10582
spec 9397 112 10583
spec 9032 17 10584
spec 8772 409 10585
spec 8540 5 10586
spec 8285 1 10587
mp 5603 10588 4272
= 555 340
imp 10590 89
all 10591
imp 10592 89
= 523 493
imp 10594 89
all 10595
imp 10596 89
* 522 2606
s 10598
= 555 10599
imp 10600 89
all 10601
imp 10602 89
* 1 10599
+ 10604 112
= 2951 10605
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 10603 10610
imp 10611 89
* 522 2904
s 10613
= 7 10614
imp 10615 89
all 10616
imp 10617 89
* 1 10614
+ 10619 5
= 483 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10618 10625
imp 10626 89
= 70 0
= 492 2254
imp 10629 89
all 10630
imp 10631 89
+ 2259 316
= 17 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10632 10638
imp 10639 89
imp 10640 89
imp 2251 10641
imp 10642 89
imp 10643 89
imp 339 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
= 7 412
imp 10653 89
all 10654
imp 10655 89
= 411 2609
imp 10657 89
all 10658
imp 10659 89
+ 2614 409
= 17 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10660 10666
imp 10667 89
imp 10668 89
imp 2605 10669
imp 10670 89
imp 10671 89
imp 339 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
= 4519 1148
imp 10681 89
all 10682
imp 10683 89
imp 10684 191
= 3671 3243
imp 10686 89
all 10687
imp 10688 89
= 3676 3412
imp 4565 3742
imp 10691 89
imp 10692 89
imp 10690 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10689 10707
imp 10708 89
imp 10685 10709
imp 10710 89
imp 10711 3765
imp 10712 89
imp 10713 89
imp 1273 10714
imp 10715 89
imp 10716 89
imp 2016 10717
imp 10718 89
imp 10719 89
imp 10680 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10734 3790
imp 10735 89
imp 10736 89
imp 8042 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 679
imp 10746 89
imp 10747 89
imp 325 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10656 10756
all 10757
imp 10758 89
imp 2139 10759
imp 10760 89
imp 10761 89
imp 305 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
= 555 1405
imp 10771 89
all 10772
imp 10773 89
+ 1410 112
= 17 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10774 10780
imp 10781 89
imp 8090 10737
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 679
imp 10791 89
imp 10792 89
imp 325 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10656 10801
all 10802
imp 10803 89
imp 10782 10804
imp 10805 89
imp 10806 89
imp 305 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
= 907 3888
imp 10816 89
imp 10815 10817
imp 10818 89
imp 10819 89
imp 10770 10820
imp 10821 89
imp 10822 89
imp 10652 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10628 10835
imp 10836 89
imp 10627 10837
imp 10612 10838
imp 10597 10839
= 492 2904
imp 10841 89
all 10842
imp 10843 89
= 7 6274
imp 10845 89
all 10846
imp 10847 89
+ 6279 5
= 2606 10849
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 10848 10854
imp 10855 89
= 7 466
imp 10857 89
all 10858
imp 10859 89
= 411 3414
imp 10861 89
all 10862
imp 10863 89
+ 3419 409
= 17 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10864 10870
imp 10871 89
imp 10872 89
imp 3411 10873
imp 10874 89
imp 10875 89
imp 339 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
= 5006 1148
imp 10885 89
all 10886
imp 10887 89
imp 10888 191
= 3671 2959
imp 10890 89
all 10891
imp 10892 89
= 3676 4007
imp 5052 3742
imp 10895 89
imp 10896 89
imp 10894 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10893 10911
imp 10912 89
imp 10889 10913
imp 10914 89
imp 10915 3765
imp 10916 89
imp 10917 89
imp 1273 10918
imp 10919 89
imp 10920 89
imp 2016 10921
imp 10922 89
imp 10923 89
imp 10884 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 3790
imp 10939 89
imp 10940 89
imp 8331 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 679
imp 10950 89
imp 10951 89
imp 325 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10860 10960
all 10961
imp 10962 89
imp 1874 10963
imp 10964 89
imp 10965 89
imp 305 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 7886 10941
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 679
imp 10983 89
imp 10984 89
imp 325 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10860 10993
all 10994
imp 10995 89
imp 3179 10996
imp 10997 89
imp 10998 89
imp 305 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 3890
imp 11008 89
imp 11009 89
imp 10974 11010
imp 11011 89
imp 11012 89
imp 2338 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
imp 3584 11025
imp 11026 89
imp 10856 11027
imp 3853 11028
imp 10844 11029
all 11030
= 555 483
imp 11032 89
all 11033
imp 11034 89
imp 11035 8652
all 11036
all 11037
spec 11038 17 4272
spec 11031 5 11039
spec 10840 1 11040
= 523 401
imp 11042 89
all 11043
imp 11044 89
= 3223 5
imp 11046 89
all 11047
imp 11048 89
= 523 5
imp 11050 89
all 11051
imp 11052 89
imp 11049 11053
imp 11045 11054
= 492 17
imp 11056 89
all 11057
imp 11058 89
= 492 5
imp 11060 89
all 11061
imp 11062 89
imp 108 11063
imp 11059 11064
all 11065
spec 125 168 4272
spec 11066 413 11067
spec 11055 1470 11068
mp 7841 11069 4272
mp 6180 11070 4272
mp 10593 11041 11071
mp 7856 11072 4272
mp 7871 11073 4272
intro 11074
intro 11075
intro 11076
gen 11077
gen 11078
gen 11079
mp 7993 10589 11080
mp 7837 11081 4272
mp 7825 11082 4272
mp 5502 11083 4272
mp 7810 11084 4272
mp 5002 11085 4272
subst 5340 5341 5337 7796 11086
= 2422 416
imp 11088 89
all 11089
imp 11090 89
+ 421 469
= 17 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11091 11097
imp 11098 89
imp 5970 5445
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 679
imp 11108 89
imp 11109 89
imp 325 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 4933 11118
all 11119
imp 11120 89
imp 11099 11121
imp 11122 89
imp 11123 89
imp 305 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 5551 5890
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
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 4309 11149
imp 1474 11150
all 11151
all 11152
imp 5656 6207
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
all 11159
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
imp 4257 11170
imp 344 11171
all 11172
all 11173
= 2749 1991
imp 11175 89
all 11176
imp 11177 89
+ 1996 1148
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
imp 6287 5793
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 679
imp 11195 89
imp 11196 89
imp 325 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 5744 11205
all 11206
imp 11207 89
imp 11186 11208
imp 11209 89
imp 11210 89
imp 305 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
= 409 17
imp 8254 11220
imp 11219 11221
imp 5728 11222
imp 11174 11223
imp 5607 11224
imp 4380 6572
imp 11226 89
imp 11227 89
all 11228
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
imp 6545 11242
imp 2763 11243
all 11244
all 11245
= 5859 5938
imp 11247 89
all 11248
imp 11249 89
+ 5943 412
= 17 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 11250 11256
imp 11257 89
imp 6632 6004
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 679
imp 11267 89
imp 11268 89
imp 325 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 5955 11277
all 11278
imp 11279 89
imp 11258 11280
imp 11281 89
imp 11282 89
imp 305 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
= 368 5
imp 8506 11292
imp 11291 11293
imp 5935 11294
imp 11246 11295
imp 5863 11296
all 11297
imp 4517 6907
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
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 6880 11315
imp 2908 11316
all 11317
all 11318
imp 3853 6321
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 679
imp 11328 89
imp 11329 89
imp 325 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 6272 11338
all 11339
imp 11340 89
imp 6268 11341
imp 11342 89
imp 11343 89
imp 305 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 8737 37
imp 11352 11353
imp 6252 11354
imp 11319 11355
imp 6180 11356
all 11357
all 11358
* 168 493
s 11360
= 7 11361
imp 11362 89
all 11363
imp 11364 89
* 1 11361
+ 11366 5
= 2904 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11365 11372
imp 11373 89
imp 4693 7136
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11374 11391
imp 487 11392
all 11393
all 11394
* 491 2598
s 11396
= 169 11397
imp 11398 89
all 11399
imp 11400 89
* 1 11397
+ 11402 17
= 3404 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11401 11408
imp 11409 89
imp 11410 6666
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 679
imp 11419 89
imp 11420 89
imp 325 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 3207 11429
all 11430
imp 11431 89
imp 3203 11432
imp 11433 89
imp 11434 89
imp 305 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 3207 8979
all 11444
imp 11445 89
imp 3368 11446
imp 11447 89
imp 11448 89
imp 305 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 37
imp 11443 11458
imp 6617 11459
imp 11395 11460
imp 6530 11461
all 11462
all 11463
all 11464
* 168 2904
s 11466
= 7 11467
imp 11468 89
all 11469
imp 11470 89
* 1 11467
+ 11472 5
= 483 11473
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 11471 11478
imp 11479 89
imp 5161 7367
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11480 11497
imp 3239 11498
all 11499
all 11500
imp 3639 3323
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 679
imp 11510 89
imp 11511 89
imp 325 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 3207 11520
all 11521
imp 11522 89
imp 3203 11523
imp 11524 89
imp 11525 89
imp 305 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 7020 7475
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 11551 679
imp 11552 89
imp 11553 89
imp 325 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 3207 11562
all 11563
imp 11564 89
imp 3368 11565
imp 11566 89
imp 11567 89
imp 305 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 37
imp 11534 11577
imp 6952 11578
imp 11501 11579
imp 6865 11580
all 11581
all 11582
all 11583
all 11584
= 2606 1150
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 1147 11590
imp 11591 89
imp 6400 7555
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11592 11609
imp 2955 11610
all 11611
all 11612
= 3678 3215
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 3213 11618
imp 11619 89
imp 11620 3323
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 679
imp 11629 89
imp 11630 89
imp 325 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 3207 11639
all 11640
imp 11641 89
imp 3203 11642
imp 11643 89
imp 11644 89
imp 305 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 7257 7603
imp 11654 89
imp 11655 89
all 11656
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
imp 11670 679
imp 11671 89
imp 11672 89
imp 325 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 3207 11681
all 11682
imp 11683 89
imp 3368 11684
imp 11685 89
imp 11686 89
imp 305 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 37
imp 11653 11696
imp 7181 11697
imp 11613 11698
imp 7102 11699
all 11700
all 11701
all 11702
all 11703
all 11704
* 369 4842
s 11706
= 7 11707
imp 11708 89
all 11709
imp 11710 89
* 1 11707
+ 11712 5
= 6700 11713
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 11711 11718
imp 11719 89
imp 11720 631
imp 11721 89
imp 11722 89
imp 3119 11723
imp 11724 89
imp 11725 89
imp 465 11726
imp 11727 89
imp 11728 89
imp 2421 11729
imp 11730 89
imp 11731 89
imp 6734 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 1157 11749
imp 2602 11750
all 11751
all 11752
imp 3460 9819
imp 11754 89
imp 11755 89
imp 465 11756
imp 11757 89
imp 11758 89
imp 441 11759
imp 11760 89
imp 11761 89
imp 7448 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 679
imp 11780 89
imp 11781 89
imp 325 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 3207 11790
all 11791
imp 11792 89
imp 3368 11793
imp 11794 89
imp 11795 89
imp 305 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 37
imp 3356 11805
imp 7412 11806
imp 11753 11807
imp 7340 11808
all 11809
all 11810
all 11811
all 11812
all 11813
all 11814
* 369 6700
s 11816
= 7 11817
imp 11818 89
all 11819
imp 11820 89
* 1 11817
+ 11822 5
= 6986 11823
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
imp 11821 11828
imp 11829 89
imp 11830 631
imp 11831 89
imp 11832 89
imp 3119 11833
imp 11834 89
imp 11835 89
imp 465 11836
imp 11837 89
imp 11838 89
imp 2421 11839
imp 11840 89
imp 11841 89
imp 2586 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 1157 11859
imp 1296 11860
all 11861
all 11862
imp 3460 10111
imp 11864 89
imp 11865 89
imp 465 11866
imp 11867 89
imp 11868 89
imp 441 11869
imp 11870 89
imp 11871 89
imp 3392 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 679
imp 11890 89
imp 11891 89
imp 325 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 3207 11900
all 11901
imp 11902 89
imp 3368 11903
imp 11904 89
imp 11905 89
imp 305 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11914 37
imp 3356 11915
imp 3191 11916
imp 11863 11917
imp 3088 11918
all 11919
all 11920
all 11921
all 11922
all 11923
all 11924
all 11925
= 7222 3127
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 3125 11931
imp 11932 89
imp 11933 631
imp 11934 89
imp 11935 89
imp 3119 11936
imp 11937 89
imp 11938 89
imp 465 11939
imp 11940 89
imp 11941 89
imp 2421 11942
imp 11943 89
imp 11944 89
imp 2586 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 1157 11962
imp 1296 11963
all 11964
all 11965
= 9435 3468
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
imp 3466 11971
imp 11972 89
imp 11973 631
imp 11974 89
imp 11975 89
imp 3460 11976
imp 11977 89
imp 11978 89
imp 465 11979
imp 11980 89
imp 11981 89
imp 441 11982
imp 11983 89
imp 11984 89
imp 3392 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 679
imp 12003 89
imp 12004 89
imp 325 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 3207 12013
all 12014
imp 12015 89
imp 3368 12016
imp 12017 89
imp 12018 89
imp 305 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 37
imp 3356 12028
imp 3191 12029
imp 11966 12030
imp 3088 12031
all 12032
all 12033
all 12034
all 12035
all 12036
all 12037
all 12038
all 12039
spec 3543 340 7772
spec 12040 1470 12041
spec 11926 400 12042
spec 11815 466 12043
spec 11705 412 12044
spec 11585 369 12045
spec 11465 369 12046
spec 11359 316 12047
spec 11298 5 12048
spec 11225 409 12049
mp 5603 12050 4272
mp 11153 12051 4272
mp 5502 12052 4272
mp 11132 12053 4272
mp 7810 12054 4272
subst 5339 5 5337 11087 12055
mp 5338 4272 12056
intro 12057
gen 12058
mp 5004 5335 12059
intro 12060
dne 12061
mp 4917 4272 12062
intro 12063
gen 12064
mp 4482 4914 12065
intro 12066
dne 12067
mp 4329 4272 12068
intro 12069
gen 12070
mp 4294 4326 12071
intro 12072
dne 12073
mp 4277 4272 12074
intro 12075
gen 12076
mp 4242 4275 12077
intro 12078
dne 12079
intro 12080
intro 12081
intro 12082
intro 12083
intro 12084
intro 12085
intro 12086
gen 12087
gen 12088
gen 12089
gen 12090
gen 12091
gen 12092
gen 12093
gen 12094
gen 12095
gen 12096
gen 12097
gen 12098
gen 12099
intro 12100
intro 12101
intro 12102
intro 4272
mp 4228 12103 12104
intro 12105
mp 3545 12106 12104
intro 12107
= 7 491
imp 12109 89
all 12110
imp 12111 89
imp 12112 3062
all 12113
imp 12114 89
imp 1707 12115
imp 12116 89
imp 12117 89
imp 305 12118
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
imp 3079 12129
all 12130
= 370 2769
imp 12132 89
all 12133
imp 12134 89
+ 2774 368
= 17 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 12135 12141
imp 12142 89
imp 12143 89
imp 2766 12144
imp 12145 89
imp 12146 89
imp 339 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
= 3223 469
imp 12156 89
all 12157
imp 12158 89
imp 12159 474
= 476 400
imp 12161 89
all 12162
imp 12163 89
= 481 1470
imp 3270 591
imp 12166 89
imp 12167 89
imp 12165 12168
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
imp 12179 89
all 12180
imp 12181 89
imp 12164 12182
imp 12183 89
imp 12160 12184
imp 12185 89
= 7 7812
imp 12187 89
all 12188
imp 12189 89
+ 7817 5
= 1470 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12190 12196
imp 12197 89
imp 12198 631
imp 12199 89
imp 12200 89
imp 12186 12201
imp 12202 89
imp 12203 89
imp 465 12204
imp 12205 89
imp 12206 89
imp 441 12207
imp 12208 89
imp 12209 89
imp 12155 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 679
imp 12228 89
imp 12229 89
imp 325 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 309 12238
all 12239
imp 12240 89
imp 1680 12241
imp 12242 89
imp 12243 89
imp 305 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
ind 3079
spec 12253 0 4272
imp 612 12201
imp 12258 89
imp 12259 89
imp 465 12260
imp 12261 89
imp 12262 89
imp 441 12263
imp 12264 89
imp 12265 89
imp 12155 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12283 679
imp 12284 89
imp 12285 89
imp 325 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 309 12294
all 12295
imp 12296 89
imp 305 12297
imp 12298 89
imp 12299 89
imp 305 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 612 3025
imp 12309 89
imp 12310 89
imp 465 12311
imp 12312 89
imp 12313 89
imp 441 12314
imp 12315 89
imp 12316 89
imp 399 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12334 679
imp 12335 89
imp 12336 89
imp 325 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 309 12345
all 12346
imp 12347 89
imp 305 12348
imp 12349 89
imp 12350 89
imp 305 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
all 12359
= 493 622
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 620 12365
imp 12366 89
imp 12367 631
imp 12368 89
imp 12369 89
imp 612 12370
imp 12371 89
imp 12372 89
imp 465 12373
imp 12374 89
imp 12375 89
imp 441 12376
imp 12377 89
imp 12378 89
imp 399 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 679
imp 12397 89
imp 12398 89
imp 325 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 309 12407
all 12408
imp 12409 89
imp 305 12410
imp 12411 89
imp 12412 89
imp 305 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
all 12421
all 12422
spec 707 112 4272
spec 12423 17 12424
spec 12360 5 12425
spec 12308 1 12426
mp 704 12257 12427
intro 12428
mp 12255 12256 12429
= 555 2863
imp 12431 89
all 12432
imp 12433 89
+ 2868 112
= 17 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12434 12440
imp 12441 89
imp 12442 2883
imp 12443 89
imp 12444 89
imp 305 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 2859 89
all 12457
= 370 1480
imp 12459 89
all 12460
imp 12461 89
+ 1485 368
= 17 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12462 12468
imp 12469 89
imp 12470 89
imp 1477 12471
imp 12472 89
imp 12473 89
imp 339 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
= 5859 368
imp 12483 89
all 12484
imp 12485 89
imp 12486 474
= 2428 412
imp 12488 89
all 12489
imp 12490 89
= 2433 614
= 492 2914
imp 12493 89
all 12494
imp 12495 89
+ 2919 316
= 17 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12496 12502
imp 12503 89
imp 12504 89
imp 2911 12505
imp 12506 89
imp 12507 89
imp 339 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 2485
imp 12517 89
imp 12518 89
imp 12492 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12491 12533
imp 12534 89
imp 12487 12535
imp 12536 89
* 369 400
s 12538
= 7 12539
imp 12540 89
all 12541
imp 12542 89
* 1 12539
+ 12544 5
= 614 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12543 12550
imp 12551 89
imp 12552 631
imp 12553 89
imp 12554 89
imp 12537 12555
imp 12556 89
imp 12557 89
imp 465 12558
imp 12559 89
imp 12560 89
imp 2421 12561
imp 12562 89
imp 12563 89
imp 12482 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
* 369 614
s 12585
= 7 12586
imp 12587 89
all 12588
imp 12589 89
* 1 12586
+ 12591 5
= 371 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
imp 12590 12597
imp 12598 89
imp 12599 631
imp 12600 89
imp 12601 89
imp 2506 12602
imp 12603 89
imp 12604 89
imp 465 12605
imp 12606 89
imp 12607 89
imp 2421 12608
imp 12609 89
imp 12610 89
imp 399 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
all 12631
* 369 371
s 12633
= 7 12634
imp 12635 89
all 12636
imp 12637 89
* 1 12634
+ 12639 5
= 1470 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12638 12645
imp 12646 89
imp 12647 631
imp 12648 89
imp 12649 89
imp 2506 12650
imp 12651 89
imp 12652 89
imp 465 12653
imp 12654 89
imp 12655 89
imp 2421 12656
imp 12657 89
imp 12658 89
imp 2397 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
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
all 12679
all 12680
= 340 2514
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 2512 12686
imp 12687 89
imp 12688 631
imp 12689 89
imp 12690 89
imp 2506 12691
imp 12692 89
imp 12693 89
imp 465 12694
imp 12695 89
imp 12696 89
imp 2421 12697
imp 12698 89
imp 12699 89
imp 2397 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
all 12720
all 12721
all 12722
spec 2557 316 4272
spec 12723 127 12724
spec 12681 112 12725
spec 12632 17 12726
spec 12584 5 12727
s 410
* 12729 5
s 12730
= 555 12731
imp 12732 89
all 12733
imp 12734 89
* 1 12731
+ 12736 112
= 17 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12735 12742
imp 12743 89
= 7 369
imp 12745 89
all 12746
imp 12747 89
= 370 3245
imp 12749 89
all 12750
imp 12751 89
+ 3250 368
= 17 12753
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 12752 12758
imp 12759 89
imp 12760 89
imp 3242 12761
imp 12762 89
imp 12763 89
imp 339 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
* 613 493
s 12773
= 7 12774
imp 12775 89
all 12776
imp 12777 89
* 1 12774
+ 12779 5
= 2904 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12778 12785
imp 12786 89
imp 12787 631
imp 12788 89
imp 12789 89
imp 3460 12790
imp 12791 89
imp 12792 89
imp 465 12793
imp 12794 89
imp 12795 89
imp 441 12796
imp 12797 89
imp 12798 89
imp 12772 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 679
imp 12817 89
imp 12818 89
imp 325 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 12748 12827
all 12828
imp 12829 89
imp 12744 12830
imp 12831 89
imp 12832 89
imp 305 12833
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
spec 12842 8 4272
imp 3207 12827
all 12846
imp 12847 89
imp 3203 12848
imp 12849 89
imp 12850 89
imp 305 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
= 411 1991
imp 12860 89
all 12861
imp 12862 89
+ 1996 409
= 17 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
imp 12871 89
imp 1988 12872
imp 12873 89
imp 12874 89
imp 339 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
= 5859 1148
imp 12884 89
all 12885
imp 12886 89
imp 12887 474
= 3671 412
imp 12889 89
all 12890
imp 12891 89
= 3676 614
imp 3739 588
imp 12894 89
imp 12895 89
imp 12516 12896
imp 12897 89
imp 12898 89
imp 12893 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 12892 12913
imp 12914 89
imp 12888 12915
imp 12916 89
* 1403 400
s 12918
= 7 12919
imp 12920 89
all 12921
imp 12922 89
* 1 12919
+ 12924 5
= 614 12925
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 12923 12930
imp 12931 89
imp 12932 631
imp 12933 89
imp 12934 89
imp 12917 12935
imp 12936 89
imp 12937 89
imp 465 12938
imp 12939 89
imp 12940 89
imp 12883 12941
imp 12942 89
imp 12943 89
imp 12482 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
s 1394
+ 12962 1
= 12963 12731
imp 12964 89
all 12965
imp 12966 89
+ 12736 1394
= 17 12968
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 12967 12973
imp 12974 89
imp 12975 12830
imp 12976 89
imp 12977 89
imp 305 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12961 12986
imp 12859 12987
= 7 469
imp 12989 89
all 12990
imp 12991 89
+ 2912 1
= 12993 469
imp 12994 89
all 12995
imp 12996 89
imp 12997 474
= 476 340
imp 12999 89
all 13000
imp 13001 89
= 481 483
= 492 5526
imp 13004 89
all 13005
imp 13006 89
+ 5531 316
= 17 13008
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 13007 13013
imp 13014 89
imp 13015 89
imp 5524 13016
imp 13017 89
imp 13018 89
imp 339 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
imp 13027 591
imp 13028 89
imp 13029 89
imp 13003 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13002 13044
imp 13045 89
imp 12998 13046
imp 13047 89
imp 13048 4155
imp 13049 89
imp 13050 89
imp 465 13051
imp 13052 89
imp 13053 89
imp 441 13054
imp 13055 89
imp 13056 89
imp 3986 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 679
imp 13075 89
imp 13076 89
imp 325 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 12992 13085
all 13086
imp 13087 89
imp 1348 13088
imp 13089 89
imp 13090 89
imp 305 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
= 169 372
imp 13100 89
all 13101
imp 13102 89
imp 13103 364
all 13104
all 13105
= 411 5938
imp 13107 89
all 13108
imp 13109 89
+ 5943 409
= 17 13111
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 13110 13116
imp 13117 89
imp 13118 89
imp 13106 13119
imp 13120 89
imp 13121 89
imp 339 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
= 468 412
imp 13131 89
all 13132
imp 13133 89
imp 13134 474
+ 412 1
= 13136 466
imp 13137 89
all 13138
imp 13139 89
+ 614 112
= 13141 371
= 523 2914
imp 13143 89
all 13144
imp 13145 89
+ 2919 127
= 17 13147
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 13146 13152
imp 13153 89
imp 13154 89
imp 2911 13155
imp 13156 89
imp 13157 89
imp 339 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13166 588
imp 13167 89
imp 13168 89
imp 521 13169
imp 13170 89
imp 13171 89
imp 13142 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13140 13186
imp 13187 89
imp 13135 13188
imp 13189 89
* 413 614
s 13191
= 7 13192
imp 13193 89
all 13194
imp 13195 89
* 1 13192
+ 13197 5
= 371 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13196 13203
imp 13204 89
imp 13205 631
imp 13206 89
imp 13207 89
imp 13190 13208
imp 13209 89
imp 13210 89
imp 465 13211
imp 13212 89
imp 13213 89
imp 13130 13214
imp 13215 89
imp 13216 89
imp 399 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
s 369
* 13235 5
s 13236
= 2861 13237
imp 13238 89
all 13239
imp 13240 89
* 1 13237
+ 13242 1291
= 17 13243
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 13241 13248
imp 13249 89
= 7 613
imp 13251 89
all 13252
imp 13253 89
imp 13254 13085
all 13255
imp 13256 89
imp 13250 13257
imp 13258 89
imp 13259 89
imp 305 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13234 13268
imp 13099 13269
all 13270
+ 494 1
= 13272 469
imp 13273 89
all 13274
imp 13275 89
imp 13276 474
= 476 493
imp 13278 89
all 13279
imp 13280 89
= 481 2606
= 492 5631
imp 13283 89
all 13284
imp 13285 89
+ 5636 316
= 17 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13286 13292
imp 13293 89
imp 13294 89
imp 5629 13295
imp 13296 89
imp 13297 89
imp 339 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13306 591
imp 13307 89
imp 13308 89
imp 13282 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13281 13323
imp 13324 89
imp 13277 13325
imp 13326 89
imp 13327 3478
imp 13328 89
imp 13329 89
imp 465 13330
imp 13331 89
imp 13332 89
imp 441 13333
imp 13334 89
imp 13335 89
imp 3392 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 679
imp 13354 89
imp 13355 89
imp 325 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 2562 13364
all 13365
imp 13366 89
imp 1776 13367
imp 13368 89
imp 13369 89
imp 305 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 2880 13364
all 13379
imp 13380 89
imp 2876 13381
imp 13382 89
imp 13383 89
imp 305 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 12227 13392
imp 13378 13393
all 13394
all 13395
= 370 3414
imp 13397 89
all 13398
imp 13399 89
+ 3419 368
= 17 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13400 13406
imp 13407 89
imp 13408 89
imp 3411 13409
imp 13410 89
imp 13411 89
imp 339 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 2655 4074
imp 13421 89
imp 13422 89
imp 465 13423
imp 13424 89
imp 13425 89
imp 441 13426
imp 13427 89
imp 13428 89
imp 13420 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 679
imp 13447 89
imp 13448 89
imp 325 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 2562 13457
all 13458
imp 13459 89
imp 1776 13460
imp 13461 89
imp 13462 89
imp 305 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 2815 3025
imp 13472 89
imp 13473 89
imp 465 13474
imp 13475 89
imp 13476 89
imp 441 13477
imp 13478 89
imp 13479 89
imp 2939 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 2880 13457
all 13498
imp 13499 89
imp 2876 13500
imp 13501 89
imp 13502 89
imp 305 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13497 13511
imp 13471 13512
all 13513
all 13514
all 13515
* 613 2951
s 13517
= 7 13518
imp 13519 89
all 13520
imp 13521 89
* 1 13518
+ 13523 5
= 2598 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13522 13529
imp 13530 89
imp 13531 631
imp 13532 89
imp 13533 89
imp 2655 13534
imp 13535 89
imp 13536 89
imp 465 13537
imp 13538 89
imp 13539 89
imp 441 13540
imp 13541 89
imp 13542 89
imp 2586 13543
imp 13544 89
imp 13545 89
all 13546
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
imp 13560 679
imp 13561 89
imp 13562 89
imp 325 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 2562 13571
all 13572
imp 13573 89
imp 1776 13574
imp 13575 89
imp 13576 89
imp 305 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 2815 2673
imp 13586 89
imp 13587 89
imp 465 13588
imp 13589 89
imp 13590 89
imp 441 13591
imp 13592 89
imp 13593 89
imp 2748 13594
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
imp 13608 89
all 13609
imp 13610 89
imp 2880 13571
all 13612
imp 13613 89
imp 2876 13614
imp 13615 89
imp 13616 89
imp 305 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13611 13625
imp 13585 13626
all 13627
all 13628
all 13629
all 13630
= 3404 2663
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 2661 13636
imp 13637 89
imp 13638 631
imp 13639 89
imp 13640 89
imp 2655 13641
imp 13642 89
imp 13643 89
imp 465 13644
imp 13645 89
imp 13646 89
imp 441 13647
imp 13648 89
imp 13649 89
imp 2586 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 679
imp 13668 89
imp 13669 89
imp 325 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
imp 2562 13678
all 13679
imp 13680 89
imp 1776 13681
imp 13682 89
imp 13683 89
imp 305 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
= 2904 2823
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 2821 13697
imp 13698 89
imp 13699 631
imp 13700 89
imp 13701 89
imp 2815 13702
imp 13703 89
imp 13704 89
imp 465 13705
imp 13706 89
imp 13707 89
imp 441 13708
imp 13709 89
imp 13710 89
imp 2748 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 2880 13678
all 13729
imp 13730 89
imp 2876 13731
imp 13732 89
imp 13733 89
imp 305 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13728 13742
imp 13692 13743
all 13744
all 13745
all 13746
all 13747
all 13748
spec 2902 409 4272
spec 13749 316 13750
spec 13631 127 13751
spec 13516 112 13752
spec 13396 17 13753
spec 13271 5 13754
spec 12988 1 13755
mp 2724 13756 4272
mp 2859 13757 4272
mp 2894 12845 13758
intro 13759
mp 12844 4272 13760
intro 13761
gen 13762
mp 12458 12728 13763
intro 13764
dne 13765
mp 12456 4272 13766
intro 13767
gen 13768
mp 3078 4272 13769
intro 13770
dne 13771
intro 13772
gen 13773
mp 12131 12430 13774
gen 13775
gen 13776
gen 13777
gen 13778
mp 3084 12108 13779
intro 13780
s 2017
+ 13782 1
= 13783 12731
imp 13784 89
all 13785
imp 13786 89
+ 12736 2017
= 17 13788
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 13787 13793
imp 13794 89
imp 13795 12830
imp 13796 89
imp 13797 89
imp 305 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
+ 409 316
s 13807
+ 13808 1
= 13809 13237
imp 13810 89
all 13811
imp 13812 89
+ 13242 13807
= 17 13814
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
imp 13813 13819
imp 13820 89
imp 13821 13257
imp 13822 89
imp 13823 89
imp 305 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
= 169 1403
imp 13833 89
all 13834
imp 13835 89
= 7 828
imp 13837 89
all 13838
imp 13839 89
* 1 828
+ 13841 5
= 409 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13840 13847
imp 13848 89
imp 13849 279
imp 13836 13850
all 13851
all 13852
imp 13853 89
imp 13821 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 958 279
imp 3588 13862
all 13863
all 13864
imp 13865 89
imp 4137 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
+ 112 17
= 1148 1117
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 1115 13880
imp 13881 89
imp 13882 279
imp 1109 13883
all 13884
all 13885
imp 13886 89
imp 1105 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
all 13895
all 13896
spec 1140 5 4272
spec 13897 1 13898
spec 1138 522 13899
spec 13874 13875 13900
+ 368 409
s 13902
+ 13903 1
= 13904 3594
imp 13905 89
all 13906
imp 13907 89
+ 3599 13902
= 17 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13908 13914
imp 13915 89
imp 3962 13364
all 13917
imp 13918 89
imp 13916 13919
imp 13920 89
imp 13921 89
imp 305 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
+ 469 368
s 13931
+ 13932 1
= 13933 2254
imp 13934 89
all 13935
imp 13936 89
+ 2259 13931
= 17 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 13937 13943
imp 13944 89
+ 3243 1
= 13946 469
imp 13947 89
all 13948
imp 13949 89
imp 13950 474
= 476 2904
imp 13952 89
all 13953
imp 13954 89
= 481 2951
= 492 4355
imp 13957 89
all 13958
imp 13959 89
+ 4360 316
= 17 13961
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 13960 13966
imp 13967 89
imp 13968 89
imp 4353 13969
imp 13970 89
imp 13971 89
imp 339 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 591
imp 13981 89
imp 13982 89
imp 13956 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13955 13997
imp 13998 89
imp 13951 13999
imp 14000 89
imp 14001 4074
imp 14002 89
imp 14003 89
imp 465 14004
imp 14005 89
imp 14006 89
imp 441 14007
imp 14008 89
imp 14009 89
imp 13420 14010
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
imp 14024 89
all 14025
imp 14026 89
imp 14027 679
imp 14028 89
imp 14029 89
imp 325 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 4345 14038
all 14039
imp 14040 89
imp 13945 14041
imp 14042 89
imp 14043 89
imp 305 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
= 112 298
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
imp 296 14057
imp 14058 89
= 112 13909
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 13908 14064
imp 14065 89
= 409 318
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 315 14071
imp 14072 89
= 409 671
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 669 14078
imp 14079 89
imp 14080 89
imp 13353 14081
imp 14082 89
imp 14083 89
imp 14073 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 3962 14092
all 14093
imp 14094 89
imp 14066 14095
imp 14096 89
imp 14097 89
imp 14059 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
spec 14050 5 4272
spec 14101 1 4272
* 51 112
s 14106
= 231 14107
imp 14108 89
all 14109
imp 14110 89
* 1 14107
+ 14112 0
= 127 14113
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
imp 14111 14118
imp 14119 89
= 231 369
imp 14121 89
all 14122
imp 14123 89
= 231 613
imp 14125 89
all 14126
imp 14127 89
* 51 127
s 14129
= 7 14130
imp 14131 89
all 14132
imp 14133 89
* 1 14130
+ 14135 5
= 316 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14134 14141
imp 14142 89
* 51 17
s 14144
= 7 14145
imp 14146 89
all 14147
imp 14148 89
* 1 14145
+ 14150 5
= 112 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14149 14156
imp 14157 89
imp 14143 14158
imp 14128 14159
spec 13852 0 4272
spec 14160 0 14161
spec 235 409 4272
mp 14124 14162 14163
mp 14120 14164 4272
mp 305 4272 14165
mp 13821 4272 4272
= 1 368
imp 14168 89
* 237 409
s 14170
= 169 14171
imp 14172 89
all 14173
imp 14174 89
* 1 14171
+ 14176 17
= 368 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14175 14182
imp 14183 89
* 663 409
s 14185
= 662 14186
imp 14187 89
all 14188
imp 14189 89
* 1 14186
+ 14191 18
= 368 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14190 14197
imp 14198 89
imp 14199 89
imp 13074 14200
imp 14201 89
imp 14202 89
imp 14184 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
* 237 368
s 14211
= 169 14212
imp 14213 89
all 14214
imp 14215 89
* 1 14212
+ 14217 17
= 469 14218
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
imp 14216 14223
imp 14224 89
* 663 368
s 14226
= 662 14227
imp 14228 89
all 14229
imp 14230 89
* 1 14227
+ 14232 18
= 469 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14231 14238
imp 14239 89
imp 14240 89
imp 13353 14241
imp 14242 89
imp 14243 89
imp 14225 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 3623 14252
spec 14253 1 4272
mp 12992 14254 4272
* 522 316
s 14256
= 169 14257
imp 14258 89
all 14259
imp 14260 89
* 1 14257
+ 14262 17
= 409 14263
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
imp 14261 14268
imp 14269 89
= 13272 1148
imp 14271 89
all 14272
imp 14273 89
imp 14274 474
= 3671 493
imp 14276 89
all 14277
imp 14278 89
= 3676 2606
imp 13306 12896
imp 14281 89
imp 14282 89
imp 14280 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 14279 14297
imp 14298 89
imp 14275 14299
imp 14300 89
* 1403 483
s 14302
= 7 14303
imp 14304 89
all 14305
imp 14306 89
* 1 14303
+ 14308 5
= 2606 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14307 14314
imp 14315 89
imp 14316 631
imp 14317 89
imp 14318 89
imp 14301 14319
imp 14320 89
imp 14321 89
imp 465 14322
imp 14323 89
imp 14324 89
imp 12883 14325
imp 14326 89
imp 14327 89
imp 3392 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
* 1208 316
s 14346
= 662 14347
imp 14348 89
all 14349
imp 14350 89
* 1 14347
+ 14352 18
= 409 14353
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
imp 14351 14358
imp 14359 89
imp 14360 89
imp 14345 14361
imp 14362 89
imp 14363 89
imp 14270 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
* 491 409
s 14373
= 169 14374
imp 14375 89
all 14376
imp 14377 89
* 1 14374
+ 14379 17
= 368 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14378 14385
imp 14386 89
= 13946 412
imp 14388 89
all 14389
imp 14390 89
imp 14391 474
= 13136 2904
imp 14393 89
all 14394
imp 14395 89
= 13141 2951
imp 13980 13169
imp 14398 89
imp 14399 89
imp 14397 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14396 14414
imp 14415 89
imp 14392 14416
imp 14417 89
* 413 2606
s 14419
= 7 14420
imp 14421 89
all 14422
imp 14423 89
* 1 14420
+ 14425 5
= 2951 14426
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 14424 14431
imp 14432 89
imp 14433 631
imp 14434 89
imp 14435 89
imp 14418 14436
imp 14437 89
imp 14438 89
imp 465 14439
imp 14440 89
imp 14441 89
imp 13130 14442
imp 14443 89
imp 14444 89
imp 13420 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
* 1974 409
s 14463
= 662 14464
imp 14465 89
all 14466
imp 14467 89
* 1 14464
+ 14469 18
= 368 14470
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 14468 14475
imp 14476 89
imp 14477 89
imp 14462 14478
imp 14479 89
imp 14480 89
imp 14387 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
= 555 14257
imp 14490 89
all 14491
imp 14492 89
+ 14262 112
= 409 14494
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 14493 14499
imp 14500 89
s 135
+ 14502 1
= 14503 14347
imp 14504 89
all 14505
imp 14506 89
+ 14352 135
= 409 14508
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 14507 14513
imp 14514 89
imp 14515 89
imp 14345 14516
imp 14517 89
imp 14518 89
imp 14501 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
spec 14487 5 4272
spec 14522 1 4272
= 555 413
imp 14527 89
all 14528
imp 14529 89
= 523 467
imp 14531 89
all 14532
imp 14533 89
* 522 368
s 14535
= 7 14536
imp 14537 89
all 14538
imp 14539 89
* 1 14536
+ 14541 5
= 469 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 14540 14547
imp 14548 89
= 7 14257
imp 14550 89
all 14551
imp 14552 89
+ 14262 5
= 409 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14553 14559
imp 14560 89
imp 14549 14561
imp 14534 14562
imp 405 1158
all 14564
spec 14565 17 4272
spec 14563 5 14566
mp 14530 14567 4272
mp 14184 14568 4272
mp 325 4272 14569
mp 13074 4272 4272
+ 663 1
= 14572 413
imp 14573 89
all 14574
imp 14575 89
= 2304 467
imp 14577 89
all 14578
imp 14579 89
* 1208 368
s 14581
= 7 14582
imp 14583 89
all 14584
imp 14585 89
* 1 14582
+ 14587 5
= 469 14588
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 14586 14593
imp 14594 89
= 7 14347
imp 14596 89
all 14597
imp 14598 89
+ 14352 5
= 409 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14599 14605
imp 14606 89
imp 14595 14607
imp 14580 14608
spec 14565 168 4272
spec 14609 8 14610
= 555 412
imp 14612 89
all 14613
imp 14614 89
= 2304 6
imp 14616 89
all 14617
imp 14618 89
imp 11053 14619
spec 175 168 4272
spec 14620 1148 14621
mp 14615 14622 4272
mp 14576 14611 14623
mp 14199 14624 4272
mp 678 14571 14625
intro 14626
mp 13076 14570 14627
intro 14628
mp 13079 14526 14629
intro 14630
mp 14524 14525 14631
intro 14632
intro 14633
mp 14199 4272 4272
intro 14635
intro 14636
mp 14201 4272 14637
intro 14638
dne 14639
mp 14199 14634 14640
intro 14641
intro 14571
intro 14643
mp 14201 4272 14644
intro 14645
dne 14646
mp 13074 14642 14647
intro 14648
mp 14202 4272 4272
intro 14650
intro 14651
mp 14204 4272 14652
intro 14653
dne 14654
mp 14202 14649 14655
intro 14656
mp 14184 4272 4272
intro 14658
intro 14659
mp 14204 4272 14660
intro 14661
dne 14662
mp 14184 14657 14663
intro 14664
mp 14205 14665 4272
mp 14489 4272 14666
intro 14667
gen 14668
mp 14207 4272 14669
intro 14670
dne 14671
mp 14372 4272 14672
intro 14673
gen 14674
mp 14210 14255 14675
intro 14676
dne 14677
intro 14678
= 8 469
imp 14680 89
all 14681
imp 14682 89
spec 210 1 4272
spec 209 368 14684
spec 758 1 4272
spec 757 368 14686
mp 13254 14687 4272
mp 14683 14685 14688
mp 14169 14689 4272
mp 12992 14679 14690
mp 13085 4272 14691
intro 14692
= 169 831
imp 14694 89
all 14695
imp 14696 89
* 1 831
+ 14698 17
= 409 14699
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
imp 14697 14704
imp 14705 89
* 663 316
s 14707
= 662 14708
imp 14709 89
all 14710
imp 14711 89
* 1 14708
+ 14713 18
= 409 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14712 14719
imp 14720 89
imp 14721 89
imp 13353 14722
imp 14723 89
imp 14724 89
imp 14706 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
subst 5346 1 368 4272 7792
* 1403 112
s 14735
= 2422 14736
imp 14737 89
all 14738
imp 14739 89
* 1 14736
+ 14741 469
= 127 14742
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 14740 14747
imp 14748 89
= 169 3243
imp 14750 89
all 14751
imp 14752 89
imp 14753 364
all 14754
all 14755
* 3987 5
s 14757
= 411 14758
imp 14759 89
all 14760
imp 14761 89
* 1 14758
+ 14763 409
= 17 14764
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 14762 14769
imp 14770 89
imp 14771 89
imp 14756 14772
imp 14773 89
imp 14774 89
imp 339 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
= 3393 371
imp 14784 89
all 14785
imp 14786 89
imp 14787 474
+ 371 1
= 14789 1470
imp 14790 89
all 14791
imp 14792 89
+ 493 112
= 14794 2904
= 523 2609
imp 14796 89
all 14797
imp 14798 89
+ 2614 127
= 17 14800
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14799 14805
imp 14806 89
imp 14807 89
imp 2605 14808
imp 14809 89
imp 14810 89
imp 339 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 588
imp 14820 89
imp 14821 89
imp 3439 14822
imp 14823 89
imp 14824 89
imp 14795 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14793 14839
imp 14840 89
imp 14788 14841
imp 14842 89
* 372 493
s 14844
= 7 14845
imp 14846 89
all 14847
imp 14848 89
* 1 14845
+ 14850 5
= 2904 14851
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
imp 14849 14856
imp 14857 89
imp 14858 631
imp 14859 89
imp 14860 89
imp 14843 14861
imp 14862 89
imp 14863 89
imp 465 14864
imp 14865 89
imp 14866 89
imp 14783 14867
imp 14868 89
imp 14869 89
imp 12772 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
+ 469 5
s 14888
+ 14889 1
* 2252 112
s 14891
= 14890 14892
imp 14893 89
all 14894
imp 14895 89
* 1 14892
+ 14897 14888
= 127 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 14896 14903
imp 14904 89
imp 14905 89
imp 14887 14906
imp 14907 89
imp 14908 89
imp 14749 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
* 413 127
s 14915
= 169 14916
imp 14917 89
all 14918
imp 14919 89
* 1 14916
+ 14921 17
= 316 14922
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
imp 14920 14927
imp 14928 89
= 169 2959
imp 14930 89
all 14931
imp 14932 89
imp 14933 364
all 14934
all 14935
* 3664 5
s 14937
= 411 14938
imp 14939 89
all 14940
imp 14941 89
* 1 14938
+ 14943 409
= 17 14944
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 14942 14949
imp 14950 89
imp 14951 89
imp 14936 14952
imp 14953 89
imp 14954 89
imp 339 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
= 12993 1470
imp 14964 89
all 14965
imp 14966 89
imp 14967 474
+ 1470 1
= 14969 340
imp 14970 89
all 14971
imp 14972 89
+ 2904 112
= 14974 483
= 523 3414
imp 14976 89
all 14977
imp 14978 89
+ 3419 127
= 17 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 14979 14985
imp 14986 89
imp 14987 89
imp 3411 14988
imp 14989 89
imp 14990 89
imp 339 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 588
imp 15000 89
imp 15001 89
imp 13027 15002
imp 15003 89
imp 15004 89
imp 14975 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 14973 15019
imp 15020 89
imp 14968 15021
imp 15022 89
* 2767 2904
s 15024
= 7 15025
imp 15026 89
all 15027
imp 15028 89
* 1 15025
+ 15030 5
= 483 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15029 15036
imp 15037 89
imp 15038 631
imp 15039 89
imp 15040 89
imp 15023 15041
imp 15042 89
imp 15043 89
imp 465 15044
imp 15045 89
imp 15046 89
imp 14963 15047
imp 15048 89
imp 15049 89
imp 3986 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
* 414 127
s 15068
= 662 15069
imp 15070 89
all 15071
imp 15072 89
* 1 15069
+ 15074 18
= 316 15075
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
imp 15073 15080
imp 15081 89
imp 15082 89
imp 15067 15083
imp 15084 89
imp 15085 89
imp 14929 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
spec 15092 409 4272
* 613 17
s 15094
= 370 15095
imp 15096 89
all 15097
imp 15098 89
* 1 15095
+ 15100 368
= 112 15101
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
imp 15099 15106
imp 15107 89
= 169 494
imp 15109 89
all 15110
imp 15111 89
imp 15112 364
all 15113
all 15114
= 411 9185
imp 15116 89
all 15117
imp 15118 89
+ 9190 409
= 17 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15119 15125
imp 15126 89
imp 15127 89
imp 15115 15128
imp 15129 89
imp 15130 89
imp 339 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
= 2587 614
imp 15140 89
all 15141
imp 15142 89
imp 15143 474
+ 614 1
= 15145 371
imp 15146 89
all 15147
imp 15148 89
+ 340 112
= 15150 493
= 523 2961
imp 15152 89
all 15153
imp 15154 89
+ 2966 127
= 17 15156
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
imp 15155 15161
imp 15162 89
imp 15163 89
imp 2958 15164
imp 15165 89
imp 15166 89
imp 339 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 588
imp 15176 89
imp 15177 89
imp 2634 15178
imp 15179 89
imp 15180 89
imp 15151 15181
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
imp 15192 89
all 15193
imp 15194 89
imp 15149 15195
imp 15196 89
imp 15144 15197
imp 15198 89
* 1478 340
s 15200
= 7 15201
imp 15202 89
all 15203
imp 15204 89
* 1 15201
+ 15206 5
= 493 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 15205 15212
imp 15213 89
= 412 82
imp 15215 89
imp 15214 15216
imp 15217 89
imp 15218 89
imp 15199 15219
imp 15220 89
imp 15221 89
imp 465 15222
imp 15223 89
imp 15224 89
imp 15139 15225
imp 15226 89
imp 15227 89
imp 2586 15228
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
imp 15242 89
all 15243
imp 15244 89
* 3592 17
s 15246
= 13904 15247
imp 15248 89
all 15249
imp 15250 89
* 1 15247
+ 15252 13902
= 112 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15251 15258
imp 15259 89
imp 15260 89
imp 15245 15261
imp 15262 89
imp 15263 89
imp 15108 15264
imp 15265 89
spec 14912 316 4272
* 613 127
s 15268
= 370 15269
imp 15270 89
all 15271
imp 15272 89
* 1 15269
+ 15274 368
= 316 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
imp 15273 15280
imp 15281 89
= 2422 613
imp 15283 89
all 15284
imp 15285 89
= 2749 1403
imp 15287 89
all 15288
imp 15289 89
* 1403 316
s 15291
= 7 15292
imp 15293 89
all 15294
imp 15295 89
* 1 15292
+ 15297 5
= 409 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 15296 15303
imp 15304 89
= 7 14736
imp 15306 89
all 15307
imp 15308 89
+ 14741 5
= 127 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 15309 15315
imp 15316 89
imp 15305 15317
imp 15290 15318
imp 958 1172
imp 3588 15320
all 15321
spec 15322 368 4272
spec 15319 409 15323
spec 92 369 4272
mp 15286 15324 15325
mp 15282 15326 4272
mp 15108 4272 15327
mp 15245 4272 4272
mp 15260 15329 4272
intro 15330
mp 15263 15328 15331
intro 15332
mp 15266 15267 15333
intro 15334
mp 14914 15093 15335
intro 15336
subst 14733 368 1 14734 15337
mp 13085 4272 15338
intro 15339
mp 14169 14693 15340
intro 15341
dne 15342
intro 15343
gen 15344
mp 13256 14167 15345
intro 15346
mp 13823 14166 15347
intro 15348
mp 13826 14105 15349
intro 15350
mp 14103 14104 15351
intro 15352
intro 15353
mp 13853 4272 4272
intro 15355
intro 15356
mp 13855 4272 15357
intro 15358
dne 15359
mp 13853 15354 15360
intro 15361
intro 14167
intro 15363
mp 13855 4272 15364
intro 15365
dne 15366
mp 13821 15362 15367
intro 15368
mp 13856 15369 4272
mp 14052 4272 15370
intro 15371
gen 15372
mp 13858 4272 15373
intro 15374
dne 15375
mp 13930 4272 15376
intro 15377
gen 15378
mp 13861 13901 15379
intro 15380
dne 15381
intro 15382
mp 2712 4272 4272
intro 15384
intro 15385
mp 2714 4272 15386
intro 15387
dne 15388
mp 2712 15383 15389
intro 15390
mp 1776 4272 4272
intro 15392
intro 15393
mp 2714 4272 15394
intro 15395
dne 15396
mp 1776 15391 15397
intro 15398
mp 2715 4272 4272
intro 15400
intro 15401
mp 2717 4272 15402
intro 15403
dne 15404
mp 2715 15399 15405
intro 15406
mp 305 4272 4272
intro 15408
intro 15409
mp 2717 4272 15410
intro 15411
dne 15412
mp 305 15407 15413
intro 15414
mp 2718 15415 4272
mp 13832 4272 15416
intro 15417
gen 15418
mp 2720 4272 15419
intro 15420
dne 15421
mp 13806 4272 15422
intro 15423
gen 15424
mp 2723 4272 15425
intro 15426
dne 15427
intro 15428
intro 15429
gen 15430
gen 15431
gen 15432
gen 15433
gen 15434
gen 15435
gen 15436
mp 2903 13781 15437
intro 15438
imp 582 89
all 15440
spec 1241 17 4272
imp 12458 89
= 169 369
imp 15444 89
all 15445
imp 15446 89
imp 15447 364
all 15448
all 15449
imp 12442 89
imp 15450 15451
imp 15452 89
imp 15453 89
imp 339 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
spec 1241 6 4272
imp 12961 89
all 15466
imp 15467 89
= 1243 127
imp 15469 89
imp 870 15470
imp 15471 89
imp 15472 89
all 15473
imp 15474 89
imp 731 15475
imp 15476 89
imp 1279 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
spec 1287 5 4272
spec 15482 1 15483
imp 13234 89
all 15485
imp 15486 89
= 411 316
imp 15488 89
all 15489
imp 15490 89
imp 15491 191
= 3229 409
imp 15493 89
all 15494
imp 15495 89
= 3234 1148
= 492 1514
imp 15498 89
all 15499
imp 15500 89
+ 1519 316
= 17 15502
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 15501 15507
imp 15508 89
imp 15509 89
imp 1512 15510
imp 15511 89
imp 15512 89
imp 339 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 3297
imp 15522 89
imp 15523 89
imp 15497 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15496 15538
imp 15539 89
imp 15492 15540
imp 15541 89
imp 15542 89
all 15543
= 370 17
imp 15545 89
all 15546
imp 15547 89
imp 15548 191
= 25 368
imp 15550 89
all 15551
imp 15552 89
= 1394 412
imp 1505 2066
imp 15555 89
imp 15556 89
imp 15554 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 15553 15571
imp 15572 89
imp 15549 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
spec 2372 127 4272
spec 15578 112 15579
= 169 2767
imp 15581 89
all 15582
imp 15583 89
imp 15584 364
all 15585
all 15586
= 411 6255
imp 15588 89
all 15589
imp 15590 89
+ 6260 409
= 17 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15591 15597
imp 15598 89
imp 15599 89
imp 15587 15600
imp 15601 89
imp 15602 89
imp 339 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
= 3223 466
imp 15612 89
all 15613
imp 15614 89
imp 15615 474
+ 466 1
= 15617 400
imp 15618 89
all 15619
imp 15620 89
+ 371 112
= 15622 1470
= 523 496
imp 15624 89
all 15625
imp 15626 89
+ 501 127
= 17 15628
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 15627 15633
imp 15634 89
imp 15635 89
imp 490 15636
imp 15637 89
imp 15638 89
imp 339 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15647 588
imp 15648 89
imp 15649 89
imp 3270 15650
imp 15651 89
imp 15652 89
imp 15623 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15621 15667
imp 15668 89
imp 15616 15669
imp 15670 89
* 467 371
s 15672
= 7 15673
imp 15674 89
all 15675
imp 15676 89
* 1 15673
+ 15678 5
= 1470 15679
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
imp 15677 15684
imp 15685 89
imp 15686 631
imp 15687 89
imp 15688 89
imp 15671 15689
imp 15690 89
imp 15691 89
imp 465 15692
imp 15693 89
imp 15694 89
imp 15611 15695
imp 15696 89
imp 15697 89
imp 12155 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
* 410 1148
s 15719
= 7 15720
imp 15721 89
all 15722
imp 15723 89
* 1 15720
+ 15725 5
= 412 15726
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 15724 15731
imp 15732 89
imp 15733 89
all 15734
* 168 412
s 15736
= 7 15737
imp 15738 89
all 15739
imp 15740 89
* 1 15737
+ 15742 5
= 466 15743
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 15741 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
= 400 272
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 261 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
all 15763
spec 289 469 4272
spec 15764 368 15765
spec 15753 127 15766
= 169 2912
imp 15768 89
all 15769
imp 15770 89
imp 15771 364
all 15772
all 15773
= 411 8925
imp 15775 89
all 15776
imp 15777 89
+ 8930 409
= 17 15779
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 15778 15784
imp 15785 89
imp 15786 89
imp 15774 15787
imp 15788 89
imp 15789 89
imp 339 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
= 2940 400
imp 15799 89
all 15800
imp 15801 89
imp 15802 474
+ 400 1
= 15804 614
imp 15805 89
all 15806
imp 15807 89
+ 1470 112
= 15809 340
= 523 3245
imp 15811 89
all 15812
imp 15813 89
+ 3250 127
= 17 15815
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 15814 15820
imp 15821 89
imp 15822 89
imp 3242 15823
imp 15824 89
imp 15825 89
imp 339 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15834 588
imp 15835 89
imp 15836 89
imp 2986 15837
imp 15838 89
imp 15839 89
imp 15810 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15808 15854
imp 15855 89
imp 15803 15856
imp 15857 89
* 401 1470
s 15859
= 7 15860
imp 15861 89
all 15862
imp 15863 89
* 1 15860
+ 15865 5
= 340 15866
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
imp 15864 15871
imp 15872 89
imp 15873 631
imp 15874 89
imp 15875 89
imp 15858 15876
imp 15877 89
imp 15878 89
imp 465 15879
imp 15880 89
imp 15881 89
imp 15798 15882
imp 15883 89
imp 15884 89
imp 2939 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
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
* 368 409
* 15906 316
= 15907 82
imp 15908 89
imp 15686 15909
imp 15910 89
imp 15911 89
imp 15671 15912
imp 15913 89
imp 15914 89
imp 465 15915
imp 15916 89
imp 15917 89
imp 15611 15918
imp 15919 89
imp 15920 89
imp 12155 15921
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
spec 15903 82 4272
= 468 374
imp 15940 89
all 15941
imp 15942 89
+ 379 466
= 17 15944
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 15943 15949
imp 15950 89
imp 15951 89
imp 367 15952
imp 15953 89
imp 15954 89
imp 339 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
= 454 1148
imp 15964 89
imp 452 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 448 15970
imp 15971 89
imp 444 15972
imp 15973 89
* 409 316
* 15975 127
= 15976 82
imp 15977 89
imp 13205 15978
imp 15979 89
imp 15980 89
imp 13190 15981
imp 15982 89
imp 15983 89
imp 15974 15984
imp 15985 89
imp 15986 89
imp 13130 15987
imp 15988 89
imp 15989 89
imp 15963 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
spec 15936 127 4272
= 5859 1480
imp 16006 89
all 16007
imp 16008 89
+ 1485 412
= 17 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16009 16015
imp 16016 89
imp 16017 89
imp 1477 16018
imp 16019 89
imp 16020 89
imp 339 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 11186 89
imp 1988 16030
imp 16031 89
imp 16032 89
imp 339 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
= 409 0
imp 16042 443
= 231 368
imp 16044 89
all 16045
imp 16046 89
* 368 112
+ 16048 1
= 16049 469
imp 16050 89
imp 12992 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16047 16056
imp 16057 89
imp 16043 16058
imp 16059 89
* 316 127
* 16061 112
= 16062 82
imp 16063 89
imp 12932 16064
imp 16065 89
imp 16066 89
imp 12917 16067
imp 16068 89
imp 16069 89
imp 16060 16070
imp 16071 89
imp 16072 89
imp 16041 16073
imp 16074 89
imp 16075 89
imp 16029 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
spec 16002 112 4272
= 2749 1514
imp 16089 89
all 16090
imp 16091 89
+ 1519 1148
= 17 16093
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
imp 16092 16098
imp 16099 89
imp 16100 89
imp 1512 16101
imp 16102 89
imp 16103 89
imp 339 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 11099 89
imp 408 16113
imp 16114 89
imp 16115 89
imp 339 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
= 316 0
imp 16125 1461
= 231 409
imp 16127 89
all 16128
imp 16129 89
+ 15975 1
= 16131 368
imp 16132 89
imp 3207 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16130 16138
imp 16139 89
imp 16126 16140
imp 16141 89
* 453 17
* 127 5
* 16144 1
= 16143 16145
imp 16146 89
imp 2830 16147
imp 16148 89
imp 16149 89
imp 2815 16150
imp 16151 89
imp 16152 89
imp 16142 16153
imp 16154 89
imp 16155 89
imp 16124 16156
imp 16157 89
imp 16158 89
imp 16112 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
spec 16085 17 4272
= 2422 1827
imp 16169 89
all 16170
imp 16171 89
+ 1832 469
= 17 16173
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 16172 16178
imp 16179 89
imp 16180 89
imp 1825 16181
imp 16182 89
imp 16183 89
imp 339 16184
imp 16185 89
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
= 370 2254
imp 16193 89
all 16194
imp 16195 89
+ 2259 368
= 17 16197
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 16196 16202
imp 16203 89
imp 16204 89
imp 2251 16205
imp 16206 89
imp 16207 89
imp 339 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 1461 442
= 231 316
imp 16218 89
all 16219
imp 16220 89
+ 16061 1
= 16222 409
imp 16223 89
imp 2562 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16221 16229
imp 16230 89
imp 16217 16231
imp 16232 89
imp 2426 443
* 59 409
= 16235 17
imp 16236 89
imp 582 16237
imp 16238 89
imp 16239 89
imp 2482 16240
imp 16241 89
imp 16242 89
imp 2458 16243
imp 16244 89
imp 16245 89
imp 2434 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 2432 16260
imp 16261 89
imp 16234 16262
imp 16263 89
* 800 5
* 800 1
= 16265 16266
imp 16267 89
imp 2521 16268
imp 16269 89
imp 16270 89
imp 16264 16271
imp 16272 89
imp 16273 89
imp 16233 16274
imp 16275 89
imp 16276 89
imp 16216 16277
imp 16278 89
imp 16279 89
imp 16192 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
spec 16165 5 4272
= 370 1861
imp 16287 89
all 16288
imp 16289 89
+ 1866 368
= 17 16291
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
imp 16290 16296
imp 16297 89
imp 16298 89
imp 1859 16299
imp 16300 89
imp 16301 89
imp 339 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
= 411 3594
imp 16311 89
all 16312
imp 16313 89
+ 3599 409
= 17 16315
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
imp 16314 16320
imp 16321 89
imp 16322 89
imp 3591 16323
imp 16324 89
imp 16325 89
imp 339 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 1460 474
imp 1539 588
imp 16336 89
imp 16337 89
imp 1505 16338
imp 16339 89
imp 16340 89
imp 1469 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 1467 16355
imp 16356 89
imp 16335 16357
imp 16358 89
= 82 82
imp 16360 89
imp 15733 16361
imp 16362 89
imp 16363 89
imp 16359 16364
imp 16365 89
imp 16366 89
imp 465 16367
imp 16368 89
imp 16369 89
imp 16334 16370
imp 16371 89
imp 16372 89
imp 16310 16373
imp 16374 89
spec 16283 1 4272
mp 16310 4272 4272
mp 16334 4272 4272
mp 465 4272 4272
mp 16359 4272 4272
mp 15733 4272 4272
refl 82
law 16382
mp 16360 16381 16383
intro 16384
mp 16363 16380 16385
intro 16386
mp 16366 16379 16387
intro 16388
mp 16369 16378 16389
intro 16390
mp 16372 16377 16391
intro 16392
mp 16375 16376 16393
intro 16394
mp 16285 16286 16395
intro 16396
mp 16167 16168 16397
intro 16398
mp 16087 16088 16399
intro 16400
mp 16004 16005 16401
intro 16402
mp 15938 15939 16403
intro 16404
mp 15905 4272 16405
intro 16406
gen 16407
mp 15735 15767 16408
intro 16409
dne 16410
mp 15718 4272 16411
intro 16412
gen 16413
mp 15544 15580 16414
intro 16415
dne 16416
mp 15487 4272 16417
intro 16418
gen 16419
mp 1285 15484 16420
intro 16421
dne 16422
mp 15468 4272 16423
intro 16424
gen 16425
mp 15464 15465 16426
intro 16427
dne 16428
mp 15443 4272 16429
intro 16430
gen 16431
mp 15441 15442 16432
intro 16433
dne 16434
gen 16435
gen 16436
gen 16437
gen 16438
gen 16439
mp 2558 15439 16440
intro 16441
= 14572 17
imp 16443 89
all 16444
imp 16445 89
imp 16446 191
= 25 237
imp 16448 89
all 16449
imp 16450 89
= 1394 410
imp 10652 2066
imp 16453 89
imp 16454 89
imp 16452 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 16451 16469
imp 16470 89
imp 16447 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
all 16476
imp 2372 16477
all 16478
imp 731 191
= 25 0
imp 16481 89
all 16482
imp 16483 89
= 1394 0
= 492 292
imp 16486 89
all 16487
imp 16488 89
+ 297 316
= 17 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 16489 16495
imp 16496 89
imp 16497 89
imp 715 16498
imp 16499 89
imp 16500 89
imp 339 16501
imp 16502 89
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
imp 16509 2066
imp 16510 89
imp 16511 89
imp 16485 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16484 16526
imp 16527 89
imp 16480 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
all 16533
ind 2372
imp 735 1289
imp 216 89
all 16537
imp 16538 89
= 1291 0
imp 16509 1369
imp 16541 89
imp 16542 89
imp 16540 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 16539 16557
imp 16558 89
imp 16536 16559
imp 16560 89
spec 16531 0 4272
imp 735 16561
spec 1392 0 4272
spec 16563 1 16564
= 0 1
imp 16566 89
imp 16567 735
imp 97 16568
spec 210 0 4272
spec 16569 1 16570
spec 97 1 4272
mp 97 16571 16572
refl 0
law 16574
subst 191 0 1 4272 16575
mp 191 4272 16576
intro 16577
mp 16567 16573 16578
mp 735 16565 16579
mp 16561 16562 16580
intro 16581
mp 16533 4272 16582
intro 16583
imp 735 1582
imp 16509 2211
imp 16586 89
imp 16587 89
imp 16540 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 16539 16602
imp 16603 89
imp 16585 16604
imp 16605 89
spec 16531 51 4272
subst 5346 1 0 4272 7792
spec 1663 0 4272
subst 16606 0 1 16608 16609
mp 16606 16607 16610
intro 16611
mp 16533 4272 16612
intro 16613
mp 192 16584 16614
intro 16615
dne 16616
gen 16617
mp 16534 16535 16618
spec 198 1 4272
mp 192 16620 4272
= 2304 112
imp 16622 89
all 16623
imp 16624 89
imp 16625 191
= 113 522
imp 16627 89
all 16628
imp 16629 89
= 2102 369
imp 2338 2179
imp 16632 89
imp 16633 89
imp 16631 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16630 16648
imp 16649 89
imp 16626 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
= 523 17
imp 16656 89
all 16657
imp 16658 89
imp 16659 191
= 25 127
imp 16661 89
all 16662
imp 16663 89
= 1394 368
imp 2127 2066
imp 16666 89
imp 16667 89
imp 16665 16668
imp 16669 89
imp 16670 89
all 16671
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
imp 16664 16682
imp 16683 89
imp 16660 16684
imp 16685 89
imp 16686 89
all 16687
imp 11059 191
= 25 316
imp 16690 89
all 16691
imp 16692 89
= 1394 469
imp 1852 2066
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
imp 16715 89
all 16716
imp 16717 89
spec 16718 1 4272
= 1975 127
imp 16720 89
all 16721
imp 16722 89
imp 16723 191
= 128 491
imp 16725 89
all 16726
imp 16727 89
= 1817 613
imp 1886 1949
imp 16730 89
imp 16731 89
imp 2016 16732
imp 16733 89
imp 16734 89
imp 16729 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 16728 16749
imp 16750 89
imp 16724 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
= 492 237
imp 16757 89
all 16758
imp 16759 89
imp 16760 191
= 555 316
imp 16762 89
all 16763
imp 16764 89
= 2243 469
imp 1852 2282
imp 16767 89
imp 16768 89
imp 16766 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 16765 16783
imp 16784 89
imp 16761 16785
imp 16786 89
imp 16787 89
all 16788
= 411 17
imp 16790 89
all 16791
imp 16792 89
imp 16793 191
= 25 409
imp 16795 89
all 16796
imp 16797 89
= 1394 1148
imp 15521 2066
imp 16800 89
imp 16801 89
imp 16799 16802
imp 16803 89
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16798 16816
imp 16817 89
imp 16794 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
spec 16823 6 4272
+ 12729 1
= 16825 316
imp 16826 89
all 16827
imp 16828 89
imp 16829 191
= 3229 410
imp 16831 89
all 16832
imp 16833 89
= 3234 1403
= 492 5938
imp 16836 89
all 16837
imp 16838 89
+ 5943 316
= 17 16840
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
imp 16839 16845
imp 16846 89
imp 16847 89
imp 13106 16848
imp 16849 89
imp 16850 89
imp 339 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 3297
imp 16860 89
imp 16861 89
imp 16835 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16834 16876
imp 16877 89
imp 16830 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 16723 216
imp 1886 2023
imp 16885 89
imp 16886 89
imp 2016 16887
imp 16888 89
imp 16889 89
imp 16729 16890
imp 16891 89
imp 16892 89
all 16893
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
imp 16728 16904
imp 16905 89
imp 16884 16906
imp 16907 89
spec 16881 8 4272
= 16825 5
imp 16910 89
all 16911
imp 16912 89
= 18 0
imp 16913 16914
= 8 410
imp 16916 89
all 16917
imp 16918 89
= 1291 1403
* 59 13807
= 16921 17
imp 16922 89
imp 582 16923
imp 16924 89
imp 16925 89
imp 1360 16926
imp 16927 89
imp 16928 89
imp 16859 16929
imp 16930 89
imp 16931 89
imp 16920 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
imp 16919 16946
imp 16947 89
imp 16915 16948
imp 16949 89
= 1 127
refl 112
law 16952
subst 16951 112 168 4272 16953
= 492 112
imp 16955 89
all 16956
imp 16957 89
imp 16958 474
= 113 316
imp 16960 89
all 16961
imp 16962 89
= 2102 469
imp 1852 2154
imp 16965 89
imp 16966 89
imp 16964 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16963 16981
imp 16982 89
imp 16959 16983
imp 16984 89
= 411 127
imp 16986 89
all 16987
imp 16988 89
imp 16989 443
= 128 409
imp 16991 89
all 16992
imp 16993 89
= 1817 1148
imp 1886 16240
imp 16996 89
imp 16997 89
imp 15521 16998
imp 16999 89
imp 17000 89
imp 16995 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 16994 17015
imp 17016 89
imp 16990 17017
imp 17018 89
= 411 522
imp 17020 89
all 17021
imp 17022 89
imp 17023 191
= 523 409
imp 17025 89
all 17026
imp 17027 89
= 1920 1148
imp 15521 1952
imp 17030 89
imp 17031 89
imp 17029 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
imp 17028 17046
imp 17047 89
imp 17024 17048
imp 17049 89
= 16825 522
imp 17051 89
all 17052
imp 17053 89
imp 17054 16481
= 523 410
imp 17056 89
all 17057
imp 17058 89
= 1920 1403
+ 409 127
* 59 17061
= 17062 17
imp 17063 89
imp 582 17064
imp 17065 89
imp 17066 89
imp 1945 17067
imp 17068 89
imp 17069 89
imp 16859 17070
imp 17071 89
imp 17072 89
imp 17060 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
imp 17059 17087
imp 17088 89
imp 17055 17089
imp 17090 89
imp 17050 17091
imp 17019 17092
= 370 316
imp 17094 89
all 17095
imp 17096 89
imp 17097 474
= 3229 368
imp 17099 89
all 17100
imp 17101 89
= 3234 412
imp 3294 588
imp 17104 89
imp 17105 89
imp 1505 17106
imp 17107 89
imp 17108 89
imp 17103 17109
imp 17110 89
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
imp 17102 17123
imp 17124 89
imp 17098 17125
imp 17126 89
= 370 491
imp 17128 89
all 17129
imp 17130 89
imp 17131 191
= 492 368
imp 17133 89
all 17134
imp 17135 89
+ 613 112
= 17137 412
imp 5838 89
imp 1988 17139
imp 17140 89
imp 17141 89
imp 339 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17150 1949
imp 17151 89
imp 17152 89
imp 1505 17153
imp 17154 89
imp 17155 89
imp 17138 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
all 17168
imp 17169 89
imp 17136 17170
imp 17171 89
imp 17132 17172
imp 17173 89
+ 13235 1
= 17175 491
imp 17176 89
all 17177
imp 17178 89
imp 17179 216
= 492 369
imp 17181 89
all 17182
imp 17183 89
= 17137 413
imp 6268 89
imp 15587 17186
imp 17187 89
imp 17188 89
imp 339 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17150 2023
imp 17198 89
imp 17199 89
imp 17197 17200
imp 17201 89
imp 17202 89
imp 17185 17203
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
imp 17214 89
all 17215
imp 17216 89
imp 17184 17217
imp 17218 89
imp 17180 17219
imp 17220 89
imp 17174 17221
imp 17127 17222
all 17223
= 2422 112
imp 17225 89
all 17226
imp 17227 89
imp 17228 474
= 113 469
imp 17230 89
all 17231
imp 17232 89
= 2102 466
imp 2458 2154
imp 17235 89
imp 17236 89
imp 17234 17237
imp 17238 89
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
imp 17233 17251
imp 17252 89
imp 17229 17253
imp 17254 89
= 2422 237
imp 17256 89
all 17257
imp 17258 89
imp 17259 191
= 555 469
imp 17261 89
all 17262
imp 17263 89
= 2243 466
imp 2458 2282
imp 17266 89
imp 17267 89
imp 17265 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17264 17282
imp 17283 89
imp 17260 17284
imp 17285 89
+ 3592 1
= 17287 237
imp 17288 89
all 17289
imp 17290 89
imp 17291 216
= 555 613
imp 17293 89
all 17294
imp 17295 89
= 2243 467
= 492 8925
imp 17298 89
all 17299
imp 17300 89
+ 8930 316
= 17 17302
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
imp 17301 17307
imp 17308 89
imp 17309 89
imp 15774 17310
imp 17311 89
imp 17312 89
imp 339 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 17321 2341
imp 17322 89
imp 17323 89
imp 17297 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 17296 17338
imp 17339 89
imp 17292 17340
imp 17341 89
imp 17286 17342
imp 17255 17343
all 17344
all 17345
spec 2367 127 4272
spec 17346 17 17347
spec 17224 5 17348
spec 17093 1 17349
mp 16985 17350 4272
mp 16787 17351 4272
subst 16950 168 112 16954 17352
mp 16908 16909 17353
intro 17354
mp 16883 4272 17355
intro 17356
gen 17357
mp 16789 16824 17358
intro 17359
dne 17360
mp 16756 4272 17361
intro 17362
gen 17363
mp 16688 16719 17364
intro 17365
dne 17366
mp 16655 4272 17367
intro 17368
gen 17369
mp 196 16621 17370
intro 17371
dne 17372
mp 16476 4272 17373
intro 17374
+ 348 1
= 17376 5
imp 17377 89
all 17378
imp 17379 89
imp 17380 1582
= 8 168
imp 17382 89
all 17383
imp 17384 89
= 1291 491
imp 3619 2211
imp 17387 89
imp 17388 89
imp 17386 17389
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
imp 17400 89
all 17401
imp 17402 89
imp 17385 17403
imp 17404 89
imp 17381 17405
imp 17406 89
spec 16474 51 4272
= 14572 5
imp 17409 89
all 17410
imp 17411 89
imp 17412 1582
= 8 237
imp 17414 89
all 17415
imp 17416 89
= 1291 410
imp 10652 2211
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
spec 1663 6 4272
subst 17439 0 1 16608 17440
mp 17407 17408 17441
intro 17442
mp 16476 4272 17443
intro 17444
mp 192 17375 17445
intro 17446
dne 17447
gen 17448
intro 17449
gen 17450
mp 16479 16619 17451
mp 2373 16442 17452
intro 17453
imp 2096 89
= 112 17
imp 17456 89
= 17 112
imp 17458 89
= 112 1
imp 17460 89
imp 17461 11053
imp 1062 17462
spec 210 17 4272
spec 17463 112 17464
imp 11063 89
= 8 316
imp 17467 89
all 17468
imp 17469 89
imp 17466 17470
spec 1667 112 4272
spec 17471 17 17472
mp 17455 17473 4272
mp 2101 17465 17474
= 1 112
refl 17
law 17477
subst 17476 17 112 4272 17478
mp 17456 4272 17479
intro 17480
mp 17459 17475 17481
imp 1979 16914
imp 1945 16926
imp 17484 89
imp 17485 89
imp 2016 17486
imp 17487 89
imp 17488 89
imp 1981 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 994 17503
imp 17504 89
imp 17483 17505
imp 17506 89
imp 1914 474
imp 1945 588
imp 17509 89
imp 17510 89
imp 1852 17511
imp 17512 89
imp 17513 89
imp 1921 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 1919 17528
imp 17529 89
imp 17508 17530
imp 17531 89
imp 1811 443
imp 1852 16998
imp 17534 89
imp 17535 89
imp 1818 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
imp 17547 89
all 17548
imp 17549 89
imp 1816 17550
imp 17551 89
imp 17533 17552
imp 17553 89
+ 522 5
= 17555 316
imp 15491 442
* 59 368
= 17558 17
imp 17559 89
imp 582 17560
imp 17561 89
imp 17562 89
imp 3294 17563
imp 17564 89
imp 17565 89
imp 15521 17566
imp 17567 89
imp 17568 89
imp 15497 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 15496 17583
imp 17584 89
imp 17557 17585
imp 17586 89
= 411 491
imp 17588 89
all 17589
imp 17590 89
imp 17591 191
= 492 409
imp 17593 89
all 17594
imp 17595 89
= 17137 1148
imp 15521 17153
imp 17598 89
imp 17599 89
imp 17597 17600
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
imp 17611 89
all 17612
imp 17613 89
imp 17596 17614
imp 17615 89
imp 17592 17616
imp 17617 89
= 16825 491
imp 17619 89
all 17620
imp 17621 89
= 113 0
imp 17622 17623
= 492 410
imp 17625 89
all 17626
imp 17627 89
= 17137 1403
+ 368 127
* 59 17630
= 17631 17
imp 17632 89
imp 582 17633
imp 17634 89
imp 17635 89
imp 17150 17636
imp 17637 89
imp 17638 89
imp 16859 17639
imp 17640 89
imp 17641 89
imp 17629 17642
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
imp 17628 17656
imp 17657 89
imp 17624 17658
imp 17659 89
imp 17618 17660
imp 17587 17661
imp 17556 17662
+ 491 17
= 17664 409
= 370 410
imp 17666 89
all 17667
imp 17668 89
imp 17669 191
+ 1403 112
= 17671 412
imp 6049 89
imp 13106 17673
imp 17674 89
imp 17675 89
imp 339 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
imp 17684 1949
imp 17685 89
imp 17686 89
imp 1505 17687
imp 17688 89
imp 17689 89
imp 17672 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 3549 17704
imp 17705 89
imp 17670 17706
imp 17707 89
= 17175 410
imp 17709 89
all 17710
imp 17711 89
imp 17712 216
= 411 369
imp 17714 89
all 17715
imp 17716 89
= 17671 413
imp 17684 2023
imp 17719 89
imp 17720 89
imp 17197 17721
imp 17722 89
imp 17723 89
imp 17718 17724
imp 17725 89
imp 17726 89
all 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 17717 17738
imp 17739 89
imp 17713 17740
imp 17741 89
imp 17708 17742
imp 16359 17743
imp 17665 17744
all 17745
+ 410 17
= 17747 368
= 2422 369
imp 17749 89
all 17750
imp 17751 89
imp 17752 191
= 370 469
imp 17754 89
all 17755
imp 17756 89
+ 413 112
= 17758 466
imp 6366 89
imp 15587 17760
imp 17761 89
imp 17762 89
imp 339 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
all 17769
imp 17770 89
imp 17771 1949
imp 17772 89
imp 17773 89
imp 2458 17774
imp 17775 89
imp 17776 89
imp 17759 17777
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
imp 17788 89
all 17789
imp 17790 89
imp 17757 17791
imp 17792 89
imp 17753 17793
imp 17794 89
= 17287 369
imp 17796 89
all 17797
imp 17798 89
imp 17799 216
= 370 613
imp 17801 89
all 17802
imp 17803 89
= 17758 467
imp 17771 2023
imp 17806 89
imp 17807 89
imp 17321 17808
imp 17809 89
imp 17810 89
imp 17805 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 17804 17825
imp 17826 89
imp 17800 17827
imp 17828 89
imp 17795 17829
imp 2506 17830
imp 17748 17831
all 17832
all 17833
= 1806 469
= 2749 127
imp 17836 89
all 17837
imp 17838 89
imp 17839 474
= 128 1148
imp 17841 89
all 17842
imp 17843 89
= 1817 400
imp 2794 1889
imp 17846 89
imp 17847 89
imp 17845 17848
imp 17849 89
imp 17850 89
all 17851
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
imp 17844 17862
imp 17863 89
imp 17840 17864
imp 17865 89
= 2749 522
imp 17867 89
all 17868
imp 17869 89
imp 17870 191
= 523 1148
imp 17872 89
all 17873
imp 17874 89
= 1920 400
imp 2794 1952
imp 17877 89
imp 17878 89
imp 17876 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
imp 17875 17893
imp 17894 89
imp 17871 17895
imp 17896 89
+ 2252 1
= 17898 522
imp 17899 89
all 17900
imp 17901 89
imp 17902 216
= 523 1403
imp 17904 89
all 17905
imp 17906 89
= 1920 401
= 492 9185
imp 17909 89
all 17910
imp 17911 89
+ 9190 316
= 17 17913
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
imp 17912 17918
imp 17919 89
imp 17920 89
imp 15115 17921
imp 17922 89
imp 17923 89
imp 339 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17932 2026
imp 17933 89
imp 17934 89
imp 17908 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17907 17949
imp 17950 89
imp 17903 17951
imp 17952 89
imp 17897 17953
imp 17866 17954
imp 17835 17955
all 17956
all 17957
all 17958
spec 2054 127 4272
spec 17959 112 17960
spec 17834 1 17961
spec 17746 17 17962
spec 17663 5 17963
mp 2239 17964 4272
mp 17554 17965 4272
mp 17532 17966 4272
mp 17507 4272 17967
intro 17968
gen 17969
mp 2241 17482 17970
intro 17971
dne 17972
mp 2362 4272 17973
intro 17974
imp 1979 191
imp 2016 1952
imp 17977 89
imp 17978 89
imp 1981 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 994 17993
imp 17994 89
imp 17976 17995
imp 17996 89
= 1 18
= 13 51
= 1 17
= 555 112
imp 18001 89
all 18002
imp 18003 89
imp 18004 1582
= 113 112
imp 18006 89
all 18007
imp 18008 89
= 2102 409
imp 2151 1639
imp 18011 89
imp 18012 89
imp 1430 18013
imp 18014 89
imp 18015 89
imp 18010 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18009 18030
imp 18031 89
imp 18005 18032
imp 18033 89
imp 18004 474
imp 1430 2154
imp 18036 89
imp 18037 89
imp 18010 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 18009 18052
imp 18053 89
imp 18035 18054
imp 18055 89
= 523 127
imp 18057 89
all 18058
imp 18059 89
imp 18060 443
= 128 127
imp 18062 89
all 18063
imp 18064 89
= 1817 368
imp 2127 16998
imp 18067 89
imp 18068 89
imp 18066 18069
imp 18070 89
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18065 18083
imp 18084 89
imp 18061 18085
imp 18086 89
imp 18060 191
imp 2127 16732
imp 18089 89
imp 18090 89
imp 18066 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 18065 18105
imp 18106 89
imp 18088 18107
imp 18108 89
imp 18109 5340
imp 18087 18110
= 492 316
imp 18112 89
all 18113
imp 18114 89
imp 18115 474
= 3229 316
imp 18117 89
all 18118
imp 18119 89
= 3234 469
imp 1852 17106
imp 18122 89
imp 18123 89
imp 18121 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18120 18138
imp 18139 89
imp 18116 18140
imp 18141 89
imp 18115 191
imp 1852 3297
imp 18144 89
imp 18145 89
imp 18121 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 18120 18160
imp 18161 89
imp 18143 18162
imp 18163 89
imp 18164 104
imp 18142 18165
all 18166
= 411 112
imp 18168 89
all 18169
imp 18170 89
imp 18171 474
= 113 409
imp 18173 89
all 18174
imp 18175 89
= 2102 1148
imp 15521 2154
imp 18178 89
imp 18179 89
imp 18177 18180
imp 18181 89
imp 18182 89
all 18183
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
imp 18176 18194
imp 18195 89
imp 18172 18196
imp 18197 89
imp 18171 191
imp 15521 2179
imp 18200 89
imp 18201 89
imp 18177 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
imp 18176 18216
imp 18217 89
imp 18199 18218
imp 18219 89
imp 18220 104
imp 18198 18221
all 18222
all 18223
spec 2205 17 4272
spec 18224 17 18225
spec 18167 5 18226
spec 18111 51 18227
imp 1261 443
= 1817 127
imp 1609 16998
imp 18231 89
imp 18232 89
imp 18230 18233
imp 18234 89
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 1062 18247
imp 18248 89
imp 18229 18249
imp 18250 89
subst 18251 112 17 4272 4272
mp 18056 18228 18252
spec 2232 17 4272
mp 18034 18253 18254
refl 5
law 18256
subst 18000 5 51 18255 18257
= 231 51
imp 1973 191
imp 1914 18260
imp 16820 191
imp 16793 18262
all 18263
spec 2091 112 4272
spec 18264 168 18265
spec 18261 1 18266
= 7 522
imp 18268 89
all 18269
imp 18270 89
subst 16951 112 17 4272 16953
spec 92 168 4272
subst 18271 17 112 18272 18273
mp 2237 18267 18274
mp 2303 18275 4272
subst 5346 1 0 18276 7792
add0 51
law 18278
subst 18259 0 1 18277 18279
subst 17999 51 5 18258 18280
refl 8
law 18282
subst 17998 8 51 18281 18283
imp 18271 1582
= 1920 127
imp 1945 1639
imp 18287 89
imp 18288 89
imp 1609 18289
imp 18290 89
imp 18291 89
imp 18286 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 11053 18306
imp 18307 89
imp 18285 18308
imp 18309 89
= 237 193
refl 168
law 18312
subst 18311 17 112 18272 18313
spec 2232 168 4272
subst 18310 168 237 18314 18315
subst 17997 51 8 18284 18316
mp 2362 4272 18317
intro 18318
mp 17457 17975 18319
intro 18320
dne 18321
mp 2362 4272 18322
intro 18323
= 13 0
imp 1811 191
imp 1852 16732
imp 18327 89
imp 18328 89
imp 1818 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
all 18341
imp 18342 89
imp 1816 18343
imp 18344 89
imp 18326 18345
imp 18346 89
imp 18347 191
imp 1811 18348
spec 18264 17 18265
spec 18349 5 18350
mp 2096 18351 4272
mp 2175 18352 4272
subst 18000 5 0 18353 18257
= 2 0
= 113 237
imp 18356 89
all 18357
imp 18358 89
imp 1062 11063
imp 1811 18360
= 411 5
imp 18362 89
all 18363
imp 18364 89
imp 108 18365
imp 16793 18366
all 18367
spec 125 237 4272
spec 18368 17 18369
spec 18361 168 18370
mp 2096 18371 4272
spec 102 17 4272
mp 18359 18372 18373
mp 2237 18267 18374
mp 2303 18375 4272
subst 5346 1 0 18376 7792
add0 0
law 18378
subst 18355 0 1 18377 18379
subst 18325 0 5 18354 18380
subst 17998 8 0 18381 18283
= 1975 5
imp 18383 89
all 18384
imp 18385 89
imp 18386 1289
= 8 491
imp 18388 89
all 18389
imp 18390 89
= 1291 613
imp 2016 1369
imp 18393 89
imp 18394 89
imp 18392 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18391 18409
imp 18410 89
imp 18387 18411
imp 18412 89
imp 18386 18413
spec 1392 237 4272
spec 18414 168 18415
= 1975 6
imp 18417 89
all 18418
imp 18419 89
imp 11063 18420
spec 175 237 4272
spec 18421 17 18422
mp 2096 18423 4272
mp 2308 18416 18424
subst 17997 0 8 18382 18425
mp 2362 4272 18426
intro 18427
mp 17455 18324 18428
intro 18429
dne 18430
intro 18431
intro 18432
gen 18433
gen 18434
gen 18435
gen 18436
mp 2368 17454 18437
intro 18438
spec 1241 1 4272
= 169 17
imp 18441 89
all 18442
imp 18443 89
imp 18444 1582
= 25 17
imp 18446 89
all 18447
imp 18448 89
= 1394 316
imp 1454 1639
imp 18451 89
imp 18452 89
imp 1326 18453
imp 18454 89
imp 18455 89
imp 18450 18456
imp 18457 89
imp 18458 89
all 18459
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
imp 18449 18470
imp 18471 89
imp 18445 18472
imp 18473 89
* 52 51
= 18475 1
+ 5 0
= 18477 5
+ 17 0
= 18479 17
= 1634 5
imp 18481 18034
imp 1692 18482
imp 1788 18483
imp 1788 18484
imp 18480 18485
+ 112 0
= 18487 112
imp 3203 89
imp 554 18489
imp 18490 89
imp 18491 89
imp 339 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 3368 89
imp 554 18501
imp 18502 89
imp 18503 89
imp 339 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
imp 18060 1582
imp 1886 1639
imp 18514 89
imp 18515 89
imp 2127 18516
imp 18517 89
imp 18518 89
imp 18066 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
imp 18065 18533
imp 18534 89
imp 18513 18535
imp 18536 89
imp 1635 18537
imp 1692 18538
imp 18512 18539
imp 18500 18540
imp 18488 18541
all 18542
+ 127 0
= 18544 127
imp 18115 1582
imp 3294 1639
imp 18547 89
imp 18548 89
imp 1852 18549
imp 18550 89
imp 18551 89
imp 18121 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
imp 18120 18566
imp 18567 89
imp 18546 18568
imp 18569 89
imp 1635 18570
imp 1692 18571
imp 1360 18572
imp 1609 18573
imp 18545 18574
all 18575
all 18576
= 411 409
imp 18578 89
all 18579
imp 18580 89
imp 18581 1582
= 1463 409
imp 18583 89
all 18584
imp 18585 89
= 1468 1148
imp 1539 1639
imp 18588 89
imp 18589 89
imp 15521 18590
imp 18591 89
imp 18592 89
imp 18587 18593
imp 18594 89
imp 18595 89
all 18596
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
imp 18586 18607
imp 18608 89
imp 18582 18609
imp 18610 89
imp 1635 18611
imp 582 18612
imp 1454 18613
imp 1326 18614
imp 18450 18615
all 18616
all 18617
all 18618
imp 3092 1461
imp 2482 1545
imp 18621 89
imp 18622 89
imp 1505 18623
imp 18624 89
imp 18625 89
imp 3098 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 3097 18640
imp 18641 89
imp 18620 18642
imp 18643 89
imp 1456 18644
imp 582 18645
imp 2151 18646
imp 1430 18647
imp 18010 18648
all 18649
all 18650
all 18651
all 18652
= 2422 409
imp 18654 89
all 18655
imp 18656 89
imp 18657 1461
= 1463 469
imp 18659 89
all 18660
imp 18661 89
= 1468 466
imp 2458 1548
imp 18664 89
imp 18665 89
imp 18663 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 18662 18680
imp 18681 89
imp 18658 18682
imp 18683 89
imp 1456 18684
imp 582 18685
imp 1454 18686
imp 2127 18687
imp 16665 18688
all 18689
all 18690
all 18691
all 18692
all 18693
spec 1580 5 4272
spec 18694 5 18695
spec 18653 51 18696
spec 18619 0 18697
spec 18577 1 18698
spec 18543 1 18699
spec 18486 51 18700
add0 5
law 18702
mp 18478 18701 18703
mp 1197 18704 4272
mp 1197 18705 4272
mp 727 18706 4272
* 5 51
* 18708 51
= 18709 1
spec 53 1 4272
= 18709 52
refl 18475
law 18713
subst 18712 52 1 18711 18714
subst 18710 52 1 18711 18715
mp 18476 18707 18716
mp 18474 4272 18717
intro 18718
gen 18719
mp 1240 18440 18720
intro 18721
dne 18722
gen 18723
mp 2233 18439 18724
intro 18725
imp 3838 89
imp 1299 18727
imp 18728 89
imp 18729 89
imp 339 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
all 18739
spec 1241 127 4272
= 127 112
= 316 127
= 69 193
imp 18744 89
all 18745
imp 3584 89
spec 198 59 4272
= 0 59
imp 735 16567
spec 189 0 4272
spec 18750 59 18751
= 231 148
imp 18753 89
all 18754
imp 18755 89
imp 735 18756
imp 925 18757
spec 742 5 4272
spec 18758 1 18759
imp 3191 735
spec 2057 409 4272
spec 18761 5 18762
mp 2151 18763 4272
mp 731 18760 18764
= 555 1335
imp 18766 89
all 18767
imp 18768 89
+ 1340 112
= 17 18770
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
imp 18769 18775
imp 18776 89
imp 18777 89
imp 1333 18778
imp 18779 89
imp 18780 89
imp 339 18781
imp 18782 89
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18789 735
spec 2057 112 4272
spec 18790 1 18791
mp 582 18792 4272
mp 735 18765 18793
mp 739 18752 18794
= 1 69
refl 59
law 18797
subst 18796 59 0 4272 18798
mp 18749 18795 18799
intro 18800
mp 18747 18748 18801
= 409 316
* 409 193
* 316 193
= 18804 18805
* 368 193
= 18807 18804
= 368 409
imp 18808 18809
* 469 193
= 18811 221
= 469 5
imp 18812 18813
all 18814
spec 229 409 4272
spec 18815 316 18816
spec 18810 1 18817
* 368 1
* 409 1
= 18819 18820
* 368 800
= 18822 1
* 69 409
* 316 69
* 800 368
= 18826 1
= 127 1
* 69 316
* 800 409
= 18830 1
* 17 316
* 5 18832
* 409 800
= 1 18834
= 18834 1
* 5 17
* 316 18837
* 17 112
* 409 18839
= 18840 1
* 316 17
* 5 18842
* 409 112
* 17 18844
= 18845 70
* 1 409
= 18820 18847
spec 66 316 4272
spec 18848 17 18849
refl 18843
law 18851
subst 18846 18842 18832 18850 18852
* 5 316
* 18854 17
* 17 409
* 18856 1
* 17 18820
= 18857 18858
* 148 1
* 112 59
= 18860 18861
all 18862
spec 86 5 4272
spec 18863 316 18864
spec 18859 17 18865
* 316 5
* 18867 17
* 409 17
* 18869 112
* 1 112
= 18870 18871
spec 18848 5 18849
refl 18868
law 18874
subst 18872 18867 18854 18873 18875
= 1 18870
* 18869 1
* 409 70
= 18878 18879
* 368 5
* 18881 1
* 368 59
= 18882 18883
all 18884
spec 86 316 4272
spec 18885 5 18886
spec 18880 17 18887
subst 18877 18868 18838 18888 18875
subst 18841 18868 18855 18876 18889
subst 18841 18855 18843 18866 18890
subst 18841 18843 18833 18853 18891
= 18834 18820
= 744 18871
spec 66 17 4272
spec 18894 5 18895
refl 18825
law 18897
subst 18893 69 18837 18896 18898
subst 18836 18838 18833 18892 18899
subst 18835 18825 18833 18900 18898
* 18837 316
* 18839 1
* 17 744
= 18903 18904
spec 18863 17 18864
spec 18905 316 18906
= 18830 18847
refl 18829
law 18909
subst 18908 69 18837 18896 18910
subst 18831 18902 18833 18907 18911
subst 18831 18833 18825 18901 18912
= 1 18830
= 411 1827
imp 18915 89
all 18916
imp 18917 89
+ 1832 409
= 17 18919
imp 18920 89
all 18921
imp 18922 89
imp 18923 89
imp 18918 18924
imp 18925 89
imp 18926 89
imp 1825 18927
imp 18928 89
imp 18929 89
imp 339 18930
imp 18931 89
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
= 17630 469
imp 2753 16125
* 59 1148
= 18941 17
imp 18942 89
imp 582 18943
imp 18944 89
imp 18945 89
imp 547 18946
imp 18947 89
imp 18948 89
imp 2794 18949
imp 18950 89
imp 18951 89
imp 2759 18952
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
imp 18963 89
all 18964
imp 18965 89
imp 2758 18966
imp 18967 89
imp 18940 18968
imp 18969 89
imp 12887 16042
* 59 412
= 18972 17
imp 18973 89
imp 582 18974
imp 18975 89
imp 18976 89
imp 3739 18977
imp 18978 89
imp 18979 89
imp 12516 18980
imp 18981 89
imp 18982 89
imp 12893 18983
imp 18984 89
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
all 18995
imp 18996 89
imp 12892 18997
imp 18998 89
imp 18971 18999
imp 19000 89
+ 469 316
= 19002 1148
* 744 409
= 19004 127
imp 18738 19005
imp 18938 19006
imp 2748 19007
imp 19003 19008
imp 19001 19009
= 368 0
imp 13134 19011
* 59 466
= 19013 17
imp 19014 89
imp 582 19015
imp 19016 89
imp 19017 89
imp 13166 19018
imp 19019 89
imp 19020 89
imp 521 19021
imp 19022 89
imp 19023 89
imp 13142 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 13140 19038
imp 19039 89
imp 19012 19040
imp 19041 89
+ 1148 409
= 19043 412
= 2422 1480
imp 19045 89
all 19046
imp 19047 89
+ 1485 469
= 17 19049
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
imp 19048 19054
imp 19055 89
imp 19056 89
imp 1477 19057
imp 19058 89
imp 19059 89
imp 339 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 10782 89
imp 1402 19069
imp 19070 89
imp 19071 89
imp 339 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
= 17558 316
imp 19080 19081
imp 1539 19082
imp 19068 19083
imp 19044 19084
imp 19042 19085
all 19086
= 469 0
imp 15615 19088
* 59 400
= 19090 17
imp 19091 89
imp 582 19092
imp 19093 89
imp 19094 89
imp 15647 19095
imp 19096 89
imp 19097 89
imp 3270 19098
imp 19099 89
imp 19100 89
imp 15623 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 15621 19115
imp 19116 89
imp 19089 19117
imp 19118 89
+ 412 368
= 19120 466
imp 3191 1541
imp 2482 19122
imp 2458 19123
imp 19121 19124
imp 19119 19125
all 19126
all 19127
= 1148 0
imp 15802 19129
* 59 614
= 19131 17
imp 19132 89
imp 582 19133
imp 19134 89
imp 19135 89
imp 15834 19136
imp 19137 89
imp 19138 89
imp 2986 19139
imp 19140 89
imp 19141 89
imp 15810 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 15808 19156
imp 19157 89
imp 19130 19158
imp 19159 89
imp 582 18942
imp 547 19161
imp 2794 19162
imp 2759 19163
imp 19160 19164
all 19165
all 19166
all 19167
imp 15143 1461
imp 15175 1545
imp 19170 89
imp 19171 89
imp 2634 19172
imp 19173 89
imp 19174 89
imp 15151 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
imp 15149 19189
imp 19190 89
imp 19169 19191
imp 19192 89
imp 3739 1794
imp 12516 19194
imp 12893 19195
imp 19193 19196
all 19197
all 19198
all 19199
all 19200
= 3393 409
imp 19202 89
all 19203
imp 19204 89
imp 19205 1461
= 1463 1470
imp 19207 89
all 19208
imp 19209 89
= 1468 2904
imp 3439 1548
imp 19212 89
imp 19213 89
imp 19211 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 19210 19228
imp 19229 89
imp 19206 19230
imp 19231 89
= 1394 371
imp 521 1795
imp 19233 19234
imp 19232 19235
all 19236
all 19237
all 19238
all 19239
all 19240
spec 1804 469 4272
spec 19241 368 19242
spec 19201 316 19243
spec 19168 127 19244
spec 19128 112 19245
spec 19087 17 19246
spec 19010 5 19247
mp 18970 19248 4272
mp 18939 19249 4272
mp 18938 19250 4272
mp 2127 19251 4272
mp 1360 19252 4272
subst 18914 18829 112 19253 18910
subst 18828 18829 18825 18913 19254
imp 2753 16042
imp 547 18977
imp 19257 89
imp 19258 89
imp 2794 19259
imp 19260 89
imp 19261 89
imp 2759 19262
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
all 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
all 19274
imp 19275 89
imp 2758 19276
imp 19277 89
imp 19256 19278
imp 19279 89
imp 12887 19011
imp 3739 19018
imp 19282 89
imp 19283 89
imp 12516 19284
imp 19285 89
imp 19286 89
imp 12893 19287
imp 19288 89
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
imp 12892 19301
imp 19302 89
imp 19281 19303
imp 19304 89
* 744 368
= 19306 127
imp 18738 19307
imp 18938 19308
imp 2748 19309
imp 19003 19310
imp 19305 19311
imp 13134 19088
imp 13166 19095
imp 19314 89
imp 19315 89
imp 521 19316
imp 19317 89
imp 19318 89
imp 13142 19319
imp 19320 89
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 13140 19333
imp 19334 89
imp 19313 19335
imp 19336 89
= 1540 316
imp 19080 19338
imp 1539 19339
imp 19068 19340
imp 19044 19341
imp 19337 19342
all 19343
imp 15615 19129
imp 15647 19136
imp 19346 89
imp 19347 89
imp 3270 19348
imp 19349 89
imp 19350 89
imp 15623 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 15621 19365
imp 19366 89
imp 19345 19367
imp 19368 89
imp 3191 18942
imp 2482 19370
imp 2458 19371
imp 19121 19372
imp 19369 19373
all 19374
all 19375
= 412 0
imp 15802 19377
* 59 371
= 19379 17
imp 19380 89
imp 582 19381
imp 19382 89
imp 19383 89
imp 15834 19384
imp 19385 89
imp 19386 89
imp 2986 19387
imp 19388 89
imp 19389 89
imp 15810 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
imp 15808 19404
imp 19405 89
imp 19378 19406
imp 19407 89
imp 582 18973
imp 547 19409
imp 2794 19410
imp 2759 19411
imp 19408 19412
all 19413
all 19414
all 19415
spec 19201 409 19243
spec 19416 127 19417
spec 19376 112 19418
spec 19344 17 19419
spec 19312 5 19420
mp 19280 19421 4272
mp 18939 19422 4272
mp 18938 19423 4272
mp 2127 19424 4272
mp 1360 19425 4272
subst 18827 112 18825 19255 19426
* 5 18856
= 1 18826
* 18837 409
spec 18905 409 18906
* 1 368
= 18826 19432
refl 18824
law 19434
subst 19433 69 18837 18896 19435
subst 18827 19430 19428 19431 19436
subst 19429 18824 19428 19437 19435
* 409 18837
* 368 18839
= 19440 1
* 5 18869
* 17 16048
= 19443 70
= 18819 19432
spec 66 409 4272
spec 19445 17 19446
refl 19442
law 19448
subst 19444 18869 18856 19447 19449
* 5 409
* 19451 17
* 17 368
* 19453 1
* 17 18819
= 19454 19455
spec 18863 409 18864
spec 19456 17 19457
* 409 5
* 19459 17
* 368 17
* 19461 112
= 19462 18871
spec 19445 5 19446
refl 19460
law 19465
subst 19463 19459 19451 19464 19466
= 1 19462
* 19461 1
* 368 70
= 19469 19470
* 469 5
* 19472 1
* 469 59
= 19473 19474
all 19475
spec 86 409 4272
spec 19476 5 19477
spec 19471 17 19478
subst 19468 19460 19439 19479 19466
subst 19441 19460 19452 19467 19480
subst 19441 19452 19442 19458 19481
subst 19441 19442 19428 19450 19482
= 18822 18819
* 409 69
refl 19485
law 19486
subst 19484 69 18837 18896 19487
subst 18823 19439 19428 19483 19488
subst 18823 19428 18824 19438 19489
subst 18823 18824 18825 19427 19490
subst 18821 69 193 4272 19491
mp 18806 18818 19492
mp 18803 4272 19493
intro 19494
gen 19495
mp 18746 18802 19496
intro 19497
dne 19498
mp 18743 4272 19499
intro 19500
gen 19501
mp 15441 15442 19502
intro 19503
dne 19504
mp 18742 4272 19505
intro 19506
gen 19507
mp 18740 18741 19508
intro 19509
dne 19510
mp 17456 4272 19511
intro 19512
gen 19513
mp 18740 18741 19514
intro 19515
dne 19516
mp 37 4272 19517
intro 19518
gen 19519
mp 2100 17474 19520
intro 19521
dne 19522
mp 104 4272 19523
intro 19524
spec 18349 1 18350
mp 2096 19526 4272
mp 2200 19527 4272
subst 5346 1 0 19528 7792
subst 5340 0 1 19529 18353
mp 104 4272 19530
intro 19531
mp 17455 19525 19532
intro 19533
dne 19534
intro 19535
intro 19536
gen 19537
gen 19538
gen 19539
gen 19540
mp 2206 18726 19541
intro 19542
mp 2063 4272 4272
intro 19544
intro 19545
mp 2086 4272 19546
intro 19547
dne 19548
mp 2062 19549 4272
intro 19550
intro 19551
gen 19552
gen 19553
gen 19554
mp 2092 19543 19555
intro 19556
imp 1719 735
all 19558
imp 2057 19559
all 19560
imp 1692 735
all 19562
ind 2057
spec 1694 1 4272
mp 1692 19565 4272
subst 5346 1 51 19566 7792
spec 235 0 4272
subst 735 51 1 19567 19568
intro 19569
gen 19570
mp 19563 19564 19571
= 5 242
imp 19573 89
imp 582 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 15462 19579
spec 1763 5 4272
spec 19580 1 19581
mp 1719 19582 4272
subst 18000 5 1754 4272 18257
= 231 237
imp 19585 89
all 19586
imp 19587 89
= 231 522
imp 19589 89
all 19590
imp 19591 89
= 231 995
imp 19593 89
all 19594
imp 19595 89
imp 735 19596
imp 19592 19597
spec 742 168 4272
spec 19598 1 19599
spec 235 17 4272
mp 19588 19600 19601
imp 582 735
spec 19603 1 4272
mp 1753 19604 4272
mp 735 19602 19605
subst 735 1754 5 19584 19606
intro 19607
mp 1755 4272 4272
intro 19609
intro 19610
mp 1757 4272 19611
intro 19612
dne 19613
mp 1755 19608 19614
intro 19615
mp 1753 4272 4272
intro 19617
intro 19618
mp 1757 4272 19619
intro 19620
dne 19621
mp 1753 19616 19622
intro 19623
mp 1758 19624 4272
mp 731 4272 19625
intro 19626
gen 19627
mp 1760 19583 19628
intro 19629
dne 19630
intro 19631
gen 19632
intro 19633
gen 19634
mp 19561 19572 19635
mp 2058 19557 19636
intro 19637
imp 17622 16914
imp 17150 16926
imp 19640 89
imp 19641 89
imp 16859 19642
imp 19643 89
imp 19644 89
imp 17629 19645
imp 19646 89
imp 19647 89
all 19648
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
imp 17628 19659
imp 19660 89
imp 19639 19661
imp 19662 89
= 13875 0
imp 17712 19664
* 59 13902
= 19666 17
imp 19667 89
imp 582 19668
imp 19669 89
imp 19670 89
imp 17684 19671
imp 19672 89
imp 19673 89
imp 17197 19674
imp 19675 89
imp 19676 89
imp 17718 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 17717 19691
imp 19692 89
imp 19665 19693
imp 19694 89
imp 17799 16540
* 59 13931
= 19697 17
imp 19698 89
imp 582 19699
imp 19700 89
imp 19701 89
imp 17771 19702
imp 19703 89
imp 19704 89
imp 17321 19705
imp 19706 89
imp 19707 89
imp 17805 19708
imp 19709 89
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 17804 19722
imp 19723 89
imp 19696 19724
imp 19725 89
* 491 1
* 556 19727
* 19728 1291
* 369 17
= 19729 19730
* 613 112
s 19732
+ 19733 1
= 19734 3594
imp 19735 89
all 19736
imp 19737 89
+ 3599 19732
= 17 19739
imp 19740 89
all 19741
imp 19742 89
imp 19743 89
imp 19738 19744
imp 19745 89
imp 19746 89
imp 3591 19747
imp 19748 89
imp 19749 89
imp 339 19750
imp 19751 89
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
all 19756
imp 19757 89
* 1403 127
s 19759
+ 19760 1
= 19761 2254
imp 19762 89
all 19763
imp 19764 89
+ 2259 19759
= 17 19766
imp 19767 89
all 19768
imp 19769 89
imp 19770 89
imp 19765 19771
imp 19772 89
imp 19773 89
imp 2251 19774
imp 19775 89
imp 19776 89
imp 339 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
* 413 316
s 19786
+ 19787 1
= 19788 416
imp 19789 89
all 19790
imp 19791 89
+ 421 19786
= 17 19793
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 19792 19798
imp 19799 89
imp 19800 89
imp 408 19801
imp 19802 89
imp 19803 89
imp 339 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
+ 410 491
= 19813 369
+ 369 410
= 19815 613
* 467 409
s 19817
+ 19818 1
= 19819 1991
imp 19820 89
all 19821
imp 19822 89
+ 1996 19817
= 17 19824
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
imp 19823 19829
imp 19830 89
imp 19831 89
imp 1988 19832
imp 19833 89
imp 19834 89
imp 339 19835
imp 19836 89
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
all 19841
imp 19842 89
imp 4341 89
imp 2251 19844
imp 19845 89
imp 19846 89
imp 339 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
* 19730 1
* 19856 2017
= 19857 19732
= 17898 613
imp 19859 89
all 19860
imp 19861 89
= 2017 0
imp 19862 19863
= 2422 1403
imp 19865 89
all 19866
imp 19867 89
+ 467 112
= 19869 401
imp 8938 89
imp 15774 19871
imp 19872 89
imp 19873 89
imp 339 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
+ 1148 469
* 59 19883
= 19884 17
imp 19885 89
imp 582 19886
imp 19887 89
imp 19888 89
imp 19882 19889
imp 19890 89
imp 19891 89
imp 17932 19892
imp 19893 89
imp 19894 89
imp 19870 19895
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19868 19909
imp 19910 89
imp 19864 19911
imp 19912 89
imp 19858 19913
imp 19855 19914
imp 19812 19915
imp 19843 19916
imp 19816 19917
+ 613 369
= 19919 1403
* 401 368
s 19921
+ 19922 1
= 19923 5938
imp 19924 89
all 19925
imp 19926 89
+ 5943 19921
= 17 19928
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
imp 19927 19933
imp 19934 89
imp 19935 89
imp 13106 19936
imp 19937 89
imp 19938 89
imp 339 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 4929 89
imp 408 19948
imp 19949 89
imp 19950 89
imp 339 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
= 16921 19759
+ 414 1
= 19961 1403
imp 19962 89
all 19963
imp 19964 89
= 13807 0
imp 19965 19966
= 2749 413
imp 19968 89
all 19969
imp 19970 89
+ 401 112
= 19972 1478
= 492 14758
imp 19974 89
all 19975
imp 19976 89
+ 14763 316
= 17 19978
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
imp 19977 19983
imp 19984 89
imp 19985 89
imp 14756 19986
imp 19987 89
imp 19988 89
imp 339 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 9198 89
imp 15115 19998
imp 19999 89
imp 20000 89
imp 339 20001
imp 20002 89
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
+ 412 1148
* 59 20010
= 20011 17
imp 20012 89
imp 582 20013
imp 20014 89
imp 20015 89
imp 20009 20016
imp 20017 89
imp 20018 89
imp 19997 20019
imp 20020 89
imp 20021 89
imp 19973 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
all 20034
imp 20035 89
imp 19971 20036
imp 20037 89
imp 19967 20038
imp 20039 89
imp 19960 20040
imp 19959 20041
imp 17150 20042
imp 19947 20043
imp 19920 20044
all 20045
+ 1403 613
= 20047 413
imp 8266 89
imp 1988 20049
imp 20050 89
imp 20051 89
imp 339 20052
imp 20053 89
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
all 20058
imp 20059 89
+ 1989 1
= 20061 413
imp 20062 89
all 20063
imp 20064 89
= 13902 0
imp 20065 20066
= 5859 467
imp 20068 89
all 20069
imp 20070 89
+ 1478 112
= 20072 372
= 492 14938
imp 20074 89
all 20075
imp 20076 89
+ 14943 316
= 17 20078
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
imp 20077 20083
imp 20084 89
imp 20085 89
imp 14936 20086
imp 20087 89
imp 20088 89
imp 339 20089
imp 20090 89
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
all 20095
imp 20096 89
= 523 14758
imp 20098 89
all 20099
imp 20100 89
+ 14763 127
= 17 20102
imp 20103 89
all 20104
imp 20105 89
imp 20106 89
imp 20101 20107
imp 20108 89
imp 20109 89
imp 14756 20110
imp 20111 89
imp 20112 89
imp 339 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
+ 466 412
* 59 20122
= 20123 17
imp 20124 89
imp 582 20125
imp 20126 89
imp 20127 89
imp 20121 20128
imp 20129 89
imp 20130 89
imp 20097 20131
imp 20132 89
imp 20133 89
imp 20073 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
all 20146
imp 20147 89
imp 20071 20148
imp 20149 89
imp 20067 20150
imp 20151 89
imp 19667 20152
imp 20060 20153
imp 17684 20154
imp 17197 20155
imp 20048 20156
all 20157
all 20158
+ 5936 1
= 20160 467
imp 20161 89
all 20162
imp 20163 89
= 13931 0
imp 20164 20165
= 468 401
imp 20167 89
all 20168
imp 20169 89
+ 372 112
= 20171 2767
= 169 2607
imp 20173 89
all 20174
imp 20175 89
imp 20176 364
all 20177
all 20178
* 4518 5
s 20180
= 492 20181
imp 20182 89
all 20183
imp 20184 89
* 1 20181
+ 20186 316
= 17 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 20185 20192
imp 20193 89
imp 20194 89
imp 20179 20195
imp 20196 89
imp 20197 89
imp 339 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
= 523 14938
imp 20207 89
all 20208
imp 20209 89
+ 14943 127
= 17 20211
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
imp 20210 20216
imp 20217 89
imp 20218 89
imp 14936 20219
imp 20220 89
imp 20221 89
imp 339 20222
imp 20223 89
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
all 20228
imp 20229 89
+ 400 466
* 59 20231
= 20232 17
imp 20233 89
imp 582 20234
imp 20235 89
imp 20236 89
imp 20230 20237
imp 20238 89
imp 20239 89
imp 20206 20240
imp 20241 89
imp 20242 89
imp 20172 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
imp 20170 20257
imp 20258 89
imp 20166 20259
imp 20260 89
imp 19698 20261
imp 582 20262
imp 17771 20263
imp 17321 20264
imp 17805 20265
all 20266
all 20267
all 20268
+ 6253 1
= 20270 401
imp 20271 89
all 20272
imp 20273 89
imp 20274 1461
= 3223 1478
imp 20276 89
all 20277
imp 20278 89
+ 2767 112
= 20280 2912
= 169 3412
imp 20282 89
all 20283
imp 20284 89
imp 20285 364
all 20286
all 20287
* 5005 5
s 20289
= 492 20290
imp 20291 89
all 20292
imp 20293 89
* 1 20290
+ 20295 316
= 17 20296
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
imp 20294 20301
imp 20302 89
imp 20303 89
imp 20288 20304
imp 20305 89
imp 20306 89
imp 339 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
all 20313
imp 20314 89
= 523 20181
imp 20316 89
all 20317
imp 20318 89
+ 20186 127
= 17 20320
imp 20321 89
all 20322
imp 20323 89
imp 20324 89
imp 20319 20325
imp 20326 89
imp 20327 89
imp 20179 20328
imp 20329 89
imp 20330 89
imp 339 20331
imp 20332 89
imp 20333 89
all 20334
imp 20335 89
imp 20336 89
all 20337
imp 20338 89
imp 20339 1545
imp 20340 89
imp 20341 89
imp 20315 20342
imp 20343 89
imp 20344 89
imp 20281 20345
imp 20346 89
imp 20347 89
all 20348
imp 20349 89
imp 20350 89
all 20351
imp 20352 89
imp 20353 89
all 20354
imp 20355 89
imp 20356 89
all 20357
imp 20358 89
imp 20279 20359
imp 20360 89
imp 20275 20361
imp 20362 89
imp 1456 20363
imp 582 20364
imp 19882 20365
imp 17932 20366
imp 19870 20367
all 20368
all 20369
all 20370
all 20371
= 1394 1478
+ 8923 1
= 20374 409
imp 20375 89
all 20376
imp 20377 89
imp 20378 1461
= 1463 372
imp 20380 89
all 20381
imp 20382 89
= 1468 494
= 169 4007
imp 20385 89
all 20386
imp 20387 89
imp 20388 364
all 20389
all 20390
* 6050 5
s 20392
= 492 20393
imp 20394 89
all 20395
imp 20396 89
* 1 20393
+ 20398 316
= 17 20399
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 20397 20404
imp 20405 89
imp 20406 89
imp 20391 20407
imp 20408 89
imp 20409 89
imp 339 20410
imp 20411 89
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
all 20416
imp 20417 89
imp 20418 1548
imp 20419 89
imp 20420 89
imp 20384 20421
imp 20422 89
imp 20423 89
all 20424
imp 20425 89
imp 20426 89
all 20427
imp 20428 89
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
all 20433
imp 20434 89
imp 20383 20435
imp 20436 89
imp 20379 20437
imp 20438 89
imp 1456 20439
imp 582 20440
imp 1454 20441
imp 19997 20442
imp 20373 20443
all 20444
all 20445
all 20446
all 20447
all 20448
spec 1580 369 4272
spec 20449 410 20450
spec 20372 1291 20451
spec 20269 491 20452
spec 20159 19730 20453
spec 20046 556 20454
spec 19918 19727 20455
= 19815 1
+ 410 316
s 20458
+ 369 409
s 20460
= 20461 193
refl 20459
law 20463
subst 20462 20458 368 4272 20464
+ 316 409
+ 51 20466
+ 51 20467
= 1 20461
= 20461 1
+ 20467 51
+ 409 368
+ 51 20472
+ 20473 51
= 20474 1
+ 20466 51
+ 51 20476
+ 20472 51
+ 51 20478
= 20479 231
= 20478 1
+ 51 409
+ 316 20482
+ 409 231
+ 51 1463
= 20484 20485
+ 368 8
+ 5 2428
= 20487 20488
all 20489
spec 34 316 4272
spec 20490 51 20491
spec 20486 409 20492
+ 409 51
+ 316 20494
+ 368 51
+ 409 20496
= 20497 1463
+ 1 368
= 2428 20499
spec 15 409 4272
spec 20500 51 20501
refl 20495
law 20503
subst 20498 20494 20482 20502 20504
+ 20472 1
+ 409 2428
= 20506 20507
+ 368 5
+ 20509 1
= 20510 20487
all 20511
spec 23 316 4272
spec 20512 409 20513
spec 20508 51 20514
subst 20481 20495 20483 20505 20515
subst 20481 20483 20467 20493 20516
refl 20477
law 20518
subst 20480 20476 20467 20517 20519
+ 20473 1
+ 51 20506
= 20521 20522
+ 51 5
+ 20524 1
+ 51 8
= 20525 20526
all 20527
spec 23 51 4272
spec 20528 20466 20529
spec 20523 51 20530
subst 20475 20477 20468 20520 20531
s 20467
= 1 20474
+ 20467 0
s 20535
+ 20473 0
s 20537
= 20538 193
add0 20467
law 20540
refl 20536
law 20542
subst 20539 20535 20467 20541 20543
addS 20467 0
law 20545
subst 20475 20536 20533 20544 20546
refl 20471
law 20548
subst 20534 20471 20533 20547 20549
= 20460 1
+ 20482 316
+ 51 368
+ 20553 409
= 20554 1
+ 51 13807
+ 51 13902
= 20557 231
spec 20500 316 20501
refl 20556
law 20560
subst 20558 13807 20466 20559 20561
+ 20553 1
+ 51 2428
= 20563 20564
spec 20528 409 20529
spec 20565 316 20566
subst 20555 20556 20467 20562 20567
+ 1 409
= 20460 20569
= 369 1
= 1 20496
= 20496 1
+ 409 0
s 20574
+ 368 0
s 20576
= 20577 193
add0 409
law 20579
refl 20575
law 20581
subst 20578 20574 409 20580 20582
addS 409 0
law 20584
subst 20573 20575 410 20583 20585
refl 20494
law 20587
subst 20572 20494 410 20586 20588
subst 20571 20494 20482 20502 20589
refl 20458
law 20591
subst 20570 410 20482 20590 20592
subst 20551 20552 20467 20568 20593
subst 20462 20458 20467 20594 20464
subst 20470 20533 20471 20550 20595
subst 20470 20471 20468 20532 20596
subst 20469 20459 20468 20597 20464
+ 51 316
+ 20482 20599
+ 20553 20482
= 20601 1
+ 409 20599
+ 51 20603
+ 368 20482
+ 51 20605
= 20606 231
= 20605 1
+ 368 231
= 20609 20564
+ 469 8
+ 5 476
= 20611 20612
all 20613
spec 34 409 4272
spec 20614 51 20615
spec 20610 316 20616
subst 20608 20556 20467 20562 20617
refl 20604
law 20619
subst 20607 20603 20467 20618 20620
spec 20565 20599 20566
subst 20602 20604 20468 20621 20622
+ 20482 491
+ 20553 410
= 20625 20563
= 410 1
+ 316 51
= 1463 20569
spec 15 316 4272
spec 20629 51 20630
= 1 20494
= 20494 1
+ 316 0
s 20634
= 20575 193
add0 316
law 20637
refl 20635
law 20639
subst 20636 20634 316 20638 20640
addS 316 0
law 20642
subst 20633 20635 491 20641 20643
refl 20628
law 20645
subst 20632 20628 491 20644 20646
subst 20627 20628 20599 20631 20647
refl 20624
law 20649
subst 20626 491 20599 20648 20650
+ 1 410
= 19815 20652
refl 19813
law 20654
subst 20653 410 20482 20590 20655
subst 20457 20624 20600 20651 20656
subst 20457 20600 20468 20623 20657
subst 20457 20468 20459 20598 20658
subst 20457 20459 369 20465 20659
mp 19814 20456 20660
= 555 1827
imp 20662 89
all 20663
imp 20664 89
+ 1832 112
= 17 20666
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 20665 20671
imp 20672 89
imp 20673 89
imp 1825 20674
imp 20675 89
imp 20676 89
imp 339 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
* 467 112
s 20686
+ 20687 1
= 20688 1991
imp 20689 89
all 20690
imp 20691 89
+ 1996 20686
= 17 20693
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
imp 20692 20698
imp 20699 89
imp 20700 89
imp 1988 20701
imp 20702 89
imp 20703 89
imp 339 20704
imp 20705 89
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
imp 20685 20712
spec 1237 368 4272
spec 20713 17 20714
mp 2127 20715 4272
mp 19812 20661 20716
* 413 112
s 20718
+ 20719 1
= 20720 416
imp 20721 89
all 20722
imp 20723 89
+ 421 20718
= 17 20725
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
imp 20724 20730
imp 20731 89
imp 20732 89
imp 408 20733
imp 20734 89
imp 20735 89
imp 339 20736
imp 20737 89
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 3191 20744
spec 1237 409 4272
spec 20745 5 20746
mp 2151 20747 4272
mp 19785 20717 20748
+ 14736 1
= 20750 2254
imp 20751 89
all 20752
imp 20753 89
+ 2259 14735
= 17 20755
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
imp 20754 20760
imp 20761 89
imp 20762 89
imp 2251 20763
imp 20764 89
imp 20765 89
imp 339 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
all 20772
imp 20773 89
imp 19080 20774
spec 1237 316 4272
spec 20775 1 20776
mp 18738 20777 4272
mp 19758 20749 20778
* 19730 556
* 20780 2017
= 20781 1
* 5 19727
* 20783 127
* 410 20784
* 556 1
* 20786 112
* 491 20787
+ 20785 20788
* 17 556
* 20790 316
* 369 20791
* 19730 5
* 20793 127
* 410 20794
+ 20792 20795
= 20796 1
* 410 17
+ 20798 4207
* 369 112
* 410 112
+ 20800 20801
* 193 112
= 20802 20803
= 1 469
= 1 20460
subst 20806 20458 368 4272 20592
refl 368
law 20808
subst 20805 368 20458 20807 20809
= 20802 1
+ 18832 18856
+ 17 20812
+ 17 20813
* 20459 17
* 20461 112
= 1 20816
= 20816 1
* 20468 17
+ 51 20473
* 20820 112
= 20821 1
* 20467 17
+ 14144 20823
* 20473 112
+ 14106 20825
= 20826 1
+ 17 20823
+ 112 20825
= 20829 113
= 20825 1
* 20466 17
+ 14144 20832
* 20472 112
+ 14106 20834
= 20835 1
+ 17 20832
+ 112 20834
= 20838 113
= 20834 1
+ 18842 18869
+ 18844 16048
= 20842 1
+ 18832 18869
* 112 409
+ 20845 16048
+ 20845 1
= 20846 20847
refl 20844
law 20849
subst 20848 18869 18856 19447 20850
+ 1 16048
= 20842 20852
refl 20841
law 20854
subst 20853 18842 18832 18850 20855
subst 20843 20844 20812 20851 20856
* 20472 1
+ 18820 18819
= 20858 20859
* 20509 1
+ 18819 59
= 20861 20862
all 20863
spec 80 316 4272
spec 20864 409 20865
spec 20860 17 20866
subst 20840 20841 20812 20857 20867
refl 20837
law 20869
subst 20839 20832 20812 20868 20870
+ 1 20834
= 20835 20872
spec 56 17 4272
refl 20833
law 20875
subst 20873 14144 17 20874 20876
subst 20836 20837 20813 20871 20877
* 20473 1
+ 55 20858
= 20879 20880
* 20524 1
+ 55 59
= 20882 20883
all 20884
spec 80 51 4272
spec 20885 20466 20886
spec 20881 17 20887
subst 20831 20833 20813 20878 20888
refl 20828
law 20890
subst 20830 20823 20813 20889 20891
+ 1 20825
= 20826 20893
refl 20824
law 20895
subst 20894 14144 17 20874 20896
subst 20827 20828 20814 20892 20897
* 20820 1
+ 55 20879
= 20899 20900
spec 20885 20467 20886
spec 20901 17 20902
subst 20822 20824 20814 20898 20903
= 20816 18871
refl 20815
law 20906
subst 20905 20459 20468 20597 20907
subst 20818 20819 20814 20904 20908
subst 20817 20815 20814 20909 20907
+ 17 18856
+ 17 18832
+ 20911 20912
* 112 368
+ 112 20914
+ 112 20845
+ 20915 20916
= 20917 1
+ 18856 20912
+ 17 20919
+ 20914 20916
+ 112 20921
= 20922 113
= 20921 1
+ 18856 18832
+ 17 20925
+ 20914 20845
+ 112 20927
= 20928 113
+ 20914 1
+ 1 20914
= 20930 20931
spec 15 18856 4272
spec 20932 18832 20933
refl 20926
law 20935
subst 20929 20925 20812 20934 20936
+ 20914 113
+ 112 20930
= 20938 20939
* 127 469
+ 20941 8
+ 20941 1
+ 5 20943
= 20942 20944
all 20945
spec 34 18856 4272
spec 20946 17 20947
spec 20940 18832 20948
subst 20924 20926 20813 20937 20949
refl 20920
law 20951
subst 20923 20919 20813 20950 20952
+ 20915 1
= 20954 20939
+ 3887 1
+ 127 8
= 20956 20957
all 20958
spec 23 17 4272
spec 20959 18856 20960
spec 20955 20912 20961
subst 20918 20920 20814 20953 20962
+ 20911 4207
+ 20915 20801
= 20965 20954
= 20801 1
* 20599 17
* 20482 112
= 20969 1
+ 14144 18842
+ 14106 18844
= 20972 1
+ 17 18842
+ 112 18844
= 20975 113
refl 20974
law 20977
subst 20976 18842 18832 18850 20978
+ 1 18844
= 20972 20980
refl 20971
law 20982
subst 20981 14144 17 20874 20983
subst 20973 20974 20912 20979 20984
* 20482 1
+ 55 18820
= 20986 20987
spec 20885 316 20886
spec 20988 17 20989
subst 20970 20971 20912 20985 20990
= 20801 18871
refl 4207
law 20993
subst 20992 491 20599 20648 20994
subst 20967 20968 20912 20991 20995
refl 20964
law 20997
subst 20966 4207 20912 20996 20998
+ 1 20801
= 20802 21000
= 20800 1
* 20482 17
* 20553 112
= 21004 1
+ 14144 18869
+ 14106 16048
= 21007 1
+ 17 18869
+ 112 16048
= 21010 113
refl 21009
law 21012
subst 21011 18869 18856 19447 21013
= 21007 20852
refl 21006
law 21016
subst 21015 14144 17 20874 21017
subst 21008 21009 20911 21014 21018
* 20553 1
+ 55 18819
= 21020 21021
spec 20885 409 20886
spec 21022 17 21023
subst 21005 21006 20911 21019 21024
= 20800 18871
refl 20798
law 21027
subst 21026 410 20482 20590 21028
subst 21002 21003 20911 21025 21029
refl 20799
law 21031
subst 21001 20798 20911 21030 21032
subst 20811 20964 20913 20999 21033
subst 20811 20913 20814 20963 21034
subst 20811 20814 20815 20910 21035
subst 20804 20458 368 20810 21036
* 369 1
+ 21038 20795
= 21039 20802
= 1 20791
+ 409 491
= 21042 368
imp 2426 1461
imp 2458 18623
imp 21045 89
imp 21046 89
imp 2434 21047
imp 21048 89
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
all 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
all 21059
imp 21060 89
imp 2432 21061
imp 21062 89
imp 21044 21063
imp 21064 89
+ 368 410
= 21066 469
* 70 316
= 21068 112
imp 19855 21069
imp 2127 21070
imp 18938 21071
imp 21067 21072
imp 18970 21073
+ 469 369
= 21075 1148
= 16235 127
imp 19959 21077
imp 3294 21078
imp 2748 21079
imp 21076 21080
imp 19001 21081
all 21082
+ 1148 613
= 21084 412
imp 20060 17559
imp 1539 21086
imp 1505 21087
imp 21085 21088
imp 19042 21089
all 21090
all 21091
imp 582 1541
imp 2482 21093
imp 2458 21094
imp 2434 21095
imp 19119 21096
all 21097
all 21098
all 21099
imp 15802 1461
imp 15834 1545
imp 21102 89
imp 21103 89
imp 2986 21104
imp 21105 89
imp 21106 89
imp 15810 21107
imp 21108 89
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
all 21113
imp 21114 89
imp 21115 89
all 21116
imp 21117 89
imp 21118 89
all 21119
imp 21120 89
imp 15808 21121
imp 21122 89
imp 21101 21123
imp 21124 89
imp 547 1794
imp 2794 21126
imp 2759 21127
imp 21125 21128
all 21129
all 21130
all 21131
all 21132
= 2587 409
imp 21134 89
all 21135
imp 21136 89
imp 21137 1461
= 1463 371
imp 21139 89
all 21140
imp 21141 89
= 1468 493
imp 2634 1548
imp 21144 89
imp 21145 89
imp 21143 21146
imp 21147 89
imp 21148 89
all 21149
imp 21150 89
imp 21151 89
all 21152
imp 21153 89
imp 21154 89
all 21155
imp 21156 89
imp 21157 89
all 21158
imp 21159 89
imp 21142 21160
imp 21161 89
imp 21138 21162
imp 21163 89
= 1394 614
imp 12516 1795
imp 21165 21166
imp 21164 21167
all 21168
all 21169
all 21170
all 21171
all 21172
spec 1804 368 4272
spec 21173 409 21174
spec 21133 127 21175
spec 21100 491 21176
spec 21092 17 21177
spec 21083 5 21178
spec 21074 19727 21179
mp 21065 21180 4272
= 21066 1
subst 20806 20458 20467 20594 20592
= 21066 2428
refl 21042
law 21185
subst 21184 491 20599 20648 21186
subst 21182 20603 20467 20618 21187
subst 21182 20467 20458 21183 21188
subst 21182 20458 368 4272 21189
mp 21043 21181 21190
mp 2127 21191 4272
mp 2151 21192 4272
mp 19758 21193 20778
refl 20784
law 21195
subst 21041 20784 17 21194 21196
* 410 1
+ 20800 21198
= 21199 20802
= 1 20794
= 20458 368
imp 17752 442
imp 17771 17563
imp 21204 89
imp 21205 89
imp 2458 21206
imp 21207 89
imp 21208 89
imp 17759 21209
imp 21210 89
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
all 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 17757 21223
imp 21224 89
imp 21203 21225
imp 21226 89
= 2749 613
imp 21228 89
all 21229
imp 21230 89
imp 21231 1461
= 2422 1148
imp 21233 89
all 21234
imp 21235 89
= 19869 400
imp 19882 1545
imp 21238 89
imp 21239 89
imp 2794 21240
imp 21241 89
imp 21242 89
imp 21237 21243
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21236 21257
imp 21258 89
imp 21232 21259
imp 21260 89
= 20460 469
* 19856 127
= 21263 112
imp 19080 21264
imp 19812 21265
imp 18938 21266
imp 21262 21267
imp 21261 21268
= 5859 1403
imp 21270 89
all 21271
imp 21272 89
imp 21273 16125
= 2749 412
imp 21275 89
all 21276
imp 21277 89
= 19972 614
imp 20009 18946
imp 21280 89
imp 21281 89
imp 12516 21282
imp 21283 89
imp 21284 89
imp 21279 21285
imp 21286 89
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
all 21297
imp 21298 89
imp 21278 21299
imp 21300 89
imp 21274 21301
imp 21302 89
+ 613 368
= 21304 1148
= 583 127
imp 3191 21306
imp 17150 21307
imp 2748 21308
imp 21305 21309
imp 21303 21310
all 21311
= 468 413
imp 21313 89
all 21314
imp 21315 89
imp 21316 16042
= 5859 466
imp 21318 89
all 21319
imp 21320 89
= 20072 371
imp 20121 18977
imp 21323 89
imp 21324 89
imp 521 21325
imp 21326 89
imp 21327 89
imp 21322 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
all 21334
imp 21335 89
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
imp 21321 21342
imp 21343 89
imp 21317 21344
imp 21345 89
+ 1403 469
= 21347 412
imp 20685 16236
imp 17684 21349
imp 1505 21350
imp 21348 21351
imp 21346 21352
all 21353
all 21354
= 3223 467
imp 21356 89
all 21357
imp 21358 89
imp 21359 19011
= 468 400
imp 21361 89
all 21362
imp 21363 89
= 20171 1470
imp 20230 19018
imp 21366 89
imp 21367 89
imp 3270 21368
imp 21369 89
imp 21370 89
imp 21365 21371
imp 21372 89
imp 21373 89
all 21374
imp 21375 89
imp 21376 89
all 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
imp 21364 21385
imp 21386 89
imp 21360 21387
imp 21388 89
imp 582 17559
imp 17771 21390
imp 2458 21391
imp 17759 21392
imp 21389 21393
all 21394
all 21395
all 21396
= 2940 401
imp 21398 89
all 21399
imp 21400 89
imp 21401 1461
= 3223 614
imp 21403 89
all 21404
imp 21405 89
= 20280 340
imp 2986 20342
imp 21408 89
imp 21409 89
imp 21407 21410
imp 21411 89
imp 21412 89
all 21413
imp 21414 89
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21406 21424
imp 21425 89
imp 21402 21426
imp 21427 89
imp 19882 1794
imp 2794 21429
imp 21237 21430
imp 21428 21431
all 21432
all 21433
all 21434
all 21435
spec 21173 410 21174
spec 21436 112 21437
spec 21397 316 21438
spec 21355 17 21439
spec 21312 556 21440
spec 21269 1 21441
mp 21227 21442 4272
mp 21202 21443 4272
mp 2127 21444 4272
mp 19785 21445 20748
mp 18738 21446 4272
refl 20787
law 21448
subst 21201 20787 17 21447 21449
subst 21200 17 20787 21450 21032
subst 21040 17 20784 21197 21451
subst 20797 20799 19730 21037 21452
* 5 112
* 1 21454
* 112 316
* 5 21456
* 1 21457
* 316 409
* 112 21459
* 5 21460
* 1 21461
* 5 20845
* 1 21463
* 5 127
* 1 21465
* 127 316
* 5 21467
* 1 21468
* 127 21459
* 5 21470
* 1 21471
* 127 409
* 5 21473
* 1 21474
+ 21472 21475
+ 21469 21476
+ 21466 21477
+ 21464 21478
+ 21462 21479
+ 21458 21480
+ 21455 21481
= 1 20796
+ 21462 21464
+ 21458 21484
+ 21455 21485
+ 21478 21486
* 17 21459
* 5 21488
* 409 368
* 316 21490
* 17 21491
* 5 21492
* 316 368
* 17 21494
* 5 21495
+ 21493 21496
+ 21489 21497
+ 18833 21498
* 17 127
* 5 21500
* 17 21473
* 5 21502
* 127 21490
* 17 21504
* 5 21505
* 127 368
* 17 21507
* 5 21508
+ 21506 21509
+ 21503 21510
+ 21501 21511
+ 21499 21512
= 21513 1
+ 21464 21477
+ 21462 21515
+ 21458 21516
+ 21455 21517
+ 21466 21518
+ 21509 21498
+ 21506 21520
+ 21503 21521
+ 21501 21522
+ 18833 21523
= 21524 1
+ 21466 21517
+ 21455 21526
+ 18833 21522
+ 21501 21528
+ 21501 1
= 21529 21530
= 21528 1
+ 21466 21516
+ 21458 21533
+ 18833 21521
+ 21503 21535
+ 21503 1
= 21536 21537
= 21535 1
+ 21466 21515
+ 21462 21540
+ 18833 21520
+ 21506 21542
+ 21506 1
= 21543 21544
+ 21509 1
+ 18833 21546
+ 18833 1
+ 21509 21548
= 21547 21549
* 17 20845
+ 21551 8
+ 21551 1
+ 5 21553
= 21552 21554
all 21555
spec 34 21466 4272
spec 21556 21464 21557
spec 21550 21477 21558
refl 21541
law 21560
subst 21545 21540 21479 21559 21561
+ 18833 21544
+ 21506 21548
= 21563 21564
spec 21556 21462 21557
spec 21565 21515 21566
subst 21539 21541 21480 21562 21567
refl 21534
law 21569
subst 21538 21533 21480 21568 21570
+ 18833 21537
+ 21503 21548
= 21572 21573
spec 21556 21458 21557
spec 21574 21516 21575
subst 21532 21534 21481 21571 21576
refl 21527
law 21578
subst 21531 21526 21481 21577 21579
+ 18833 21530
+ 21501 21548
= 21581 21582
spec 21556 21455 21557
spec 21583 21517 21584
subst 21525 21527 21482 21580 21585
+ 21477 21486
+ 21466 21587
+ 21498 21512
+ 18833 21589
= 21590 21548
= 21589 1
+ 21464 21476
+ 21462 21593
+ 21458 21594
+ 21455 21595
+ 21469 21596
+ 21509 21497
+ 21506 21598
+ 21503 21599
+ 21501 21600
+ 21489 21601
= 21602 1
+ 21469 21595
+ 21455 21604
+ 21489 21600
+ 21501 21606
= 21607 21530
= 21606 1
+ 21469 21594
+ 21458 21610
+ 21489 21599
+ 21503 21612
= 21613 21537
= 21612 1
+ 21469 21593
+ 21462 21616
+ 21489 21598
+ 21506 21618
= 21619 21544
+ 21489 21546
+ 21489 1
+ 21509 21622
= 21621 21623
* 112 21490
* 17 21625
+ 21626 8
+ 21626 1
+ 5 21628
= 21627 21629
all 21630
spec 34 21469 4272
spec 21631 21464 21632
spec 21624 21476 21633
refl 21617
law 21635
subst 21620 21616 21515 21634 21636
+ 21489 21544
+ 21506 21622
= 21638 21639
spec 21631 21462 21632
spec 21640 21593 21641
subst 21615 21617 21516 21637 21642
refl 21611
law 21644
subst 21614 21610 21516 21643 21645
+ 21489 21537
+ 21503 21622
= 21647 21648
spec 21631 21458 21632
spec 21649 21594 21650
subst 21609 21611 21517 21646 21651
refl 21605
law 21653
subst 21608 21604 21517 21652 21654
+ 21489 21530
+ 21501 21622
= 21656 21657
spec 21631 21455 21632
spec 21658 21595 21659
subst 21603 21605 21518 21655 21660
+ 21476 21486
+ 21469 21662
+ 21497 21512
+ 21489 21664
= 21665 21622
= 21664 1
+ 21464 21475
+ 21462 21668
+ 21458 21669
+ 21455 21670
+ 21472 21671
+ 21509 21496
+ 21506 21673
+ 21503 21674
+ 21501 21675
+ 21493 21676
= 21677 1
+ 21472 21670
+ 21455 21679
+ 21493 21675
+ 21501 21681
= 21682 21530
= 21681 1
+ 21472 21669
+ 21458 21685
+ 21493 21674
+ 21503 21687
= 21688 21537
= 21687 1
+ 21472 21668
+ 21462 21691
+ 21493 21673
+ 21506 21693
= 21694 21544
+ 21493 21546
+ 21493 1
+ 21509 21697
= 21696 21698
* 368 469
* 409 21700
* 112 21701
* 17 21702
+ 21703 8
+ 21703 1
+ 5 21705
= 21704 21706
all 21707
spec 34 21472 4272
spec 21708 21464 21709
spec 21699 21475 21710
refl 21692
law 21712
subst 21695 21691 21593 21711 21713
+ 21493 21544
+ 21506 21697
= 21715 21716
spec 21708 21462 21709
spec 21717 21668 21718
subst 21690 21692 21594 21714 21719
refl 21686
law 21721
subst 21689 21685 21594 21720 21722
+ 21493 21537
+ 21503 21697
= 21724 21725
spec 21708 21458 21709
spec 21726 21669 21727
subst 21684 21686 21595 21723 21728
refl 21680
law 21730
subst 21683 21679 21595 21729 21731
+ 21493 21530
+ 21501 21697
= 21733 21734
spec 21708 21455 21709
spec 21735 21670 21736
subst 21678 21680 21596 21732 21737
+ 21475 21486
+ 21472 21739
+ 21496 21512
+ 21493 21741
= 21742 21697
= 21741 1
+ 21475 21485
+ 21455 21745
+ 21496 21511
+ 21501 21747
= 21748 21530
= 21747 1
+ 21475 21484
+ 21458 21751
+ 21496 21510
+ 21503 21753
= 21754 21537
= 21753 1
+ 21475 21464
+ 21462 21757
+ 21496 21509
+ 21506 21759
= 21760 21544
+ 21496 1
+ 1 21496
= 21762 21763
spec 15 21475 4272
spec 21764 21464 21765
refl 21758
law 21767
subst 21761 21757 21668 21766 21768
+ 21496 21544
+ 21506 21762
= 21770 21771
* 409 469
* 112 21773
* 17 21774
+ 21775 8
+ 21775 1
+ 5 21777
= 21776 21778
all 21779
spec 34 21475 4272
spec 21780 21462 21781
spec 21772 21464 21782
subst 21756 21758 21669 21769 21783
refl 21752
law 21785
subst 21755 21751 21669 21784 21786
+ 21496 21537
+ 21503 21762
= 21788 21789
spec 21780 21458 21781
spec 21790 21484 21791
subst 21750 21752 21670 21787 21792
refl 21746
law 21794
subst 21749 21745 21670 21793 21795
+ 21496 21530
+ 21501 21762
= 21797 21798
spec 21780 21455 21781
spec 21799 21485 21800
subst 21744 21746 21671 21796 21801
refl 21740
law 21803
subst 21743 21739 21671 21802 21804
+ 21497 1
+ 21493 21762
= 21806 21807
+ 21703 5
+ 21809 1
= 21810 21704
all 21811
spec 23 21472 4272
spec 21812 21475 21813
spec 21808 21486 21814
subst 21667 21740 21672 21805 21815
subst 21667 21672 21596 21738 21816
refl 21663
law 21818
subst 21666 21662 21596 21817 21819
+ 21498 1
+ 21489 21806
= 21821 21822
+ 21626 5
+ 21824 1
= 21825 21627
all 21826
spec 23 21469 4272
spec 21827 21476 21828
spec 21823 21486 21829
subst 21592 21663 21597 21820 21830
subst 21592 21597 21518 21661 21831
refl 21588
law 21833
subst 21591 21587 21518 21832 21834
+ 21499 1
+ 18833 21821
= 21836 21837
+ 21551 5
+ 21839 1
= 21840 21552
all 21841
spec 23 21466 4272
spec 21842 21477 21843
spec 21838 21486 21844
subst 21514 21588 21519 21835 21845
subst 21514 21519 21482 21586 21846
+ 21478 20788
+ 21499 20795
= 21849 21836
= 20795 1
+ 21455 21464
* 20599 21852
+ 21501 21509
* 20482 21854
= 21855 1
+ 21458 21462
+ 21852 21857
+ 21503 21506
+ 21854 21859
= 21860 1
+ 21464 21857
+ 21455 21862
+ 21509 21859
+ 21501 21864
= 21865 21530
= 21864 1
+ 21464 21462
+ 21458 21868
+ 21509 21506
+ 21503 21870
= 21871 21537
+ 1 21509
= 21546 21873
spec 15 21464 4272
spec 21874 21462 21875
refl 21869
law 21877
subst 21872 21868 21484 21876 21878
+ 21509 21537
+ 21503 21546
= 21880 21881
* 316 469
* 112 21883
* 17 21884
+ 21885 8
+ 21885 1
+ 5 21887
= 21886 21888
all 21889
spec 34 21464 4272
spec 21890 21458 21891
spec 21882 21462 21892
subst 21867 21869 21485 21879 21893
refl 21863
law 21895
subst 21866 21862 21485 21894 21896
+ 21854 1
+ 21501 21546
= 21898 21899
* 17 21456
+ 21901 5
+ 21902 1
+ 21901 8
= 21903 21904
all 21905
spec 23 21455 4272
spec 21906 21464 21907
spec 21900 21857 21908
subst 21861 21863 21486 21897 21909
* 51 21852
* 316 21852
+ 21911 21912
* 51 21854
* 409 21854
+ 21914 21915
= 21916 1
+ 21852 21912
+ 21854 21915
= 21919 21898
= 21915 1
* 316 21455
* 316 21464
+ 21922 21923
* 409 21501
* 409 21509
+ 21925 21926
= 21927 1
+ 21458 21923
+ 21503 21926
= 21930 21537
= 21926 1
* 316 21463
* 1 21933
* 409 21508
* 5 21935
= 21936 59
= 21935 1
* 316 20845
* 5 21939
* 409 21507
* 17 21941
= 21942 70
= 21941 1
* 21456 409
* 21473 1
* 127 18820
= 21946 21947
* 18867 1
* 316 59
= 21949 21950
all 21951
spec 86 112 4272
spec 21952 316 21953
spec 21948 409 21954
* 316 112
* 21956 409
* 409 127
* 21958 368
= 21959 19432
spec 18848 112 18849
refl 21957
law 21962
subst 21960 21956 21456 21961 21963
= 1 21959
* 21958 1
* 127 1
* 409 21967
= 21966 21968
spec 18885 112 18886
spec 21969 409 21970
subst 21965 21957 21939 21971 21963
subst 21944 21957 21945 21964 21972
subst 21944 21945 21460 21955 21973
refl 21940
law 21975
subst 21943 21939 21460 21974 21976
* 18854 20845
spec 18859 20845 18865
* 18867 20845
* 18869 21507
* 1 21507
= 21981 21982
refl 21980
law 21984
subst 21983 18867 18854 18873 21985
= 1 21981
spec 18880 20845 18887
subst 21987 21980 21933 21988 21985
subst 21938 21980 21978 21986 21989
subst 21938 21978 21940 21979 21990
subst 21938 21940 21461 21977 21991
refl 21934
law 21993
subst 21937 21933 21461 21992 21994
* 1 316
* 21996 21463
* 19451 1
* 5 18820
= 21998 21999
spec 86 1 4272
spec 85 316 22001
spec 22000 21463 22002
* 316 1
* 22004 21463
* 19459 21508
* 1 21508
= 22006 22007
spec 18848 1 18849
refl 22005
law 22010
subst 22008 22004 21996 22009 22011
= 1 22006
* 19459 1
* 409 59
= 22014 22015
spec 18885 1 18886
spec 22016 21463 22017
subst 22013 22005 21923 22018 22011
subst 21932 22005 21997 22012 22019
subst 21932 21997 21934 22003 22020
subst 21932 21934 21462 21995 22021
refl 21929
law 22023
subst 21931 21923 21462 22022 22024
+ 1 21926
= 21927 22026
= 21925 1
* 316 21454
* 1 22029
* 409 21500
* 5 22031
= 22032 59
= 22031 1
* 5 21956
* 17 21958
= 22036 70
refl 22035
law 22038
subst 22037 21956 21456 21961 22039
* 18854 112
spec 18859 112 18865
* 18867 112
* 18869 127
* 1 127
= 22044 22045
refl 22043
law 22047
subst 22046 18867 18854 18873 22048
= 1 22044
spec 18880 112 18887
subst 22050 22043 22029 22051 22048
subst 22034 22043 22041 22049 22052
subst 22034 22041 22035 22042 22053
subst 22034 22035 21457 22040 22054
refl 22030
law 22056
subst 22033 22029 21457 22055 22057
* 21996 21454
spec 22000 21454 22002
* 22004 21454
* 19459 21500
* 1 21500
= 22062 22063
refl 22061
law 22065
subst 22064 22004 21996 22009 22066
= 1 22062
spec 22016 21454 22017
subst 22068 22061 21922 22069 22066
subst 22028 22061 22059 22067 22070
subst 22028 22059 22030 22060 22071
subst 22028 22030 21458 22058 22072
refl 21924
law 22074
subst 22027 21922 21458 22073 22075
subst 21928 21929 21857 22025 22076
* 409 21530
+ 21925 18820
= 22078 22079
* 368 8
+ 18881 18819
= 22081 22082
all 22083
spec 74 316 4272
spec 22084 21455 22085
spec 22080 21464 22086
subst 21921 21924 21857 22077 22087
refl 21918
law 22089
subst 21920 21912 21857 22088 22090
+ 1 21915
= 21916 22092
= 21914 1
* 51 21455
* 51 21464
+ 22095 22096
* 51 21501
* 51 21509
+ 22098 22099
= 22100 1
+ 21455 22096
+ 21501 22099
= 22103 21530
spec 56 21464 4272
refl 22102
law 22106
subst 22104 22096 21464 22105 22107
+ 1 22099
= 22100 22109
spec 56 21455 4272
refl 22097
law 22112
subst 22110 22095 21455 22111 22113
subst 22101 22102 21852 22108 22114
* 51 21530
+ 22098 55
= 22116 22117
* 51 8
+ 291 55
= 22119 22120
all 22121
spec 74 51 4272
spec 22122 21455 22123
spec 22118 21464 22124
subst 22094 22097 21852 22115 22125
refl 21913
law 22127
subst 22093 21911 21852 22126 22128
subst 21917 21918 21858 22091 22129
spec 20988 21852 20989
subst 21856 21913 21858 22130 22131
subst 21856 21858 21486 21910 22132
* 20599 20787
* 20482 20794
= 22135 20986
= 20794 1
* 1 19451
+ 64 22138
* 22139 112
* 5 19453
+ 18837 22141
* 22142 127
= 22143 1
* 64 112
* 22138 112
+ 22145 22146
* 18837 127
* 22141 127
+ 22148 22149
= 22150 1
+ 21455 22146
+ 21501 22149
= 22153 21530
= 22149 1
* 19451 112
* 1 22156
* 19453 127
* 5 22158
= 22159 59
= 22158 1
* 5 18844
* 368 127
* 17 22163
= 22164 70
spec 19445 112 19446
refl 22162
law 22167
subst 22165 18844 20845 22166 22168
spec 19456 112 19457
subst 22161 22162 21463 22169 22170
refl 22157
law 22172
subst 22160 22156 21463 22171 22173
* 22141 1
* 5 19454
= 22175 22176
spec 85 19451 22001
spec 22177 112 22178
subst 22155 22157 21464 22174 22179
refl 22152
law 22181
subst 22154 22146 21464 22180 22182
+ 1 22149
= 22150 22184
* 18837 1
* 5 70
= 22186 22187
spec 85 5 22001
spec 22188 112 22189
refl 22147
law 22191
subst 22185 22145 21455 22190 22192
subst 22151 22152 21852 22183 22193
* 22142 1
+ 22186 22175
= 22195 22196
+ 18839 5
* 22198 1
+ 18903 59
= 22199 22200
all 22201
spec 80 64 4272
spec 22202 22138 22203
spec 22197 112 22204
subst 22144 22147 21852 22194 22205
= 20794 22045
= 20793 1
+ 5 19451
* 22209 1
+ 17 19453
* 22211 5
= 22212 1
+ 59 21998
* 19453 5
+ 69 22215
= 22216 1
+ 64 21998
+ 18837 22215
+ 18837 1
= 22219 22220
= 22215 1
* 5 18847
* 5 368
* 17 22224
= 22225 1
* 64 409
spec 22188 409 22189
* 69 368
= 22229 19432
* 1 17
= 70 22231
spec 66 5 4272
spec 22232 1 22233
refl 16235
law 22235
subst 22230 59 64 22234 22236
= 1 22229
spec 18863 1 18864
spec 84 409 22239
subst 22238 16235 22223 22240 22236
subst 22226 16235 22227 22237 22241
subst 22226 22227 22138 22228 22242
* 17 18881
= 22244 70
spec 19445 1 19446
refl 21999
law 22247
subst 22245 18820 18847 22246 22248
spec 19456 1 19457
subst 22222 21999 22223 22249 22250
subst 22222 22223 22138 22243 22251
refl 22218
law 22253
subst 22221 21998 22138 22252 22254
+ 1 22215
= 22216 22256
refl 22214
law 22258
subst 22257 59 64 22234 22259
subst 22217 22218 22139 22255 22260
* 22211 1
+ 70 19454
= 22262 22263
* 135 1
+ 744 59
= 22265 22266
all 22267
spec 80 5 4272
spec 22268 19451 22269
spec 22264 1 22270
subst 22213 22214 22139 22261 22271
= 20793 64
= 19730 1
* 20482 5
* 20553 17
= 22276 1
+ 291 19459
+ 14144 19461
= 22279 1
+ 5 19459
+ 17 19461
= 22282 25
refl 22281
law 22284
subst 22283 19459 19451 19464 22285
+ 1 19461
= 22279 22287
spec 56 5 4272
refl 22278
law 22290
subst 22288 291 5 22289 22291
subst 22280 22281 22209 22286 22292
spec 21022 5 21023
subst 22277 22278 22209 22293 22294
= 19730 22231
refl 556
law 22297
subst 22296 410 20482 20590 22298
subst 22274 22275 22209 22295 22299
refl 20786
law 22301
subst 22273 556 22209 22300 22302
subst 22208 22210 22139 22272 22303
subst 22207 20786 22139 22304 21449
subst 22137 22140 21852 22206 22305
refl 22134
law 22307
subst 22136 20787 21852 22306 22308
* 1 20794
= 20795 22310
refl 20788
law 22312
subst 22311 491 20599 20648 22313
subst 21851 22134 21853 22309 22314
subst 21851 21853 21486 22133 22315
refl 21848
law 22317
subst 21850 20788 21486 22316 22318
+ 1 20795
= 20796 22320
= 20792 1
+ 21466 21469
* 20482 22323
+ 18833 21489
* 20553 22325
= 22326 1
+ 22323 21476
+ 22325 1
+ 18833 21622
= 22329 22330
spec 21842 21469 21843
spec 22331 21476 22332
* 51 22323
* 409 22323
+ 22334 22335
* 51 22325
* 368 22325
+ 22337 22338
= 22339 1
+ 22323 22335
+ 22325 22338
= 22342 22329
= 22338 1
+ 21475 21472
spec 21764 21472 21765
* 409 21466
* 409 21469
+ 22347 22348
* 368 18833
* 368 21489
+ 22350 22351
= 22352 1
+ 21475 22348
+ 21496 22351
= 22355 21762
= 22351 1
* 409 21468
* 1 22358
* 368 21488
* 5 22360
= 22361 59
= 22360 1
* 409 21467
* 5 22364
* 368 21459
* 17 22366
= 22367 70
= 22366 1
* 127 15975
* 316 15906
= 22371 22004
spec 19445 316 19446
refl 22370
law 22374
subst 22372 15975 21459 22373 22375
* 21473 316
* 21494 1
* 316 18819
= 22378 22379
all 22016
spec 86 127 4272
spec 22381 409 22382
spec 22380 316 22383
* 21958 316
* 368 316
* 22386 409
= 22387 18847
spec 19445 127 19446
refl 22385
law 22390
subst 22388 21958 21473 22389 22391
= 1 22387
* 22386 1
* 368 22004
= 22394 22395
spec 19476 127 19477
spec 22396 316 22397
subst 22393 22385 22364 22398 22391
subst 22369 22385 22377 22392 22399
subst 22369 22377 22370 22384 22400
subst 22369 22370 21470 22376 22401
refl 22365
law 22403
subst 22368 22364 21470 22402 22404
* 19451 21467
spec 19456 21467 19457
* 19459 21467
* 19461 21459
* 1 21459
= 22409 22410
refl 22408
law 22412
subst 22411 19459 19451 19464 22413
= 1 22409
spec 19471 21467 19478
subst 22415 22408 22358 22416 22413
subst 22363 22408 22406 22414 22417
subst 22363 22406 22365 22407 22418
subst 22363 22365 21471 22405 22419
refl 22359
law 22421
subst 22362 22358 21471 22420 22422
* 18847 21468
* 22224 1
* 5 18819
= 22425 22426
spec 85 409 22001
spec 22427 21468 22428
* 18820 21468
* 18881 21488
* 1 21488
= 22431 22432
refl 22430
law 22434
subst 22433 18820 18847 22246 22435
= 1 22431
spec 19476 1 19477
spec 18884 21468 22438
subst 22437 22430 22348 22439 22435
subst 22357 22430 22424 22436 22440
subst 22357 22424 22359 22429 22441
subst 22357 22359 21472 22423 22442
refl 22354
law 22444
subst 22356 22348 21472 22443 22445
+ 1 22351
= 22352 22447
= 22350 1
* 409 21465
* 1 22450
* 368 18832
* 5 22452
= 22453 59
= 22452 1
* 5 21958
* 17 22386
= 22457 70
refl 22456
law 22459
subst 22458 21958 21473 22389 22460
* 19451 127
spec 19456 127 19457
* 19459 127
* 19461 316
= 22465 21996
refl 22464
law 22467
subst 22466 19459 19451 19464 22468
= 1 22465
spec 19471 127 19478
subst 22470 22464 22450 22471 22468
subst 22455 22464 22462 22469 22472
subst 22455 22462 22456 22463 22473
subst 22455 22456 21474 22461 22474
refl 22451
law 22476
subst 22454 22450 21474 22475 22477
* 18847 21465
spec 22427 21465 22428
* 18820 21465
* 18881 18832
* 1 18832
= 22482 22483
refl 22481
law 22485
subst 22484 18820 18847 22246 22486
= 1 22482
spec 18884 21465 22438
subst 22488 22481 22347 22489 22486
subst 22449 22481 22479 22487 22490
subst 22449 22479 22451 22480 22491
subst 22449 22451 21475 22478 22492
refl 22349
law 22494
subst 22448 22347 21475 22493 22495
subst 22353 22354 22345 22446 22496
* 368 21548
+ 22350 18819
= 22498 22499
* 469 8
* 469 1
+ 19472 22502
= 22501 22503
all 22504
spec 74 409 4272
spec 22505 21466 22506
spec 22500 21469 22507
subst 22344 22349 22345 22497 22508
subst 22344 22345 21476 22346 22509
refl 22341
law 22511
subst 22343 22335 21476 22510 22512
+ 1 22338
= 22339 22514
= 22337 1
* 51 21466
* 51 21469
+ 22517 22518
* 51 18833
* 51 21489
+ 22520 22521
= 22522 1
+ 21466 22518
+ 18833 22521
= 22525 21548
spec 56 21469 4272
refl 22524
law 22528
subst 22526 22518 21469 22527 22529
+ 1 22521
= 22522 22531
spec 56 21466 4272
refl 22519
law 22534
subst 22532 22517 21466 22533 22535
subst 22523 22524 22323 22530 22536
* 51 21548
+ 22520 55
= 22538 22539
spec 22122 21466 22123
spec 22540 21469 22541
subst 22516 22519 22323 22537 22542
refl 22336
law 22544
subst 22515 22334 22323 22543 22545
subst 22340 22341 22328 22513 22546
spec 21022 22323 21023
subst 22327 22336 22328 22547 22548
subst 22327 22328 21478 22333 22549
* 20482 20784
* 20553 20791
= 22552 21020
= 20791 1
* 1 18854
+ 64 22555
* 22556 127
+ 18837 19428
* 22558 316
= 22559 1
* 64 127
* 22555 127
+ 22561 22562
* 19428 316
+ 18902 22564
= 22565 1
+ 21466 22562
+ 18833 22564
= 22568 21548
= 22564 1
* 18854 127
* 1 22571
* 18856 316
* 5 22573
= 22574 59
= 22573 1
* 5 16061
* 17 15975
= 22578 70
spec 18848 127 18849
refl 22577
law 22581
subst 22579 16061 21467 22580 22582
spec 18859 127 18865
subst 22576 22577 21468 22583 22584
refl 22572
law 22586
subst 22575 22571 21468 22585 22587
* 19428 1
* 5 18857
= 22589 22590
spec 85 18854 22001
spec 22591 127 22592
subst 22570 22572 21469 22588 22593
refl 22567
law 22595
subst 22569 22562 21469 22594 22596
+ 1 22564
= 22565 22598
spec 22188 127 22189
refl 22563
law 22601
subst 22599 22561 21466 22600 22602
subst 22566 22567 22323 22597 22603
* 22558 1
+ 22186 22589
= 22605 22606
spec 22202 22555 22203
spec 22607 127 22608
subst 22560 22563 22323 22604 22609
= 20791 21996
= 20790 1
+ 1 21996
* 5 22613
* 17 22209
= 22615 1
* 5 21996
+ 59 22617
* 17 19451
+ 69 22619
= 22620 1
+ 64 22617
+ 18837 22619
= 22623 22220
= 22619 1
* 64 316
spec 22188 316 22189
= 18824 18847
refl 583
law 22629
subst 22628 59 64 22234 22630
= 1 18824
spec 84 316 22239
subst 22632 583 22617 22633 22630
subst 22625 583 22626 22631 22634
subst 22625 22626 22555 22627 22635
refl 22622
law 22637
subst 22624 22617 22555 22636 22638
+ 1 22619
= 22620 22640
refl 22618
law 22642
subst 22641 59 64 22234 22643
subst 22621 22622 22556 22639 22644
* 112 8
+ 148 744
= 22646 22647
all 22648
spec 74 5 4272
spec 22649 1 22650
spec 72 21996 22651
subst 22616 22618 22556 22645 22652
= 20790 70
= 556 1
* 20599 1
= 22275 1
+ 55 22004
= 22278 1
+ 1 22004
= 22281 8
refl 22660
law 22662
subst 22661 22004 21996 22009 22663
+ 1 19459
= 22278 22665
spec 56 1 4272
refl 22658
law 22668
subst 22666 55 1 22667 22669
subst 22659 22660 22613 22664 22670
spec 20988 1 20989
subst 22657 22658 22613 22671 22672
= 556 64
refl 19727
law 22675
subst 22674 491 20599 20648 22676
subst 22655 22656 22613 22673 22677
refl 20783
law 22679
subst 22654 19727 22613 22678 22680
subst 22612 22614 22556 22653 22681
subst 22611 20783 22556 22682 21196
subst 22554 22557 22323 22610 22683
refl 22551
law 22685
subst 22553 20784 22323 22684 22686
* 1 20791
= 20792 22688
refl 20785
law 22690
subst 22689 410 20482 20590 22691
subst 22322 22551 22324 22687 22692
subst 22322 22324 21478 22550 22693
refl 20789
law 22695
subst 22321 20785 21478 22694 22696
subst 20797 21848 21487 22319 22697
subst 20797 21487 21482 21847 22698
subst 21483 20789 21482 22699 22696
* 5 21459
* 1 22701
+ 22702 22138
+ 22555 22703
+ 64 22704
+ 112 127
* 22705 22706
* 17 21490
* 5 22708
+ 22709 22141
+ 19428 22710
+ 18837 22711
+ 127 316
* 22712 22713
= 22714 1
+ 21455 21466
+ 22716 21517
+ 21501 18833
+ 22718 21522
= 22719 1
+ 22718 1
= 22721 21582
spec 21906 21466 21907
spec 22722 21517 22723
subst 22720 21527 21482 21580 22724
* 64 22706
* 22704 22706
+ 22726 22727
* 18837 22713
* 22711 22713
+ 22729 22730
= 22731 1
+ 22716 22727
+ 22718 22730
= 22734 22721
= 22730 1
+ 21458 21469
+ 22737 21594
+ 21503 21489
+ 22739 21599
= 22740 1
+ 22739 1
= 22742 21648
* 112 21494
* 17 22744
+ 22745 5
+ 22746 1
+ 22745 8
= 22747 22748
all 22749
spec 23 21458 4272
spec 22750 21469 22751
spec 22743 21594 22752
subst 22741 21611 21517 21646 22753
* 22555 22706
* 22703 22706
+ 22755 22756
* 19428 22713
* 22710 22713
+ 22758 22759
= 22760 1
+ 22737 22756
+ 22739 22759
= 22763 22742
= 22759 1
+ 21462 21472
+ 22766 21668
+ 21506 21493
+ 22768 21673
= 22769 1
+ 22768 1
= 22771 21716
* 316 21700
* 112 22773
* 17 22774
+ 22775 5
+ 22776 1
+ 22775 8
= 22777 22778
all 22779
spec 23 21462 4272
spec 22780 21472 22781
spec 22772 21668 22782
subst 22770 21692 21594 21714 22783
* 22702 22706
* 22138 22706
+ 22785 22786
* 22709 22713
* 22141 22713
+ 22788 22789
= 22790 1
+ 22766 22786
+ 22768 22789
= 22793 22771
= 22789 1
* 22138 127
+ 22146 22796
* 22141 316
+ 22149 22798
= 22799 1
+ 21464 22796
+ 21509 22798
= 22802 21546
= 22798 1
* 1 22462
* 19453 316
* 5 22806
= 22807 59
= 22806 1
subst 22809 22456 21474 22461 22463
refl 22805
law 22811
subst 22808 22462 21474 22810 22812
spec 22177 127 22178
subst 22804 22805 21475 22813 22814
refl 22801
law 22816
subst 22803 22796 21475 22815 22817
+ 1 22798
= 22799 22819
refl 22797
law 22821
subst 22820 22146 21464 22180 22822
subst 22800 22801 21668 22818 22823
* 22141 128
+ 22149 22175
= 22825 22826
* 112 469
* 17 22828
* 22829 8
* 22829 5
* 22829 1
+ 22831 22832
= 22830 22833
all 22834
spec 74 22138 4272
spec 22835 112 22836
spec 22827 127 22837
subst 22795 22797 21668 22824 22838
refl 22792
law 22840
subst 22794 22786 21668 22839 22841
+ 1 22789
= 22790 22843
= 22788 1
* 22702 112
* 22702 127
+ 22846 22847
* 22709 127
* 22709 316
+ 22849 22850
= 22851 1
+ 21462 22847
+ 21506 22850
= 22854 21544
= 22850 1
* 22701 127
* 1 22857
* 22708 316
* 5 22859
= 22860 59
= 22859 1
* 21459 127
* 5 22863
* 21490 316
* 17 22865
= 22866 70
= 22865 1
* 316 21473
* 409 21494
= 22870 1
* 21467 409
* 21459 1
* 316 18820
= 22873 22874
spec 22381 316 22382
spec 22875 409 22876
* 16061 409
* 15975 368
= 22879 19432
refl 22878
law 22881
subst 22880 16061 21467 22580 22882
= 1 22879
* 15975 1
* 409 22004
= 22885 22886
spec 18885 127 18886
spec 22887 409 22888
subst 22884 22878 22869 22889 22882
subst 22871 22878 22872 22883 22890
subst 22871 22872 21470 22877 22891
* 316 21958
* 409 22386
= 22894 18820
refl 22893
law 22896
subst 22895 21958 21473 22389 22897
* 21490 1
* 409 18819
= 22899 22900
spec 18885 409 18886
spec 22901 127 22902
subst 22868 22893 22869 22898 22903
subst 22868 22869 21470 22892 22904
refl 22864
law 22906
subst 22867 22863 21470 22905 22907
* 22708 1
* 17 22899
= 22909 22910
spec 18863 21459 18864
spec 22911 127 22912
subst 22862 22864 21471 22908 22913
refl 22858
law 22915
subst 22861 22857 21471 22914 22916
* 22709 1
* 5 22909
= 22918 22919
spec 85 22701 22001
spec 22920 127 22921
subst 22856 22858 21472 22917 22922
refl 22853
law 22924
subst 22855 22847 21472 22923 22925
+ 1 22850
= 22851 22927
= 22849 1
* 22701 112
* 1 22930
* 22708 127
* 5 22932
= 22933 59
= 22932 1
* 21459 112
* 5 22936
* 21490 127
* 17 22938
= 22939 70
= 22938 1
* 316 18844
* 409 22163
= 22943 18820
refl 22942
law 22945
subst 22944 18844 20845 22166 22946
spec 22901 112 22902
subst 22941 22942 21939 22947 22948
subst 22941 21939 21460 21974 22949
refl 22937
law 22951
subst 22940 22936 21460 22950 22952
spec 22911 112 22912
subst 22935 22937 21461 22953 22954
refl 22931
law 22956
subst 22934 22930 21461 22955 22957
spec 22920 112 22921
subst 22929 22931 21462 22958 22959
refl 22848
law 22961
subst 22928 22846 21462 22960 22962
subst 22852 22853 22766 22926 22963
* 22709 128
+ 22849 22918
= 22965 22966
* 112 21700
* 17 22968
* 22969 8
* 22969 5
* 22969 1
+ 22971 22972
= 22970 22973
all 22974
spec 74 22702 4272
spec 22975 112 22976
spec 22967 127 22977
subst 22845 22848 22766 22964 22978
refl 22787
law 22980
subst 22844 22785 22766 22979 22981
subst 22791 22792 22767 22842 22982
* 22710 1
+ 22918 22175
= 22984 22985
+ 22969 5
* 22987 1
+ 22972 59
= 22988 22989
all 22990
spec 80 22702 4272
spec 22991 22138 22992
spec 22986 22706 22993
subst 22765 22787 22767 22983 22994
subst 22765 22767 21594 22784 22995
refl 22762
law 22997
subst 22764 22756 21594 22996 22998
+ 1 22759
= 22760 23000
= 22758 1
* 22555 112
+ 23003 22562
* 19428 127
+ 23005 22564
= 23006 1
+ 21458 22562
+ 21503 22564
= 23009 21537
refl 23008
law 23011
subst 23010 22562 21469 22594 23012
= 23006 22598
= 23005 1
* 1 22041
* 18856 127
* 5 23017
= 23018 59
= 23017 1
subst 23020 22035 21457 22040 22042
refl 23016
law 23022
subst 23019 22041 21457 23021 23023
spec 22591 112 22592
subst 23015 23016 21458 23024 23025
refl 23004
law 23027
subst 23014 23003 21458 23026 23028
subst 23007 23008 22737 23013 23029
* 19428 128
+ 23005 22589
= 23031 23032
* 17 20914
* 23034 8
* 23034 5
* 23034 1
+ 23036 23037
= 23035 23038
all 23039
spec 74 22555 4272
spec 23040 112 23041
spec 23033 127 23042
subst 23002 23004 22737 23030 23043
refl 22757
law 23045
subst 23001 22755 22737 23044 23046
subst 22761 22762 22738 22999 23047
* 22711 1
+ 22589 22984
= 23049 23050
+ 23034 5
* 23052 1
+ 23037 59
= 23053 23054
all 23055
spec 80 22555 4272
spec 23056 22703 23057
spec 23051 22706 23058
subst 22736 22757 22738 23048 23059
subst 22736 22738 21517 22754 23060
refl 22733
law 23062
subst 22735 22727 21517 23061 23063
+ 1 22730
= 22731 23065
= 22729 1
+ 22145 22561
+ 22148 18902
= 23069 1
+ 21455 22561
+ 21501 18902
= 23072 21530
refl 23071
law 23074
subst 23073 22561 21466 22600 23075
+ 1 18902
= 23069 23077
refl 23068
law 23079
subst 23078 22145 21455 22190 23080
subst 23070 23071 22716 23076 23081
* 18837 128
+ 22148 22186
= 23083 23084
* 18839 8
* 18839 5
+ 23087 18903
= 23086 23088
all 23089
spec 74 64 4272
spec 23090 112 23091
spec 23085 127 23092
subst 23067 23068 22716 23082 23093
refl 22728
law 23095
subst 23066 22726 22716 23094 23096
subst 22732 22733 22717 23064 23097
* 22712 1
+ 22186 23049
= 23099 23100
spec 22202 22704 22203
spec 23101 22706 23102
subst 22715 22728 22717 23098 23103
subst 22715 22717 21482 22725 23104
* 22705 1291
* 22712 2017
= 23107 23099
+ 1 316
= 3229 23109
spec 15 127 4272
spec 23110 112 23111
refl 23106
law 23113
subst 23108 1291 22706 23112 23114
* 1 2017
= 20781 23116
= 20780 1
* 22209 22613
* 22211 22209
= 23120 1
+ 22556 22703
+ 22558 1
+ 19428 1
+ 18837 23124
= 23123 23125
+ 22198 1
+ 18839 8
= 23127 23128
all 23129
spec 23 64 4272
spec 23130 22555 23131
spec 23126 22703 23132
* 19451 22613
+ 22614 23134
* 19453 22209
+ 22615 23136
= 23137 1
+ 22556 23134
+ 22558 23136
= 23140 23123
= 23136 1
+ 22138 22702
+ 22141 1
+ 1 22141
= 23144 23145
spec 15 22138 4272
spec 23146 22702 23147
* 19451 21996
+ 21998 23149
* 19453 19451
+ 22215 23151
= 23152 1
+ 22138 23149
+ 22141 23151
= 23155 23144
= 23151 1
* 5 22410
* 5 21490
* 17 23159
= 23160 1
* 64 21459
spec 22188 21459 22189
* 59 21459
* 69 21490
* 1 21490
= 23165 23166
refl 23164
law 23168
subst 23167 59 64 22234 23169
= 1 23165
spec 84 21459 22239
subst 23171 23164 23158 23172 23169
subst 23161 23164 23162 23170 23173
subst 23161 23162 22702 23163 23174
* 409 21996
* 5 23176
* 368 19451
* 17 23178
= 23179 70
= 23178 1
* 1 15975
* 5 15906
= 23183 59
refl 23182
law 23185
subst 23184 15975 21459 22373 23186
* 18847 316
spec 22427 316 22428
* 18820 316
* 18881 409
= 23191 18847
refl 23190
law 23193
subst 23192 18820 18847 22246 23194
= 1 23191
spec 18884 316 22438
subst 23196 23190 23176 23197 23194
subst 23181 23190 23188 23195 23198
subst 23181 23188 23182 23189 23199
subst 23181 23182 22410 23187 23200
refl 23177
law 23202
subst 23180 23176 22410 23201 23203
spec 19456 21996 19457
subst 23157 23177 23158 23204 23205
subst 23157 23158 22702 23175 23206
refl 23154
law 23208
subst 23156 23149 22702 23207 23209
+ 1 23151
= 23152 23211
refl 23150
law 23213
subst 23212 21998 22138 22252 23214
subst 23153 23154 23143 23210 23215
* 19453 8
+ 22215 19454
= 23217 23218
* 22828 8
* 22828 5
* 22828 1
+ 23221 23222
= 23220 23223
all 23224
spec 74 19451 4272
spec 23225 1 23226
spec 23219 21996 23227
subst 23142 23150 23143 23216 23228
subst 23142 23143 22703 23148 23229
refl 23139
law 23231
subst 23141 23134 22703 23230 23232
+ 1 23136
= 23137 23234
refl 23135
law 23236
subst 23235 22614 22556 22653 23237
subst 23138 23139 23122 23233 23238
spec 22264 22613 22270
subst 23121 23135 23122 23239 23240
subst 23121 23122 22705 23133 23241
* 22209 19727
* 22211 556
= 23244 22262
refl 23243
law 23246
subst 23245 19727 22613 22678 23247
* 1 556
= 20780 23249
refl 19728
law 23251
subst 23250 556 22209 22300 23252
subst 23118 23243 23119 23248 23253
subst 23118 23119 22705 23242 23254
refl 19729
law 23256
subst 23117 19728 22705 23255 23257
subst 20782 23106 22707 23115 23258
subst 20782 22707 21482 23105 23259
subst 20782 21482 20789 22700 23260
subst 20782 20789 19730 21453 23261
mp 19731 20779 23262
mp 19726 4272 23263
intro 23264
gen 23265
mp 18740 18741 23266
intro 23267
dne 23268
mp 19695 4272 23269
intro 23270
gen 23271
mp 18740 18741 23272
intro 23273
dne 23274
mp 19663 4272 23275
intro 23276
gen 23277
mp 18740 18741 23278
intro 23279
dne 23280
intro 23281
intro 23282
intro 23283
gen 23284
gen 23285
gen 23286
gen 23287
gen 23288
mp 2055 19638 23289
intro 23290
mp 1566 4272 4272
intro 23292
intro 23293
mp 1568 4272 23294
intro 23295
dne 23296
spec 1465 112 4272
mp 1395 23298 4272
intro 23299
mp 1467 23297 23300
= 18829 112
= 18830 127
* 453 368
= 23304 316
* 16061 469
= 23306 409
* 15975 1148
= 23308 1
= 2749 1480
imp 23310 89
all 23311
imp 23312 89
+ 1485 1148
= 17 23314
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
imp 23313 23319
imp 23320 89
imp 23321 89
imp 1477 23322
imp 23323 89
imp 23324 89
imp 339 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
imp 23330 89
all 23331
imp 23332 89
= 5859 374
imp 23334 89
all 23335
imp 23336 89
+ 379 412
= 17 23338
imp 23339 89
all 23340
imp 23341 89
imp 23342 89
imp 23337 23343
imp 23344 89
imp 23345 89
imp 367 23346
imp 23347 89
imp 23348 89
imp 339 23349
imp 23350 89
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
all 23355
imp 23356 89
= 555 374
imp 23358 89
all 23359
imp 23360 89
+ 379 112
= 17 23362
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
imp 23361 23367
imp 23368 89
imp 23369 89
imp 367 23370
imp 23371 89
imp 23372 89
imp 339 23373
imp 23374 89
imp 23375 89
all 23376
imp 23377 89
imp 23378 89
all 23379
imp 23380 89
= 368 1
imp 23381 23382
imp 23357 23383
= 555 2769
imp 23385 89
all 23386
imp 23387 89
+ 2774 112
= 17 23389
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
imp 23388 23394
imp 23395 89
imp 23396 89
imp 2766 23397
imp 23398 89
imp 23399 89
imp 339 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
all 23406
imp 23407 89
imp 23408 104
imp 3739 23409
all 23410
spec 1792 412 4272
spec 23411 409 23412
spec 23384 17 23413
mp 23333 23414 4272
mp 1505 23415 4272
refl 409
law 23417
subst 14168 409 17 23416 23418
* 21996 1148
= 23420 112
= 1 409
= 2422 1514
imp 23423 89
all 23424
imp 23425 89
+ 1519 469
= 17 23427
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
imp 23426 23432
imp 23433 89
imp 23434 89
imp 1512 23435
imp 23436 89
imp 23437 89
imp 339 23438
imp 23439 89
imp 23440 89
all 23441
imp 23442 89
imp 23443 89
all 23444
imp 23445 89
= 555 1480
imp 23447 89
all 23448
imp 23449 89
+ 1485 112
= 17 23451
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
imp 23450 23456
imp 23457 89
imp 23458 89
imp 1477 23459
imp 23460 89
imp 23461 89
imp 339 23462
imp 23463 89
imp 23464 89
all 23465
imp 23466 89
imp 23467 89
all 23468
imp 23469 89
imp 23470 5339
imp 23333 23471
imp 23381 104
imp 547 23473
all 23474
spec 1792 1148 4272
spec 23475 316 23476
spec 23472 5 23477
mp 23446 23478 4272
mp 1539 23479 4272
refl 316
law 23481
subst 23422 316 5 23480 23482
* 70 1148
= 23484 112
= 316 1
imp 20685 23486
imp 16192 23487
= 555 1514
imp 23489 89
all 23490
imp 23491 89
+ 1519 112
= 17 23493
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
imp 23492 23498
imp 23499 89
imp 23500 89
imp 1512 23501
imp 23502 89
imp 23503 89
imp 339 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
all 23510
imp 23511 89
imp 23512 104
imp 1539 23513
all 23514
spec 1792 368 4272
spec 23515 127 23516
spec 23488 1 23517
mp 16310 23518 4272
imp 943 364
all 23520
all 23521
* 237 5
s 23523
= 523 23524
imp 23525 89
all 23526
imp 23527 89
* 1 23524
+ 23529 127
= 17 23530
imp 23531 89
all 23532
imp 23533 89
imp 23534 89
imp 23528 23535
imp 23536 89
imp 23537 89
imp 23522 23538
imp 23539 89
imp 23540 89
imp 339 23541
imp 23542 89
imp 23543 89
all 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
+ 1148 368
= 1468 23550
+ 1 127
+ 1 469
= 23552 23553
= 127 469
imp 23554 23555
= 23109 13
imp 23557 5853
all 23558
spec 46 112 4272
spec 23559 368 23560
spec 23556 1148 23561
+ 412 127
= 23563 1
+ 412 469
= 1 23565
refl 23550
law 23567
subst 23566 23550 412 4272 23568
subst 23564 412 23550 23569 4272
mp 23551 23562 23570
subst 23549 112 368 23571 4272
mp 3191 23519 23572
subst 5347 127 1 23573 7789
subst 23485 1 127 23574 4272
subst 23421 5 316 23483 23575
subst 23309 17 409 23419 23576
intro 23577
mp 1541 4272 4272
intro 23579
intro 23580
mp 1543 4272 23581
intro 23582
dne 23583
mp 1541 23578 23584
intro 23585
mp 582 4272 4272
intro 23587
intro 23588
mp 1543 4272 23589
intro 23590
dne 23591
mp 582 23586 23592
intro 23593
mp 1544 4272 4272
intro 23595
intro 23596
mp 1546 4272 23597
intro 23598
dne 23599
mp 1544 23594 23600
intro 23601
mp 1539 4272 4272
intro 23603
intro 23604
mp 1546 4272 23605
intro 23606
dne 23607
mp 1539 23602 23608
intro 23609
mp 1547 4272 4272
intro 23611
intro 23612
mp 1549 4272 23613
intro 23614
dne 23615
mp 1547 23610 23616
intro 23617
mp 1505 4272 4272
intro 23619
intro 23620
mp 1549 4272 23621
intro 23622
dne 23623
mp 1505 23618 23624
intro 23625
mp 1550 4272 4272
intro 23627
intro 23628
mp 1552 4272 23629
intro 23630
dne 23631
mp 1550 23626 23632
intro 23633
mp 1469 4272 4272
intro 23635
intro 23636
mp 1552 4272 23637
intro 23638
dne 23639
mp 1469 23634 23640
intro 23641
mp 1553 23642 4272
mp 23307 4272 23643
intro 23644
gen 23645
mp 1555 4272 23646
intro 23647
dne 23648
mp 23305 4272 23649
intro 23650
gen 23651
mp 1558 4272 23652
intro 23653
dne 23654
mp 23303 4272 23655
intro 23656
gen 23657
mp 1561 4272 23658
intro 23659
dne 23660
mp 23302 4272 23661
intro 23662
gen 23663
mp 1564 23301 23664
intro 23665
dne 23666
intro 23667
intro 23668
intro 23669
intro 23670
intro 23671
gen 23672
gen 23673
gen 23674
gen 23675
gen 23676
gen 23677
gen 23678
mp 1805 23291 23679
intro 23680
= 523 2863
imp 23682 89
all 23683
imp 23684 89
+ 2868 127
= 17 23686
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
imp 23685 23691
imp 23692 89
imp 23693 89
imp 15450 23694
imp 23695 89
imp 23696 89
imp 339 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 15462 104
imp 23705 23706
all 23707
all 23708
imp 1792 23709
all 23710
imp 1692 104
imp 1633 23712
all 23713
all 23714
ind 1792
spec 1694 5 4272
mp 1633 23717 4272
subst 5340 51 1 19567 23718
intro 23719
intro 23720
gen 23721
gen 23722
mp 23715 23716 23723
= 17 242
imp 23725 89
imp 582 23726
imp 23727 89
imp 23728 89
all 23729
= 169 613
imp 23731 89
all 23732
imp 23733 89
imp 23734 364
all 23735
all 23736
imp 12744 89
imp 23737 23738
imp 23739 89
imp 23740 89
imp 339 23741
imp 23742 89
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
= 5 998
imp 23750 89
imp 18789 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23749 23756
spec 1763 17 4272
spec 23757 5 23758
mp 23705 23759 4272
= 17 998
imp 23761 89
imp 18789 23762
imp 23763 89
imp 23764 89
all 23765
= 523 12731
imp 23767 89
all 23768
imp 23769 89
+ 12736 127
= 17 23771
imp 23772 89
all 23773
imp 23774 89
imp 23775 89
imp 23770 23776
imp 23777 89
imp 23778 89
imp 23737 23779
imp 23780 89
imp 23781 89
imp 339 23782
imp 23783 89
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
all 23788
imp 23789 89
imp 13836 364
all 23791
all 23792
= 555 13237
imp 23794 89
all 23795
imp 23796 89
+ 13242 112
= 17 23798
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
imp 23797 23803
imp 23804 89
imp 23805 89
imp 23793 23806
imp 23807 89
imp 23808 89
imp 339 23809
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
imp 23814 89
all 23815
imp 23816 89
= 5 19727
imp 23818 89
imp 18738 23819
imp 23820 89
imp 23821 89
all 23822
imp 23823 89
imp 23817 23824
spec 1763 112 4272
spec 23825 5 23826
mp 23790 23827 4272
= 4207 1
mp 23761 4272 4272
intro 23830
intro 23831
mp 23763 4272 23832
intro 23833
dne 23834
subst 17476 17 998 23835 17478
= 4207 19727
imp 18738 5340
imp 1326 23838
imp 19080 104
imp 2151 23840
all 23841
spec 23842 5 4272
spec 23839 1 23843
= 112 995
imp 23845 89
imp 1360 23846
mp 1360 4272 4272
intro 23848
intro 23849
mp 23847 4272 23850
intro 23851
dne 23852
mp 1360 23844 23853
mp 18789 4272 4272
intro 23855
intro 23856
mp 23763 4272 23857
intro 23858
dne 23859
mp 18789 23854 23860
refl 995
law 23862
subst 23837 5 1 23861 23863
subst 23829 998 17 23836 23864
mp 23845 4272 4272
intro 23866
intro 23867
mp 23847 4272 23868
intro 23869
dne 23870
subst 18828 995 17 23865 23871
mp 17456 4272 23872
intro 23873
gen 23874
mp 23766 23828 23875
intro 23876
dne 23877
mp 37 4272 23878
intro 23879
gen 23880
mp 23730 23760 23881
intro 23882
dne 23883
intro 23884
intro 23885
gen 23886
gen 23887
intro 23888
gen 23889
mp 23711 23724 23890
mp 1793 23681 23891
intro 23892
imp 23730 89
= 112 998
imp 23895 89
imp 18789 23896
imp 23897 89
imp 23898 89
all 23899
imp 23900 89
s 4207
= 7 23902
imp 23903 89
all 23904
imp 23905 89
* 1 23902
+ 23907 5
= 112 23908
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
imp 23906 23913
imp 23914 89
imp 23915 89
all 23916
= 316 272
imp 23918 89
all 23919
imp 23920 89
imp 23921 89
imp 261 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
all 23927
spec 289 5 4272
spec 23928 1 23929
spec 287 112 23930
= 127 19727
imp 23932 89
imp 18738 23933
imp 23934 89
imp 23935 89
all 23936
imp 23937 89
spec 23936 1 4272
= 127 332
imp 23940 89
all 23941
imp 23942 89
imp 23943 89
imp 331 23944
imp 23945 89
= 409 272
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
imp 261 23951
imp 23952 89
= 409 356
imp 23954 89
all 23955
imp 23956 89
imp 23957 89
imp 354 23958
imp 23959 89
imp 23953 23960
imp 551 23961
all 23962
all 23963
= 169 557
imp 23965 89
all 23966
imp 23967 89
+ 562 17
= 127 23969
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
imp 23968 23974
imp 23975 89
imp 23976 89
imp 23964 23977
imp 23978 89
imp 23979 89
imp 23946 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
spec 18787 17 4272
= 327 14145
imp 23987 89
all 23988
imp 23989 89
+ 14150 51
= 112 23991
imp 23992 89
all 23993
imp 23994 89
imp 23995 89
imp 23990 23996
imp 23997 89
* 348 127
s 23999
= 347 24000
imp 24001 89
all 24002
imp 24003 89
* 1 24000
+ 24005 345
= 316 24006
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
imp 24004 24011
imp 24012 89
imp 1172 24013
imp 1723 24014
all 24015
all 24016
imp 24017 23916
imp 24018 89
imp 24019 89
imp 23998 24020
imp 24021 89
spec 23983 5 4272
mp 23998 4272 4272
= 7 831
imp 24025 89
all 24026
imp 24027 89
+ 14698 5
= 409 24029
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
imp 24028 24034
imp 24035 89
+ 23524 1
= 24037 14708
imp 24038 89
all 24039
imp 24040 89
+ 14713 23523
= 409 24042
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
imp 24041 24047
imp 24048 89
imp 24036 24049
imp 17296 24050
* 348 409
s 24052
= 347 24053
imp 24054 89
all 24055
imp 24056 89
* 1 24053
+ 24058 345
= 368 24059
imp 24060 89
all 24061
imp 24062 89
imp 24063 89
imp 24057 24064
imp 24065 89
imp 958 24066
imp 13836 24067
all 24068
spec 24069 5 4272
spec 24051 1 24070
= 2428 369
imp 24072 89
all 24073
imp 24074 89
= 476 5
imp 24076 89
all 24077
imp 24078 89
= 555 5
imp 24080 89
all 24081
imp 24082 89
imp 24079 24083
imp 17264 24084
imp 108 11053
imp 16659 24086
all 24087
spec 125 6 4272
spec 24088 409 24089
spec 24085 410 24090
mp 1723 24091 4272
spec 102 409 4272
mp 24075 24092 24093
mp 15447 24071 24094
mp 1172 24095 4272
intro 24096
intro 24097
gen 24098
gen 24099
mp 24017 4272 24100
mp 23915 24101 4272
intro 24102
mp 24019 24024 24103
intro 24104
mp 24022 24023 24105
intro 24106
mp 23985 23986 24107
intro 24108
mp 18789 4272 24109
+ 1728 1
* 1974 17
s 24112
= 24111 24113
imp 24114 89
all 24115
imp 24116 89
* 1 24113
+ 24118 1727
= 112 24119
imp 24120 89
all 24121
imp 24122 89
imp 24123 89
imp 24117 24124
imp 24125 89
= 523 24113
imp 24127 89
all 24128
imp 24129 89
+ 24118 127
= 112 24131
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
imp 24130 24136
imp 24137 89
* 12729 112
s 24139
= 492 24140
imp 24141 89
all 24142
imp 24143 89
* 1 24140
+ 24145 316
= 127 24146
imp 24147 89
all 24148
imp 24149 89
imp 24150 89
imp 24144 24151
imp 24152 89
= 7 24140
imp 24154 89
all 24155
imp 24156 89
+ 24145 5
= 127 24158
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
imp 24157 24163
imp 24164 89
imp 24165 18828
imp 24153 24166
* 13235 127
s 24168
= 169 24169
imp 24170 89
all 24171
imp 24172 89
* 1 24169
+ 24174 17
= 316 24175
imp 24176 89
all 24177
imp 24178 89
imp 24179 89
imp 24173 24180
imp 24181 89
= 7 24169
imp 24183 89
all 24184
imp 24185 89
+ 24174 5
= 316 24187
imp 24188 89
all 24189
imp 24190 89
imp 24191 89
imp 24186 24192
imp 24193 89
imp 24194 104
imp 24182 24195
all 24196
imp 24036 104
imp 14706 24198
all 24199
all 24200
= 368 318
imp 24202 89
all 24203
imp 24204 89
imp 24205 89
imp 315 24206
imp 24207 89
= 368 1044
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
imp 1043 24213
imp 24214 89
imp 24215 104
imp 24208 24216
all 24217
all 24218
all 24219
spec 1057 17 4272
spec 24220 5 24221
spec 24201 522 24222
spec 24197 112 24223
spec 24167 998 24224
mp 24138 24225 4272
= 492 491
imp 24227 89
all 24228
imp 24229 89
= 411 410
imp 24231 89
all 24232
imp 24233 89
s 20801
= 7 24235
imp 24236 89
all 24237
imp 24238 89
* 1 24235
+ 24240 5
= 127 24241
imp 24242 89
all 24243
imp 24244 89
imp 24245 89
imp 24239 24246
imp 24247 89
+ 557 1
= 24249 24140
imp 24250 89
all 24251
imp 24252 89
+ 24145 556
= 127 24254
imp 24255 89
all 24256
imp 24257 89
imp 24258 89
imp 24253 24259
imp 24260 89
imp 24248 24261
imp 24234 24262
imp 15447 24014
all 24264
spec 24265 127 4272
spec 24263 1 24266
spec 92 522 4272
mp 24230 24267 24268
mp 23915 24269 4272
mp 24126 24226 24270
mp 23895 24110 24271
intro 24272
mp 23898 23939 24273
intro 24274
mp 23938 4272 24275
intro 24276
gen 24277
mp 23917 23931 24278
intro 24279
dne 24280
intro 24281
mp 1707 4272 4272
intro 24283
intro 24284
mp 1709 4272 24285
intro 24286
dne 24287
mp 1707 24282 24288
intro 24289
mp 1204 4272 4272
intro 24291
intro 24292
mp 1709 4272 24293
intro 24294
dne 24295
mp 1204 24290 24296
intro 24297
mp 1710 4272 4272
intro 24299
intro 24300
mp 1712 4272 24301
intro 24302
dne 24303
mp 1710 24298 24304
intro 24305
mp 339 4272 4272
intro 24307
intro 24308
mp 1712 4272 24309
intro 24310
dne 24311
mp 339 24306 24312
intro 24313
mp 1713 24314 4272
mp 23901 4272 24315
intro 24316
gen 24317
mp 1715 4272 24318
intro 24319
dne 24320
mp 23894 4272 24321
intro 24322
gen 24323
mp 1718 4272 24324
intro 24325
dne 24326
intro 24327
gen 24328
gen 24329
mp 1764 23893 24330
intro 24331
= 5 51
= 17 51
= 523 14145
imp 24335 89
all 24336
imp 24337 89
+ 14150 127
= 112 24339
imp 24340 89
all 24341
imp 24342 89
imp 24343 89
imp 24338 24344
imp 24345 89
imp 14158 17460
imp 24346 24347
= 169 14107
imp 24349 89
all 24350
imp 24351 89
+ 14112 17
= 127 24353
imp 24354 89
all 24355
imp 24356 89
imp 24357 89
imp 24352 24358
imp 24359 89
= 7 14107
imp 24361 89
all 24362
imp 24363 89
+ 14112 5
= 127 24365
imp 24366 89
all 24367
imp 24368 89
imp 24369 89
imp 24364 24370
imp 24371 89
imp 24372 104
imp 24360 24373
all 24374
= 409 1044
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
imp 1043 24380
imp 24381 89
imp 24382 104
imp 14073 24383
all 24384
all 24385
all 24386
spec 1057 5 4272
spec 24387 1 24388
spec 1055 0 24389
spec 24375 17 24390
spec 24348 51 24391
mp 1680 24392 4272
mp 339 24393 4272
intro 24394
mp 1680 4272 4272
intro 24396
intro 24397
mp 1682 4272 24398
intro 24399
dne 24400
mp 1680 24395 24401
intro 24402
mp 715 4272 4272
intro 24404
intro 24405
mp 1682 4272 24406
intro 24407
dne 24408
mp 715 24403 24409
intro 24410
mp 1683 4272 4272
intro 24412
intro 24413
mp 1685 4272 24414
intro 24415
dne 24416
mp 1683 24411 24417
intro 24418
mp 1685 4272 24309
intro 24420
dne 24421
mp 339 24419 24422
intro 24423
mp 1686 24424 4272
mp 24334 4272 24425
intro 24426
gen 24427
mp 1688 4272 24428
intro 24429
dne 24430
mp 24333 4272 24431
intro 24432
gen 24433
mp 1691 4272 24434
intro 24435
dne 24436
intro 24437
gen 24438
mp 1695 24332 24439
intro 24440
imp 204 89
spec 989 1 4272
spec 988 5 24443
mp 24442 24444 4272
mp 186 4272 24445
intro 24446
dne 24447
intro 24448
gen 24449
gen 24450
mp 1668 24441 24451
intro 24452
imp 712 1582
= 2 17
imp 24455 89
all 24456
imp 24457 89
= 1584 316
imp 1326 1642
imp 24460 89
imp 24461 89
imp 24459 24462
imp 24463 89
imp 24464 89
all 24465
imp 24466 89
imp 24467 89
all 24468
imp 24469 89
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
all 24474
imp 24475 89
imp 24458 24476
imp 24477 89
imp 24454 24478
imp 24479 89
* 55 51
= 24481 1
+ 0 5
= 24483 5
+ 0 17
= 24485 17
= 24481 5
= 555 0
imp 24488 89
all 24489
imp 24490 89
imp 24491 1582
= 2 112
imp 24493 89
all 24494
imp 24495 89
= 1584 409
imp 1430 1642
imp 24498 89
imp 24499 89
imp 24497 24500
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
all 24512
imp 24513 89
imp 24496 24514
imp 24515 89
imp 24492 24516
imp 24517 89
imp 24487 24518
imp 1753 24519
imp 727 24520
imp 1788 24521
imp 24486 24522
= 1584 112
= 523 0
imp 24525 89
all 24526
imp 24527 89
imp 24528 1582
= 2 127
imp 24530 89
all 24531
imp 24532 89
= 1584 368
imp 2127 1642
imp 24535 89
imp 24536 89
imp 24534 24537
imp 24538 89
imp 24539 89
all 24540
imp 24541 89
imp 24542 89
all 24543
imp 24544 89
imp 24545 89
all 24546
imp 24547 89
imp 24548 89
all 24549
imp 24550 89
imp 24533 24551
imp 24552 89
imp 24529 24553
imp 24554 89
imp 1635 24555
imp 582 24556
imp 1633 24557
imp 18500 24558
imp 24524 24559
all 24560
+ 0 127
= 24562 127
= 492 0
imp 24564 89
all 24565
imp 24566 89
imp 24567 1582
= 2 316
imp 24569 89
all 24570
imp 24571 89
= 1584 469
imp 1852 1642
imp 24574 89
imp 24575 89
imp 24573 24576
imp 24577 89
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 24572 24590
imp 24591 89
imp 24568 24592
imp 24593 89
imp 1635 24594
imp 18789 24595
imp 1633 24596
imp 1609 24597
imp 24563 24598
all 24599
all 24600
= 411 0
imp 24602 89
all 24603
imp 24604 89
imp 24605 1582
= 2 409
imp 24607 89
all 24608
imp 24609 89
= 1584 1148
imp 15521 1642
imp 24612 89
imp 24613 89
imp 24611 24614
imp 24615 89
imp 24616 89
all 24617
imp 24618 89
imp 24619 89
all 24620
imp 24621 89
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
all 24626
imp 24627 89
imp 24610 24628
imp 24629 89
imp 24606 24630
imp 24631 89
imp 1635 24632
imp 582 24633
imp 1633 24634
imp 1326 24635
imp 24459 24636
all 24637
all 24638
all 24639
= 370 0
imp 24641 89
all 24642
imp 24643 89
imp 24644 1461
= 2 368
imp 24646 89
all 24647
imp 24648 89
= 1584 412
imp 1633 1545
imp 24651 89
imp 24652 89
imp 1505 24653
imp 24654 89
imp 24655 89
imp 24650 24656
imp 24657 89
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
imp 24649 24670
imp 24671 89
imp 24645 24672
imp 24673 89
imp 1456 24674
imp 582 24675
imp 1633 24676
imp 1430 24677
imp 24497 24678
all 24679
all 24680
all 24681
all 24682
spec 18694 0 18695
spec 24683 51 24684
spec 24640 5 24685
spec 24601 1 24686
spec 24561 51 24687
spec 24523 1 24688
spec 3 5 4272
mp 24484 24689 24690
mp 1197 24691 4272
mp 727 24692 4272
mp 1197 24693 4272
* 291 51
= 24695 1
= 24695 52
refl 24481
law 24698
subst 24697 55 1 22667 24699
subst 24696 52 1 18711 24700
mp 24482 24694 24701
mp 24480 4272 24702
intro 24703
gen 24704
mp 1240 18440 24705
intro 24706
dne 24707
gen 24708
mp 1664 24453 24709
intro 24710
spec 181 409 4272
= 2428 5
imp 24713 89
all 24714
imp 24715 89
= 2422 5
imp 24717 89
all 24718
imp 24719 89
imp 24716 24720
imp 2426 24721
= 2749 17
imp 24723 89
all 24724
imp 24725 89
= 2749 5
imp 24727 89
all 24728
imp 24729 89
imp 108 24730
imp 24726 24731
all 24732
spec 125 410 4272
spec 24733 316 24734
spec 24722 409 24735
mp 1460 24736 4272
mp 1467 24737 23300
mp 3092 24712 24738
intro 24739
dne 24740
intro 24741
mp 1462 4272 24742
+ 469 409
= 24744 1148
imp 19080 17560
imp 24746 89
imp 24747 89
imp 3294 24748
imp 24749 89
imp 24750 89
imp 15521 24751
imp 24752 89
imp 24753 89
imp 24745 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
imp 24759 89
all 24760
imp 24761 89
imp 24762 89
all 24763
imp 24764 89
spec 1563 112 4272
+ 368 316
= 24767 469
imp 21077 89
imp 18738 24769
imp 24770 89
imp 24771 89
imp 1886 24772
imp 24773 89
imp 24774 89
imp 2397 24775
imp 24776 89
imp 24777 89
imp 24768 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
all 24784
imp 24785 89
spec 24763 17 4272
= 17061 368
= 411 1861
imp 24789 89
all 24790
imp 24791 89
+ 1866 409
= 17 24793
imp 24794 89
all 24795
imp 24796 89
imp 24797 89
imp 24792 24798
imp 24799 89
imp 24800 89
imp 1859 24801
imp 24802 89
imp 24803 89
imp 339 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 24809 89
all 24810
imp 24811 89
imp 21069 89
imp 18789 24813
imp 24814 89
imp 24815 89
imp 1430 24816
imp 24817 89
imp 24818 89
imp 24812 24819
imp 24820 89
imp 24821 89
imp 24788 24822
imp 24823 89
imp 24824 89
all 24825
imp 24826 89
spec 24784 5 4272
spec 24825 1 4272
mp 1395 4272 4272
mp 1430 4272 4272
mp 1454 4272 4272
mp 1456 23587 4272
intro 24833
mp 1948 24832 24834
intro 24835
mp 2065 24831 24836
intro 24837
mp 2068 24830 24838
intro 24839
mp 2071 24829 24840
intro 24841
mp 24827 24828 24842
intro 24843
mp 24786 24787 24844
intro 24845
mp 24765 24766 24846
intro 24847
intro 24848
mp 1566 24743 24849
intro 24850
intro 24851
intro 24852
intro 24853
intro 24854
intro 24855
gen 24856
gen 24857
gen 24858
gen 24859
gen 24860
gen 24861
gen 24862
mp 1581 24711 24863
intro 24864
intro 16575
mp 1290 4272 24866
spec 181 5 4272
imp 108 24083
imp 2062 24869
spec 24088 1 24089
spec 24870 5 24871
mp 186 24872 4272
mp 204 24873 4272
mp 18444 24868 24874
intro 24875
dne 24876
intro 24877
mp 1387 24867 24878
intro 24879
intro 24880
gen 24881
gen 24882
mp 1393 24865 24883
intro 24884
imp 15475 89
all 24886
imp 24887 89
imp 735 24888
spec 1255 5 4272
spec 24889 1 24890
mp 735 24891 16579
imp 443 191
+ 148 1
= 24894 127
imp 24895 89
imp 1261 24896
imp 24897 89
imp 24898 89
all 24899
imp 24900 89
imp 925 24901
imp 24902 89
imp 24893 24903
imp 24904 89
imp 24905 89
all 24906
imp 24907 89
imp 442 191
+ 16144 1
= 24910 316
imp 24911 89
imp 452 24912
imp 24913 89
imp 24914 89
all 24915
imp 24916 89
imp 448 24917
imp 24918 89
imp 24909 24919
imp 24920 89
imp 24921 89
all 24922
imp 24923 89
spec 24922 5 4272
imp 1266 465
imp 1461 474
+ 18842 1
= 24928 409
imp 24929 89
imp 2562 24930
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
imp 16221 24935
imp 24936 89
imp 24927 24937
imp 24938 89
imp 24914 24939
all 24940
= 1243 409
imp 24942 89
imp 870 24943
imp 24944 89
= 1262 368
imp 24946 89
imp 1261 24947
imp 24948 89
imp 24949 89
all 24950
imp 24951 89
imp 925 24952
imp 24953 89
imp 1257 24954
imp 24955 89
imp 24945 24956
all 24957
all 24958
spec 1277 112 4272
spec 24959 17 24960
spec 24941 5 24961
spec 24926 1 24962
mp 1247 24963 4272
mp 1273 24925 24964
intro 24965
mp 24924 4272 24966
intro 24967
gen 24968
mp 1249 4272 24969
intro 24970
dne 24971
mp 24908 4272 24972
intro 24973
gen 24974
mp 1252 24892 24975
intro 24976
dne 24977
mp 1286 4272 24978
intro 24979
imp 191 1289
* 5 0
+ 24982 1
= 24983 17
imp 24984 89
imp 826 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
imp 735 24990
imp 24991 89
imp 24981 24992
imp 24993 89
spec 1284 0 4272
mp 24981 4272 24866
spec 18750 1 18751
mp 735 24997 4272
mp 16566 24998 16608
intro 24999
dne 25000
intro 25001
mp 24991 24996 25002
intro 25003
mp 24994 24995 25004
intro 25005
mp 1286 4272 25006
intro 25007
mp 192 24980 25008
intro 25009
dne 25010
gen 25011
gen 25012
mp 1288 24885 25013
intro 25014
= 0 17
spec 18750 17 18751
= 231 168
imp 25018 89
all 25019
imp 25020 89
imp 186 735
imp 25021 25022
imp 108 735
imp 731 25024
all 25025
spec 125 51 4272
spec 25026 193 25027
spec 25023 17 25028
imp 97 235
spec 175 0 4272
spec 25030 1 25031
mp 97 25032 16572
mp 235 25029 25033
mp 870 4272 4272
intro 25035
intro 25036
mp 1246 4272 25037
intro 25038
dne 25039
mp 870 25034 25040
mp 925 25017 25041
subst 17476 17 0 4272 17478
mp 25016 25042 25043
intro 25044
dne 25045
intro 25046
mp 1257 4272 25047
spec 1267 1 4272
mp 1247 25049 4272
intro 25050
intro 25051
mp 1270 25048 25052
intro 25053
intro 25054
gen 25055
gen 25056
gen 25057
gen 25058
mp 1278 25015 25059
intro 25060
spec 789 1 4272
mp 735 25062 4272
imp 24901 89
all 25064
imp 25065 89
= 1243 316
imp 25067 89
imp 870 25068
imp 25069 89
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
all 25074
imp 25075 89
subst 18000 5 193 4272 18257
= 7 168
imp 25078 89
all 25079
imp 25080 89
+ 1754 5
= 25082 127
imp 25083 89
all 25084
imp 25085 89
imp 25086 89
imp 25081 25087
imp 25088 89
imp 25089 89
all 25090
spec 254 1 4272
spec 253 17 25092
+ 23523 1
= 25094 316
imp 25095 89
imp 18271 25096
imp 25097 89
imp 25098 89
all 25099
imp 25100 89
imp 25101 89
all 25102
imp 25103 89
+ 995 1
= 25105 409
imp 25106 89
imp 12112 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
all 25113
imp 25114 89
spec 25113 1 4272
imp 1013 25084
imp 25117 89
spec 25099 5 4272
mp 1013 4272 4272
mp 25083 25120 4272
intro 25121
mp 25118 25119 25122
intro 25123
mp 25101 25116 25124
intro 25125
mp 25115 4272 25126
intro 25127
gen 25128
mp 25085 4272 25129
intro 25130
dne 25131
intro 25132
mp 25086 4272 4272
intro 25134
intro 25135
mp 25088 4272 25136
intro 25137
dne 25138
mp 25086 25133 25139
intro 25140
mp 25081 4272 4272
intro 25142
intro 25143
mp 25088 4272 25144
intro 25145
dne 25146
mp 25081 25141 25147
intro 25148
mp 25089 25149 4272
mp 25104 4272 25150
intro 25151
gen 25152
mp 25091 25093 25153
intro 25154
dne 25155
subst 25076 193 5 25077 25156
mp 25066 4272 25157
intro 25158
gen 25159
mp 196 25063 25160
intro 25161
dne 25162
intro 25163
gen 25164
gen 25165
mp 1256 25061 25166
intro 25167
imp 1719 89
all 25169
imp 25170 89
imp 1241 25171
all 25172
imp 1692 89
all 25174
imp 25175 89
ind 1241
spec 25174 51 4272
mp 727 25178 4272
intro 25179
mp 25176 25177 25180
imp 15464 89
spec 15463 58 4272
* 491 112
s 25184
+ 25185 1
= 25186 2863
imp 25187 89
all 25188
imp 25189 89
+ 2868 25184
= 17 25191
imp 25192 89
all 25193
imp 25194 89
imp 25195 89
imp 25190 25196
imp 25197 89
imp 25198 89
imp 15450 25199
imp 25200 89
imp 25201 89
imp 339 25202
imp 25203 89
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
all 25208
imp 25209 89
imp 1753 25210
spec 1237 5 4272
spec 25211 1 25212
mp 1197 25213 4272
mp 1235 25183 25214
intro 25215
mp 25182 4272 25216
intro 25217
gen 25218
mp 1240 4272 25219
intro 25220
dne 25221
intro 25222
gen 25223
mp 25173 25181 25224
mp 1242 25168 25225
intro 25226
s 4327
+ 25228 1
= 25229 2863
imp 25230 89
all 25231
imp 25232 89
+ 2868 4327
= 17 25234
imp 25235 89
all 25236
imp 25237 89
imp 25238 89
imp 25233 25239
imp 25240 89
imp 25241 89
imp 15450 25242
imp 25243 89
imp 25244 89
imp 339 25245
imp 25246 89
imp 25247 89
all 25248
imp 25249 89
imp 25250 89
all 25251
imp 25252 89
s 4915
+ 25254 1
= 25255 12731
imp 25256 89
all 25257
imp 25258 89
+ 12736 4915
= 17 25260
imp 25261 89
all 25262
imp 25263 89
imp 25264 89
imp 25259 25265
imp 25266 89
imp 25267 89
imp 23737 25268
imp 25269 89
imp 25270 89
imp 339 25271
imp 25272 89
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
all 25277
imp 25278 89
imp 23734 13850
all 25280
all 25281
imp 25282 89
imp 25267 25283
imp 25284 89
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
all 25289
imp 13836 13862
all 25291
all 25292
imp 25293 89
imp 23805 25294
imp 25295 89
imp 25296 89
all 25297
imp 25298 89
imp 25299 89
all 25300
imp 25301 89
* 237 17
spec 1138 237 13899
spec 25302 25303 25304
s 5336
+ 25306 1
= 25307 13237
imp 25308 89
all 25309
imp 25310 89
+ 13242 5336
= 17 25312
imp 25313 89
all 25314
imp 25315 89
imp 25316 89
imp 25311 25317
imp 25318 89
imp 25319 89
imp 23793 25320
imp 25321 89
imp 25322 89
imp 339 25323
imp 25324 89
imp 25325 89
all 25326
imp 25327 89
imp 25328 89
all 25329
imp 25330 89
s 5342
+ 25332 1
= 25333 3594
imp 25334 89
all 25335
imp 25336 89
+ 3599 5342
= 17 25338
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
imp 25337 25343
imp 25344 89
imp 25345 89
imp 3591 25346
imp 25347 89
imp 25348 89
imp 339 25349
imp 25350 89
imp 25351 89
all 25352
imp 25353 89
imp 25354 89
all 25355
imp 25356 89
= 112 332
imp 25358 89
all 25359
imp 25360 89
imp 25361 89
imp 331 25362
imp 25363 89
= 316 356
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
imp 354 25369
imp 25370 89
imp 23924 25371
imp 13836 25372
all 25373
all 25374
= 112 25312
imp 25376 89
all 25377
imp 25378 89
imp 25379 89
imp 25311 25380
imp 25381 89
imp 25382 89
imp 25375 25383
imp 25384 89
imp 25385 89
imp 25364 25386
imp 25387 89
imp 25388 89
all 25389
imp 25390 89
spec 25355 5 4272
spec 25389 1 4272
= 327 14107
imp 25394 89
all 25395
imp 25396 89
+ 14112 51
= 127 25398
imp 25399 89
all 25400
imp 25401 89
imp 25402 89
imp 25397 25403
imp 25404 89
= 231 410
imp 25406 89
all 25407
imp 25408 89
imp 14124 14159
spec 25281 0 4272
spec 25410 51 25411
spec 235 316 4272
mp 25409 25412 25413
mp 25405 25414 4272
mp 339 4272 25415
= 5 368
imp 25417 89
* 348 316
s 25419
= 347 25420
imp 25421 89
all 25422
imp 25423 89
* 1 25420
+ 25425 345
= 409 25426
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
imp 25424 25431
imp 25432 89
= 17376 613
imp 25434 89
all 25435
imp 25436 89
= 14572 1403
imp 25438 89
all 25439
imp 25440 89
= 7 14186
imp 25442 89
all 25443
imp 25444 89
+ 14191 5
= 368 25446
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 25445 25451
imp 25452 89
= 7 665
imp 25454 89
all 25455
imp 25456 89
+ 670 5
= 316 25458
imp 25459 89
all 25460
imp 25461 89
imp 25462 89
imp 25457 25463
imp 25464 89
imp 25453 25465
imp 25441 25466
imp 1124 13849
imp 3588 25468
all 25469
spec 25470 6 4272
spec 25467 58 25471
= 14572 6
imp 25473 89
all 25474
imp 25475 89
imp 24083 25476
spec 175 6 4272
spec 25477 368 25478
mp 551 25479 4272
mp 25437 25472 25480
= 555 1148
imp 25482 89
all 25483
imp 25484 89
= 7 14171
imp 25486 89
all 25487
imp 25488 89
+ 14176 5
= 368 25490
imp 25491 89
all 25492
imp 25493 89
imp 25494 89
imp 25489 25495
imp 25496 89
= 24037 14186
imp 25498 89
all 25499
imp 25500 89
+ 14191 23523
= 368 25502
imp 25503 89
all 25504
imp 25505 89
imp 25506 89
imp 25501 25507
imp 25508 89
imp 25497 25509
imp 25485 25510
* 348 368
s 25512
= 347 25513
imp 25514 89
all 25515
imp 25516 89
* 1 25513
+ 25518 345
= 469 25519
imp 25520 89
all 25521
imp 25522 89
imp 25523 89
imp 25517 25524
imp 25525 89
imp 1124 25526
imp 1296 25527
all 25528
spec 25529 5 4272
spec 25511 1 25530
mp 551 25531 4272
all 25470
imp 2248 1158
all 25534
all 25535
imp 1051 25497
imp 3553 25537
imp 25536 25538
* 168 1148
s 25540
= 7 25541
imp 25542 89
all 25543
imp 25544 89
* 1 25541
+ 25546 5
= 412 25547
imp 25548 89
all 25549
imp 25550 89
imp 25551 89
imp 25545 25552
imp 25553 89
imp 25554 1124
imp 405 25555
all 25556
all 25557
imp 13849 1124
imp 3588 25559
imp 25558 25560
all 25561
imp 15750 1157
imp 943 25563
all 25564
all 25565
imp 958 1157
imp 1165 25567
imp 25566 25568
all 25569
all 25570
= 412 951
imp 25572 89
all 25573
imp 25574 89
imp 25575 89
imp 949 25576
imp 25577 89
imp 5517 25578
imp 943 25579
all 25580
all 25581
= 469 1070
imp 25583 89
all 25584
imp 25585 89
imp 25586 89
imp 1068 25587
imp 25588 89
imp 25589 25554
imp 1165 25590
imp 25582 25591
all 25592
all 25593
all 25594
imp 5622 958
imp 943 25596
all 25597
all 25598
imp 1172 15750
imp 1165 25600
imp 25599 25601
all 25602
all 25603
all 25604
all 25605
= 371 1150
imp 25607 89
all 25608
imp 25609 89
imp 25610 89
imp 1147 25611
imp 25612 89
imp 25613 958
imp 943 25614
all 25615
all 25616
= 400 951
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
imp 949 25622
imp 25623 89
imp 1172 25624
imp 1165 25625
imp 25617 25626
all 25627
all 25628
all 25629
all 25630
all 25631
spec 1181 316 4272
spec 25632 127 25633
spec 25606 112 25634
spec 25595 17 25635
spec 25571 369 25636
spec 25562 5 25637
spec 25539 1 25638
mp 25533 25639 4272
mp 23734 25640 4272
mp 279 25641 4272
mp 13849 25532 25642
mp 25433 25481 25643
intro 25644
= 25 469
imp 25646 89
all 25647
imp 25648 89
imp 5340 89
imp 25650 24083
imp 121 25651
spec 210 5 4272
spec 25652 368 25653
= 555 6
imp 25655 89
all 25656
imp 25657 89
imp 25658 121
spec 758 5 4272
spec 25659 368 25660
mp 23734 25661 4272
mp 25649 25654 25662
mp 25418 25663 4272
mp 551 25645 25664
mp 363 4272 25665
intro 25666
* 6 17
s 25668
+ 25669 1
s 6
* 25671 127
s 25672
= 25670 25673
imp 25674 89
all 25675
imp 25676 89
* 1 25673
+ 25678 25668
= 316 25679
imp 25680 89
all 25681
imp 25682 89
imp 25683 89
imp 25677 25684
imp 25685 89
subst 18000 5 368 4272 18257
+ 1405 1
* 2252 127
s 25689
= 25688 25690
imp 25691 89
all 25692
imp 25693 89
* 1 25690
+ 25695 1404
= 316 25696
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 25694 25701
imp 25702 89
= 7 19733
imp 25704 89
all 25705
imp 25706 89
* 1 19733
+ 25708 5
= 127 25709
imp 25710 89
all 25711
imp 25712 89
imp 25713 89
imp 25707 25714
imp 25715 89
= 370 19733
imp 25717 89
all 25718
imp 25719 89
+ 25708 368
= 127 25721
imp 25722 89
all 25723
imp 25724 89
imp 25725 89
imp 25720 25726
imp 25727 89
= 2422 19760
imp 25729 89
all 25730
imp 25731 89
* 1 19760
+ 25733 469
= 316 25734
imp 25735 89
all 25736
imp 25737 89
imp 25738 89
imp 25732 25739
imp 25740 89
= 7 19760
imp 25742 89
all 25743
imp 25744 89
+ 25733 5
= 316 25746
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
imp 25745 25751
imp 25752 89
imp 25753 23382
imp 25741 25754
= 169 19787
imp 25756 89
all 25757
imp 25758 89
* 1 19787
+ 25760 17
= 409 25761
imp 25762 89
all 25763
imp 25764 89
imp 25765 89
imp 25759 25766
imp 25767 89
= 7 19787
imp 25769 89
all 25770
imp 25771 89
+ 25760 5
= 409 25773
imp 25774 89
all 25775
imp 25776 89
imp 25777 89
imp 25772 25778
imp 25779 89
imp 25780 104
imp 25768 25781
all 25782
imp 25497 104
imp 14184 25784
all 25785
all 25786
= 469 318
imp 25788 89
all 25789
imp 25790 89
imp 25791 89
imp 315 25792
imp 25793 89
= 469 1044
imp 25795 89
all 25796
imp 25797 89
imp 25798 89
imp 1043 25799
imp 25800 89
imp 25801 104
imp 25794 25802
all 25803
all 25804
all 25805
spec 1057 112 4272
spec 25806 17 25807
spec 25787 368 25808
spec 25783 409 25809
spec 25755 1 25810
* 613 316
s 25812
= 370 25813
imp 25814 89
all 25815
imp 25816 89
* 1 25813
+ 25818 368
= 409 25819
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
imp 25817 25824
imp 25825 89
* 1403 409
s 25827
= 7 25828
imp 25829 89
all 25830
imp 25831 89
* 1 25828
+ 25833 5
= 368 25834
imp 25835 89
all 25836
imp 25837 89
imp 25838 89
imp 25832 25839
imp 25840 89
imp 25841 25753
imp 15290 25842
spec 25470 368 4272
spec 25843 409 25844
mp 15286 25845 15325
mp 25826 25846 4272
mp 25728 25811 25847
= 169 872
imp 25849 89
all 25850
imp 25851 89
* 1 872
+ 25853 17
= 316 25854
imp 25855 89
all 25856
imp 25857 89
imp 25858 89
imp 25852 25859
imp 25860 89
subst 25861 5 368 4272 4272
mp 25716 25848 25862
subst 25703 409 1 25863 4272
subst 25686 368 5 25687 25864
mp 363 4272 25865
intro 25866
mp 25418 25667 25867
intro 25868
dne 25869
intro 25870
intro 25871
gen 25872
gen 25873
mp 23737 4272 25874
mp 25267 25875 4272
intro 25876
mp 25270 25416 25877
intro 25878
mp 25273 25393 25879
intro 25880
mp 25391 25392 25881
intro 25882
intro 25883
mp 25282 4272 4272
intro 25885
intro 25886
mp 25284 4272 25887
intro 25888
dne 25889
mp 25282 25884 25890
intro 25891
mp 25267 4272 4272
intro 25893
intro 25894
mp 25284 4272 25895
intro 25896
dne 25897
mp 25267 25892 25898
intro 25899
mp 25285 25900 4272
mp 25357 4272 25901
intro 25902
gen 25903
mp 25287 4272 25904
intro 25905
dne 25906
mp 25331 4272 25907
intro 25908
gen 25909
mp 25290 25305 25910
intro 25911
dne 25912
intro 25913
mp 1105 4272 4272
intro 25915
intro 25916
mp 1187 4272 25917
intro 25918
dne 25919
mp 1105 25914 25920
intro 25921
mp 1185 4272 4272
intro 25923
intro 25924
mp 1187 4272 25925
intro 25926
dne 25927
mp 1185 25922 25928
intro 25929
mp 1188 4272 4272
intro 25931
intro 25932
mp 1190 4272 25933
intro 25934
dne 25935
mp 1188 25930 25936
intro 25937
mp 1190 4272 24309
intro 25939
dne 25940
mp 339 25938 25941
intro 25942
mp 1191 25943 4272
mp 25279 4272 25944
intro 25945
gen 25946
mp 1193 4272 25947
intro 25948
dne 25949
mp 25253 4272 25950
intro 25951
gen 25952
mp 1196 4272 25953
intro 25954
dne 25955
intro 25956
gen 25957
gen 25958
mp 1238 25227 25959
intro 25960
= 7 14212
imp 25962 89
all 25963
imp 25964 89
+ 14217 5
= 469 25966
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
imp 25965 25971
imp 25972 89
imp 25973 89
all 25974
imp 1157 89
all 25976
imp 25977 89
= 412 272
imp 25979 89
all 25980
imp 25981 89
imp 25982 89
imp 261 25983
imp 25984 89
imp 25985 89
all 25986
imp 25987 89
all 25988
spec 289 409 4272
spec 25989 316 25990
spec 25978 5 25991
* 522 469
s 25993
= 7 25994
imp 25995 89
all 25996
imp 25997 89
* 1 25994
+ 25999 5
= 1148 26000
imp 26001 89
all 26002
imp 26003 89
imp 26004 89
imp 25998 26005
imp 26006 89
* 522 409
s 26008
= 169 26009
imp 26010 89
all 26011
imp 26012 89
* 1 26009
+ 26014 17
= 368 26015
imp 26016 89
all 26017
imp 26018 89
imp 26019 89
imp 26013 26020
imp 26021 89
= 7 26009
imp 26023 89
all 26024
imp 26025 89
+ 26014 5
= 368 26027
imp 26028 89
all 26029
imp 26030 89
imp 26031 89
imp 26026 26032
imp 26033 89
imp 26034 104
imp 26022 26035
* 491 368
s 26037
= 169 26038
imp 26039 89
all 26040
imp 26041 89
* 1 26038
+ 26043 17
= 469 26044
imp 26045 89
all 26046
imp 26047 89
imp 26048 89
imp 26042 26049
imp 26050 89
= 7 26038
imp 26052 89
all 26053
imp 26054 89
+ 26043 5
= 469 26056
imp 26057 89
all 26058
imp 26059 89
imp 26060 89
imp 26055 26061
imp 26062 89
imp 26063 104
imp 26051 26064
all 26065
* 237 469
s 26067
= 169 26068
imp 26069 89
all 26070
imp 26071 89
* 1 26068
+ 26073 17
= 1148 26074
imp 26075 89
all 26076
imp 26077 89
imp 26078 89
imp 26072 26079
imp 26080 89
= 7 26068
imp 26082 89
all 26083
imp 26084 89
+ 26073 5
= 1148 26086
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
imp 26085 26091
imp 26092 89
imp 26093 104
imp 26081 26094
all 26095
all 26096
= 412 318
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
imp 315 26102
imp 26103 89
= 412 1044
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
imp 1043 26109
imp 26110 89
imp 26111 104
imp 26104 26112
all 26113
all 26114
all 26115
spec 1057 316 4272
spec 26116 127 26117
spec 26097 17 26118
spec 26066 1 26119
spec 26036 5 26120
imp 26007 26034
imp 1919 26122
imp 1109 25555
all 26124
spec 26125 17 4272
spec 26123 1 26126
mp 2242 26127 4272
mp 25973 26128 4272
mp 24036 26121 26129
mp 14706 26130 4272
subst 26007 1 5 26131 4272
mp 14225 4272 26132
intro 26133
gen 26134
mp 25975 25992 26135
intro 26136
dne 26137
intro 26138
intro 26139
intro 26140
gen 26141
gen 26142
gen 26143
gen 26144
gen 26145
gen 26146
gen 26147
mp 1182 25961 26148
intro 26149
imp 811 774
imp 735 26151
all 26152
+ 316 17
+ 26154 1
= 26155 5
imp 26156 89
all 26157
imp 26158 89
imp 26159 89
imp 26153 26160
imp 26161 89
imp 26162 89
imp 735 26163
imp 26164 89
imp 26165 89
all 26166
+ 2102 1
= 26168 5
imp 26169 89
all 26170
imp 26171 89
imp 26172 89
imp 777 26173
imp 26174 89
imp 26175 89
imp 735 26176
imp 26177 89
imp 26178 89
all 26179
imp 26180 89
spec 787 113 4272
spec 26181 5 26182
imp 1157 279
imp 1723 26184
all 26185
all 26186
imp 26187 89
imp 1776 26188
imp 26189 89
imp 26190 89
all 26191
imp 26192 89
imp 26193 89
all 26194
imp 26195 89
imp 1124 1077
imp 1109 26197
all 26198
all 26199
imp 26200 89
all 26201
= 3229 5
imp 26203 89
all 26204
imp 26205 89
imp 17470 774
imp 735 26207
all 26208
= 1463 5
imp 26210 89
all 26211
imp 26212 89
imp 1157 1077
imp 1723 26214
all 26215
all 26216
imp 26217 89
all 26218
imp 26219 89
imp 26213 26220
imp 26209 26221
imp 735 26222
imp 25554 1077
imp 943 26224
all 26225
all 26226
imp 26227 89
all 26228
imp 26229 89
imp 24716 26230
imp 777 26231
imp 735 26232
all 26233
= 466 951
imp 26235 89
all 26236
imp 26237 89
imp 26238 89
imp 949 26239
imp 26240 89
imp 26241 1077
imp 943 26242
all 26243
all 26244
imp 26245 89
all 26246
imp 26247 89
imp 24079 26248
imp 777 26249
imp 735 26250
all 26251
all 26252
spec 1090 127 4272
spec 26253 112 26254
spec 26234 17 26255
spec 26223 1 26256
mp 735 26257 4272
mp 26153 26258 4272
= 3229 26154
imp 26260 89
all 26261
imp 26262 89
= 1463 2102
imp 26264 89
all 26265
imp 26266 89
imp 26172 26213
imp 26267 26268
= 2428 17
imp 26270 89
all 26271
imp 26272 89
imp 108 24716
imp 26273 26274
all 26275
spec 125 127 4272
spec 26276 3887 26277
spec 26269 1 26278
= 3887 3887
spec 26261 5 4272
refl 3887
law 26282
mp 26280 26281 26283
intro 26284
mp 26263 26279 26285
mp 26159 26286 4272
mp 26206 26259 26287
imp 25554 279
imp 551 26289
all 26290
all 26291
imp 26292 89
imp 3203 26293
imp 26294 89
imp 26295 89
all 26296
imp 26297 89
imp 26298 89
all 26299
imp 26300 89
= 523 25185
imp 26302 89
all 26303
imp 26304 89
* 1 25185
+ 26306 127
= 5 26307
imp 26308 89
all 26309
imp 26310 89
imp 26311 89
imp 26305 26312
imp 26313 89
= 127 13842
imp 26315 89
all 26316
imp 26317 89
imp 26318 89
imp 13840 26319
imp 26320 89
= 112 13842
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
imp 13840 26326
imp 26327 89
imp 26321 26328
imp 1723 26329
all 26330
all 26331
imp 26332 89
imp 26314 26333
imp 26334 89
imp 26335 89
all 26336
imp 17470 863
imp 735 26338
all 26339
= 8 409
imp 26341 89
all 26342
imp 26343 89
imp 26344 929
imp 735 26345
all 26346
* 410 127
s 26348
= 169 26349
imp 26350 89
all 26351
imp 26352 89
* 1 26349
+ 26354 17
= 5 26355
imp 26356 89
all 26357
imp 26358 89
imp 26359 89
imp 26353 26360
imp 26361 89
= 316 951
imp 26363 89
all 26364
imp 26365 89
imp 26366 89
imp 949 26367
imp 26368 89
imp 26369 965
imp 551 26370
all 26371
all 26372
imp 26373 89
imp 26362 26374
imp 26375 89
imp 26376 89
all 26377
imp 26378 89
imp 770 26379
imp 26347 26380
imp 925 26381
imp 770 815
imp 735 26383
all 26384
= 5 14699
imp 26386 89
all 26387
imp 26388 89
imp 26389 89
imp 14697 26390
imp 26391 89
= 409 1117
imp 26393 89
all 26394
imp 26395 89
imp 26396 89
imp 1115 26397
imp 26398 89
= 112 1117
imp 26400 89
all 26401
imp 26402 89
imp 26403 89
imp 1115 26404
imp 26405 89
imp 26399 26406
imp 943 26407
all 26408
all 26409
imp 26410 89
imp 26392 26411
imp 26412 89
imp 26413 89
all 26414
imp 26415 89
imp 811 26416
imp 26385 26417
imp 448 26418
all 26419
spec 981 1 4272
spec 980 5 26421
spec 26420 112 26422
spec 26382 17 26423
mp 731 26424 4272
mp 26340 26425 4272
= 26168 17
imp 26427 89
all 26428
imp 26429 89
= 113 2102
imp 26431 89
all 26432
imp 26433 89
= 128 17630
imp 26435 89
all 26436
imp 26437 89
+ 17630 1
= 26439 5
imp 26440 89
all 26441
imp 26442 89
imp 26443 1062
imp 26438 26444
= 3229 17
imp 26446 89
all 26447
imp 26448 89
imp 108 26206
imp 26449 26450
all 26451
spec 125 17 4272
spec 26452 26154 26453
spec 26445 5 26454
+ 17 316
= 26456 26154
spec 26432 316 4272
+ 1 112
= 113 26459
spec 15 17 4272
spec 26460 316 26461
mp 26457 26458 26462
intro 26463
mp 26434 26455 26464
mp 26430 26465 4272
mp 117 26426 26466
= 411 1335
imp 26468 89
all 26469
imp 26470 89
+ 1340 409
= 17 26472
imp 26473 89
all 26474
imp 26475 89
imp 26476 89
imp 26471 26477
imp 26478 89
imp 15750 279
imp 1330 26480
all 26481
all 26482
imp 26483 89
imp 26479 26484
imp 26485 89
imp 26486 89
all 26487
imp 26488 89
imp 26489 89
all 26490
imp 26491 89
spec 26490 1 4272
imp 1157 26328
imp 1723 26494
all 26495
all 26496
imp 26497 89
imp 26314 26498
imp 26499 89
spec 26296 17 4272
mp 26314 4272 4272
= 316 25490
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
imp 25489 26507
imp 26508 89
= 127 25490
imp 26510 89
all 26511
imp 26512 89
imp 26513 89
imp 25489 26514
imp 26515 89
imp 26509 26516
imp 17264 26517
= 316 1117
imp 26519 89
all 26520
imp 26521 89
imp 26522 89
imp 1115 26523
imp 26524 89
imp 26399 26525
imp 1330 26526
all 26527
spec 26528 5 4272
spec 26518 1 26529
mp 1723 26530 4272
* 237 1148
s 26532
= 7 26533
imp 26534 89
all 26535
imp 26536 89
* 1 26533
+ 26538 5
= 412 26539
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
imp 26537 26544
imp 26545 89
imp 26546 26509
imp 17264 26547
imp 15750 26399
imp 1330 26549
all 26550
spec 26551 5 4272
spec 26548 1 26552
mp 1723 26553 4272
mp 1157 26554 4272
mp 26321 26531 26555
intro 26556
intro 26557
gen 26558
gen 26559
mp 26497 26502 26560
intro 26561
mp 26500 26501 26562
intro 26563
mp 26298 26493 26564
intro 26565
intro 26566
mp 26332 4272 4272
intro 26568
intro 26569
mp 26334 4272 26570
intro 26571
dne 26572
mp 26332 26567 26573
intro 26574
intro 26502
intro 26576
mp 26334 4272 26577
intro 26578
dne 26579
mp 26314 26575 26580
intro 26581
mp 26335 26582 4272
mp 26492 4272 26583
intro 26584
gen 26585
mp 26337 26467 26586
intro 26587
dne 26588
mp 26301 4272 26589
intro 26590
gen 26591
mp 26202 26288 26592
intro 26593
dne 26594
intro 26595
mp 26159 4272 4272
intro 26597
intro 26598
mp 26161 4272 26599
intro 26600
dne 26601
mp 26159 26596 26602
intro 26603
mp 26153 4272 4272
intro 26605
intro 26606
mp 26161 4272 26607
intro 26608
dne 26609
mp 26153 26604 26610
intro 26611
mp 26162 4272 4272
intro 26613
intro 26614
mp 26164 4272 26615
intro 26616
dne 26617
mp 26162 26612 26618
intro 26619
mp 735 4272 4272
intro 26621
intro 26622
mp 26164 4272 26623
intro 26624
dne 26625
mp 735 26620 26626
intro 26627
mp 26165 26628 4272
mp 26196 4272 26629
intro 26630
gen 26631
mp 26167 26183 26632
intro 26633
dne 26634
gen 26635
gen 26636
gen 26637
gen 26638
mp 1141 26150 26639
intro 26640
= 169 127
imp 26642 89
all 26643
imp 26644 89
imp 1124 26328
imp 26645 26646
all 26647
all 26648
imp 26649 89
all 26650
imp 26651 89
imp 770 26652
all 26653
spec 26653 5 4272
spec 92 5 4272
mp 18449 26655 26656
intro 26657
= 169 522
imp 26659 89
all 26660
imp 26661 89
imp 26662 26646
all 26663
all 26664
imp 26665 89
all 26666
imp 26667 89
imp 870 26668
imp 26653 26669
all 26670
imp 712 1078
all 26672
all 26673
imp 26674 89
all 26675
imp 26676 89
imp 24458 26677
ind 26653
= 0 272
imp 26680 89
all 26681
imp 26682 89
imp 26683 89
imp 261 26684
imp 26685 89
imp 13849 26686
imp 712 26687
all 26688
all 26689
spec 26675 0 4272
imp 97 24083
imp 24491 26692
spec 24088 0 24089
spec 26693 5 26694
mp 712 26695 4272
spec 97 5 4272
mp 24458 26696 26697
mp 18444 24868 26698
intro 26699
dne 26700
intro 26701
intro 26702
gen 26703
gen 26704
mp 26690 26691 26705
intro 26706
intro 26707
mp 26678 26679 26708
mp 770 4272 4272
= 169 491
imp 26711 89
all 26712
imp 26713 89
imp 1157 965
imp 26714 26715
all 26716
all 26717
imp 26718 89
all 26719
imp 26720 89
imp 25497 89
all 26722
imp 1124 89
all 26724
imp 26725 89
= 1148 272
imp 26727 89
all 26728
imp 26729 89
imp 26730 89
imp 261 26731
imp 26732 89
imp 26733 89
all 26734
imp 26735 89
all 26736
spec 289 316 4272
spec 26737 127 26738
spec 26726 5 26739
imp 25554 26406
imp 1201 26741
all 26742
all 26743
imp 26744 89
all 26745
imp 26746 89
= 5 14263
imp 26748 89
all 26749
imp 26750 89
imp 26751 89
imp 14261 26752
imp 26753 89
imp 26525 26406
imp 1109 26755
all 26756
all 26757
imp 26758 89
imp 26754 26759
imp 26760 89
imp 26761 89
all 26762
= 59 409
imp 26764 89
all 26765
imp 26766 89
imp 17470 26767
imp 735 26768
all 26769
= 5 14380
imp 26771 89
all 26772
imp 26773 89
imp 26774 89
imp 14378 26775
imp 26776 89
= 409 1150
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
imp 1147 26782
imp 26783 89
= 112 1150
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
imp 1147 26789
imp 26790 89
imp 26784 26791
imp 1723 26792
all 26793
all 26794
imp 26795 89
imp 26777 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 17470 26801
imp 26770 26802
imp 16221 26803
= 59 368
imp 26805 89
all 26806
imp 26807 89
imp 770 26808
imp 735 26809
all 26810
= 5 14218
imp 26812 89
all 26813
imp 26814 89
imp 26815 89
imp 14216 26816
imp 26817 89
= 368 25547
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
imp 25545 26823
imp 26824 89
= 112 25547
imp 26826 89
all 26827
imp 26828 89
imp 26829 89
imp 25545 26830
imp 26831 89
imp 26825 26832
imp 943 26833
all 26834
all 26835
imp 26836 89
imp 26818 26837
imp 26838 89
imp 26839 89
all 26840
imp 26841 89
imp 26344 26842
imp 26811 26843
imp 16130 26844
all 26845
= 469 951
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
imp 949 26851
imp 26852 89
imp 26853 965
imp 943 26854
all 26855
all 26856
imp 26857 89
imp 939 26858
imp 26859 89
imp 26860 89
all 26861
imp 26862 89
imp 770 26863
imp 932 26864
imp 925 26865
all 26866
all 26867
spec 981 5 4272
spec 26868 112 26869
spec 26846 17 26870
spec 26804 1 26871
mp 448 26872 4272
= 8 368
imp 26874 89
all 26875
imp 26876 89
imp 26877 26767
imp 735 26878
spec 26879 1 4272
mp 735 26880 4272
imp 26206 108
imp 16693 26882
spec 125 1 4272
spec 124 112 26884
spec 26883 316 26885
mp 811 26886 4272
mp 16994 26887 4272
mp 26344 26881 26888
intro 26889
intro 26890
gen 26891
mp 818 26873 26892
= 2428 127
imp 26894 89
all 26895
imp 26896 89
imp 24079 108
imp 25649 26898
spec 124 409 26884
spec 26899 112 26900
imp 14549 14683
= 8 1148
imp 26903 89
all 26904
imp 26905 89
imp 1157 26906
all 26907
= 8 412
imp 26909 89
all 26910
imp 26911 89
imp 25985 26912
all 26913
all 26914
spec 986 409 4272
spec 26915 316 26916
spec 26908 17 26917
spec 26902 1 26918
mp 25497 26919 4272
mp 26877 26901 26920
mp 26897 26921 4272
mp 811 26893 26922
imp 15750 26791
imp 15447 26924
all 26925
all 26926
imp 26927 89
all 26928
imp 26929 89
spec 26928 1 4272
= 5 316
imp 26932 89
= 555 368
imp 26934 89
all 26935
imp 26936 89
= 409 26086
imp 26938 89
all 26939
imp 26940 89
imp 26941 89
imp 26085 26942
imp 26943 89
= 127 26086
imp 26945 89
all 26946
imp 26947 89
imp 26948 89
imp 26085 26949
imp 26950 89
imp 26944 26951
imp 26937 26952
= 316 25547
imp 26954 89
all 26955
imp 26956 89
imp 26957 89
imp 25545 26958
imp 26959 89
imp 26825 26960
imp 551 26961
all 26962
spec 26963 5 4272
spec 26953 1 26964
mp 1109 26965 4272
* 237 412
s 26967
= 7 26968
imp 26969 89
all 26970
imp 26971 89
* 1 26968
+ 26973 5
= 466 26974
imp 26975 89
all 26976
imp 26977 89
imp 26978 89
imp 26972 26979
imp 26980 89
imp 26981 26944
imp 26937 26982
imp 5517 26825
imp 551 26984
all 26985
spec 26986 5 4272
spec 26983 1 26987
mp 1109 26988 4272
mp 25554 26989 4272
mp 26525 26966 26990
intro 26991
spec 25652 316 25653
spec 25659 316 25660
mp 1201 26994 4272
mp 16798 26993 26995
mp 26933 26996 4272
mp 1109 26992 26997
mp 26406 4272 26998
intro 26999
* 6 469
s 27001
= 169 27002
imp 27003 89
all 27004
imp 27005 89
* 1 27002
+ 27007 17
= 127 27008
imp 27009 89
all 27010
imp 27011 89
imp 27012 89
imp 27006 27013
imp 27014 89
subst 18000 5 316 4272 18257
* 369 469
s 27017
= 7 27018
imp 27019 89
all 27020
imp 27021 89
* 1 27018
+ 27023 5
= 127 27024
imp 27025 89
all 27026
imp 27027 89
imp 27028 89
imp 27022 27029
imp 27030 89
= 523 15720
imp 27032 89
all 27033
imp 27034 89
+ 15725 127
= 412 27036
imp 27037 89
all 27038
imp 27039 89
imp 27040 89
imp 27035 27041
imp 27042 89
= 492 2508
imp 27044 89
all 27045
imp 27046 89
+ 2513 316
= 466 27048
imp 27049 89
all 27050
imp 27051 89
imp 27052 89
imp 27047 27053
imp 27054 89
imp 2521 18828
imp 27055 27056
= 169 2817
imp 27058 89
all 27059
imp 27060 89
+ 2822 17
= 400 27062
imp 27063 89
all 27064
imp 27065 89
imp 27066 89
imp 27061 27067
imp 27068 89
imp 2830 104
imp 27069 27070
all 27071
* 237 400
s 27073
= 169 27074
imp 27075 89
all 27076
imp 27077 89
* 1 27074
+ 27079 17
= 614 27080
imp 27081 89
all 27082
imp 27083 89
imp 27084 89
imp 27078 27085
imp 27086 89
= 7 27074
imp 27088 89
all 27089
imp 27090 89
+ 27079 5
= 614 27092
imp 27093 89
all 27094
imp 27095 89
imp 27096 89
imp 27091 27097
imp 27098 89
imp 27099 104
imp 27087 27100
all 27101
all 27102
= 371 318
imp 27104 89
all 27105
imp 27106 89
imp 27107 89
imp 315 27108
imp 27109 89
= 371 1044
imp 27111 89
all 27112
imp 27113 89
imp 27114 89
imp 1043 27115
imp 27116 89
imp 27117 104
imp 27110 27118
all 27119
all 27120
all 27121
spec 1057 1148 4272
spec 27122 469 27123
spec 27103 316 27124
spec 27072 112 27125
spec 27057 1 27126
mp 27043 27127 4272
mp 15733 27128 4272
subst 27031 112 1 27129 4272
intro 27130
* 6 412
s 27132
= 169 27133
imp 27134 89
all 27135
imp 27136 89
* 1 27133
+ 27138 17
= 466 27139
imp 27140 89
all 27141
imp 27142 89
imp 27143 89
imp 27137 27144
imp 27145 89
subst 23422 316 5 27016 23482
subst 27146 5 316 27147 4272
mp 15733 27131 27148
subst 27015 316 5 27016 27149
mp 26406 4272 27150
intro 27151
mp 26933 27000 27152
intro 27153
dne 27154
intro 27155
intro 27156
gen 27157
gen 27158
mp 26744 26931 27159
intro 27160
intro 27161
mp 26758 4272 4272
intro 27163
intro 27164
mp 26760 4272 27165
intro 27166
dne 27167
mp 26758 27162 27168
intro 27169
mp 26754 4272 4272
intro 27171
intro 27172
mp 26760 4272 27173
intro 27174
dne 27175
mp 26754 27170 27176
intro 27177
mp 26761 27178 4272
mp 26930 4272 27179
intro 27180
gen 27181
mp 26763 26923 27182
intro 27183
dne 27184
mp 26747 4272 27185
intro 27186
gen 27187
mp 26723 26740 27188
intro 27189
dne 27190
mp 26721 4272 27191
intro 27192
gen 27193
mp 26651 26710 27194
intro 27195
dne 27196
intro 27197
= 25 168
imp 27199 89
all 27200
imp 27201 89
imp 186 108
imp 27202 27203
spec 124 193 26884
spec 27204 17 27205
spec 102 1 4272
mp 102 27206 27207
mp 870 27208 4272
mp 770 27198 27209
intro 27210
intro 27211
gen 27212
mp 26671 26709 27213
mp 26654 26658 27214
intro 27215
intro 27216
intro 27217
gen 27218
gen 27219
gen 27220
gen 27221
mp 1091 26641 27222
intro 27223
+ 902 5
= 27225 316
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
imp 1043 27230
imp 27231 89
+ 902 17
= 27233 316
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
imp 315 27238
imp 27239 89
* 14257 1
+ 27241 112
= 27242 409
imp 27243 89
all 27244
imp 27245 89
imp 27246 89
imp 14493 27247
imp 27248 89
+ 27241 5
= 27250 409
imp 27251 89
all 27252
imp 27253 89
imp 27254 89
imp 14553 27255
imp 27256 89
imp 27257 5340
imp 27249 27258
* 14374 1
+ 27260 17
= 27261 368
imp 27262 89
all 27263
imp 27264 89
imp 27265 89
imp 14378 27266
imp 27267 89
= 7 14374
imp 27269 89
all 27270
imp 27271 89
+ 27260 5
= 27273 368
imp 27274 89
all 27275
imp 27276 89
imp 27277 89
imp 27272 27278
imp 27279 89
imp 27280 104
imp 27268 27281
all 27282
= 1014 469
imp 27284 89
all 27285
imp 27286 89
imp 27287 89
imp 1013 27288
imp 27289 89
= 243 469
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
imp 241 27295
imp 27296 89
imp 27297 104
imp 27290 27298
all 27299
all 27300
spec 1033 127 4272
spec 27301 256 27302
spec 27283 5 27303
spec 27259 1 27304
imp 14561 27257
* 945 1
+ 27307 5
= 27308 368
imp 27309 89
all 27310
imp 27311 89
imp 27312 89
imp 949 27313
imp 27314 89
imp 958 27315
all 27316
= 469 272
imp 27318 89
all 27319
imp 27320 89
imp 27321 89
imp 261 27322
imp 27323 89
= 263 469
imp 27325 89
all 27326
imp 27327 89
imp 27328 89
imp 261 27329
imp 27330 89
imp 27324 27331
all 27332
all 27333
spec 1038 127 4272
spec 27334 112 27335
spec 27317 17 27336
spec 27306 5 27337
mp 325 27338 4272
mp 27240 27305 27339
spec 27306 1 27337
mp 1051 27341 4272
mp 27232 27340 27342
intro 27343
intro 27344
gen 27345
gen 27346
gen 27347
gen 27348
gen 27349
mp 1058 27224 27350
intro 27351
mp 261 4272 4272
intro 27353
intro 27354
mp 278 4272 27355
intro 27356
dne 27357
mp 261 4272 27358
mp 276 4272 4272
intro 27360
intro 27361
mp 278 4272 27362
intro 27363
dne 27364
spec 27235 1 4272
* 311 5
+ 27367 17
= 27368 1
subst 5347 127 272 4272 7789
= 27368 42
= 902 317
spec 66 257 4272
spec 27372 1 27373
refl 263
law 27375
subst 27371 262 271 27374 27376
subst 27369 272 127 27370 27377
mp 264 27366 27378
intro 27379
mp 27237 4272 27380
intro 27381
gen 27382
mp 275 27365 27383
intro 27384
dne 27385
mp 267 27359 27386
intro 27387
intro 27388
gen 27389
gen 27390
gen 27391
gen 27392
mp 1039 27352 27393
intro 27394
imp 1000 89
all 27396
+ 995 17
= 996 27398
= 23552 26459
imp 27400 18742
spec 23559 17 23560
spec 27401 995 27402
+ 4207 127
= 27404 1
+ 19727 112
+ 4207 112
= 27406 27407
imp 770 5340
imp 121 27409
spec 214 5 4272
spec 27410 1 27411
= 555 491
imp 27413 89
all 27414
imp 27415 89
+ 1727 112
= 27417 409
+ 19727 127
= 27419 409
imp 27420 204
imp 27418 27421
imp 17059 27422
+ 556 127
= 27424 368
+ 21198 316
= 27426 368
imp 27427 204
imp 27425 27428
imp 17184 27429
all 27430
= 411 613
imp 27432 89
all 27433
imp 27434 89
+ 1334 316
= 27436 469
+ 21038 17
= 27438 469
imp 27439 204
imp 27437 27440
imp 27435 27441
all 27442
all 27443
+ 1300 112
= 27445 1148
* 613 1
+ 27447 17
= 27448 1148
imp 27449 204
imp 27446 27450
imp 17907 27451
all 27452
all 27453
all 27454
= 996 412
= 999 412
imp 27457 204
imp 27456 27458
imp 994 27459
all 27460
all 27461
all 27462
all 27463
spec 1008 316 4272
spec 27464 127 27465
spec 27455 17 27466
spec 27444 112 27467
spec 27431 1 27468
spec 27423 5 27469
mp 27416 27470 4272
mp 1000 27471 4272
mp 997 27472 4272
mp 108 27412 27473
= 27404 409
= 27406 409
imp 27476 770
imp 27475 27477
imp 17628 27478
+ 556 316
= 27480 368
+ 21198 127
= 27482 368
imp 27483 204
imp 27481 27484
imp 17717 27485
all 27486
+ 1334 409
= 27488 469
imp 27489 27440
imp 17804 27490
all 27491
all 27492
spec 27455 112 27466
spec 27493 17 27494
spec 27487 5 27495
spec 27479 1 27496
mp 994 27497 4272
mp 997 27498 4272
mp 1000 27499 4272
mp 204 27474 27500
subst 18000 5 1 27501 18257
subst 5346 1 5 27502 7792
refl 27398
law 27504
subst 27408 5 1 27503 27505
= 1 27417
refl 999
law 27508
subst 27507 999 316 4272 27509
subst 5339 999 27398 27506 27510
subst 27405 316 27398 27511 4272
mp 27399 27403 27512
mp 17456 4272 27513
intro 27514
gen 27515
mp 27397 4272 27516
intro 27517
dne 27518
mp 37 4272 27519
intro 27520
gen 27521
mp 1017 4272 27522
intro 27523
dne 27524
intro 27525
mp 1025 4272 4272
intro 27527
intro 27528
mp 1027 4272 27529
intro 27530
dne 27531
mp 1025 27526 27532
intro 27533
mp 241 4272 4272
intro 27535
intro 27536
mp 1027 4272 27537
intro 27538
dne 27539
mp 241 27534 27540
intro 27541
mp 1028 27542 4272
intro 27543
mp 1018 4272 4272
intro 27545
intro 27546
mp 1020 4272 27547
intro 27548
dne 27549
mp 1018 27544 27550
intro 27551
intro 25120
intro 27553
mp 1020 4272 27554
intro 27555
dne 27556
mp 1013 27552 27557
intro 27558
mp 1021 27559 4272
intro 27560
intro 27561
gen 27562
gen 27563
gen 27564
gen 27565
mp 1034 27395 27566
intro 27567
s 27404
+ 27569 1
= 27570 27404
imp 27571 89
all 27572
imp 27573 89
spec 181 996 4272
+ 27417 1
= 27576 27404
imp 27577 89
all 27578
imp 27579 89
= 27570 27417
imp 27581 89
all 27582
imp 27583 89
+ 20801 316
s 27585
+ 27586 1
+ 20798 127
= 27587 27588
imp 27589 89
all 27590
imp 27591 89
+ 27588 1
= 27593 5
imp 27594 89
all 27595
imp 27596 89
= 27587 5
imp 27598 89
all 27599
imp 27600 89
imp 27597 27601
imp 27592 27602
* 369 127
+ 27604 409
s 27605
+ 27606 1
= 27607 17
imp 27608 89
all 27609
imp 27610 89
= 27607 5
imp 27612 89
all 27613
imp 27614 89
imp 108 27615
imp 27611 27616
all 27617
s 996
spec 125 27619 4272
spec 27618 999 27620
spec 27603 996 27621
+ 4207 491
+ 27623 1
= 27624 27417
imp 27625 89
all 27626
imp 27627 89
= 27570 27623
imp 27629 89
all 27630
imp 27631 89
+ 20801 410
= 27587 27633
imp 27634 89
all 27635
imp 27636 89
+ 27633 1
= 27638 5
imp 27639 89
all 27640
imp 27641 89
imp 27642 27601
imp 27637 27643
+ 995 522
spec 27618 27645 27620
spec 27644 999 27646
+ 4207 522
+ 27648 1
= 27649 27623
imp 27650 89
all 27651
imp 27652 89
= 27570 27648
imp 27654 89
all 27655
imp 27656 89
+ 20801 491
= 27587 27658
imp 27659 89
all 27660
imp 27661 89
+ 27658 1
= 27663 5
imp 27664 89
all 27665
imp 27666 89
imp 27667 27601
imp 27662 27668
+ 995 237
spec 27618 27670 27620
spec 27669 27645 27671
= 27619 27670
= 27569 1
imp 27674 27601
spec 110 27619 4272
spec 27675 27670 27676
= 1 27648
addS 995 112
law 27679
refl 27670
law 27681
subst 27678 27670 27619 27680 27682
mp 27673 27677 27683
mp 27657 27672 27684
+ 4207 1
= 27686 4207
imp 27687 89
all 27688
imp 27689 89
+ 20801 1
= 27691 20801
imp 27692 89
all 27693
imp 27694 89
+ 20801 5
= 27663 27696
imp 27697 89
all 27698
imp 27699 89
imp 11063 27700
imp 27695 27701
+ 27604 1
= 27703 27604
imp 27704 89
all 27705
imp 27706 89
+ 27604 17
+ 27708 1
+ 27604 5
= 27709 27710
imp 27711 89
all 27712
imp 27713 89
imp 108 27714
imp 27707 27715
all 27716
+ 25812 1
= 27718 112
imp 27719 89
all 27720
imp 27721 89
+ 25812 17
+ 27723 1
= 27724 135
imp 27725 89
all 27726
imp 27727 89
imp 108 27728
imp 27722 27729
all 27730
all 27731
spec 144 995 4272
spec 27732 995 27733
spec 27717 237 27734
spec 27702 522 27735
spec 92 995 4272
mp 27690 27736 27737
mp 994 27738 4272
mp 27653 27685 27739
mp 27632 27647 27740
+ 1727 1
= 27742 27417
imp 27743 89
all 27744
imp 27745 89
= 27624 1727
imp 27747 89
all 27748
imp 27749 89
= 27638 20798
imp 27751 89
all 27752
imp 27753 89
+ 20798 1
= 27755 5
imp 27756 89
all 27757
imp 27758 89
imp 27759 27642
imp 27754 27760
+ 27604 369
+ 27762 1
= 27763 17
imp 27764 89
all 27765
imp 27766 89
= 27763 5
imp 27768 89
all 27769
imp 27770 89
imp 108 27771
imp 27767 27772
all 27773
spec 125 27645 4272
spec 27774 998 27775
spec 27761 999 27776
* 491 168
+ 27778 1
= 27779 1727
imp 27780 89
all 27781
imp 27782 89
= 27624 27778
imp 27784 89
all 27785
imp 27786 89
* 410 237
= 27638 27788
imp 27789 89
all 27790
imp 27791 89
+ 27788 1
= 27793 5
imp 27794 89
all 27795
imp 27796 89
imp 27797 27642
imp 27792 27798
* 522 6
spec 27774 27800 27775
spec 27799 998 27801
= 27645 27800
= 27623 1
imp 27804 27642
spec 110 27645 4272
spec 27805 27800 27806
= 1 27778
mulS 522 5
law 27809
refl 27800
law 27811
subst 27808 27800 27645 27810 27812
mp 27803 27807 27813
mp 27787 27802 27814
= 27793 556
imp 27816 89
all 27817
imp 27818 89
imp 24083 27819
imp 24234 27820
= 370 369
imp 27822 89
all 27823
imp 27824 89
+ 19730 1
= 27826 1334
imp 27827 89
all 27828
imp 27829 89
imp 108 27830
imp 27825 27831
all 27832
+ 15094 1
= 27834 148
imp 27835 89
all 27836
imp 27837 89
imp 108 27838
imp 17228 27839
all 27840
all 27841
spec 157 522 4272
spec 27842 522 27843
spec 27833 6 27844
spec 27821 1 27845
mp 24230 27846 24268
mp 186 27847 4272
mp 27783 27815 27848
mp 27750 27777 27849
= 999 999
spec 27744 17 4272
mp 27851 27852 27509
intro 27853
mp 27746 27850 27854
mp 27628 27741 27855
mp 27584 27622 27856
= 999 996
= 27417 1
imp 27859 27597
spec 110 999 4272
spec 27860 996 27861
= 1 27404
refl 996
law 27864
subst 27863 996 316 4272 27865
subst 27859 316 996 27866 4272
mp 27858 27862 27867
mp 27580 27857 27868
mp 27574 27575 27869
intro 27870
mp 186 27871 24445
intro 27872
dne 27873
intro 27874
intro 27875
intro 27876
gen 27877
gen 27878
gen 27879
gen 27880
gen 27881
gen 27882
mp 1009 27568 27883
intro 27884
imp 5346 89
spec 209 5 14684
imp 778 770
spec 206 5 4272
spec 27888 1 27889
mp 200 27890 4272
mp 204 27887 27891
imp 5340 121
spec 110 5 4272
spec 27893 1 27894
subst 5346 1 5 4272 7792
mp 104 27895 27896
mp 108 4272 27897
intro 27898
mp 27886 27892 27899
intro 27900
gen 27901
gen 27902
mp 990 27885 27903
intro 27904
+ 5 271
= 27906 127
spec 16691 271 4272
* 5 311
+ 17 27909
= 27910 1
= 25 42
spec 15 5 4272
spec 27912 271 27913
subst 27911 272 127 27370 27914
mp 27907 27908 27915
intro 27916
mp 16693 4272 27917
intro 27918
gen 27919
mp 275 27365 27920
intro 27921
dne 27922
intro 27923
gen 27924
gen 27925
gen 27926
gen 27927
mp 987 27905 27928
intro 27929
* 6 316
s 27931
* 27932 1
* 14257 17
s 27934
= 27933 27935
imp 27936 89
all 27937
imp 27938 89
imp 1261 27939
all 27940
imp 27941 89
all 27942
imp 204 815
imp 735 27944
all 27945
* 6 409
s 27947
* 27948 1
* 14171 17
s 27950
= 27949 27951
imp 27952 89
all 27953
imp 27954 89
imp 870 27955
all 27956
imp 27957 89
all 27958
imp 27959 89
imp 27946 27960
imp 448 27961
spec 887 17 4272
spec 27962 5 27963
mp 925 27964 4272
mp 932 27965 4272
= 5 14494
imp 27967 89
all 27968
imp 27969 89
imp 27970 89
imp 14493 27971
imp 27972 89
imp 1124 26406
imp 1109 27974
all 27975
all 27976
imp 27977 89
imp 27973 27978
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
s 27367
* 310 316
+ 27985 17
* 27984 27986
+ 316 27987
= 27988 318
imp 27989 89
all 27990
imp 27991 89
imp 27992 89
imp 315 27993
imp 27994 89
* 14374 112
s 27996
* 14373 368
+ 27998 127
* 27997 27999
+ 368 28000
= 28001 951
imp 28002 89
all 28003
imp 28004 89
imp 28005 89
imp 949 28006
imp 28007 89
imp 958 28008
imp 943 28009
all 28010
all 28011
imp 28012 89
imp 27995 28013
imp 28014 89
s 262
* 256 127
+ 28017 5
* 28016 28018
+ 127 28019
spec 27981 28020 4272
= 25 310
imp 28022 89
all 28023
imp 28024 89
imp 121 25658
spec 175 5 4272
spec 28026 256 28027
= 128 310
imp 28029 89
all 28030
imp 28031 89
imp 26206 121
imp 16963 28033
= 128 17
imp 28035 89
all 28036
imp 28037 89
imp 108 1062
imp 28038 28039
all 28040
spec 125 5 4272
spec 28041 112 28042
spec 28034 256 28043
mp 16664 28044 4272
+ 14129 1
= 28046 310
imp 28047 89
all 28048
imp 28049 89
= 128 14129
imp 28051 89
all 28052
imp 28053 89
* 51 316
= 3229 28055
imp 28056 89
all 28057
imp 28058 89
+ 28055 1
= 28060 5
imp 28061 89
all 28062
imp 28063 89
imp 28064 26206
imp 28059 28065
= 1463 17
imp 28067 89
all 28068
imp 28069 89
imp 108 26213
imp 28070 28071
all 28072
spec 125 112 4272
spec 28073 14106 28074
spec 28066 256 28075
= 112 14106
imp 18828 26206
spec 110 112 4272
spec 28078 14106 28079
= 1 14129
spec 56 112 4272
refl 14106
law 28083
subst 28081 14106 112 28082 28084
mp 28077 28080 28085
mp 28054 28076 28086
= 28060 995
imp 28088 89
all 28089
imp 28090 89
imp 26206 28091
imp 19592 28092
= 231 491
imp 28094 89
all 28095
imp 28096 89
+ 14144 1
= 28098 1727
imp 28099 89
all 28100
imp 28101 89
imp 108 28102
imp 28097 28103
all 28104
= 28098 148
imp 28106 89
all 28107
imp 28108 89
imp 108 28109
imp 925 28110
all 28111
all 28112
spec 157 51 4272
spec 28113 168 28114
spec 28105 112 28115
spec 28093 112 28116
mp 19588 28117 19601
spec 92 112 4272
mp 18065 28118 28119
mp 28050 28087 28120
mp 28032 28045 28121
mp 28025 28028 28122
mp 315 4272 28123
* 1 28018
+ 28125 127
* 28126 257
+ 28127 5
= 28020 28128
spec 27990 28126 4272
s 902
* 28131 27986
+ 316 28132
* 1 27986
+ 28134 316
* 28135 311
+ 28136 17
= 28133 28137
s 27241
* 14256 409
+ 28140 5
* 28139 28141
+ 409 28142
* 1 28141
+ 28144 409
* 28145 14257
+ 28146 5
= 28143 28147
all 28148
s 27260
* 14373 17
+ 28151 5
* 28150 28152
+ 17 28153
* 1 28152
+ 28155 17
* 28156 14374
+ 28157 5
= 28154 28158
all 28159
all 28160
spec 900 256 4272
spec 28161 127 28162
spec 28149 5 28163
spec 28138 1 28164
mp 28129 28130 28165
intro 28166
mp 27992 28124 28167
intro 28168
mp 27995 4272 28169
= 27307 28000
imp 28171 89
all 28172
imp 28173 89
* 14212 1
= 28175 5
imp 28176 89
all 28177
imp 28178 89
= 14888 14218
imp 28180 89
all 28181
imp 28182 89
imp 28183 89
imp 14216 28184
imp 28185 89
imp 28179 28186
imp 14225 28187
+ 28140 112
* 27935 28189
= 169 25994
imp 28191 89
all 28192
imp 28193 89
+ 25999 17
= 1148 28195
imp 28196 89
all 28197
imp 28198 89
imp 28199 89
imp 28194 28200
imp 28201 89
* 25994 1
= 28203 5
imp 28204 89
all 28205
imp 28206 89
+ 1148 5
= 28208 28195
imp 28209 89
all 28210
imp 28211 89
imp 28212 89
imp 28194 28213
imp 28214 89
imp 28207 28215
imp 28202 28216
all 28217
= 169 26533
imp 28219 89
all 28220
imp 28221 89
+ 26538 17
= 412 28223
imp 28224 89
all 28225
imp 28226 89
imp 28227 89
imp 28222 28228
imp 28229 89
* 26533 1
= 28231 5
imp 28232 89
all 28233
imp 28234 89
+ 412 5
= 28236 28223
imp 28237 89
all 28238
imp 28239 89
imp 28240 89
imp 28222 28241
imp 28242 89
imp 28235 28243
imp 28230 28244
all 28245
all 28246
= 466 318
imp 28248 89
all 28249
imp 28250 89
imp 28251 89
imp 315 28252
imp 28253 89
+ 466 5
= 28255 318
imp 28256 89
all 28257
imp 28258 89
imp 28259 89
imp 315 28260
imp 28261 89
imp 906 28262
imp 28254 28263
all 28264
all 28265
all 28266
spec 920 409 4272
spec 28267 316 28268
spec 28247 5 28269
spec 28218 1 28270
spec 28188 28190 28271
mp 958 28272 4272
= 27307 27997
imp 28274 89
all 28275
imp 28276 89
* 410 368
s 28278
* 28279 127
s 28280
= 28175 28281
imp 28282 89
all 28283
imp 28284 89
* 28281 5
= 28175 28286
imp 28287 89
all 28288
imp 28289 89
imp 28285 28290
= 28203 17
imp 28292 89
all 28293
imp 28294 89
= 28203 69
imp 28296 89
all 28297
imp 28298 89
imp 28295 28299
all 28300
spec 755 27932 4272
spec 28301 27935 28302
spec 28291 28189 28303
* 6 368
s 28305
* 28306 1
= 28307 28281
imp 28308 89
all 28309
imp 28310 89
imp 2562 28311
spec 28312 5 4272
mp 943 28313 4272
mp 28277 28304 28314
mp 28174 28273 28315
intro 28316
intro 28317
gen 28318
gen 28319
mp 28012 28170 28320
intro 28321
mp 28015 28021 28322
intro 28323
mp 27983 4272 28324
intro 28325
gen 28326
mp 27943 27966 28327
intro 28328
dne 28329
intro 28330
intro 28331
intro 28332
gen 28333
gen 28334
gen 28335
gen 28336
mp 982 27930 28337
intro 28338
mp 315 4272 4272
intro 28340
intro 28341
mp 324 4272 28342
intro 28343
dne 28344
mp 315 4272 28345
mp 322 4272 4272
intro 28347
intro 28348
mp 324 4272 28349
intro 28350
dne 28351
+ 409 17
= 28353 14494
imp 28354 89
all 28355
imp 28356 89
= 27241 17
imp 28358 89
all 28359
+ 14379 127
= 1817 28361
imp 28362 89
all 28363
imp 28364 89
* 8 14257
+ 28366 112
= 28353 28367
spec 28363 8 4272
* 18 14374
+ 28370 127
= 26459 28371
* 5 14257
+ 28373 112
subst 14168 409 28374 4272 23418
* 17 14374
+ 28376 127
+ 28377 1
= 28378 28371
* 14374 5
= 1 28380
refl 27241
law 28382
subst 28381 27241 17 4272 28383
subst 17476 17 27241 28384 17478
+ 28377 28380
= 28386 1
* 1 21467
+ 18854 112
+ 21468 28389
+ 5 28390
+ 21996 28391
+ 28388 28392
+ 1 28393
= 1 28371
= 28371 1
+ 21468 18854
+ 5 28397
+ 21996 28398
+ 28388 28399
+ 1 28400
+ 28401 112
+ 21488 18856
+ 17 28403
+ 19451 28404
+ 22701 28405
+ 5 28406
+ 28407 127
= 28408 1
+ 28400 112
+ 1 28410
+ 28406 127
+ 5 28412
= 28413 8
= 28412 1
+ 28399 112
+ 28388 28416
+ 28405 127
+ 22701 28418
+ 22701 1
= 28419 28420
= 28418 1
+ 28398 112
+ 21996 28423
+ 28404 127
+ 19451 28425
+ 19451 1
= 28426 28427
= 28425 1
+ 28397 112
+ 5 28430
+ 28403 127
+ 17 28432
= 28433 25
+ 28403 1
+ 18856 1
+ 21488 28436
= 28435 28437
+ 21625 5
+ 28439 1
+ 21625 8
= 28440 28441
all 28442
spec 23 21468 4272
spec 28443 18854 28444
spec 28438 112 28445
refl 28431
law 28447
subst 28434 28430 28390 28446 28448
+ 28404 1
+ 17 28435
= 28450 28451
+ 112 8
= 159 28453
all 28454
spec 23 5 4272
spec 28455 28397 28456
spec 28452 112 28457
subst 28429 28431 28391 28449 28458
refl 28424
law 28460
subst 28428 28423 28391 28459 28461
+ 28405 1
+ 19451 28450
= 28463 28464
+ 19453 5
+ 28466 1
+ 19453 8
= 28467 28468
all 28469
spec 23 21996 4272
spec 28470 28398 28471
spec 28465 112 28472
subst 28422 28424 28392 28462 28473
refl 28417
law 28475
subst 28421 28416 28392 28474 28476
+ 28406 1
+ 22701 28463
= 28478 28479
+ 22708 5
+ 28481 1
+ 22708 8
= 28482 28483
all 28484
spec 23 28388 4272
spec 28485 28399 28486
spec 28480 112 28487
subst 28415 28417 28393 28477 28488
refl 28411
law 28490
subst 28414 28410 28393 28489 28491
+ 28407 1
+ 5 28478
= 28493 28494
spec 23 1 4272
spec 22 28400 28496
spec 28495 112 28497
subst 28409 28411 28394 28492 28498
= 28371 23552
= 28370 1
+ 21467 316
+ 51 28502
* 13 28503
+ 5 17
+ 21459 409
+ 51 28506
* 28505 28507
= 28508 1
+ 28388 21996
+ 1 28510
+ 28511 28398
+ 22701 19451
+ 5 28513
+ 28514 28404
= 28515 1
+ 28510 28398
+ 1 28517
+ 28513 28404
+ 5 28519
= 28520 8
+ 28513 1
+ 22701 28427
= 28522 28523
spec 28485 21996 28486
spec 28524 28398 28525
refl 28518
law 28527
subst 28521 28517 28400 28526 28528
+ 28514 1
+ 5 28522
= 28530 28531
spec 22 28510 28496
spec 28532 28398 28533
subst 28516 28518 28401 28529 28534
* 1 28503
* 5 28503
+ 28536 28537
* 5 28507
* 17 28507
+ 28539 28540
= 28541 1
+ 28511 28537
+ 28514 28540
= 28544 28530
= 28540 1
* 5 28502
+ 18708 28547
* 17 51
* 17 28506
+ 28549 28550
= 28551 1
+ 5 28547
+ 17 28550
= 28554 25
+ 21459 1
* 17 28556
+ 21488 70
= 28557 28558
spec 22649 21467 22650
spec 28559 316 28560
refl 28553
law 28562
subst 28555 28547 28397 28561 28563
+ 1 28550
= 28551 28565
spec 53 5 4272
refl 28548
law 28568
subst 28566 18708 5 28567 28569
subst 28552 28553 28398 28564 28570
* 17 231
+ 28549 70
= 28572 28573
spec 22649 51 22650
spec 28574 28502 28575
subst 28546 28548 28398 28571 28576
refl 28543
law 28578
subst 28545 28537 28398 28577 28579
+ 1 28540
= 28541 28581
= 28539 1
* 1 28502
+ 52 28584
* 5 28506
+ 18708 28586
= 28587 1
+ 1 28584
+ 5 28586
= 28590 8
* 5 28556
+ 22701 59
= 28592 28593
spec 74 1 4272
spec 73 21467 28595
spec 28594 316 28596
refl 28589
law 28598
subst 28591 28584 28510 28597 28599
+ 1 28586
= 28587 28601
refl 28585
law 28603
subst 28602 52 1 18711 28604
subst 28588 28589 28511 28600 28605
* 5 231
+ 18708 59
= 28607 28608
spec 73 51 28595
spec 28609 28502 28610
subst 28583 28585 28511 28606 28611
refl 28538
law 28613
subst 28582 28536 28511 28612 28614
subst 28542 28543 28512 28580 28615
* 28505 1
+ 59 70
= 28617 28618
spec 80 1 4272
spec 79 5 28620
spec 28619 28503 28621
subst 28509 28538 28512 28616 28622
subst 28509 28512 28401 28535 28623
* 13 14257
* 28505 14374
= 28626 28617
= 14374 1
+ 28502 51
+ 28506 51
= 28630 1
+ 21467 20599
+ 21459 231
+ 51 28556
= 28633 28634
+ 21490 8
+ 21490 1
+ 5 28637
= 28636 28638
all 28639
spec 34 21467 4272
spec 28640 51 28641
spec 28635 316 28642
+ 21467 20628
+ 21459 20494
= 28645 28556
refl 28644
law 28647
subst 28646 20628 20599 20631 28648
+ 28506 1
+ 21459 1463
= 28650 28651
+ 21490 5
+ 28653 1
= 28654 28636
all 28655
spec 23 21467 4272
spec 28656 316 28657
spec 28652 51 28658
subst 28631 28644 28632 28649 28659
subst 28631 28632 28503 28643 28660
s 28502
= 1 28630
+ 28502 0
s 28664
+ 28506 0
s 28666
= 28667 193
add0 28502
law 28669
refl 28665
law 28671
subst 28668 28664 28502 28670 28672
addS 28502 0
law 28674
subst 28631 28665 28662 28673 28675
refl 28629
law 28677
subst 28663 28629 28662 28676 28678
= 14374 193
= 14373 1
+ 51 127
* 28682 316
* 20599 409
= 28684 1
+ 316 21467
spec 20629 21467 20630
+ 28055 21467
* 51 409
+ 28689 21459
+ 1 21459
= 28690 28691
spec 56 316 4272
refl 28688
law 28694
subst 28692 28055 316 28693 28695
= 22656 22658
spec 20885 127 20886
spec 28697 316 28698
subst 28685 28688 28686 28696 28699
subst 28685 28686 28502 28687 28700
= 14373 18847
= 491 1
+ 127 51
spec 23110 51 23111
= 1 20628
= 20628 1
s 18544
= 20635 193
add0 127
law 28710
refl 28708
law 28712
subst 28709 18544 127 28711 28713
addS 127 0
law 28715
subst 28707 28708 522 28714 28716
refl 28704
law 28718
subst 28706 28704 522 28717 28719
subst 28703 28704 28682 28705 28720
refl 14256
law 28722
subst 28702 522 28682 28721 28723
subst 28681 28683 28502 28701 28724
refl 14257
law 28726
subst 28680 14256 28502 28725 28727
subst 28628 28662 28629 28679 28728
subst 28628 28629 28503 28661 28729
refl 28625
law 28731
subst 28627 14257 28503 28730 28732
= 28370 14379
spec 27912 1 27913
refl 28366
law 28736
subst 28734 8 13 28735 28737
subst 28501 28625 28504 28733 28738
subst 28501 28504 28401 28624 28739
refl 28367
law 28741
subst 28500 28366 28401 28740 28742
subst 28396 28402 28394 28499 28743
subst 28395 28367 28394 28744 28742
+ 28391 28511
+ 18856 127
+ 21488 28747
+ 17 28748
+ 28749 28514
= 28750 1
+ 21996 28390
+ 28388 28752
+ 1 28753
+ 5 28754
+ 19451 28748
+ 22701 28756
+ 5 28757
+ 17 28758
= 28759 1
+ 5 28753
+ 1 28761
+ 17 28757
+ 5 28763
= 28764 8
= 28763 1
+ 5 28752
+ 28388 28767
+ 17 28756
+ 22701 28769
= 28770 28420
+ 17 28427
+ 19451 25
= 28772 28773
+ 5 113
= 28453 28775
all 28776
spec 34 5 4272
spec 28777 21996 28778
spec 28774 28390 28779
refl 28768
law 28781
subst 28771 28767 28392 28780 28782
+ 17 28420
+ 22701 25
= 28784 28785
spec 28777 28388 28778
spec 28786 28752 28787
subst 28766 28768 28393 28783 28788
refl 28762
law 28790
subst 28765 28761 28393 28789 28791
spec 28777 1 28778
spec 32 28753 28793
subst 28760 28762 28394 28792 28794
+ 28390 28511
+ 5 28796
+ 28748 28514
+ 17 28798
= 28799 25
= 28798 1
+ 21996 28389
+ 28388 28802
+ 1 28803
+ 21468 28804
+ 19451 28747
+ 22701 28806
+ 5 28807
+ 21488 28808
= 28809 1
+ 21468 28803
+ 1 28811
+ 21488 28807
+ 5 28813
= 28814 8
= 28813 1
+ 21468 28802
+ 28388 28817
+ 21488 28806
+ 22701 28819
= 28820 28420
+ 21488 28427
+ 21488 1
+ 19451 28823
= 28822 28824
+ 21625 1
+ 5 28826
= 28441 28827
all 28828
spec 34 21468 4272
spec 28829 21996 28830
spec 28825 28389 28831
refl 28818
law 28833
subst 28821 28817 28752 28832 28834
+ 21488 28420
+ 22701 28823
= 28836 28837
spec 28829 28388 28830
spec 28838 28802 28839
subst 28816 28818 28753 28835 28840
refl 28812
law 28842
subst 28815 28811 28753 28841 28843
+ 21488 8
+ 5 28823
= 28845 28846
spec 28829 1 28830
spec 28847 28803 28848
subst 28810 28812 28754 28844 28849
+ 28389 28511
+ 21468 28851
+ 28747 28514
+ 21488 28853
= 28854 28823
= 28853 1
+ 21996 112
+ 28388 28857
+ 1 28858
+ 18854 28859
+ 19451 127
+ 22701 28861
+ 5 28862
+ 18856 28863
= 28864 1
+ 18854 28858
+ 1 28866
+ 18856 28862
+ 5 28868
= 28869 8
= 28868 1
+ 18854 28857
+ 28388 28872
+ 18856 28861
+ 22701 28874
= 28875 28420
+ 18856 28427
+ 19451 28436
= 28877 28878
+ 20914 8
+ 5 20930
= 28880 28881
all 28882
spec 34 18854 4272
spec 28883 21996 28884
spec 28879 112 28885
refl 28873
law 28887
subst 28876 28872 28802 28886 28888
+ 18856 28420
+ 22701 28436
= 28890 28891
spec 28883 28388 28884
spec 28892 28857 28893
subst 28871 28873 28803 28889 28894
refl 28867
law 28896
subst 28870 28866 28803 28895 28897
+ 18856 8
+ 5 28436
= 28899 28900
spec 28883 1 28884
spec 28901 28858 28902
subst 28865 28867 28804 28898 28903
+ 112 28511
+ 18854 28905
+ 127 28514
+ 18856 28907
= 28908 28436
= 28907 1
+ 112 28510
+ 1 28911
+ 127 28513
+ 5 28913
= 28914 8
= 28913 1
+ 112 21996
+ 28388 28917
+ 127 19451
+ 22701 28919
= 28920 28420
= 128 23552
spec 15 112 4272
spec 28922 21996 28923
refl 28918
law 28925
subst 28921 28917 28857 28924 28926
+ 127 28420
+ 22701 128
= 28928 28929
+ 316 8
+ 5 3229
= 28931 28932
all 28933
spec 34 112 4272
spec 28934 28388 28935
spec 28930 21996 28936
subst 28916 28918 28858 28927 28937
refl 28912
law 28939
subst 28915 28911 28858 28938 28940
+ 5 128
= 20957 28942
spec 28934 1 28935
spec 28943 28510 28944
subst 28910 28912 28859 28941 28945
refl 28906
law 28947
subst 28909 28905 28859 28946 28948
+ 28747 1
+ 18856 128
= 28950 28951
+ 20914 5
+ 28953 1
= 28954 28880
all 28955
spec 23 18854 4272
spec 28956 112 28957
spec 28952 28511 28958
subst 28856 28906 28860 28949 28959
subst 28856 28860 28804 28904 28960
refl 28852
law 28962
subst 28855 28851 28804 28961 28963
+ 28748 1
+ 21488 28950
= 28965 28966
spec 28443 28389 28444
spec 28967 28511 28968
subst 28801 28852 28805 28964 28969
subst 28801 28805 28754 28850 28970
refl 28797
law 28972
subst 28800 28796 28754 28971 28973
+ 28749 1
+ 17 28965
= 28975 28976
spec 28455 28390 28456
spec 28977 28511 28978
subst 28751 28797 28755 28974 28979
subst 28751 28755 28394 28795 28980
+ 28391 27241
+ 28749 28380
= 28983 28975
= 28380 1
* 28503 1
* 28507 5
= 28987 1
* 28502 1
+ 55 28989
* 28506 5
+ 291 28991
= 28992 1
+ 1 28989
+ 5 28991
= 28995 8
= 28991 1
* 21467 1
+ 28998 22004
* 21459 5
+ 29000 19459
= 29001 1
+ 28388 22004
+ 22701 19459
= 29004 28420
refl 29003
law 29006
subst 29005 22004 21996 22009 29007
= 29001 22665
= 29000 1
* 127 21996
* 316 19451
= 29012 1
* 22045 316
* 18854 1
* 5 22004
= 29015 29016
spec 85 127 22001
spec 29017 316 29018
* 21967 316
* 18867 409
= 29021 18847
= 22004 21996
spec 66 127 4272
spec 29023 1 29024
refl 29020
law 29026
subst 29022 21967 22045 29025 29027
= 1 29021
spec 22381 1 22382
spec 21951 316 29030
subst 29029 29020 29011 29031 29027
subst 29013 29020 29014 29028 29032
subst 29013 29014 28388 29019 29033
* 127 22004
* 316 19459
= 29036 22004
refl 29035
law 29038
subst 29037 22004 21996 22009 29039
spec 22875 1 22876
subst 29010 29035 29011 29040 29041
subst 29010 29011 28388 29034 29042
refl 28999
law 29044
subst 29009 28998 28388 29043 29045
subst 29002 29003 28510 29008 29046
* 28506 1
+ 22873 18820
= 29048 29049
* 28653 1
+ 22899 59
= 29051 29052
all 29053
spec 80 21467 4272
spec 29054 316 29055
spec 29050 1 29056
subst 28997 28999 28510 29047 29057
refl 28994
law 29059
subst 28996 28989 28510 29058 29060
+ 1 28991
= 28992 29062
refl 28990
law 29064
subst 29063 55 1 22667 29065
subst 28993 28994 28511 29061 29066
* 28507 1
+ 55 29048
= 29068 29069
spec 20885 28502 20886
spec 29070 1 29071
subst 28988 28990 28511 29067 29072
= 28380 64
subst 29074 14257 28503 28730 28383
subst 28985 28986 28511 29073 29075
refl 28982
law 29077
subst 28984 27241 28511 29076 29078
+ 1 28380
= 28386 29080
= 28377 1
= 28377 23552
= 28376 1
= 28376 70
refl 28373
law 29086
subst 29085 14257 28503 28730 29087
subst 29084 28537 28398 28577 29088
refl 28374
law 29090
subst 29083 28373 28398 29089 29091
subst 29082 28423 28391 28459 29092
+ 28374 27241
refl 29094
law 29095
subst 29081 28374 28391 29093 29096
subst 28387 28982 28746 29079 29097
subst 28387 28746 28394 28981 29098
subst 28387 28394 28367 28745 29099
subst 28379 27241 17 28385 29100
subst 28372 28374 409 28375 29101
mp 28368 28369 29102
intro 29103
mp 28365 4272 29104
intro 29105
gen 29106
mp 28360 4272 29107
intro 29108
dne 29109
mp 28357 4272 29110
intro 29111
gen 29112
mp 321 28352 29113
intro 29114
dne 29115
mp 911 28346 29116
intro 29117
intro 29118
intro 29119
gen 29120
gen 29121
gen 29122
gen 29123
gen 29124
mp 921 28339 29125
intro 29126
+ 453 17
* 1092 29128
+ 112 29129
= 29130 1
* 1 18839
* 112 112
* 17 29133
* 1 29134
+ 17 18839
+ 5 29136
+ 29135 29137
+ 29132 29138
+ 21455 29139
+ 64 29140
* 5 29128
+ 29142 112
* 29143 522
+ 29144 17
= 1 29145
= 29145 1
+ 29135 29136
+ 29132 29148
+ 21455 29149
+ 64 29150
+ 29151 5
* 112 127
* 5 29153
* 127 127
* 112 29155
* 5 29156
+ 112 29153
+ 29157 29158
+ 29154 29159
+ 21501 29160
+ 18837 29161
+ 29162 17
= 29163 1
+ 29150 5
+ 64 29165
+ 29161 17
+ 18837 29167
= 29168 22220
= 29167 1
+ 29149 5
+ 21455 29171
+ 29160 17
+ 21501 29173
= 29174 21530
= 29173 1
+ 29148 5
+ 29132 29177
+ 29159 17
+ 29154 29179
+ 29154 1
= 29180 29181
= 29179 1
+ 29136 5
+ 29135 29184
+ 29158 17
+ 29157 29186
+ 29157 1
= 29187 29188
= 29186 1
+ 5 18839
+ 17 29191
+ 17 113
= 3888 29193
all 28943
spec 34 17 4272
spec 29195 5 29196
spec 29194 18839 29197
+ 17 22198
+ 29153 17
+ 112 29200
= 29201 113
+ 29153 1
+ 1 29153
= 29203 29204
spec 15 18839 4272
spec 29205 5 29206
refl 29199
law 29208
subst 29202 22198 29191 29207 29209
+ 29158 1
+ 112 29203
= 29211 29212
spec 20959 18839 20960
spec 29213 5 29214
subst 29190 29199 29192 29210 29215
subst 29190 29192 29137 29198 29216
refl 29185
law 29218
subst 29189 29184 29137 29217 29219
+ 29159 1
+ 29157 29211
= 29221 29222
* 316 316
* 127 29224
* 17 29225
+ 29226 5
+ 29227 1
+ 29226 8
= 29228 29229
all 29230
spec 23 29135 4272
spec 29231 29136 29232
spec 29223 5 29233
subst 29183 29185 29138 29220 29234
refl 29178
law 29236
subst 29182 29177 29138 29235 29237
+ 29160 1
+ 29154 29221
= 29239 29240
* 17 21467
+ 29242 5
+ 29243 1
+ 29242 8
= 29244 29245
all 29246
spec 23 29132 4272
spec 29247 29148 29248
spec 29241 5 29249
subst 29176 29178 29139 29238 29250
refl 29172
law 29252
subst 29175 29171 29139 29251 29253
+ 29161 1
+ 21501 29239
= 29255 29256
spec 21906 29149 21907
spec 29257 5 29258
subst 29170 29172 29140 29254 29259
refl 29166
law 29261
subst 29169 29165 29140 29260 29262
+ 29162 1
+ 18837 29255
= 29264 29265
spec 23130 29150 23131
spec 29266 5 29267
subst 29164 29166 29141 29263 29268
= 29145 42
= 29144 1
+ 29132 17
+ 64 29272
+ 51 112
* 29273 29274
+ 29154 112
+ 18837 29276
* 29277 28682
= 29278 1
+ 64 21455
+ 29280 29149
+ 18837 21501
+ 29282 1
+ 18837 21530
= 29283 29284
spec 23130 21455 23131
spec 29285 29149 29286
* 64 29274
* 29272 29274
+ 29288 29289
* 18837 28682
* 29276 28682
+ 29291 29292
= 29293 1
+ 29280 29289
+ 29282 29292
= 29296 29283
= 29292 1
+ 29132 29135
+ 29299 29136
+ 29154 29157
+ 29301 1
+ 29154 29188
= 29302 29303
spec 29247 29135 29248
spec 29304 29136 29305
* 29132 29274
* 17 29274
+ 29307 29308
* 29154 28682
* 112 28682
+ 29310 29311
= 29312 1
+ 29299 29308
+ 29301 29311
= 29315 29302
= 29311 1
+ 28549 18839
* 112 51
+ 29319 29153
= 29320 29204
spec 53 17 4272
refl 29318
law 29323
subst 29321 28549 17 29322 29324
* 112 231
+ 29319 744
= 29326 29327
* 127 8
+ 16144 21967
= 29329 29330
all 29331
spec 74 17 4272
spec 29332 51 29333
spec 29328 112 29334
subst 29317 29318 29136 29325 29335
refl 29314
law 29337
subst 29316 29308 29136 29336 29338
+ 1 29311
= 29312 29340
= 29310 1
* 29132 51
* 29132 112
+ 29343 29344
* 29154 51
* 29154 127
+ 29346 29347
= 29348 1
+ 29132 29344
+ 29154 29347
= 29351 29181
= 29347 1
* 18839 112
* 1 29354
* 29153 127
* 5 29356
= 29357 59
* 29153 1
* 112 21967
= 29359 29360
* 127 59
= 16145 29362
all 29363
spec 86 17 4272
spec 29364 112 29365
spec 29361 112 29366
refl 29355
law 29368
subst 29358 29354 29134 29367 29369
* 29154 1
* 5 29359
= 29371 29372
spec 85 18839 22001
spec 29373 112 29374
subst 29353 29355 29135 29370 29375
refl 29350
law 29377
subst 29352 29344 29135 29376 29378
+ 1 29347
= 29348 29380
spec 53 29132 4272
refl 29345
law 29383
subst 29381 29343 29132 29382 29384
subst 29349 29350 29299 29379 29385
* 29154 231
+ 29346 29371
= 29387 29388
* 29242 8
* 29242 5
* 29242 1
+ 29391 29392
= 29390 29393
all 29394
spec 74 29132 4272
spec 29395 51 29396
spec 29389 112 29397
subst 29342 29345 29299 29386 29398
refl 29309
law 29400
subst 29341 29307 29299 29399 29401
subst 29313 29314 29300 29339 29402
* 29276 1
+ 29371 744
= 29404 29405
* 29243 1
+ 29392 59
= 29407 29408
all 29409
spec 80 29132 4272
spec 29410 17 29411
spec 29406 29274 29412
subst 29298 29309 29300 29403 29413
subst 29298 29300 29149 29306 29414
refl 29295
law 29416
subst 29297 29289 29149 29415 29417
+ 1 29292
= 29293 29419
= 29291 1
* 64 51
+ 29422 22145
* 18837 51
+ 29424 22148
= 29425 1
+ 64 22145
+ 18837 22148
= 29428 22220
refl 29427
law 29430
subst 29429 22145 21455 22190 29431
+ 1 22148
= 29425 29433
spec 53 64 4272
refl 29423
law 29436
subst 29434 29422 64 29435 29437
subst 29426 29427 29280 29432 29438
* 18837 231
+ 29424 22186
= 29440 29441
spec 23090 51 23091
spec 29442 112 29443
subst 29421 29423 29280 29439 29444
refl 29290
law 29446
subst 29420 29288 29280 29445 29447
subst 29294 29295 29281 29418 29448
* 29277 1
+ 22186 29404
= 29450 29451
spec 22202 29272 22203
spec 29452 29274 29453
subst 29279 29290 29281 29449 29454
subst 29279 29281 29151 29287 29455
* 29273 237
* 29277 522
= 29458 29450
= 522 1
+ 112 51
spec 28922 51 28923
= 1 28704
= 28704 1
s 18487
= 28708 193
add0 112
law 29467
refl 29465
law 29469
subst 29466 18487 112 29468 29470
addS 112 0
law 29472
subst 29464 29465 237 29471 29473
refl 29461
law 29475
subst 29463 29461 237 29474 29476
subst 29460 29461 29274 29462 29477
refl 29457
law 29479
subst 29459 237 29274 29478 29480
* 1 522
= 29144 29482
= 29143 1
+ 64 29132
+ 29485 17
+ 18837 29154
+ 29487 1
+ 18837 29181
= 29488 29489
spec 23130 29132 23131
spec 29490 17 29491
= 29143 26459
= 29142 1
* 1 29191
* 5 25
+ 18837 59
= 29496 29497
spec 73 5 28595
spec 29498 18839 29499
= 29142 59
= 29128 1
= 29128 42
= 21967 22045
spec 66 112 4272
spec 29504 17 29505
refl 890
law 29507
subst 29503 800 18839 29506 29508
subst 29502 22198 29191 29207 29509
refl 893
law 29511
subst 29501 890 29191 29510 29512
subst 29494 29495 29485 29500 29513
refl 894
law 29515
subst 29493 893 29485 29514 29516
subst 29484 29486 29273 29492 29517
refl 895
law 29519
subst 29483 894 29273 29518 29520
subst 29271 29457 29275 29481 29521
subst 29271 29275 29151 29456 29522
refl 896
law 29524
subst 29270 895 29151 29523 29525
subst 29147 29152 29141 29269 29526
subst 29146 896 29141 29527 29525
+ 29135 29191
+ 29132 29529
+ 21455 29530
+ 64 29531
+ 17 29532
+ 17 29153
+ 29157 29534
+ 29154 29535
+ 21501 29536
+ 18837 29537
+ 112 29538
= 29539 1
+ 17 29531
+ 64 29541
+ 112 29537
+ 18837 29543
= 29544 22220
= 29543 1
+ 17 29530
+ 21455 29547
+ 112 29536
+ 21501 29549
= 29550 21530
= 29549 1
+ 17 29529
+ 29132 29553
+ 112 29535
+ 29154 29555
= 29556 29181
= 29555 1
+ 29135 29192
+ 112 29534
+ 29157 29560
= 29561 29188
refl 29559
law 29563
subst 29562 29192 29137 29198 29564
+ 112 29188
+ 29157 113
= 29566 29567
spec 29195 29135 29196
spec 29568 29191 29569
subst 29558 29559 29138 29565 29570
refl 29554
law 29572
subst 29557 29553 29138 29571 29573
+ 112 29181
+ 29154 113
= 29575 29576
spec 29195 29132 29196
spec 29577 29529 29578
subst 29552 29554 29139 29574 29579
refl 29548
law 29581
subst 29551 29547 29139 29580 29582
+ 112 21530
+ 21501 113
= 29584 29585
spec 29195 21455 29196
spec 29586 29530 29587
subst 29546 29548 29140 29583 29588
refl 29542
law 29590
subst 29545 29541 29140 29589 29591
+ 112 22220
+ 18837 113
= 29593 29594
spec 29195 64 29196
spec 29595 29531 29596
subst 29540 29542 29141 29592 29597
= 29130 113
= 29129 1
+ 1 18871
+ 51 29601
* 29602 29191
+ 5 21465
+ 51 29604
* 29605 29534
= 29606 1
+ 21455 29299
+ 64 29608
+ 29191 29609
+ 21501 29301
+ 18837 29611
+ 29534 29612
= 29613 1
+ 29135 18839
+ 29132 29615
+ 21455 29616
+ 64 29617
+ 5 29618
+ 29157 29153
+ 29154 29620
+ 21501 29621
+ 18837 29622
+ 17 29623
= 29624 1
+ 5 29617
+ 64 29626
+ 17 29622
+ 18837 29628
= 29629 22220
= 29628 1
+ 5 29616
+ 21455 29632
+ 17 29621
+ 21501 29634
= 29635 21530
= 29634 1
+ 5 29615
+ 29132 29638
+ 17 29620
+ 29154 29640
= 29641 29181
+ 17 29188
+ 29157 25
= 29643 29644
spec 28777 29135 28778
spec 29645 18839 29646
refl 29639
law 29648
subst 29642 29638 29529 29647 29649
+ 17 29181
+ 29154 25
= 29651 29652
spec 28777 29132 28778
spec 29653 29615 29654
subst 29637 29639 29530 29650 29655
refl 29633
law 29657
subst 29636 29632 29530 29656 29658
+ 17 21530
+ 21501 25
= 29660 29661
spec 28777 21455 28778
spec 29662 29616 29663
subst 29631 29633 29531 29659 29664
refl 29627
law 29666
subst 29630 29626 29531 29665 29667
+ 17 22220
+ 18837 25
= 29669 29670
spec 28777 64 28778
spec 29671 29617 29672
subst 29625 29627 29532 29668 29673
+ 18839 29609
+ 5 29675
+ 29153 29612
+ 17 29677
= 29678 25
= 29677 1
+ 18839 29608
+ 64 29681
+ 29153 29611
+ 18837 29683
= 29684 22220
= 29683 1
+ 18839 29299
+ 21455 29687
+ 29153 29301
+ 21501 29689
= 29690 21530
= 29689 1
+ 18839 29135
+ 29132 29693
+ 29153 29157
+ 29154 29695
= 29696 29181
spec 29205 29135 29206
refl 29694
law 29699
subst 29697 29693 29615 29698 29700
+ 29153 29181
+ 29154 29203
= 29702 29703
+ 21467 8
+ 21467 1
+ 5 29706
= 29705 29707
all 29708
spec 34 18839 4272
spec 29709 29132 29710
spec 29704 29135 29711
subst 29692 29694 29616 29701 29712
refl 29688
law 29714
subst 29691 29687 29616 29713 29715
+ 29153 21530
+ 21501 29203
= 29717 29718
spec 29709 21455 29710
spec 29719 29299 29720
subst 29686 29688 29617 29716 29721
refl 29682
law 29723
subst 29685 29681 29617 29722 29724
+ 29153 22220
+ 18837 29203
= 29726 29727
spec 29709 64 29710
spec 29728 29608 29729
subst 29680 29682 29618 29725 29730
refl 29676
law 29732
subst 29679 29675 29618 29731 29733
+ 29534 1
+ 17 29203
= 29735 29736
spec 28455 18839 28456
spec 29737 29609 29738
subst 29614 29676 29619 29734 29739
subst 29614 29619 29532 29674 29740
* 51 29191
* 29601 29191
+ 29742 29743
* 51 29534
* 29604 29534
+ 29745 29746
= 29747 1
+ 29191 29743
+ 29534 29746
= 29750 29735
= 29746 1
+ 21455 29135
+ 29485 29753
+ 21501 29157
+ 29487 29755
= 29756 1
+ 29132 29753
+ 64 29758
+ 29154 29755
+ 18837 29760
= 29761 22220
+ 29154 21530
+ 21501 29181
= 29763 29764
+ 29242 1
+ 5 29766
= 29245 29767
all 29768
spec 34 29132 4272
spec 29769 21455 29770
spec 29765 29135 29771
refl 29759
law 29773
subst 29762 29758 29608 29772 29774
spec 29490 29753 29491
subst 29757 29759 29609 29775 29776
* 18871 29191
+ 29495 29778
* 5 29534
* 21465 29534
+ 29780 29781
= 29782 1
+ 29485 29778
+ 29487 29781
= 29785 29488
= 29781 1
* 18871 5
* 18871 18839
+ 29788 29789
* 21465 17
* 21465 29153
+ 29791 29792
= 29793 1
+ 21455 29789
+ 21501 29792
= 29796 21530
= 29792 1
* 112 18839
* 1 29799
* 127 29153
* 5 29801
= 29802 59
= 29801 1
* 800 112
* 453 127
= 29806 22045
refl 29805
law 29808
subst 29807 800 18839 29506 29809
= 1 29806
* 453 1
* 127 744
= 29812 29813
spec 21952 17 21953
spec 29814 112 29815
subst 29811 29805 29799 29816 29809
subst 29804 29805 29354 29810 29817
subst 29804 29354 29134 29367 29818
refl 29800
law 29820
subst 29803 29799 29134 29819 29821
* 21465 1
* 5 21967
= 29823 29824
spec 85 112 22001
spec 29825 18839 29826
subst 29798 29800 29135 29822 29827
refl 29795
law 29829
subst 29797 29789 29135 29828 29830
+ 1 29792
= 29793 29832
= 29791 1
* 1 148
* 5 146
= 29836 59
spec 29504 5 29505
refl 29835
law 29839
subst 29837 148 21454 29838 29840
spec 29825 5 29826
subst 29834 29835 21455 29841 29842
refl 29790
law 29844
subst 29833 29788 21455 29843 29845
subst 29794 29795 29753 29831 29846
* 21465 25
+ 29791 29823
= 29848 29849
* 18832 8
* 18832 5
* 18832 1
+ 29852 29853
= 29851 29854
all 29855
spec 74 18871 4272
spec 29856 5 29857
spec 29850 18839 29858
subst 29787 29790 29753 29847 29859
refl 29784
law 29861
subst 29786 29778 29753 29860 29862
+ 1 29781
= 29782 29864
refl 29779
law 29866
subst 29865 29495 29485 29500 29867
subst 29783 29784 29754 29863 29868
* 29604 1
+ 59 29823
= 29870 29871
spec 79 18871 28620
spec 29872 29191 29873
subst 29752 29779 29754 29869 29874
subst 29752 29754 29609 29777 29875
refl 29749
law 29877
subst 29751 29743 29609 29876 29878
+ 1 29746
= 29747 29880
= 29745 1
* 51 18839
+ 291 29883
* 51 29153
+ 14144 29885
= 29886 1
+ 5 29883
+ 17 29885
= 29889 25
spec 56 18839 4272
refl 29888
law 29892
subst 29890 29883 18839 29891 29893
+ 1 29885
= 29886 29895
refl 29884
law 29897
subst 29896 291 5 22289 29898
subst 29887 29888 29191 29894 29899
* 51 25
+ 14144 55
= 29901 29902
spec 22122 5 22123
spec 29903 18839 29904
subst 29882 29884 29191 29900 29905
refl 29744
law 29907
subst 29881 29742 29191 29906 29908
subst 29748 29749 29610 29879 29909
* 29605 1
+ 55 29870
= 29911 29912
spec 20885 29601 20886
spec 29913 29191 29914
subst 29607 29744 29610 29910 29915
subst 29607 29610 29532 29741 29916
* 29602 890
* 29605 29128
= 29919 29911
refl 29918
law 29921
subst 29920 890 29191 29510 29922
* 1 29128
= 29129 29924
= 1092 1
+ 29601 51
+ 29604 51
= 29928 1
+ 51 18871
+ 1 29930
+ 5 231
= 29932 20526
spec 34 1 4272
spec 33 51 29934
spec 29933 18871 29935
+ 18871 51
+ 1 29937
+ 21465 51
+ 5 29939
= 29940 8
+ 21465 1
+ 1 21465
= 29942 29943
spec 15 18871 4272
spec 29944 51 29945
refl 29938
law 29947
subst 29941 29937 29930 29946 29948
+ 29604 1
+ 5 29942
= 29950 29951
spec 22 18871 28496
spec 29952 51 29953
subst 29929 29938 29931 29949 29954
subst 29929 29931 29602 29936 29955
s 29601
= 1 29928
+ 29601 0
s 29959
+ 29604 0
s 29961
= 29962 193
add0 29601
law 29964
refl 29960
law 29966
subst 29963 29959 29601 29965 29967
addS 29601 0
law 29969
subst 29929 29960 29957 29968 29970
refl 29927
law 29972
subst 29958 29927 29957 29971 29973
= 1092 193
= 995 1
* 29274 1
* 28682 5
= 29978 1
+ 55 744
+ 291 16144
= 29981 1
+ 1 744
+ 5 16144
= 29984 8
spec 29504 1 29505
refl 29983
law 29987
subst 29985 744 18871 29986 29988
+ 1 16144
= 29981 29990
refl 29980
law 29992
subst 29991 55 1 22667 29993
subst 29982 29983 29601 29989 29994
* 28682 1
+ 55 21967
= 29996 29997
spec 20885 112 20886
spec 29998 1 29999
subst 29979 29980 29601 29995 30000
= 995 64
refl 242
law 30003
subst 30002 237 29274 29478 30004
subst 29976 29977 29601 30001 30005
refl 889
law 30007
subst 29975 242 29601 30006 30008
subst 29926 29957 29927 29974 30009
subst 29926 29927 29602 29956 30010
refl 891
law 30012
subst 29925 889 29602 30011 30013
subst 29600 29918 29603 29923 30014
subst 29600 29603 29532 29917 30015
refl 892
law 30017
subst 29599 891 29532 30016 30018
subst 29131 29533 29141 29598 30019
subst 29131 29141 896 29528 30020
gen 30021
gen 30022
gen 30023
gen 30024
mp 901 29127 30025
intro 30026
imp 870 27939
all 30028
imp 30029 89
all 30030
imp 30031 89
imp 204 30032
all 30033
spec 30033 1 4272
spec 92 1 4272
mp 92 30035 30036
intro 30037
imp 241 27939
all 30039
imp 30040 89
all 30041
imp 30042 89
imp 826 30043
imp 30033 30044
all 30045
imp 309 879
all 30047
imp 30048 89
all 30049
imp 30050 89
imp 97 30051
ind 30033
* 6 112
s 30054
* 30055 1
* 257 0
s 30057
= 30056 30058
imp 30059 89
all 30060
imp 30061 89
imp 309 30062
all 30063
spec 30049 0 4272
spec 181 1 4272
imp 97 186
imp 712 30067
all 24870
spec 125 193 4272
spec 30069 0 30070
spec 30068 1 30071
mp 309 30072 4272
mp 97 30073 16572
mp 180 30066 30074
intro 30075
dne 30076
intro 30077
gen 30078
mp 30064 30065 30079
intro 30080
intro 30081
mp 30052 30053 30082
spec 27204 5 27205
mp 102 30084 27207
mp 826 30085 4272
mp 204 4272 30086
* 14374 17
s 30088
= 27949 30089
imp 30090 89
all 30091
imp 30092 89
imp 18271 30093
all 30094
imp 30095 89
all 30096
imp 30097 89
* 831 5
= 30099 28139
imp 30100 89
all 30101
imp 30102 89
imp 30103 89
all 30104
* 945 5
= 30106 28150
imp 30107 89
all 30108
imp 30109 89
imp 30110 89
all 30111
imp 30112 89
imp 1261 30113
imp 18065 30114
imp 26770 30115
imp 16221 30116
imp 26344 26808
imp 735 30118
all 30119
* 1111 5
s 28175
= 30121 30122
imp 30123 89
all 30124
imp 30125 89
imp 30126 89
all 30127
imp 30128 89
imp 826 30129
imp 16693 30130
imp 30120 30131
imp 16130 30132
all 30133
= 59 469
imp 30135 89
all 30136
imp 30137 89
imp 811 30138
imp 735 30139
all 30140
* 1143 5
* 26068 1
s 30143
= 30142 30144
imp 30145 89
all 30146
imp 30147 89
imp 30148 89
all 30149
imp 30150 89
imp 826 30151
imp 822 30152
imp 30141 30153
imp 16047 30154
all 30155
all 30156
spec 847 112 4272
spec 30157 17 30158
spec 30134 17 30159
spec 30117 5 30160
mp 448 30161 4272
mp 818 30162 4272
spec 92 17 4272
mp 18009 30163 30164
mp 1165 30165 4272
* 28279 17
s 30167
= 28307 30168
imp 30169 89
all 30170
imp 30171 89
imp 12112 30172
all 30173
imp 30174 89
all 30175
imp 30176 89
* 27002 1
* 27018 17
s 30179
= 30178 30180
imp 30181 89
all 30182
imp 30183 89
imp 2880 30184
all 30185
imp 30186 89
all 30187
imp 30188 89
* 127 30168
+ 30190 17
* 28279 30191
s 30192
= 28307 30193
imp 30194 89
all 30195
imp 30196 89
imp 12112 30197
all 30198
* 17 28139
+ 30200 1
spec 30187 30201 4272
* 1143 1
= 30203 5
imp 30204 89
all 30205
imp 30206 89
s 28380
* 27997 30208
* 112 30208
+ 30210 5
* 14374 30211
s 30212
= 1 30193
* 28279 1
s 30215
* 127 30216
+ 30217 1
* 28279 30218
s 30219
* 28281 30216
= 30220 30221
* 27018 1
s 30223
* 5 30224
+ 30225 1
* 27018 30226
s 30227
* 27018 5
s 30229
* 30230 30224
= 30228 30231
all 30232
spec 858 14374 4272
spec 30233 112 30234
spec 30222 5 30235
refl 30213
law 30237
subst 30214 30213 30209 30236 30238
imp 16951 89
* 28281 30168
= 28307 30241
imp 30242 89
all 30243
imp 30244 89
* 27018 316
s 30246
= 30203 30247
imp 30248 89
all 30249
imp 30250 89
* 30247 5
= 30203 30252
imp 30253 89
all 30254
imp 30255 89
imp 30251 30256
= 28231 17
imp 30258 89
all 30259
imp 30260 89
= 28231 69
imp 30262 89
all 30263
imp 30264 89
imp 30261 30265
all 30266
* 193 409
s 30268
spec 755 30269 4272
spec 30267 27997 30270
spec 30257 30208 30271
= 30178 30247
imp 30273 89
all 30274
imp 30275 89
imp 2562 30276
spec 30277 1 4272
spec 209 127 14684
spec 757 127 14686
mp 12112 30280 4272
mp 17470 30279 30281
mp 30240 30282 4272
mp 452 30278 30283
mp 28311 30272 30284
mp 30245 4272 30285
intro 30286
* 27018 112
s 30288
* 30247 30289
= 30178 30290
imp 30291 89
all 30292
imp 30293 89
subst 5346 1 127 4272 7792
* 3933 1
= 30296 5
imp 30297 89
all 30298
imp 30299 89
* 30208 27997
= 1 30241
* 28281 1
* 1 28281
= 30303 30304
spec 66 27997 4272
spec 30305 30208 30306
refl 30209
law 30308
subst 30302 30209 30301 30307 30309
* 26038 1
= 30311 30168
imp 30312 89
all 30313
imp 30314 89
= 30296 30289
imp 30316 89
all 30317
imp 30318 89
* 30289 5
= 30296 30320
imp 30321 89
all 30322
imp 30323 89
imp 30319 30324
* 369 1148
s 30326
* 30327 1
= 30328 17
imp 30329 89
all 30330
imp 30331 89
= 30328 69
imp 30333 89
all 30334
imp 30335 89
imp 30332 30336
all 30337
spec 755 26009 4272
spec 30338 30208 30339
spec 30325 27997 30340
* 26009 17
= 30342 30208
spec 30313 17 4272
mp 30343 30344 4272
intro 30345
mp 30315 30341 30346
subst 30300 30301 30209 30310 30347
subst 30294 127 1 30295 30348
mp 30245 4272 30349
intro 30350
mp 30240 30287 30351
intro 30352
dne 30353
subst 30207 30209 30213 30239 30354
intro 30355
gen 30356
mp 30199 30202 30357
intro 30358
mp 30189 4272 30359
intro 30360
gen 30361
mp 30102 4272 30362
intro 30363
dne 30364
mp 30177 4272 30365
intro 30366
gen 30367
mp 30105 30166 30368
intro 30369
dne 30370
mp 30098 4272 30371
intro 30372
gen 30373
mp 30031 30087 30374
intro 30375
dne 30376
intro 30377
intro 30378
gen 30379
mp 30046 30083 30380
mp 30034 30038 30381
intro 30382
intro 30383
gen 30384
gen 30385
mp 888 30027 30386
intro 30387
s 148
* 17 30389
+ 30390 5
* 112 30391
s 30392
= 30393 1
* 17 17
* 5 30395
* 1 30396
+ 22231 18837
+ 30397 30398
+ 51 30399
s 800
* 30401 30389
= 1 30402
= 30402 1
+ 51 18837
+ 51 22231
* 30405 30406
+ 51 18839
+ 51 21454
* 30408 30409
= 30410 1
+ 30397 18837
+ 30406 30412
* 5 29134
+ 30414 18839
+ 30409 30415
= 30416 1
+ 22231 30412
+ 51 30418
+ 21454 30415
+ 51 30420
= 30421 231
+ 30414 1
+ 21454 30423
+ 21454 1
+ 30414 30425
= 30424 30426
+ 21500 8
+ 21500 1
+ 5 30429
= 30428 30430
all 30431
spec 34 22231 4272
spec 30432 30397 30433
spec 30427 18837 30434
refl 30419
law 30436
subst 30422 30418 30399 30435 30437
+ 30409 1
+ 51 30425
= 30439 30440
spec 20528 22231 20529
spec 30441 30412 30442
subst 30417 30419 30400 30438 30443
* 51 30406
* 18837 30406
+ 30445 30446
* 51 30409
* 18839 30409
+ 30448 30449
= 30450 1
+ 30406 30446
+ 30409 30449
= 30453 30439
= 30449 1
+ 18837 30397
+ 18839 1
+ 1 18839
= 30457 30458
spec 15 18837 4272
spec 30459 30397 30460
* 18837 22231
+ 29424 30462
* 18839 51
* 18839 21454
+ 30464 30465
= 30466 1
+ 18837 30462
+ 18839 30465
= 30469 30457
= 30465 1
* 1 30395
* 5 30472
* 5 29133
* 17 30474
= 30475 1
* 64 30395
spec 22188 30395 22189
* 59 30395
* 69 29133
* 1 29133
= 30480 30481
refl 30479
law 30483
subst 30482 59 64 22234 30484
= 1 30480
spec 84 30395 22239
subst 30486 30479 30473 30487 30484
subst 30476 30479 30477 30485 30488
subst 30476 30477 30397 30478 30489
* 17 22231
* 5 30491
* 112 21454
* 17 30493
= 30494 70
= 30493 1
* 22231 17
* 21454 1
* 5 744
= 30498 30499
spec 85 17 22001
spec 30500 17 30501
* 70 17
* 148 112
= 30504 18871
spec 18894 1 18895
refl 30503
law 30507
subst 30505 70 22231 30506 30508
= 1 30504
spec 29364 1 29365
spec 18862 17 30511
subst 30510 30503 30491 30512 30508
subst 30496 30503 30497 30509 30513
subst 30496 30497 30472 30502 30514
refl 30492
law 30516
subst 30495 30491 30472 30515 30517
spec 18905 22231 18906
subst 30471 30492 30473 30518 30519
subst 30471 30473 30397 30490 30520
refl 30468
law 30522
subst 30470 30462 30397 30521 30523
+ 1 30465
= 30466 30525
spec 53 18837 4272
refl 30463
law 30528
subst 30526 29424 18837 30527 30529
subst 30467 30468 30456 30524 30530
* 18839 231
+ 30464 18903
= 30532 30533
* 29153 8
* 29153 5
+ 30536 29359
= 30535 30537
all 30538
spec 74 18837 4272
spec 30539 51 30540
spec 30534 22231 30541
subst 30455 30463 30456 30531 30542
subst 30455 30456 30412 30461 30543
refl 30452
law 30545
subst 30454 30446 30412 30544 30546
+ 1 30449
= 30450 30548
= 30448 1
* 51 51
* 51 22231
+ 30551 30552
* 51 21454
+ 30551 30554
= 30555 1
+ 51 30552
+ 51 30554
= 30558 231
spec 56 22231 4272
refl 30557
law 30561
subst 30559 30552 22231 30560 30562
+ 1 30554
= 30555 30564
spec 56 51 4272
refl 30553
law 30567
subst 30565 30551 51 30566 30568
subst 30556 30557 30406 30563 30569
* 51 231
+ 30551 55
= 30571 30572
spec 22122 51 22123
spec 30573 22231 30574
subst 30550 30553 30406 30570 30575
refl 30447
law 30577
subst 30549 30445 30406 30576 30578
subst 30451 30452 30413 30547 30579
* 30408 1
+ 55 18903
= 30581 30582
spec 20885 18837 20886
spec 30583 30406 30584
subst 30411 30447 30413 30580 30585
subst 30411 30413 30400 30444 30586
* 30405 849
* 30408 30389
= 30589 30581
= 30389 1
+ 22231 51
+ 1 21454
= 30425 30593
spec 15 22231 4272
spec 30594 51 30595
s 22231
+ 21454 51
= 1 30598
= 30598 1
+ 22231 0
s 30601
+ 21454 0
s 30603
= 30604 193
add0 22231
law 30606
refl 30602
law 30608
subst 30605 30601 22231 30607 30609
addS 22231 0
law 30611
subst 30600 30602 30597 30610 30612
refl 30592
law 30614
subst 30599 30592 30597 30613 30615
= 30389 193
refl 849
law 30618
subst 30617 70 22231 30506 30619
subst 30591 30597 30592 30616 30620
subst 30591 30592 30406 30596 30621
refl 30588
law 30623
subst 30590 849 30406 30622 30624
* 1 30389
= 30402 30626
= 30401 1
+ 18837 51
spec 30459 51 30460
s 18837
+ 18839 51
= 1 30632
= 30632 1
+ 18837 0
s 30635
+ 18839 0
s 30637
= 30638 193
add0 18837
law 30640
refl 30636
law 30642
subst 30639 30635 18837 30641 30643
addS 18837 0
law 30645
subst 30634 30636 30631 30644 30646
refl 30629
law 30648
subst 30633 30629 30631 30647 30649
= 30401 193
refl 854
law 30652
subst 30651 69 18837 18896 30653
subst 30628 30631 30629 30650 30654
subst 30628 30629 30405 30630 30655
refl 855
law 30657
subst 30627 854 30405 30656 30658
subst 30404 30588 30407 30625 30659
subst 30404 30407 30400 30587 30660
subst 30403 855 30400 30661 30658
+ 30399 51
+ 21454 18839
+ 30414 30664
+ 30665 51
= 30666 1
+ 51 30398
+ 30397 30668
+ 30414 231
+ 51 30423
= 30670 30671
* 17 29156
+ 30673 8
+ 30673 1
+ 5 30675
= 30674 30676
all 30677
spec 34 30397 4272
spec 30678 51 30679
spec 30672 30398 30680
+ 30398 51
+ 30397 30682
+ 30664 51
+ 30414 30684
= 30685 30423
= 30684 1
+ 22231 30405
+ 21454 231
= 30689 30440
spec 30432 51 30433
spec 30690 18837 30691
+ 22231 30629
+ 21454 30632
= 30694 30425
refl 30693
law 30696
subst 30695 30629 30405 30630 30697
+ 30664 1
+ 21454 30457
= 30699 30700
+ 21500 5
+ 30702 1
= 30703 30428
all 30704
spec 23 22231 4272
spec 30705 18837 30706
spec 30701 51 30707
subst 30687 30693 30688 30698 30708
subst 30687 30688 30668 30692 30709
refl 30683
law 30711
subst 30686 30682 30668 30710 30712
+ 30665 1
+ 30414 30699
= 30714 30715
+ 30673 5
+ 30717 1
= 30718 30674
all 30719
spec 23 30397 4272
spec 30720 30398 30721
spec 30716 51 30722
subst 30667 30683 30669 30713 30723
subst 30667 30669 30400 30681 30724
s 30399
= 1 30666
+ 30399 0
s 30728
+ 30665 0
s 30730
= 30731 193
add0 30399
law 30733
refl 30729
law 30735
subst 30732 30728 30399 30734 30736
addS 30399 0
law 30738
subst 30667 30729 30726 30737 30739
refl 30663
law 30741
subst 30727 30663 30726 30740 30742
= 30393 193
= 30392 1
* 1 18837
+ 30746 5
+ 1 30747
* 17 30748
* 5 18839
+ 30750 17
+ 5 30751
* 112 30752
= 30753 1
* 17 30747
+ 70 30755
* 112 30751
+ 148 30757
= 30758 1
+ 22231 30755
+ 21454 30757
= 30761 30425
= 30757 1
* 17 30746
+ 30764 69
* 112 30750
+ 30766 800
= 30767 1
+ 30397 69
+ 30414 800
= 30770 30423
refl 30769
law 30772
subst 30771 69 18837 18896 30773
+ 1 800
= 30767 30775
= 30766 1
* 17 18837
* 1 30778
* 5 29799
= 30780 59
= 29799 1
* 18837 17
spec 18905 17 18906
* 69 17
= 29805 18871
refl 30785
law 30787
subst 30786 69 18837 18896 30788
= 1 29805
* 112 70
= 16266 30791
spec 29364 5 29365
spec 30792 17 30793
subst 30790 30785 30778 30794 30788
subst 30782 30785 30783 30789 30795
subst 30782 30783 30396 30784 30796
refl 30779
law 30798
subst 30781 30778 30396 30797 30799
* 22231 18837
spec 30500 18837 30501
* 70 18837
* 148 18839
= 30804 29132
refl 30803
law 30806
subst 30805 70 22231 30506 30807
= 1 30804
spec 18862 18837 30511
subst 30809 30803 30764 30810 30807
subst 30777 30803 30801 30808 30811
subst 30777 30801 30779 30802 30812
subst 30777 30779 30397 30800 30813
refl 30765
law 30815
subst 30776 30764 30397 30814 30816
subst 30768 30769 30412 30774 30817
+ 30750 1
* 112 30819
+ 30766 744
= 30820 30821
spec 29332 30746 29333
spec 30822 5 30823
subst 30763 30765 30412 30818 30824
refl 30760
law 30826
subst 30762 30755 30412 30825 30827
+ 1 30757
= 30758 30829
refl 30756
law 30831
subst 30830 70 22231 30506 30832
subst 30759 30760 30418 30828 30833
spec 29332 1 29333
spec 22648 30747 30835
subst 30754 30756 30418 30834 30836
subst 30754 30418 30399 30435 30837
= 30392 744
= 30391 1
+ 30747 1
+ 30751 5
= 30842 1
+ 30746 13
+ 30750 8
+ 5 30819
= 30845 30846
* 17 29153
+ 30848 8
+ 30848 1
+ 5 30850
= 30849 30851
all 30852
spec 34 30746 4272
spec 30853 1 30854
spec 30847 5 30855
+ 30746 8
+ 30750 18
= 30858 30819
refl 30857
law 30860
subst 30859 8 13 28735 30861
+ 30751 1
+ 30750 25
= 30863 30864
+ 30848 5
+ 30866 1
= 30867 30849
all 30868
spec 23 30746 4272
spec 30869 5 30870
spec 30865 1 30871
subst 30843 30857 30844 30862 30872
subst 30843 30844 30748 30856 30873
= 30391 13
= 30390 1
* 5 30406
* 17 30409
= 30878 1
+ 5 30746
spec 27912 30746 27913
* 5 22231
+ 18708 30882
* 17 21454
+ 28549 30884
= 30885 1
+ 5 30882
+ 17 30884
= 30888 25
= 30884 1
* 64 17
spec 22188 17 22189
* 59 17
* 69 112
= 30894 18871
refl 30893
law 30896
subst 30895 59 64 22234 30897
= 1 30894
spec 84 17 22239
subst 30899 30893 30882 30900 30897
subst 30890 30893 30891 30898 30901
subst 30890 30891 30746 30892 30902
refl 30887
law 30904
subst 30889 30882 30746 30903 30905
+ 1 30884
= 30885 30907
refl 30883
law 30909
subst 30908 18708 5 28567 30910
subst 30886 30887 30880 30906 30911
spec 28574 22231 28575
subst 30879 30883 30880 30912 30913
subst 30879 30880 30747 30881 30914
= 30390 70
refl 850
law 30917
subst 30916 849 30406 30622 30918
subst 30876 30877 30747 30915 30919
refl 851
law 30921
subst 30875 850 30747 30920 30922
subst 30840 30841 30748 30874 30923
refl 852
law 30925
subst 30839 851 30748 30924 30926
subst 30745 30749 30399 30838 30927
refl 853
law 30929
subst 30744 852 30399 30928 30930
subst 30394 30726 30663 30743 30931
subst 30394 30663 30400 30725 30932
subst 30394 30400 855 30662 30933
gen 30934
gen 30935
gen 30936
mp 859 30388 30937
intro 30938
* 14171 5
* 26009 1
s 30941
= 30940 30942
imp 30943 89
all 30944
imp 30945 89
imp 30946 89
all 30947
imp 30948 89
= 58 316
imp 30950 89
all 30951
spec 26769 193 4272
spec 235 1 4272
mp 235 30953 30954
imp 1062 186
imp 26645 30956
spec 30069 17 30070
spec 30957 112 30958
+ 193 5
= 30960 17
spec 868 5 4272
+ 6 17
= 30963 1
+ 51 13
+ 168 5
= 1 30966
= 30966 1
+ 51 17
+ 30969 5
= 30970 1
+ 51 18
= 30972 231
refl 20526
law 30974
subst 30973 8 13 28735 30975
+ 30969 1
+ 51 25
= 30977 30978
spec 20528 5 20529
spec 30979 1 30980
subst 30971 20526 30965 30976 30981
= 30966 13
= 168 1
+ 5 51
spec 27912 51 27913
+ 17 51
= 1 30987
= 30987 1
s 18477
s 18479
= 30991 193
refl 30990
law 30993
subst 30992 18477 5 18703 30994
addS 5 0
law 30996
subst 30989 30990 6 30995 30997
refl 30985
law 30999
subst 30988 30985 6 30998 31000
subst 30984 30985 20524 30986 31001
refl 7
law 31003
subst 30983 6 20524 31002 31004
subst 30968 20525 30965 30982 31005
subst 30967 7 30965 31006 31004
+ 231 5
spec 20528 1 20529
spec 20527 5 31009
= 30963 42
= 6 1
+ 1 51
spec 15 1 4272
spec 14 51 31014
= 1 30985
= 30985 1
+ 1 0
s 31018
= 30990 193
add0 1
law 31021
refl 31019
law 31023
subst 31020 31018 1 31022 31024
addS 1 0
law 31026
subst 31017 31019 193 31025 31027
refl 31013
law 31029
subst 31016 31013 193 31028 31030
subst 31012 31013 231 31015 31031
refl 30960
law 31033
subst 31011 193 231 31032 31034
subst 30964 31008 30965 31010 31035
subst 30964 30965 7 31007 31036
subst 30964 7 17 4272 31037
mp 30961 30962 31038
intro 31039
mp 870 30959 31040
mp 2101 31041 4272
mp 1261 30955 31042
* 14536 5
s 30311
= 31044 31045
imp 31046 89
all 31047
imp 31048 89
imp 31049 89
all 31050
imp 31051 89
* 14171 1
* 14170 14170
* 14170 31054
s 31055
= 31053 31056
imp 31057 89
all 31058
= 231 14170
imp 31060 89
all 31061
imp 31062 89
spec 798 827 4272
spec 19598 316 19599
mp 19588 31065 19601
mp 16130 31066 4272
mp 31063 31064 31067
* 491 469
s 31069
* 31070 5
s 30296
= 31071 31072
imp 31073 89
all 31074
imp 31075 89
imp 31076 89
all 31077
imp 31078 89
* 522 17
* 522 14535
* 31080 31081
+ 31082 5
* 14536 31083
= 31084 31045
imp 31085 89
all 31086
imp 31087 89
* 237 14170
* 23523 31089
+ 31090 1
spec 31077 31091 4272
* 14171 31091
* 26009 31090
s 31094
= 31093 31095
spec 31086 31090 4272
= 31084 1
* 14171 31090
+ 31099 31053
* 14536 31082
+ 31101 31044
= 31102 1
+ 31099 31056
* 14535 14535
* 14535 31105
s 31106
+ 31101 31107
= 31108 1
* 944 31090
s 31110
+ 31099 31111
* 14211 31082
s 31113
+ 31101 31114
= 31115 1
+ 14171 944
* 31117 31090
s 31118
+ 14536 14211
* 31120 31082
s 31121
* 1 31082
s 31123
= 31122 31124
= 1 26038
= 26038 1
+ 237 168
* 31128 409
s 31129
+ 522 237
* 31131 368
s 31132
= 31133 1
+ 14170 944
s 31135
= 1 31120
+ 14536 1
+ 14535 1
s 31139
= 31138 31140
spec 11 14170 4272
spec 31141 944 31142
refl 31117
law 31144
subst 31137 31117 31136 31143 31145
= 31133 193
* 31131 1
+ 998 242
= 31148 31149
+ 491 5
* 31151 1
+ 19727 59
= 31152 31153
all 31154
spec 80 237 4272
spec 31155 168 31156
spec 31150 409 31157
refl 31130
law 31159
subst 31147 31129 31135 31158 31160
subst 31134 31136 31117 31146 31161
s 19432
= 26038 31163
s 1806
= 1 31131
addS 237 17
law 31167
refl 31128
law 31169
subst 31166 31128 31165 31168 31170
= 491 193
+ 522 112
= 1 31173
refl 1806
law 31175
subst 31174 1806 127 4272 31176
refl 522
law 31178
subst 31172 127 1806 31177 31179
subst 28703 31165 31128 31171 31180
refl 26009
law 31182
subst 31164 522 31128 31181 31183
subst 31127 31130 31117 31162 31184
subst 31126 26009 31117 31185 31183
refl 31119
law 31187
subst 31125 31117 26009 31186 31188
+ 31099 31110
s 31190
+ 31101 31113
s 31192
= 31193 193
= 1 31121
* 31120 1
* 14536 1
* 14211 1
+ 31197 31198
= 31196 31199
+ 31070 5
* 31201 1
* 31070 1
+ 31203 59
= 31202 31204
all 31205
spec 80 14171 4272
spec 31206 944 31207
spec 31200 31090 31208
refl 31118
law 31210
subst 31195 31118 31190 31209 31211
refl 31191
law 31213
subst 31194 31190 31118 31212 31214
addS 31099 31110
law 31216
subst 31116 31191 31119 31215 31217
subst 31116 31119 31095 31189 31218
+ 31101 193
= 31108 31220
= 1 31113
= 31113 1
* 168 23523
* 409 31089
* 31224 31225
* 368 31081
* 1 31227
= 31228 31106
* 237 31080
= 1 31230
= 31230 1
* 237 345
* 522 25303
= 31234 998
refl 31233
law 31236
subst 31235 345 409 4272 31237
+ 30750 21454
+ 18837 31239
+ 5 31240
= 1 31234
= 31234 1
+ 5 18837
* 29274 31244
* 28682 29136
= 31246 1
+ 31244 31239
+ 29136 1
+ 17 30457
= 31249 31250
spec 28455 18837 28456
spec 31251 31239 31252
* 51 31244
* 112 31244
+ 31254 31255
* 51 29136
* 127 29136
+ 31257 31258
= 31259 1
+ 31244 31255
+ 29136 31258
= 31262 31249
= 31258 1
+ 21454 30750
+ 1 21500
= 30429 31266
spec 15 21454 4272
spec 31267 30750 31268
* 112 18837
+ 148 31270
* 127 18839
+ 146 31272
= 31273 1
+ 21454 31270
+ 21500 31272
= 31276 30429
= 31272 1
* 5 800
* 17 453
= 31280 70
refl 31279
law 31282
subst 31281 800 18839 29506 31283
* 21454 17
* 21500 1
* 17 21967
= 31286 31287
spec 18863 112 18864
spec 31288 17 31289
* 148 17
* 146 112
= 31292 18871
refl 31291
law 31294
subst 31293 148 21454 29838 31295
= 1 31292
* 146 1
* 127 70
= 31298 31299
spec 21952 5 21953
spec 31300 17 31301
subst 31297 31291 31270 31302 31295
subst 31278 31291 31285 31296 31303
subst 31278 31285 31279 31290 31304
subst 31278 31279 30750 31284 31305
refl 31275
law 31307
subst 31277 31270 30750 31306 31308
+ 1 31272
= 31273 31310
refl 31271
law 31312
subst 31311 148 21454 29838 31313
subst 31274 31275 31265 31309 31314
* 127 25
+ 146 21967
= 31316 31317
* 316 8
+ 18867 22004
= 31319 31320
all 31321
spec 74 112 4272
spec 31322 5 31323
spec 31318 18837 31324
subst 31264 31271 31265 31315 31325
subst 31264 31265 31239 31269 31326
refl 31261
law 31328
subst 31263 31255 31239 31327 31329
+ 1 31258
= 31259 31331
= 31257 1
* 51 18837
+ 291 31334
+ 14144 29883
= 31336 1
+ 5 31334
+ 17 29883
= 31339 25
spec 56 18837 4272
refl 31338
law 31342
subst 31340 31334 18837 31341 31343
+ 1 29883
= 31336 31345
refl 31335
law 31347
subst 31346 291 5 22289 31348
subst 31337 31338 31244 31344 31349
spec 29903 18837 29904
subst 31333 31335 31244 31350 31351
refl 31256
law 31353
subst 31332 31254 31244 31352 31354
subst 31260 31261 31248 31330 31355
spec 29998 31244 29999
subst 31247 31256 31248 31356 31357
subst 31247 31248 31241 31253 31358
* 29274 345
* 28682 25303
= 31361 29996
= 25303 1
* 30969 5
* 29274 17
= 31365 1
+ 291 69
+ 14144 800
= 31368 1
+ 5 69
+ 17 800
= 31371 25
refl 31370
law 31373
subst 31372 69 18837 18896 31374
= 31368 30775
refl 31367
law 31377
subst 31376 291 5 22289 31378
subst 31369 31370 31244 31375 31379
= 29977 29980
spec 20885 17 20886
spec 31381 5 31382
subst 31366 31367 31244 31380 31383
= 25303 22231
= 237 1
spec 26460 51 26461
= 1 29461
= 29461 1
= 29465 193
add0 17
law 31391
refl 30991
law 31393
subst 31390 18479 17 31392 31394
addS 17 0
law 31396
subst 31389 30991 168 31395 31397
refl 30987
law 31399
subst 31388 30987 168 31398 31400
subst 31386 30987 30969 31387 31401
refl 345
law 31403
subst 31385 168 30969 31402 31404
subst 31363 31364 31244 31384 31405
refl 31360
law 31407
subst 31362 345 31244 31406 31408
* 1 25303
= 31234 31410
subst 31411 237 29274 29478 31237
subst 31243 31360 31245 31409 31412
subst 31243 31245 31241 31359 31413
subst 31242 31233 31241 31414 31237
+ 5 21454
* 30969 31416
+ 17 21500
* 29274 31418
= 31419 1
+ 18837 30750
+ 31416 31421
+ 18839 30848
+ 31418 31423
= 31424 1
+ 21454 31421
+ 5 31426
+ 21500 31423
+ 17 31428
= 31429 25
= 31428 1
+ 18837 31265
+ 21500 30848
+ 18839 31433
= 31434 30457
refl 31432
law 31436
subst 31435 31265 31239 31269 31437
+ 21500 30457
+ 18839 30429
= 31439 31440
+ 21456 8
+ 21456 1
+ 5 31443
= 31442 31444
all 31445
spec 34 21454 4272
spec 31446 18837 31447
spec 31441 30750 31448
subst 31431 31432 31240 31438 31449
refl 31427
law 31451
subst 31430 31426 31240 31450 31452
+ 31418 1
+ 17 30429
= 31454 31455
spec 28455 21454 28456
spec 31456 31421 31457
subst 31425 31427 31241 31453 31458
* 51 31416
* 17 31416
+ 31460 31461
* 51 31418
* 112 31418
+ 31463 31464
= 31465 1
+ 31416 31461
+ 31418 31464
= 31468 31454
= 31464 1
+ 69 30884
* 112 21500
+ 800 31472
= 31473 1
+ 18837 30884
+ 18839 31472
= 31476 30457
= 31472 1
* 18837 112
spec 18905 112 18906
* 800 127
= 31481 22045
refl 30894
law 31483
subst 31482 69 18837 18896 31484
= 1 31481
spec 30792 112 30793
subst 31486 30894 30884 31487 31484
subst 31478 30894 31479 31485 31488
subst 31478 31479 30750 31480 31489
refl 31475
law 31491
subst 31477 30884 30750 31490 31492
+ 1 31472
= 31473 31494
refl 31471
law 31496
subst 31495 69 18837 18896 31497
subst 31474 31475 31421 31493 31498
* 112 25
+ 800 744
= 31500 31501
spec 29332 5 29333
spec 31502 21454 31503
subst 31470 31471 31421 31499 31504
refl 31467
law 31506
subst 31469 31461 31421 31505 31507
+ 1 31464
= 31465 31509
= 31463 1
+ 291 30554
* 51 21500
+ 14144 31513
= 31514 1
+ 5 30554
+ 17 31513
= 31517 25
spec 56 21454 4272
refl 31516
law 31520
subst 31518 30554 21454 31519 31521
+ 1 31513
= 31514 31523
refl 31512
law 31525
subst 31524 291 5 22289 31526
subst 31515 31516 31416 31522 31527
spec 29903 21454 29904
subst 31511 31512 31416 31528 31529
refl 31462
law 31531
subst 31510 31460 31416 31530 31532
subst 31466 31467 31422 31508 31533
spec 31381 31416 31382
subst 31420 31462 31422 31534 31535
subst 31420 31422 31241 31459 31536
* 30969 23523
* 29274 31080
= 31539 29977
= 31080 1
* 29274 5
* 28682 17
= 31543 1
+ 291 148
+ 14144 146
= 31546 1
+ 5 148
+ 17 146
= 31549 25
refl 31548
law 31551
subst 31550 148 21454 29838 31552
+ 1 146
= 31546 31554
refl 31545
law 31556
subst 31555 291 5 22289 31557
subst 31547 31548 31416 31553 31558
spec 29998 5 29999
subst 31544 31545 31416 31559 31560
= 31080 22231
refl 23523
law 31563
subst 31562 237 29274 29478 31564
subst 31541 31542 31416 31561 31565
refl 31538
law 31567
subst 31540 23523 31416 31566 31568
* 1 31080
= 31230 31570
refl 31224
law 31572
subst 31571 168 30969 31402 31573
subst 31232 31538 31417 31569 31574
subst 31232 31417 31241 31537 31575
subst 31232 31241 31233 31415 31576
subst 31232 31233 14170 31238 31577
subst 31231 31224 14170 31578 31573
* 14535 1
= 31580 31106
= 1 31227
= 31227 1
* 409 237
* 31584 14170
* 368 522
* 31586 14535
* 1 14535
= 31587 31588
spec 19445 237 19446
refl 31585
law 31591
subst 31589 31584 14170 31590 31592
= 1 31587
* 31586 1
* 368 998
= 31595 31596
spec 19476 237 19477
spec 31597 14170 31598
subst 31594 31585 31225 31599 31592
subst 31583 31585 31054 31593 31600
refl 31225
law 31602
subst 31582 31225 31054 31601 31603
refl 31055
law 31605
subst 31581 31054 31225 31604 31606
subst 31229 14170 31224 31579 31607
* 31080 1
* 14211 31609
* 31230 18819
= 31610 31611
* 25993 59
* 995 22502
= 31613 31614
all 31615
* 4207 59
* 1727 70
= 31617 31618
all 31619
all 31620
spec 806 168 4272
spec 31621 409 31622
spec 31616 23523 31623
spec 31612 31089 31624
subst 31223 31226 31055 31608 31625
refl 31110
law 31627
subst 31222 31110 31055 31626 31628
refl 31104
law 31630
subst 31221 31055 31110 31629 31631
subst 31109 31112 31095 31219 31632
+ 31101 1
= 31102 31634
refl 31100
law 31636
subst 31635 31053 31056 4272 31637
subst 31103 31104 31095 31633 31638
+ 31082 1
* 14536 31640
+ 31101 31197
= 31641 31642
* 31070 8
+ 31071 31203
= 31644 31645
all 31646
spec 74 14171 4272
spec 31647 31090 31648
spec 31643 1 31649
subst 31098 31100 31095 31639 31650
mp 31096 31097 31651
intro 31652
mp 31088 31092 31653
intro 31654
mp 31079 4272 31655
intro 31656
gen 31657
mp 31059 31068 31658
intro 31659
dne 31660
mp 31052 4272 31661
intro 31662
gen 31663
mp 30952 31043 31664
intro 31665
dne 31666
mp 30949 4272 31667
intro 31668
gen 31669
mp 825 4272 31670
intro 31671
dne 31672
intro 31673
intro 31674
intro 31675
intro 31676
gen 31677
gen 31678
gen 31679
gen 31680
mp 848 30939 31681
intro 31682
* 453 69
= 31684 1
* 112 83
* 112 69
* 127 31687
= 31688 1
* 112 22187
* 146 148
= 1 31691
spec 31300 70 31301
refl 802
law 31694
subst 31692 802 31690 31693 31695
= 31688 21967
= 31687 1
* 17 148
= 1 31699
= 31699 1
= 31699 70
refl 22187
law 31703
subst 31702 70 22231 30506 31704
subst 31701 30882 30746 30903 31705
subst 31700 22187 30746 31706 31704
* 17 64
= 31270 1
* 1 69
= 31279 59
refl 31710
law 31712
subst 31711 69 18837 18896 31713
* 22231 5
spec 30500 5 30501
* 70 5
= 31291 22231
refl 31717
law 31719
subst 31718 70 22231 30506 31720
= 1 31291
spec 18862 5 30511
subst 31722 31717 31708 31723 31720
subst 31709 31717 31715 31721 31724
subst 31709 31715 31710 31716 31725
subst 31709 31710 30746 31714 31726
= 31687 744
refl 83
law 31729
subst 31728 59 64 22234 31730
subst 31698 31708 30746 31727 31731
subst 31698 30746 22187 31707 31732
refl 31686
law 31734
subst 31697 83 22187 31733 31735
subst 31689 31690 802 31696 31736
spec 29814 59 29815
subst 31685 31686 802 31737 31738
gen 31739
gen 31740
gen 31741
gen 31742
mp 807 31683 31743
intro 31744
* 17 30395
s 31746
= 1754 31747
imp 31748 89
all 31749
imp 31750 89
s 59
* 6 31752
= 31753 793
spec 31749 31752 4272
s 64
* 193 31756
* 1 1
* 1 31758
s 31759
= 31757 31760
* 6 5
s 31762
* 25671 31763
= 31764 1
+ 31758 31759
+ 31758 31766
+ 31758 31767
+ 1 31768
+ 1 31769
+ 1 31770
+ 51 31771
+ 51 31772
* 193 193
* 193 31774
s 31775
* 6 6
* 6 31777
s 31778
= 1 31779
= 31779 1
+ 31772 51
+ 791 792
+ 791 31783
+ 791 31784
+ 5 31785
+ 5 31786
+ 5 31787
+ 51 31788
+ 31789 51
= 31790 1
+ 31771 51
+ 51 31792
+ 31788 51
+ 51 31794
= 31795 231
= 31794 1
+ 51 31770
+ 1 31798
spec 29933 31770 29935
+ 31770 51
+ 1 31801
+ 31787 51
+ 5 31803
= 31804 8
= 31803 1
+ 51 31769
+ 1 31807
spec 29933 31769 29935
+ 31769 51
+ 1 31810
+ 31786 51
+ 5 31812
= 31813 8
= 31812 1
+ 51 31768
+ 1 31816
spec 29933 31768 29935
+ 31768 51
+ 1 31819
+ 31785 51
+ 5 31821
= 31822 8
= 31821 1
+ 51 31767
+ 31758 31825
+ 791 231
+ 791 1
+ 51 31828
= 31827 31829
+ 30395 8
+ 30395 1
+ 5 31832
= 31831 31833
all 31834
spec 34 31758 4272
spec 31835 51 31836
spec 31830 31767 31837
+ 31767 51
+ 31758 31839
+ 31784 51
+ 791 31841
= 31842 31828
= 31841 1
+ 51 31766
+ 31758 31845
spec 31830 31766 31837
+ 31766 51
+ 31758 31848
+ 31783 51
+ 791 31850
= 31851 31828
= 31850 1
+ 51 31759
+ 31758 31854
spec 31830 31759 31837
+ 31759 51
+ 31758 31857
+ 792 51
+ 791 31859
= 31860 31828
+ 792 1
+ 1 792
= 31862 31863
spec 15 31759 4272
spec 31864 51 31865
refl 31858
law 31867
subst 31861 31857 31854 31866 31868
+ 31783 1
+ 791 31862
= 31870 31871
+ 30395 5
+ 31873 1
= 31874 31831
all 31875
spec 23 31758 4272
spec 31876 31759 31877
spec 31872 51 31878
subst 31853 31858 31855 31869 31879
subst 31853 31855 31845 31856 31880
refl 31849
law 31882
subst 31852 31848 31845 31881 31883
+ 31784 1
+ 791 31870
= 31885 31886
spec 31876 31766 31877
spec 31887 51 31888
subst 31844 31849 31846 31884 31889
subst 31844 31846 31825 31847 31890
refl 31840
law 31892
subst 31843 31839 31825 31891 31893
+ 31785 1
+ 791 31885
= 31895 31896
spec 31876 31767 31877
spec 31897 51 31898
subst 31824 31840 31826 31894 31899
subst 31824 31826 31816 31838 31900
refl 31820
law 31902
subst 31823 31819 31816 31901 31903
+ 31786 1
+ 5 31895
= 31905 31906
spec 22 31768 28496
spec 31907 51 31908
subst 31815 31820 31817 31904 31909
subst 31815 31817 31807 31818 31910
refl 31811
law 31912
subst 31814 31810 31807 31911 31913
+ 31787 1
+ 5 31905
= 31915 31916
spec 22 31769 28496
spec 31917 51 31918
subst 31806 31811 31808 31914 31919
subst 31806 31808 31798 31809 31920
refl 31802
law 31922
subst 31805 31801 31798 31921 31923
+ 31788 1
+ 5 31915
= 31925 31926
spec 22 31770 28496
spec 31927 51 31928
subst 31797 31802 31799 31924 31929
subst 31797 31799 31772 31800 31930
refl 31793
law 31932
subst 31796 31792 31772 31931 31933
+ 31789 1
+ 51 31925
= 31935 31936
spec 20528 31771 20529
spec 31937 51 31938
subst 31791 31793 31773 31934 31939
s 31772
= 1 31790
+ 31772 0
s 31943
+ 31789 0
s 31945
= 31946 193
add0 31772
law 31948
refl 31944
law 31950
subst 31947 31943 31772 31949 31951
addS 31772 0
law 31953
subst 31791 31944 31941 31952 31954
refl 31782
law 31956
subst 31942 31782 31941 31955 31957
= 31779 193
= 31778 1
+ 1 31758
+ 1 31961
+ 51 31962
* 231 31963
+ 5 791
+ 5 31965
+ 51 31966
* 20524 31967
= 31968 1
+ 1 31767
+ 31963 31970
+ 5 31784
+ 31967 31972
= 31973 1
+ 31962 31970
+ 51 31975
+ 31966 31972
+ 51 31977
= 31978 231
= 31977 1
+ 31961 31970
+ 1 31981
+ 31965 31972
+ 5 31983
= 31984 8
= 31983 1
+ 31758 31970
+ 1 31987
+ 791 31972
+ 5 31989
= 31990 8
+ 791 8
+ 5 31828
= 31992 31993
spec 31835 1 31836
spec 31994 31767 31995
refl 31988
law 31997
subst 31991 31987 31769 31996 31998
+ 31965 1
= 32000 31993
spec 22 31758 28496
spec 32001 31970 32002
subst 31986 31988 31770 31999 32003
refl 31982
law 32005
subst 31985 31981 31770 32004 32006
+ 31966 1
+ 5 32000
= 32008 32009
spec 22 31961 28496
spec 32010 31970 32011
subst 31980 31982 31771 32007 32012
refl 31976
law 32014
subst 31979 31975 31771 32013 32015
+ 31967 1
+ 51 32008
= 32017 32018
spec 20528 31962 20529
spec 32019 31970 32020
subst 31974 31976 31772 32016 32021
* 51 31963
* 1 31963
+ 32023 32024
* 51 31967
* 5 31967
+ 32026 32027
= 32028 1
+ 31963 32024
+ 31967 32027
= 32031 32017
= 32027 1
* 1 31962
+ 52 32034
* 5 31966
+ 18708 32036
= 32037 1
+ 1 32034
+ 5 32036
= 32040 8
= 32036 1
* 1 31961
+ 31758 32043
* 5 31965
+ 791 32045
= 32046 31828
* 5 8
+ 791 59
= 32048 32049
spec 73 1 28595
spec 32050 31758 32051
refl 32044
law 32053
subst 32047 32043 31766 32052 32054
spec 32050 31961 32051
subst 32042 32044 31767 32055 32056
refl 32039
law 32058
subst 32041 32034 31767 32057 32059
+ 1 32036
= 32037 32061
refl 32035
law 32063
subst 32062 52 1 18711 32064
subst 32038 32039 31970 32060 32065
spec 28609 31962 28610
subst 32033 32035 31970 32066 32067
refl 32030
law 32069
subst 32032 32024 31970 32068 32070
+ 1 32027
= 32028 32072
= 32026 1
* 51 31962
+ 30551 32075
* 51 31966
+ 30551 32077
= 32078 1
+ 51 32075
+ 51 32077
= 32081 231
= 32077 1
* 51 31961
+ 55 32084
* 51 31965
+ 291 32086
= 32087 1
+ 1 32084
+ 5 32086
= 32090 8
= 32086 1
* 51 31758
+ 55 32093
* 51 791
+ 291 32095
= 32096 1
+ 1 32093
+ 5 32095
= 32099 8
spec 56 31758 4272
refl 32098
law 32102
subst 32100 32093 31758 32101 32103
+ 1 32095
= 32096 32105
refl 32094
law 32107
subst 32106 55 1 22667 32108
subst 32097 32098 31961 32104 32109
spec 22122 1 22123
spec 22121 31758 32111
subst 32092 32094 31961 32110 32112
refl 32089
law 32114
subst 32091 32084 31961 32113 32115
+ 1 32086
= 32087 32117
refl 32085
law 32119
subst 32118 55 1 22667 32120
subst 32088 32089 31962 32116 32121
spec 22121 31961 32111
subst 32083 32085 31962 32122 32123
refl 32080
law 32125
subst 32082 32075 31962 32124 32126
+ 1 32077
= 32078 32128
refl 32076
law 32130
subst 32129 30551 51 30566 32131
subst 32079 32080 31963 32127 32132
spec 30573 31962 30574
subst 32074 32076 31963 32133 32134
refl 32025
law 32136
subst 32073 32023 31963 32135 32137
subst 32029 32030 31971 32071 32138
spec 20885 1 20886
spec 20884 31963 32140
subst 31969 32025 31971 32139 32141
subst 31969 31971 31772 32022 32142
* 231 31774
* 20524 31777
= 32145 20882
= 31777 1
* 231 231
* 20524 20524
= 32149 1
+ 231 31961
spec 20527 31961 31009
* 1 231
+ 30571 32153
* 51 20524
* 5 20524
+ 32155 32156
= 32157 1
+ 231 32153
+ 20524 32156
= 32160 20525
= 32156 1
+ 52 31758
+ 18708 791
+ 1 791
= 32164 32165
refl 32163
law 32167
subst 32166 52 1 18711 32168
spec 28609 1 28610
subst 32162 32163 31961 32169 32170
refl 32159
law 32172
subst 32161 32153 31961 32171 32173
+ 1 32156
= 32157 32175
= 32155 1
+ 30551 291
= 32178 1
+ 51 55
+ 51 291
= 32181 231
refl 32180
law 32183
subst 32182 55 1 22667 32184
+ 1 291
= 32178 32186
refl 30572
law 32188
subst 32187 30551 51 30566 32189
subst 32179 32180 231 32185 32190
spec 30573 1 30574
subst 32177 30572 231 32191 32192
refl 32154
law 32194
subst 32176 30571 231 32193 32195
subst 32158 32159 32151 32174 32196
spec 20884 231 32140
subst 32150 32154 32151 32197 32198
subst 32150 32151 31963 32152 32199
* 231 193
* 20524 6
= 32202 20882
refl 32201
law 32204
subst 32203 193 231 31032 32205
* 1 6
= 31777 32207
refl 31774
law 32209
subst 32208 193 231 31032 32210
subst 32147 32201 32148 32206 32211
subst 32147 32148 31963 32200 32212
refl 32144
law 32214
subst 32146 31774 31963 32213 32215
* 1 31777
= 31778 32217
refl 31775
law 32219
subst 32218 193 231 31032 32220
subst 31960 32144 31964 32216 32221
subst 31960 31964 31772 32143 32222
refl 31776
law 32224
subst 31959 31775 31772 32223 32225
subst 31781 31941 31782 31958 32226
subst 31781 31782 31773 31940 32227
subst 31780 31776 31773 32228 32225
+ 51 231
+ 51 31961
* 32230 32231
+ 51 20524
+ 51 31965
* 32233 32234
= 32235 1
+ 1 31970
+ 51 32237
+ 32231 32238
+ 5 31972
+ 51 32240
+ 32234 32241
= 32242 1
+ 31961 32238
+ 51 32244
+ 31965 32241
+ 51 32246
= 32247 231
= 32246 1
+ 31758 32238
+ 1 32250
+ 791 32241
+ 5 32252
= 32253 8
= 32252 1
+ 31758 32237
+ 51 32256
+ 791 32240
+ 51 32258
= 32259 231
= 32258 1
spec 31994 31970 31995
subst 32261 31988 31770 31999 32262
refl 32257
law 32264
subst 32260 32256 31770 32263 32265
spec 31830 32237 31837
subst 32255 32257 31798 32266 32267
refl 32251
law 32269
subst 32254 32250 31798 32268 32270
spec 32001 32238 32002
subst 32249 32251 31799 32271 32272
subst 32249 31799 31772 31800 32273
refl 32245
law 32275
subst 32248 32244 31772 32274 32276
+ 32234 1
+ 51 32000
= 32278 32279
spec 20528 31961 20529
spec 32280 32238 32281
subst 32243 32245 31773 32277 32282
* 51 32231
* 231 32231
+ 32284 32285
* 51 32234
* 20524 32234
+ 32287 32288
= 32289 1
+ 32231 32285
+ 32234 32288
= 32292 32278
= 32288 1
+ 1 31766
+ 32231 32295
+ 5 31783
+ 32234 32297
= 32298 1
+ 31961 32295
+ 51 32300
+ 31965 32297
+ 51 32302
= 32303 231
= 32302 1
+ 31758 32295
+ 1 32306
+ 791 32297
+ 5 32308
= 32309 8
spec 31994 31766 31995
refl 32307
law 32312
subst 32310 32306 31970 32311 32313
spec 32001 32295 32002
subst 32305 32307 32237 32314 32315
refl 32301
law 32317
subst 32304 32300 32237 32316 32318
spec 32280 32295 32281
subst 32299 32301 32238 32319 32320
* 1 32231
+ 32284 32322
* 5 32234
+ 32287 32324
= 32325 1
+ 32231 32322
+ 32234 32324
= 32328 32278
= 32324 1
+ 52 32043
+ 18708 32045
= 32332 1
+ 1 32043
+ 5 32045
= 32335 8
refl 32334
law 32337
subst 32336 32043 31766 32052 32338
+ 1 32045
= 32332 32340
refl 32331
law 32342
subst 32341 52 1 18711 32343
subst 32333 32334 32295 32339 32344
spec 28609 31961 28610
subst 32330 32331 32295 32345 32346
refl 32327
law 32348
subst 32329 32322 32295 32347 32349
+ 1 32324
= 32325 32351
= 32287 1
+ 30551 32084
+ 30551 32086
= 32355 1
+ 51 32084
+ 51 32086
= 32358 231
refl 32357
law 32360
subst 32359 32084 31961 32113 32361
= 32355 32117
refl 32354
law 32364
subst 32363 30551 51 30566 32365
subst 32356 32357 32231 32362 32366
spec 30573 31961 30574
subst 32353 32354 32231 32367 32368
refl 32323
law 32370
subst 32352 32284 32231 32369 32371
subst 32326 32327 32296 32350 32372
spec 20884 32231 32140
subst 32294 32323 32296 32373 32374
subst 32294 32296 32238 32321 32375
refl 32291
law 32377
subst 32293 32285 32238 32376 32378
+ 1 32288
= 32289 32380
refl 32286
law 32382
subst 32381 32284 32231 32369 32383
subst 32290 32291 32239 32379 32384
* 32233 1
+ 55 20882
= 32386 32387
spec 20885 231 20886
spec 32388 32231 32389
subst 32236 32286 32239 32385 32390
subst 32236 32239 31773 32283 32391
* 193 1
s 32393
* 32230 32394
* 32233 31763
= 32396 32386
= 31763 1
+ 31961 51
+ 31965 51
= 32400 1
+ 51 31758
+ 1 32402
spec 29933 31758 29935
+ 31758 51
+ 1 32405
+ 791 51
+ 5 32407
= 32408 8
= 31828 32165
spec 15 31758 4272
spec 32410 51 32411
refl 32406
law 32413
subst 32409 32405 32402 32412 32414
spec 32001 51 32002
subst 32401 32406 32403 32415 32416
subst 32401 32403 32231 32404 32417
s 31961
= 1 32400
+ 31961 0
s 32421
+ 31965 0
s 32423
= 32424 193
add0 31961
law 32426
refl 32422
law 32428
subst 32425 32421 31961 32427 32429
addS 31961 0
law 32431
subst 32401 32422 32419 32430 32432
refl 32399
law 32434
subst 32420 32399 32419 32433 32435
= 31763 193
= 31762 1
* 231 1
* 20524 5
= 32440 1
+ 55 31758
+ 291 791
= 32443 32165
refl 32442
law 32445
subst 32444 55 1 22667 32446
spec 20884 1 32140
subst 32441 32442 31961 32447 32448
= 31762 64
refl 32393
law 32451
subst 32450 193 231 31032 32452
subst 32438 32439 31961 32449 32453
refl 32394
law 32455
subst 32437 32393 31961 32454 32456
subst 32398 32419 32399 32436 32457
subst 32398 32399 32231 32418 32458
refl 32395
law 32460
subst 32397 32394 32231 32459 32461
* 1 31763
= 31764 32463
s 193
= 25671 1
+ 231 51
+ 20524 51
= 32468 1
+ 51 31013
+ 51 30985
= 32471 231
refl 32470
law 32473
subst 32472 31013 231 31015 32474
spec 20527 51 31009
subst 32469 32470 32230 32475 32476
s 231
= 1 32468
+ 231 0
s 32480
+ 20524 0
s 32482
= 32483 193
add0 231
law 32485
refl 32481
law 32487
subst 32484 32480 231 32486 32488
addS 231 0
law 32490
subst 32469 32481 32478 32489 32491
refl 32467
law 32493
subst 32479 32467 32478 32492 32494
= 25671 193
refl 32465
law 32497
subst 32496 193 231 31032 32498
subst 32466 32478 32467 32495 32499
subst 32466 32467 32230 32477 32500
* 32465 32394
refl 32502
law 32503
subst 32464 32465 32230 32501 32504
subst 31765 32395 32232 32462 32505
subst 31765 32232 31773 32392 32506
subst 31765 31773 31776 32229 32507
subst 31761 193 5 25077 32508
mp 31754 31755 32509
intro 32510
mp 31751 4272 32511
intro 32512
gen 32513
mp 196 25063 32514
intro 32515
dne 32516
intro 32517
gen 32518
mp 799 31745 32519
intro 32520
mp 192 16620 25000
intro 32522
gen 32523
mp 790 32521 32524
intro 32525
imp 17417 774
imp 735 32527
all 32528
imp 32529 778
imp 32530 89
imp 32531 89
imp 735 32532
imp 32533 89
imp 32534 89
all 32535
imp 32536 89
imp 786 32537
all 32538
imp 16539 774
imp 735 32540
all 32541
imp 32542 200
imp 32543 89
imp 32544 89
imp 735 32545
imp 32546 89
imp 32547 89
all 32548
imp 32549 89
ind 786
= 59 168
imp 32552 89
all 32553
imp 32554 89
imp 16539 32555
imp 735 32556
all 32557
imp 102 89
imp 32558 32559
imp 32560 89
imp 32561 89
imp 235 32562
imp 32563 89
spec 32548 193 4272
mp 235 4272 30954
= 231 0
imp 32567 89
all 32568
imp 32569 89
spec 181 0 4272
spec 25026 1 25027
spec 25025 0 32572
mp 735 32573 4272
mp 16539 32574 4272
mp 32570 32571 32575
intro 32576
dne 32577
intro 32578
intro 32579
gen 32580
mp 32558 4272 32581
mp 102 32582 27207
intro 32583
mp 32561 32566 32584
intro 32585
mp 32564 32565 32586
intro 32587
mp 32550 32551 32588
= 8 522
imp 32590 89
all 32591
imp 32592 89
imp 32593 774
imp 735 32594
all 32595
imp 1062 89
imp 32596 32597
imp 32598 89
imp 32599 89
imp 735 32600
imp 32601 89
imp 32602 89
all 32603
imp 32604 89
* 5 168
= 231 32606
imp 32607 89
all 32608
imp 32609 89
* 17 237
= 59 32611
imp 32612 89
all 32613
imp 32614 89
imp 17417 32615
imp 735 32616
all 32617
= 113 32606
imp 32619 89
all 32620
imp 32621 89
imp 32622 89
imp 32618 32623
imp 32624 89
imp 32625 89
imp 32610 32626
imp 32627 89
spec 32603 32207 4272
spec 742 1 4272
spec 741 6 32630
mp 735 32631 4272
spec 235 5 4272
mp 25021 32632 32633
mp 32610 4272 32634
= 1 168
imp 32636 89
= 70 112
imp 32638 89
all 32639
imp 32640 89
= 70 148
imp 32642 89
all 32643
imp 32644 89
imp 32641 32645
spec 755 1 4272
spec 754 5 32647
spec 32646 168 32648
imp 811 863
imp 735 32650
spec 32651 1 4272
mp 735 32652 4272
spec 757 17 14686
spec 209 168 14684
mp 17417 32655 4272
mp 32637 32656 4272
mp 241 32654 32657
mp 770 32653 32658
mp 774 32649 32659
mp 32615 4272 32660
intro 32661
= 64 32606
spec 32613 5 4272
= 22231 32611
subst 5346 1 168 4272 7792
* 1 237
= 242 32667
spec 66 168 4272
spec 32668 5 32669
subst 32665 168 1 32666 32670
mp 32663 32664 32671
intro 32672
mp 32615 4272 32673
intro 32674
mp 32637 32662 32675
intro 32676
dne 32677
intro 32678
intro 32679
gen 32680
mp 32618 4272 32681
= 8 32606
imp 32683 89
all 32684
imp 32685 89
spec 26452 1 26453
spec 28040 32207 32687
mp 121 32688 4272
spec 765 1 4272
spec 764 6 32690
mp 25021 32691 32633
mp 32686 32689 32692
mp 32622 32682 32693
intro 32694
mp 32625 32635 32695
intro 32696
mp 32628 32629 32697
intro 32698
intro 32699
mp 121 4272 4272
intro 32701
intro 32702
mp 779 4272 32703
intro 32704
dne 32705
mp 121 32700 32706
intro 32707
mp 777 4272 4272
intro 32709
intro 32710
mp 779 4272 32711
intro 32712
dne 32713
mp 777 32708 32714
intro 32715
mp 780 4272 4272
intro 32717
intro 32718
mp 782 4272 32719
intro 32720
dne 32721
mp 780 32716 32722
intro 32723
mp 782 4272 26623
intro 32725
dne 32726
mp 735 32724 32727
intro 32728
mp 783 32729 4272
mp 32605 4272 32730
intro 32731
gen 32732
mp 785 4272 32733
intro 32734
dne 32735
intro 32736
gen 32737
mp 32539 32589 32738
gen 32739
mp 788 32526 32740
intro 32741
+ 28549 1
= 32743 69
imp 32744 89
all 32745
imp 32746 89
= 25 28549
imp 32748 89
all 32749
imp 32750 89
= 113 29319
imp 32752 89
all 32753
imp 32754 89
+ 29319 1
= 32756 5
imp 32757 89
all 32758
imp 32759 89
imp 32760 121
imp 32755 32761
spec 28041 18708 28042
spec 32762 59 32763
= 5 18708
spec 27893 18708 27894
= 1 28549
refl 18708
law 32768
subst 32767 18708 5 28567 32769
mp 32765 32766 32770
mp 32751 32764 32771
= 32756 148
imp 32773 89
all 32774
imp 32775 89
imp 735 32776
imp 18009 32777
= 147 16144
imp 32779 89
all 32780
imp 32781 89
imp 108 32782
imp 18065 32783
all 32784
= 3229 112
imp 32786 89
all 32787
imp 32788 89
= 24928 148
imp 32790 89
all 32791
imp 32792 89
imp 108 32793
imp 32789 32794
all 32795
all 32796
spec 157 5 4272
spec 32797 5 32798
spec 32785 51 32799
spec 32778 1 32800
mp 18449 32801 26656
mp 735 32802 4272
mp 32747 32772 32803
intro 32804
gen 32805
gen 32806
mp 766 32742 32807
intro 32808
+ 30987 1
= 32810 30985
imp 32811 89
all 32812
imp 32813 89
= 20956 18
imp 32815 89
all 32816
imp 32817 89
imp 32818 28038
all 32819
spec 166 5 4272
spec 32820 1 32821
spec 164 51 32822
= 169 30985
imp 32824 89
all 32825
imp 32826 89
= 32810 168
imp 32828 89
all 32829
imp 32830 89
+ 29461 1
= 32832 237
imp 32833 89
all 32834
imp 32835 89
= 32832 5
imp 32837 89
all 32838
imp 32839 89
imp 24083 32840
imp 32836 32841
+ 28704 1
= 32843 17
imp 32844 89
all 32845
imp 32846 89
= 32843 5
imp 32848 89
all 32849
imp 32850 89
imp 108 32851
imp 32847 32852
all 32853
spec 125 30985 4272
spec 32854 6 32855
spec 32842 31013 32856
= 30985 6
imp 30989 32840
spec 110 30985 4272
spec 32859 6 32860
refl 6
law 32862
subst 32636 6 20524 31002 32863
subst 30989 20524 6 32864 30986
mp 32858 32861 32865
mp 32831 32857 32866
= 7 30985
imp 32868 89
all 32869
imp 32870 89
= 555 168
imp 32872 89
all 32873
imp 32874 89
imp 186 24083
imp 32875 32876
spec 24088 193 24089
spec 32877 31013 32878
mp 173 32879 4272
= 193 31013
imp 31012 186
spec 110 193 4272
spec 32882 31013 32883
subst 31016 31013 231 31015 31030
subst 31012 231 31013 32885 31032
mp 32881 32884 32886
mp 32871 32880 32887
mp 32827 32867 32888
mp 32814 32823 32889
intro 32890
gen 32891
gen 32892
mp 759 32809 32893
intro 32894
= 21967 800
imp 32896 89
all 32897
imp 32898 89
* 112 64
= 32900 69
spec 32897 64 4272
* 127 18837
= 32903 1
* 744 5
* 16144 17
= 32906 22231
refl 32905
law 32908
subst 32907 744 17 4272 32909
= 1 32906
spec 21952 1 21953
spec 29363 5 32912
subst 32911 32905 32900 32913 32909
subst 32904 32905 69 32910 32914
mp 32901 32902 32915
intro 32916
mp 32899 4272 32917
intro 32918
gen 32919
mp 747 4272 32920
intro 32921
dne 32922
intro 32923
gen 32924
gen 32925
gen 32926
mp 756 32895 32927
intro 32928
+ 30551 1
= 32930 69
imp 32931 89
all 32932
imp 32933 89
= 231 30551
imp 32935 89
all 32936
imp 32937 89
= 32930 5
imp 32939 89
all 32940
imp 32941 89
imp 32942 735
imp 32938 32943
spec 25026 30551 25027
spec 32944 59 32945
= 51 30551
= 51 1
imp 32948 735
spec 110 51 4272
spec 32949 30551 32950
= 1 30551
refl 30551
law 32953
subst 32952 30551 51 30566 32954
mp 32947 32951 32955
mp 32938 32946 32956
= 32930 148
imp 32958 89
all 32959
imp 32960 89
imp 735 32961
imp 925 32962
= 28098 16144
imp 32964 89
all 32965
imp 32966 89
imp 108 32967
imp 448 32968
all 32969
spec 28113 5 28114
spec 32970 51 32971
spec 32963 1 32972
mp 731 32973 4272
mp 735 32974 4272
mp 32934 32957 32975
intro 32976
intro 32977
gen 32978
gen 32979
mp 743 32929 32980
intro 32981
= 51 332
imp 32983 89
all 32984
imp 32985 89
imp 32986 89
imp 331 32987
imp 32988 89
= 51 272
imp 32990 89
all 32991
imp 32992 89
imp 32993 89
imp 261 32994
imp 32995 89
= 51 356
imp 32997 89
all 32998
imp 32999 89
imp 33000 89
imp 354 33001
imp 33002 89
imp 32996 33003
imp 712 33004
all 33005
all 33006
imp 32989 89
imp 33007 33008
imp 33009 89
imp 33010 89
imp 32989 33011
imp 33012 89
imp 33013 89
all 33014
imp 33015 89
spec 725 51 4272
s 30551
= 327 33018
imp 33019 89
all 33020
imp 33021 89
* 1 33018
+ 33023 51
= 51 33024
imp 33025 89
all 33026
imp 33027 89
imp 33028 89
imp 33022 33029
imp 33030 89
* 168 51
s 33032
= 7 33033
imp 33034 89
all 33035
imp 33036 89
* 1 33033
+ 33038 5
= 51 33039
imp 33040 89
all 33041
imp 33042 89
imp 33043 89
imp 33037 33044
imp 33045 89
* 348 51
s 33047
= 347 33048
imp 33049 89
all 33050
imp 33051 89
* 1 33048
+ 33053 345
= 51 33054
imp 33055 89
all 33056
imp 33057 89
imp 33058 89
imp 33052 33059
imp 33060 89
imp 33046 33061
imp 712 33062
all 33063
all 33064
imp 33031 89
imp 33065 33066
imp 33067 89
imp 33068 89
imp 33031 33069
imp 33070 89
spec 33014 51 4272
+ 326 0
= 33073 33018
spec 33020 0 4272
= 33073 1
+ 51 51
= 1 33018
= 33018 1
= 1 33077
= 33077 1
+ 51 0
s 33082
= 33083 193
refl 33083
law 33085
subst 33084 33082 51 18279 33086
addS 51 0
law 33088
subst 33081 33083 326 33087 33089
refl 33077
law 33091
subst 33080 33077 326 33090 33092
= 33018 193
refl 33018
law 33095
subst 33094 30551 51 30566 33096
subst 33079 326 33077 33093 33097
subst 33078 33018 33077 33098 33096
+ 33077 0
add0 33077
law 33101
= 33073 31018
refl 33073
law 33104
subst 33103 326 33077 33093 33105
subst 33076 33100 33077 33102 33106
subst 33076 33077 33018 33099 33107
mp 33074 33075 33108
intro 33109
mp 33022 4272 33110
* 0 33018
+ 33112 51
= 51 33113
spec 33026 0 4272
= 1 33113
= 33113 1
+ 0 51
spec 3 51 4272
= 33113 31013
= 33112 1
* 0 33077
spec 49 33077 4272
= 33112 48
refl 33112
law 33125
subst 33124 33018 33077 33098 33126
subst 33121 33122 0 33123 33127
refl 33113
law 33129
subst 33120 33112 0 33128 33130
subst 33117 33118 51 33119 33131
subst 33116 33113 51 33132 33130
mp 33114 33115 33133
intro 33134
mp 33028 33111 33135
intro 33136
mp 33031 4272 33137
mp 33065 4272 26705
mp 33031 33139 33137
intro 33140
mp 33068 33138 33141
intro 33142
mp 33071 33072 33143
intro 33144
mp 33016 33017 33145
intro 33146
mp 727 32982 33147
intro 33148
= 0 298
imp 33150 89
all 33151
imp 33152 89
imp 33153 89
imp 296 33154
imp 33155 89
= 0 318
imp 33157 89
all 33158
imp 33159 89
imp 33160 89
imp 315 33161
imp 33162 89
= 5859 469
imp 33164 89
all 33165
imp 33166 89
imp 33167 474
= 476 412
imp 33169 89
all 33170
imp 33171 89
= 481 614
imp 12516 591
imp 33174 89
imp 33175 89
imp 33173 33176
imp 33177 89
imp 33178 89
all 33179
imp 33180 89
imp 33181 89
all 33182
imp 33183 89
imp 33184 89
all 33185
imp 33186 89
imp 33187 89
all 33188
imp 33189 89
imp 33172 33190
imp 33191 89
imp 33168 33192
imp 33193 89
* 613 400
s 33195
= 7 33196
imp 33197 89
all 33198
imp 33199 89
* 1 33196
+ 33201 5
= 614 33202
imp 33203 89
all 33204
imp 33205 89
imp 33206 89
imp 33200 33207
imp 33208 89
imp 33209 631
imp 33210 89
imp 33211 89
imp 33194 33212
imp 33213 89
imp 33214 89
imp 465 33215
imp 33216 89
imp 33217 89
imp 441 33218
imp 33219 89
imp 33220 89
imp 12482 33221
imp 33222 89
imp 33223 89
all 33224
imp 33225 89
imp 33226 89
all 33227
imp 33228 89
imp 33229 89
all 33230
imp 33231 89
imp 33232 89
all 33233
imp 33234 89
imp 33235 89
all 33236
imp 33237 89
= 0 671
imp 33239 89
all 33240
imp 33241 89
imp 33242 89
imp 669 33243
imp 33244 89
imp 33245 89
imp 33238 33246
imp 33247 89
imp 33248 89
imp 33163 33249
imp 33250 89
imp 33251 89
all 33252
imp 33253 89
imp 33254 89
all 33255
imp 33256 89
imp 309 33257
all 33258
imp 33259 89
imp 33156 33260
imp 33261 89
imp 33262 89
imp 33156 33263
imp 33264 89
imp 33265 89
all 33266
imp 33267 89
spec 702 0 4272
* 51 0
s 33270
= 231 33271
imp 33272 89
all 33273
imp 33274 89
* 1 33271
+ 33276 0
= 0 33277
imp 33278 89
all 33279
imp 33280 89
imp 33281 89
imp 33275 33282
imp 33283 89
* 237 0
s 33285
= 169 33286
imp 33287 89
all 33288
imp 33289 89
* 1 33286
+ 33291 17
= 0 33292
imp 33293 89
all 33294
imp 33295 89
imp 33296 89
imp 33290 33297
imp 33298 89
* 663 0
s 33300
= 662 33301
imp 33302 89
all 33303
imp 33304 89
* 1 33301
+ 33306 18
= 0 33307
imp 33308 89
all 33309
imp 33310 89
imp 33311 89
imp 33305 33312
imp 33313 89
imp 33314 89
imp 2859 33315
imp 33316 89
imp 33317 89
imp 33299 33318
imp 33319 89
imp 33320 89
all 33321
imp 33322 89
imp 33323 89
all 33324
imp 33325 89
imp 309 33326
all 33327
imp 33328 89
imp 33284 33329
imp 33330 89
imp 33331 89
imp 33284 33332
imp 33333 89
spec 33266 0 4272
spec 235 33270 4272
mp 33275 4272 33336
* 0 33271
+ 33338 0
= 0 33339
spec 33279 0 4272
= 1 33339
= 33339 1
+ 0 0
= 33339 31018
= 33338 1
* 0 51
spec 49 51 4272
= 33338 48
= 33271 193
mul0 51
law 33351
refl 33271
law 33353
subst 33350 33270 0 33352 33354
refl 33338
law 33356
subst 33349 33271 51 33355 33357
subst 33346 33347 0 33348 33358
refl 33339
law 33360
subst 33345 33338 0 33359 33361
subst 33343 33344 0 18379 33362
subst 33342 33339 0 33363 33361
mp 33340 33341 33364
intro 33365
mp 33281 33337 33366
intro 33367
mp 33284 4272 33368
mp 33328 33369 30079
intro 33370
mp 33331 33369 33371
intro 33372
mp 33334 33335 33373
intro 33374
mp 33268 33269 33375
intro 33376
gen 33377
gen 33378
gen 33379
gen 33380
mp 708 33149 33381
intro 33382
imp 270 89
all 33384
= 27225 17
imp 33386 89
all 33387
imp 33388 89
imp 33389 89
imp 1043 33390
imp 33391 89
imp 33392 89
all 33393
imp 33394 89
* 193 5
spec 254 33396 4272
spec 33395 17 33397
imp 1051 89
all 33399
imp 33400 89
spec 33399 1 4272
imp 27232 1051
* 828 1
+ 33404 5
= 33405 409
imp 33406 89
all 33407
imp 33408 89
imp 33409 89
imp 13840 33410
imp 33411 89
imp 33412 13849
all 33413
= 263 368
imp 33415 89
all 33416
imp 33417 89
imp 33418 89
imp 261 33419
imp 33420 89
= 368 272
imp 33422 89
all 33423
imp 33424 89
imp 33425 89
imp 261 33426
imp 33427 89
imp 33421 33428
all 33429
all 33430
spec 283 112 4272
spec 33431 17 33432
spec 33414 5 33433
spec 33403 1 33434
mp 270 33435 4272
mp 279 33402 33436
intro 33437
mp 33401 4272 33438
intro 33439
gen 33440
mp 33385 33398 33441
intro 33442
dne 33443
gen 33444
gen 33445
gen 33446
mp 290 33383 33447
intro 33448
mp 269 4272 27355
intro 33450
dne 33451
mp 261 4272 33452
mp 267 4272 4272
intro 33454
intro 33455
mp 269 4272 33456
intro 33457
dne 33458
spec 320 1 4272
= 1 27368
subst 33461 263 127 4272 27376
subst 23486 263 272 27377 33462
mp 273 33460 33463
intro 33464
mp 322 4272 33465
intro 33466
gen 33467
mp 266 33459 33468
intro 33469
dne 33470
mp 276 33453 33471
intro 33472
intro 33473
gen 33474
gen 33475
gen 33476
gen 33477
mp 284 33449 33478
intro 33479
= 243 168
imp 33481 89
all 33482
imp 33483 89
imp 33484 89
imp 241 33485
imp 33486 89
imp 33487 89
all 33488
imp 33489 89
imp 253 33490
all 33491
= 25082 0
imp 33493 89
all 33494
imp 33495 89
imp 33496 89
imp 25081 33497
imp 33498 89
imp 33499 89
all 33500
imp 33501 89
ind 253
+ 58 0
= 33504 0
imp 33505 89
all 33506
imp 33507 89
imp 33508 89
imp 235 33509
imp 33510 89
spec 33500 0 4272
* 193 0
+ 33513 0
= 33514 0
spec 33506 0 4272
* 6 0
+ 33517 0
= 33518 1
mul0 193
law 33520
add0 33513
law 33522
subst 33519 33513 0 33521 33523
mp 33515 33516 33524
intro 33525
mp 33508 32566 33526
intro 33527
mp 33511 33512 33528
intro 33529
mp 33502 33503 33530
+ 998 5
= 33532 237
imp 33533 89
all 33534
imp 33535 89
imp 33536 89
imp 18271 33537
imp 33538 89
imp 33539 89
all 33540
imp 33541 89
mp 247 4272 4272
intro 33543
intro 33544
mp 249 4272 33545
intro 33546
dne 33547
+ 19727 5
= 33549 522
imp 33550 89
all 33551
imp 33552 89
imp 33553 89
imp 12112 33554
imp 33555 89
imp 33556 89
all 33557
imp 33558 89
= 6 237
imp 33560 89
= 17376 522
imp 33562 89
all 33563
imp 33564 89
+ 998 168
= 33566 237
imp 33567 89
all 33568
imp 33569 89
imp 33570 89
imp 33565 33571
imp 33572 89
spec 33557 6 4272
imp 30984 89
imp 33575 17412
imp 24083 33576
spec 210 6 4272
spec 33577 237 33578
mp 26662 33579 4272
mp 33561 33580 4272
mp 33565 4272 33581
+ 242 6
= 33583 168
spec 33568 1 4272
+ 995 168
= 33586 1
s 243
s 27398
= 33589 193
refl 33588
law 33591
subst 33590 243 17 4272 33592
addS 242 5
law 33594
subst 33587 33588 168 33593 33595
mp 33584 33585 33596
intro 33597
mp 33570 33582 33598
intro 33599
mp 33573 33574 33600
intro 33601
mp 33559 4272 33602
intro 33603
+ 998 0
= 33605 237
imp 33606 89
all 33607
imp 33608 89
imp 33609 89
imp 19592 33610
imp 33611 89
spec 33557 0 4272
spec 235 112 4272
mp 19592 4272 33614
* 237 193
+ 33616 0
= 33617 168
spec 33607 193 4272
+ 27800 0
= 33620 1
+ 242 237
= 27645 1
+ 64 1
+ 64 168
= 33624 33625
= 1 522
subst 32636 6 237 4272 32863
refl 237
law 33629
subst 33627 237 6 33628 33630
+ 58 6
refl 33632
law 33633
subst 33626 6 237 33631 33634
subst 33623 33583 168 33596 33635
mulS 237 1
law 33637
add0 33616
law 33639
subst 33621 33616 33622 33638 33640
subst 33621 33622 168 33636 33641
mp 33618 33619 33642
intro 33643
mp 33609 33615 33644
intro 33645
mp 33612 33613 33646
intro 33647
mp 33559 4272 33648
intro 33649
mp 33561 33604 33650
intro 33651
dne 33652
mp 33559 4272 33653
intro 33654
gen 33655
mp 246 33548 33656
intro 33657
dne 33658
intro 33659
mp 249 4272 27537
intro 33661
dne 33662
mp 241 33660 33663
mp 33542 4272 33664
intro 33665
gen 33666
mp 252 4272 33667
intro 33668
dne 33669
intro 33670
gen 33671
mp 33492 33531 33672
gen 33673
mp 255 33480 33674
intro 33675
gen 25033
mp 236 33676 33677
intro 33678
imp 117 89
= 221 220
* 112 193
= 220 33682
imp 33683 17458
imp 2101 33684
= 33682 221
= 112 5
imp 33686 33687
imp 28038 33688
all 33689
spec 226 5 4272
spec 33690 17 33691
spec 33685 1 33692
imp 32597 811
spec 206 17 4272
spec 33694 5 33695
mp 33680 33696 4272
mp 822 33693 33697
* 112 6
= 1 33699
refl 220
law 33701
subst 33700 220 221 4272 33702
mp 33681 33698 33703
subst 18000 5 17 33704 18257
mp 37 4272 33705
intro 33706
= 33682 220
imp 33708 17456
imp 132 33709
* 127 193
= 33711 221
= 127 5
imp 33712 33713
imp 26449 33714
all 33715
spec 226 17 4272
spec 33716 5 33717
spec 33710 1 33718
mp 117 33719 4272
mp 222 33720 4272
mp 37 4272 33721
intro 33722
mp 33680 33707 33723
intro 33724
dne 33725
intro 33726
gen 33727
gen 33728
gen 33729
mp 230 33679 33730
intro 33731
= 32207 0
= 127 128
= 1 18544
refl 18487
law 33736
subst 33735 18487 112 29468 33737
subst 33734 0 1 16608 33738
subst 18828 113 17 4272 33739
intro 33740
= 33624 0
= 22220 0
imp 33743 191
spec 218 64 4272
spec 33744 1 33745
+ 18837 5
= 33747 1
= 1 32606
mulS 1 5
law 33750
refl 32207
law 33752
subst 33749 32207 33624 33751 33753
subst 33748 32207 0 4272 33754
mp 33742 33746 33755
mp 191 33741 33756
intro 33757
+ 33699 32207
+ 33699 0
= 33759 33760
+ 1 32606
= 33762 31018
= 32606 0
imp 33763 33764
+ 1 32611
= 33766 13
= 32611 5
imp 33767 33768
all 33769
spec 46 32207 4272
spec 33770 0 33771
spec 33765 33699 33772
* 127 168
+ 33774 32606
= 33775 1
* 113 6
* 3887 168
= 33778 1
* 17 6
* 112 168
= 33781 1
+ 33774 0
= 1 33783
add0 33699
law 33785
refl 33760
law 33787
subst 33784 33760 33699 33786 33788
= 1 33774
refl 33699
law 33791
subst 33790 33699 33780 4272 33792
subst 33782 33699 33760 33789 33793
* 1 168
= 33778 33795
refl 33777
law 33797
subst 33796 113 17 4272 33798
subst 33779 33780 33760 33794 33799
+ 21454 112
+ 64 33801
+ 1 33802
= 1 33778
* 26459 20524
+ 5 127
* 33806 30969
= 33807 1
+ 1 64
+ 33809 33801
+ 31244 1
+ 5 22220
= 33811 33812
spec 22 64 28496
spec 33813 33801 33814
* 1 20524
* 112 20524
+ 33816 33817
* 5 30969
* 127 30969
+ 33819 33820
= 33821 1
+ 33809 33817
+ 31244 33820
= 33824 33811
= 33820 1
+ 112 21454
spec 28922 21454 28923
+ 29319 148
* 127 51
+ 33830 146
= 33831 1
+ 112 148
+ 127 146
= 33834 128
refl 33833
law 33836
subst 33835 148 21454 29838 33837
= 33831 31554
spec 53 112 4272
refl 33829
law 33841
subst 33839 29319 112 33840 33842
subst 33832 33833 33827 33838 33843
* 127 231
+ 33830 21967
= 33845 33846
spec 31322 51 31323
spec 33847 5 33848
subst 33826 33829 33827 33844 33849
subst 33826 33827 33801 33828 33850
refl 33823
law 33852
subst 33825 33817 33801 33851 33853
+ 1 33820
= 33821 33855
= 33819 1
+ 52 64
+ 18708 18837
+ 1 18837
= 33859 33860
refl 33858
law 33862
subst 33861 52 1 18711 33863
spec 28609 5 28610
subst 33857 33858 33809 33864 33865
refl 33818
law 33867
subst 33856 33816 33809 33866 33868
subst 33822 33823 33810 33854 33869
* 33806 1
+ 59 21967
= 33871 33872
spec 79 112 28620
spec 33873 20524 33874
subst 33808 33818 33810 33870 33875
subst 33808 33810 33803 33815 33876
* 26459 6
* 33806 168
= 33879 33871
refl 33878
law 33881
subst 33880 6 20524 31002 33882
spec 28922 1 28923
subst 33796 113 26459 33884 33798
subst 33779 33878 33805 33883 33885
subst 33779 33805 33803 33877 33886
subst 33804 33777 33803 33887 33798
+ 33801 33809
+ 21500 127
+ 33890 31244
= 33891 1
+ 64 112
+ 1 33893
+ 21454 33894
+ 18837 127
+ 5 33896
+ 21500 33897
= 33898 1
+ 21454 33893
+ 1 33900
+ 21500 33896
+ 5 33902
= 33903 8
+ 21500 22220
+ 18837 30429
= 33905 33906
spec 31446 64 31447
spec 33907 112 33908
refl 33901
law 33910
subst 33904 33900 33802 33909 33911
spec 31446 1 31447
spec 30431 33893 33913
subst 33899 33901 33803 33912 33914
+ 112 33809
+ 21454 33916
+ 127 31244
+ 21500 33918
= 33919 30429
= 33918 1
+ 112 64
+ 1 33922
+ 127 18837
+ 5 33924
= 33925 8
spec 28922 64 28923
refl 33923
law 33928
subst 33926 33922 33893 33927 33929
spec 28943 64 28944
subst 33921 33923 33894 33930 33931
refl 33917
law 33933
subst 33920 33916 33894 33932 33934
+ 33890 1
+ 21500 128
= 33936 33937
+ 21456 5
+ 33939 1
= 33940 31442
all 33941
spec 23 21454 4272
spec 33942 112 33943
spec 33938 33809 33944
subst 33892 33917 33895 33935 33945
subst 33892 33895 33803 33915 33946
+ 33801 32207
+ 33890 32606
= 33949 33936
= 32606 1
= 32606 59
subst 33952 6 20524 31002 33753
subst 33951 33816 33809 33866 33953
refl 33948
law 33955
subst 33950 32207 33809 33954 33956
= 33775 33762
= 33774 1
= 33774 21967
subst 33960 6 20524 31002 33792
subst 33959 33817 33801 33851 33961
refl 33759
law 33963
subst 33958 33699 33801 33962 33964
subst 33776 33948 33889 33957 33965
subst 33776 33889 33803 33947 33966
subst 33776 33803 33777 33888 33967
subst 33776 33777 33760 33800 33968
mp 33761 33773 33969
mp 33733 33758 33970
mp 17456 4272 33971
intro 33972
gen 33973
mp 116 4272 33974
intro 33975
dne 33976
intro 33977
intro 33978
gen 33979
gen 33980
gen 33981
mp 227 33732 33982
intro 33983
+ 5 193
= 33985 0
= 193 0
imp 33986 33987
imp 217 33988
all 33989
= 31018 0
imp 33991 1289
ind 217
mp 33992 33993 24866
= 9 0
nz 8
law 33996
= 661 1
+ 17 6
= 1 33999
addS 5 1
law 34001
refl 33985
law 34003
subst 34000 33985 9 34002 34004
subst 33998 33985 0 4272 34005
mp 33995 33997 34006
intro 34007
dne 34008
intro 34009
intro 34010
gen 34011
mp 33990 33994 34012
gen 34013
mp 219 33984 34014
intro 34015
spec 25652 1 25653
mp 108 34017 4272
mp 187 34018 4272
mp 186 24872 34019
mp 204 34020 4272
mp 18444 24868 34021
intro 34022
dne 34023
intro 34024
intro 34025
gen 34026
gen 34027
mp 215 34016 34028
intro 34029
spec 2094 1 4272
= 17555 1
= 1 133
refl 135
law 34034
subst 34033 135 17 4272 34035
subst 17476 17 135 34036 17478
= 17555 128
+ 51 26459
+ 112 193
+ 127 6
= 1 34041
= 34041 1
+ 112 231
+ 127 20524
= 34045 1
+ 51 113
+ 51 3887
= 34048 231
refl 34047
law 34050
subst 34049 113 26459 33884 34051
+ 127 231
+ 51 128
= 34053 34054
spec 28934 51 28935
spec 34055 1 34056
subst 34046 34047 34039 34052 34057
= 34041 128
refl 34040
law 34060
subst 34059 193 231 31032 34061
subst 34043 34044 34039 34058 34062
subst 34042 34040 34039 34063 34061
+ 29274 1
+ 28682 5
= 34066 1
+ 28682 1
= 34068 34054
spec 20528 112 20529
spec 34069 1 34070
subst 34067 34047 34039 34052 34071
= 17555 13
refl 555
law 34074
subst 34073 237 29274 29478 34075
subst 34032 34065 34039 34072 34076
subst 34032 34039 34040 34064 34077
subst 34038 193 5 25077 34078
subst 34032 135 17 34037 34079
mp 2059 34031 34080
intro 34081
mp 2096 4272 34082
intro 34083
gen 34084
mp 196 16621 34085
intro 34086
dne 34087
mp 2062 4272 34088
intro 34089
= 112 113
= 1 18487
refl 18479
law 34093
subst 34092 18479 17 31392 34094
subst 34091 0 1 16608 34095
subst 17460 25 5 4272 34096
mp 37 4272 34097
intro 34098
dne 34099
mp 2062 4272 34100
intro 34101
mp 192 34090 34102
intro 34103
dne 34104
mp 2062 4272 34105
intro 34106
gen 34107
mp 107 4272 34108
intro 34109
dne 34110
intro 34111
intro 34112
gen 34113
gen 34114
mp 211 34030 34115
intro 34116
imp 1665 17385
all 34118
imp 206 34119
all 34120
imp 97 89
imp 34122 16539
all 34123
ind 206
mp 97 4272 16572
intro 34126
dne 34127
intro 34128
gen 34129
mp 34124 34125 34130
spec 175 1 4272
spec 174 17 34132
spec 33694 1 4272
= 523 6
imp 34135 89
all 34136
imp 34137 89
imp 1062 34138
spec 175 17 4272
spec 34139 1 34140
mp 121 34141 4272
subst 11053 193 5 25077 34142
mp 2062 4272 34143
intro 34144
mp 778 34134 34145
mp 770 34133 34146
subst 32593 193 5 25077 34147
mp 16451 4272 34148
intro 34149
gen 34150
mp 196 16621 34151
intro 34152
dne 34153
mp 17385 4272 34154
intro 34155
spec 97 6 4272
subst 17417 0 1 16608 34157
mp 17385 4272 34158
intro 34159
mp 192 34156 34160
intro 34161
dne 34162
intro 34163
gen 34164
intro 34165
gen 34166
mp 34121 34131 34167
mp 207 34117 34168
intro 34169
imp 33987 89
= 6 193
imp 34172 89
all 34173
imp 34174 89
imp 34171 34175
imp 198 34176
all 34177
imp 1289 89
= 0 193
imp 34180 89
all 34181
imp 34182 89
imp 34179 34183
ind 198
mp 1289 4272 16575
intro 34186
dne 34187
intro 34188
mp 34184 34185 34189
= 193 193
spec 34173 1 4272
refl 193
law 34193
mp 34191 34192 34194
intro 34195
intro 34196
intro 34197
gen 34198
mp 34178 34190 34199
mp 199 34170 34200
intro 34201
spec 110 1 4272
spec 109 5 34203
subst 18000 5 1 4272 18257
mp 5346 34204 34205
mp 204 24873 34206
mp 18444 24868 34207
intro 34208
intro 34209
gen 34210
gen 34211
mp 190 34202 34212
intro 34213
nz 1
law 34215
= 33985 18477
+ 1 6
= 34218 31018
= 6 0
imp 34219 34220
+ 1 168
= 34222 13
= 168 5
imp 34223 34224
all 34225
spec 46 193 4272
spec 34226 0 34227
spec 34221 5 34228
= 33999 1
= 1 18479
refl 18477
law 34232
subst 34231 18477 5 18703 34233
subst 30968 5 18477 34234 4272
+ 17 20524
= 34236 1
+ 17 231
= 34238 30978
spec 28777 51 28778
spec 34239 1 34240
subst 34237 20526 30965 30976 34241
= 33999 25
subst 34243 193 231 31032 34004
subst 34230 29932 30965 34242 34244
subst 34230 30965 7 31007 34245
subst 34230 7 18477 34235 34246
mp 34217 34229 34247
mp 33987 34216 34248
mp 89 4272 34249
intro 34250
gen 34251
mp 179 4272 34252
intro 34253
dne 34254
intro 34255
gen 34256
mp 182 34214 34257
intro 34258
spec 32873 1 4272
+ 237 5
= 34261 193
= 1 135
refl 25
law 34264
subst 34263 25 5 4272 34265
subst 18000 5 25 34266 18257
= 34261 1
+ 51 42
s 25
= 1 14502
= 14502 1
+ 42 51
+ 5 112
+ 34274 51
= 34275 1
+ 1 30969
spec 29933 17 29935
+ 1 30987
+ 5 29461
= 34280 8
refl 34279
law 34282
subst 34281 30987 30969 31387 34283
+ 34274 1
= 34285 28775
spec 22 17 28496
spec 34286 51 34287
subst 34276 34279 34277 34284 34288
subst 34276 34277 34269 34278 34289
s 42
= 1 34275
+ 42 0
s 34293
+ 34274 0
s 34295
= 34296 193
add0 42
law 34298
refl 34294
law 34300
subst 34297 34293 42 34299 34301
addS 42 0
law 34303
subst 34276 34294 34291 34302 34304
refl 34273
law 34306
subst 34292 34273 34291 34305 34307
= 14502 193
spec 26460 1 26461
refl 34270
law 34311
subst 34309 25 42 34310 34312
subst 34272 34291 34273 34308 34313
subst 34272 34273 34269 34290 34314
subst 34271 34270 34269 34315 34312
+ 29274 5
= 34317 1
+ 51 135
= 34319 231
refl 30978
law 34321
subst 34320 25 42 34310 34322
= 34065 34047
spec 20528 17 20529
spec 34324 1 34325
subst 34318 30978 34269 34323 34326
= 34261 13
refl 169
law 34329
subst 34328 168 30969 31402 34330
subst 34268 30977 34269 34327 34331
subst 34268 34269 34270 34316 34332
subst 34262 25 5 34267 34333
mp 170 34260 34334
intro 34335
mp 32875 4272 34336
intro 34337
gen 34338
mp 107 4272 34339
intro 34340
dne 34341
intro 34342
gen 34343
gen 34344
mp 176 34259 34345
intro 34346
spec 130 1 4272
+ 113 5
= 34349 18
= 20956 113
= 3887 112
imp 34351 34352
= 26155 8
= 26154 5
imp 34354 34355
all 34356
spec 40 113 4272
spec 34357 17 34358
spec 34353 5 34359
+ 3887 17
= 34361 1
+ 1 34274
+ 133 5
= 1 34364
= 34364 1
+ 17 127
+ 34367 5
= 34368 1
+ 5 26459
spec 32 112 28793
+ 17 3887
= 34372 25
refl 28775
law 34374
subst 34373 113 26459 33884 34375
+ 34367 1
+ 17 128
= 34377 34378
spec 28455 112 28456
spec 34379 1 34380
subst 34369 28775 34370 34376 34381
subst 34369 34370 34363 34371 34382
= 34364 13
spec 28922 5 28923
refl 159
law 34386
subst 34384 135 34274 34385 34387
subst 34366 34285 34363 34383 34388
subst 34365 159 34363 34389 34387
+ 26459 5
+ 33806 17
= 34392 1
+ 1 135
+ 5 133
= 34395 8
refl 34394
law 34397
subst 34396 135 34274 34385 34398
+ 33806 1
= 34400 28942
spec 22 112 28496
spec 34401 5 34402
subst 34393 34394 34363 34399 34403
= 34361 42
refl 34349
law 34406
subst 34405 113 26459 33884 34407
subst 34362 34391 34363 34404 34408
subst 34362 34363 159 34390 34409
subst 34362 159 18 4272 34410
mp 34350 34360 34411
mp 114 34348 34412
intro 34413
mp 132 4272 34414
intro 34415
gen 34416
mp 162 4272 34417
intro 34418
dne 34419
intro 34420
gen 34421
gen 34422
gen 34423
mp 167 34347 34424
intro 34425
+ 21956 1
= 34427 146
imp 34428 89
all 34429
imp 34430 89
+ 21958 1
= 34432 21956
imp 34433 89
all 34434
imp 34435 89
+ 21454 21967
+ 21956 34437
= 34438 146
spec 34434 34437 4272
+ 21500 64
+ 21958 34441
= 34442 18871
= 1 28353
refl 907
law 34445
subst 34444 907 127 4272 34446
subst 5347 127 907 34447 7789
* 28353 5
+ 21500 34449
+ 21958 34450
* 28353 1
= 34451 34452
= 1 3887
refl 113
law 34455
subst 34454 113 17 4272 34456
subst 17476 17 113 34457 17478
= 34451 1
+ 21454 21456
+ 21996 34460
+ 64 34461
* 907 113
* 28353 3887
= 1 34464
= 34464 1
+ 5 316
* 34467 26459
+ 17 409
* 34469 33806
= 34470 1
+ 64 21454
+ 21996 21456
+ 34472 34473
+ 18837 21500
+ 19451 21473
+ 34475 34476
= 34477 1
+ 21454 34473
+ 64 34479
+ 21500 34476
+ 18837 34481
= 34482 22220
+ 21500 28427
+ 19451 30429
= 34484 34485
spec 31446 21996 31447
spec 34486 21456 34487
refl 34480
law 34489
subst 34483 34479 34461 34488 34490
+ 34475 1
= 34492 33906
spec 23130 21454 23131
spec 34493 34473 34494
subst 34478 34480 34462 34491 34495
* 5 26459
* 316 26459
+ 34497 34498
* 17 33806
* 409 33806
+ 34500 34501
= 34502 1
+ 34472 34498
+ 34475 34501
= 34505 34492
= 34501 1
+ 22004 21956
+ 19459 21958
= 34509 1
+ 21996 21956
+ 19451 21958
= 34512 28427
refl 34511
law 34514
subst 34513 21956 21456 21961 34515
+ 1 21958
= 34509 34517
refl 34508
law 34519
subst 34518 22004 21996 22009 34520
subst 34510 34511 34473 34516 34521
* 409 8
+ 19459 18820
= 34523 34524
spec 22084 1 22085
spec 34525 112 34526
subst 34507 34508 34473 34522 34527
refl 34504
law 34529
subst 34506 34498 34473 34528 34530
+ 1 34501
= 34502 34532
= 34500 1
+ 59 21454
+ 69 21500
= 34536 31266
refl 34535
law 34538
subst 34537 59 64 22234 34539
spec 72 112 22651
subst 34534 34535 34472 34540 34541
refl 34499
law 34543
subst 34533 34497 34472 34542 34544
subst 34503 34504 34474 34531 34545
* 34469 1
+ 70 18820
= 34547 34548
spec 22268 316 22269
spec 34549 26459 34550
subst 34471 34499 34474 34546 34551
subst 34471 34474 34462 34496 34552
* 34467 113
* 34469 3887
= 34555 34547
refl 34554
law 34557
subst 34556 113 26459 33884 34558
* 1 3887
= 34464 34560
spec 20629 5 20630
refl 34463
law 34563
subst 34561 907 34467 34562 34564
subst 34466 34554 34468 34559 34565
subst 34466 34468 34462 34553 34566
subst 34465 34463 34462 34567 34564
+ 21996 21454
+ 64 34569
+ 21456 34570
+ 19451 21500
+ 18837 34572
+ 21473 34573
= 34574 1
+ 21456 34569
+ 64 34576
+ 21473 34572
+ 18837 34578
= 34579 22220
= 34578 1
+ 21456 21454
+ 21996 34582
+ 21473 21500
+ 19451 34584
= 34585 28427
+ 21473 1
+ 1 21473
= 34587 34588
spec 15 21456 4272
spec 34589 21454 34590
refl 34583
law 34592
subst 34586 34582 34460 34591 34593
+ 21473 28427
+ 19451 34587
= 34595 34596
+ 21494 8
+ 21494 1
+ 5 34599
= 34598 34600
all 34601
spec 34 21456 4272
spec 34602 21996 34603
spec 34597 21454 34604
subst 34581 34583 34461 34594 34605
refl 34577
law 34607
subst 34580 34576 34461 34606 34608
+ 21473 22220
+ 18837 34587
= 34610 34611
spec 34602 64 34603
spec 34612 34569 34613
subst 34575 34577 34462 34609 34614
* 907 1
+ 21454 34616
+ 21456 34617
+ 21473 34450
= 34619 34587
= 34450 1
+ 64 21996
+ 21454 34622
+ 18837 19451
+ 21500 34624
= 34625 1
+ 21454 21996
+ 64 34627
+ 21500 19451
+ 18837 34629
= 34630 22220
spec 31267 21996 31268
refl 34628
law 34633
subst 34631 34627 34569 34632 34634
spec 33907 21996 33908
subst 34626 34628 34570 34635 34636
= 34450 30429
= 34449 1
* 34467 1
* 34469 5
= 34641 1
+ 59 22004
+ 69 19459
= 34644 1
+ 64 22004
+ 18837 19459
= 34647 22220
refl 34646
law 34649
subst 34648 22004 21996 22009 34650
= 34644 22665
refl 34643
law 34653
subst 34652 59 64 22234 34654
subst 34645 34646 34622 34651 34655
spec 34549 1 34550
subst 34642 34643 34622 34656 34657
= 34449 64
refl 34616
law 34660
subst 34659 907 34467 34562 34661
subst 34639 34640 34622 34658 34662
refl 34617
law 34664
subst 34638 34616 34622 34663 34665
subst 34621 34623 34570 34637 34666
refl 34618
law 34668
subst 34620 34617 34570 34667 34669
+ 1 34450
= 34451 34671
+ 21956 34617
refl 34673
law 34674
subst 34672 21956 21456 21961 34675
subst 34459 34618 34571 34670 34676
subst 34459 34571 34462 34615 34677
subst 34459 34462 34463 34568 34678
subst 34453 113 17 34458 34679
subst 34443 907 127 34448 34680
mp 34439 34440 34681
intro 34682
mp 34436 4272 34683
intro 34684
gen 34685
mp 116 4272 34686
intro 34687
dne 34688
mp 34431 4272 34689
intro 34690
gen 34691
mp 131 4272 34692
intro 34693
dne 34694
intro 34695
intro 34696
gen 34697
gen 34698
gen 34699
gen 34700
mp 158 34426 34701
intro 34702
+ 1394 1
= 34704 133
imp 34705 89
all 34706
imp 34707 89
+ 17061 1
= 34709 1394
imp 34710 89
all 34711
imp 34712 89
+ 1394 8
= 34714 133
spec 34711 8 4272
+ 17061 18
= 34717 26459
+ 28353 1
= 34717 34719
= 34717 1
+ 112 316
+ 5 34722
+ 1 34723
+ 907 113
+ 28353 3887
= 1 34726
= 34726 1
+ 34467 26459
+ 34469 33806
= 34730 1
+ 1 34722
+ 5 34732
spec 32 34722 28793
+ 316 26459
+ 5 34735
+ 409 33806
+ 17 34737
= 34738 25
= 34737 1
+ 1 1394
+ 5 17061
= 34742 8
spec 20629 112 20630
refl 34741
law 34745
subst 34743 1394 34722 34744 34746
+ 409 8
+ 5 1463
= 34748 34749
spec 20490 1 20491
spec 34750 112 34751
subst 34740 34741 34732 34747 34752
refl 34736
law 34754
subst 34739 34735 34732 34753 34755
+ 34469 1
+ 17 1463
= 34757 34758
spec 28455 316 28456
spec 34759 26459 34760
subst 34731 34736 34733 34756 34761
subst 34731 34733 34724 34734 34762
+ 34467 113
+ 34469 3887
= 34765 34757
refl 34764
law 34767
subst 34766 113 26459 33884 34768
+ 1 3887
= 34726 34770
refl 34725
law 34772
subst 34771 907 34467 34562 34773
subst 34728 34764 34729 34769 34774
subst 34728 34729 34724 34763 34775
subst 34727 34725 34724 34776 34773
+ 34722 13
+ 127 409
+ 34779 28505
= 34780 1
+ 1 34467
+ 112 34782
+ 5 34469
+ 127 34784
= 34785 1
+ 112 34467
+ 1 34787
+ 127 34469
+ 5 34789
= 34790 8
+ 127 25
= 34792 34378
spec 28934 5 28935
spec 34793 316 34794
refl 34788
law 34796
subst 34791 34787 34723 34795 34797
spec 28943 34467 28944
subst 34786 34788 34724 34798 34799
+ 316 13
+ 112 34801
+ 409 28505
+ 127 34803
= 34804 128
= 34803 1
+ 1 907
+ 5 28353
= 34808 8
refl 34807
law 34810
subst 34809 907 34467 34562 34811
spec 34750 5 34751
subst 34806 34807 34782 34812 34813
refl 34802
law 34815
subst 34805 34801 34782 34814 34816
+ 34779 1
+ 127 1463
= 34818 34819
+ 907 1
= 34821 28931
all 34822
spec 23 112 4272
spec 34823 316 34824
spec 34820 13 34825
subst 34781 34802 34783 34817 34826
subst 34781 34783 34724 34800 34827
+ 34722 8
+ 34779 18
= 34830 34818
refl 34829
law 34832
subst 34831 8 13 28735 34833
+ 1 18
= 34717 34835
refl 34714
law 34837
subst 34836 1394 34722 34744 34838
subst 34721 34829 34778 34834 34839
subst 34721 34778 34724 34828 34840
subst 34721 34724 34725 34777 34841
subst 34720 113 17 34458 34842
subst 34718 907 127 34448 34843
mp 34715 34716 34844
intro 34845
mp 34713 4272 34846
intro 34847
gen 34848
mp 116 4272 34849
intro 34850
dne 34851
mp 34708 4272 34852
intro 34853
gen 34854
mp 131 4272 34855
intro 34856
dne 34857
intro 34858
intro 34859
gen 34860
gen 34861
gen 34862
gen 34863
mp 145 34703 34864
intro 34865
= 20957 17
spec 32787 8 4272
+ 316 18
= 34869 1
= 34869 13
= 1 26154
subst 34872 3887 112 4272 26283
subst 16951 112 3887 34873 16953
+ 1 33806
+ 26154 5
= 1 34876
= 34876 1
+ 26456 5
= 34879 1
+ 5 23552
spec 32 127 28793
+ 17 907
= 34883 25
spec 23110 1 23111
refl 28942
law 34886
subst 34884 128 23552 34885 34887
+ 26456 1
+ 17 3229
= 34889 34890
spec 28455 127 28456
spec 34891 1 34892
subst 34880 28942 34881 34888 34893
subst 34880 34881 34875 34882 34894
= 34876 13
spec 23110 5 23111
refl 20956
law 34898
subst 34896 3887 33806 34897 34899
subst 34878 34400 34875 34895 34900
subst 34877 20956 34875 34901 34899
+ 127 13
+ 316 28505
= 34904 1
+ 5 26154
= 34906 8
refl 34770
law 34908
subst 34907 3887 33806 34897 34909
all 34750
spec 34 127 4272
spec 34911 1 34912
spec 28933 5 34913
subst 34905 34770 34875 34910 34914
= 34869 3229
refl 20957
law 34917
subst 34916 8 13 28735 34918
subst 34870 34903 34875 34915 34919
subst 34870 34875 20956 34902 34920
subst 34871 3887 112 34874 34921
subst 34870 113 17 34458 34922
mp 34867 34868 34923
intro 34924
mp 32789 4272 34925
intro 34926
gen 34927
mp 116 4272 34928
intro 34929
dne 34930
mp 28038 4272 34931
intro 34932
gen 34933
mp 116 4272 34934
intro 34935
dne 34936
intro 34937
intro 34938
gen 34939
gen 34940
gen 34941
mp 126 34866 34942
intro 34943
= 18477 1
spec 106 0 4272
= 18479 1
subst 34947 5 1 4272 18703
mp 34945 34946 34948
intro 34949
intro 34950
gen 34951
gen 34952
mp 111 34944 34953
intro 34954
= 31013 193
spec 100 51 4272
= 1 6
subst 34958 193 231 31032 34194
subst 31017 231 193 34959 31015
mp 34956 34957 34960
intro 34961
gen 34962
mp 103 34955 34963
intro 34964
spec 95 1 4272
spec 3 1 4272
mp 3 34966 34967
intro 34968
gen 34969
mp 98 34965 34970
intro 34971
= 31018 1
spec 90 0 4272
mp 34973 34974 31022
intro 34975
gen 34976
mp 93 34972 34977
intro 34978
* 69 193
* 17 221
= 34980 34981
imp 84 34982
all 34983
* 1 0
* 5 34985
= 1361 34986
ind 84
* 69 0
= 34989 1
* 17 0
= 34991 70
= 1 24982
mul0 1
law 34994
refl 34985
law 34996
subst 34993 34985 0 34995 34997
refl 24982
law 34999
subst 34992 0 34985 34998 35000
= 1 34991
mul0 5
law 35003
subst 35002 24982 0 35004 35000
subst 16566 24982 34986 35001 35005
mul0 59
law 35007
subst 34990 0 34986 35006 35008
mp 34987 34988 35009
* 800 6
= 35011 1
+ 82 69
+ 16265 800
= 35014 1
+ 83 69
+ 31687 800
= 35017 1
+ 59 5
* 17 35019
+ 69 17
* 112 35021
= 35022 744
= 1 33780
mulS 5 1
law 35025
refl 221
law 35027
subst 35024 221 35019 35026 35028
refl 35020
law 35030
subst 35023 35019 221 35029 35031
= 1 35022
* 112 1243
+ 31687 744
= 35034 35035
spec 29332 59 29333
spec 35036 5 35037
subst 35033 35020 35016 35038 35031
subst 35018 35020 34981 35032 35039
= 35014 30775
refl 35013
law 35042
subst 35041 82 83 4272 35043
subst 35015 35016 34981 35040 35044
mulS 69 1
law 35046
subst 35012 35013 34981 35045 35047
intro 35048
gen 35049
mp 34984 35010 35050
gen 35051
gen 35052
mp 87 34979 35053
intro 35054
* 13875 5
= 35056 1
* 1 18
* 5 13875
= 35059 1
+ 22231 64
+ 21454 18837
= 35062 1
+ 70 64
+ 148 18837
= 35065 24894
spec 66 1 4272
spec 65 5 35067
refl 35064
law 35069
subst 35066 64 59 35068 35070
= 35062 33860
spec 65 17 35067
refl 35061
law 35074
subst 35072 22231 70 35073 35075
subst 35063 35064 77 35071 35076
* 5 113
+ 21454 59
= 35078 35079
spec 73 17 28595
spec 35080 5 35081
subst 35060 35061 77 35077 35082
* 13875 1
* 1 13875
= 35084 35085
spec 66 18 4272
spec 35086 1 35087
subst 35057 35058 77 35083 35088
gen 35089
gen 35090
gen 35091
mp 81 35055 35092
intro 35093
* 17 33985
+ 69 220
= 35095 35096
imp 72 35097
all 35098
* 5 31018
+ 59 24982
= 35100 35101
ind 72
* 17 18477
= 35104 1
= 69 1
+ 59 0
+ 69 0
= 35108 1243
refl 35107
law 35110
subst 35109 0 24982 35005 35111
= 1 35108
add0 59
law 35114
subst 35113 35107 59 35115 35111
subst 35106 35107 35101 35112 35116
= 35104 70
refl 35100
law 35119
subst 35118 31018 1 31022 35120
subst 35105 59 35101 35117 35121
mp 35102 35103 35122
* 112 33999
= 35124 1
* 17 9
* 112 661
= 35127 1
+ 68 17
* 112 18
+ 35130 112
= 35131 1
+ 71 17
+ 800 148
+ 35134 112
= 35135 1
+ 70 17
+ 69 35137
+ 148 112
+ 800 35139
= 35140 1262
mulS 17 1
law 35142
subst 33700 220 35137 35143 33702
refl 35138
law 35145
subst 35141 35137 220 35144 35146
+ 35134 1
+ 800 24894
= 35148 35149
+ 453 5
+ 35151 1
+ 453 8
= 35152 35153
all 35154
spec 23 69 4272
spec 35155 70 35156
spec 35150 17 35157
subst 35136 35138 35096 35147 35158
= 35131 26459
refl 35129
law 35161
subst 35160 68 71 4272 35162
subst 35132 35133 35096 35159 35163
mulS 17 8
law 35165
subst 35128 35129 35096 35164 35166
= 35124 744
refl 35095
law 35169
subst 35168 33985 9 34002 35170
subst 35125 35126 35096 35167 35171
intro 35172
gen 35173
mp 35099 35123 35174
gen 35175
gen 35176
mp 75 35094 35177
intro 35178
= 221 33396
imp 65 35180
all 35181
= 34985 48
ind 65
= 24982 1
* 0 5
= 1 35186
spec 49 1 4272
refl 48
law 35189
subst 35187 48 0 35188 35190
subst 35185 0 48 35191 34995
mp 35183 35184 35192
= 33780 1
= 35021 1
+ 64 5
= 1 25668
spec 62 1 4272
spec 61 5 35198
refl 33396
law 35200
subst 35197 33396 35196 35199 35201
= 35021 42
refl 35019
law 35204
subst 35203 59 64 4272 35205
subst 35195 35196 33396 35202 35206
subst 35194 35019 33396 35207 35026
intro 35208
gen 35209
mp 35182 35193 35210
gen 35211
mp 67 35179 35212
intro 35213
* 6 193
+ 221 193
= 35215 35216
imp 61 35217
all 35218
+ 34985 0
= 33513 35220
ind 61
= 33517 1
+ 24982 0
= 1 35224
add0 34985
law 35226
refl 35220
law 35228
subst 35225 35220 34985 35227 35229
subst 16566 34985 35220 35230 34998
subst 35223 0 35220 35231 33521
mp 35221 35222 35232
* 168 6
= 35234 1
+ 345 168
= 35236 1
+ 60 6
+ 69 5
+ 35239 168
= 35240 1
+ 60 5
s 35242
+ 35239 17
s 35244
= 35245 1
+ 35019 1
s 35247
+ 35021 5
s 35249
= 35250 1
+ 35019 193
+ 35021 6
= 35253 34218
refl 35252
law 35255
subst 35254 35019 221 35029 35256
= 1 35253
addS 35019 1
law 35259
subst 35258 35252 35248 35260 35256
subst 35251 35252 35216 35257 35261
= 35245 193
+ 35239 1
+ 1243 5
= 35264 35265
+ 890 1
+ 1262 5
= 35267 35268
all 35269
spec 29 59 4272
spec 35270 1 35271
spec 35266 5 35272
refl 35243
law 35274
subst 35263 35242 35247 35273 35275
subst 35246 35248 35216 35262 35276
addS 60 5
law 35278
subst 35241 35243 35216 35277 35279
= 35236 34222
subst 35281 58 60 4272 33634
subst 35237 35238 35216 35280 35282
mulS 6 1
law 35284
subst 35235 33632 35216 35283 35285
intro 35286
gen 35287
mp 35219 35233 35288
gen 35289
mp 63 35214 35290
intro 35291
* 51 193
= 35293 193
imp 56 35294
all 35295
= 33270 0
ind 56
mp 35297 35298 33352
* 51 6
= 35300 1
+ 55 51
+ 291 51
= 35303 1
+ 55 0
s 35305
+ 291 0
s 35307
= 35308 1
s 55
= 292 193
refl 35310
law 35312
subst 35311 55 1 4272 35313
= 35308 193
add0 55
law 35316
refl 35306
law 35318
subst 35315 35305 55 35317 35319
subst 35309 35310 193 35314 35320
addS 55 0
law 35322
subst 35304 35306 193 35321 35323
mulS 51 1
law 35325
subst 35301 35302 193 35324 35326
intro 35327
gen 35328
mp 35296 35299 35329
mp 57 35292 35330
intro 35331
= 18708 1
+ 34985 1
+ 24982 5
= 35335 1
= 35335 13
refl 35334
law 35338
subst 35337 34985 0 34995 35339
subst 35336 2 1 34967 35340
mulS 1 0
law 35342
subst 35333 35334 1 35341 35343
gen 35344
mp 54 35332 35345
intro 35346
* 0 193
= 35348 0
imp 49 35349
all 35350
* 0 0
= 35352 0
ind 49
mul0 0
law 35355
mp 35353 35354 35356
* 0 6
= 35358 1
+ 48 0
+ 35186 0
= 35361 1
add0 48
law 35363
subst 35362 48 0 4272 35364
mulS 0 1
law 35366
subst 35359 35360 0 35365 35367
intro 35368
gen 35369
mp 35351 35357 35370
mp 50 35347 35371
intro 35372
= 113 25
imp 35374 17456
= 128 8
imp 35376 33713
all 35377
spec 40 17 4272
spec 35378 5 35379
spec 35375 1 35380
= 135 1
= 34274 1
spec 14 5 31014
subst 35383 13 8 35384 4272
subst 35382 42 8 35385 34310
mp 36 35381 35386
intro 35387
gen 35388
gen 35389
gen 35390
mp 47 35373 35391
intro 35392
+ 17 193
= 35394 33985
imp 35395 37
imp 38 35396
all 35397
= 18477 31018
imp 35399 104
ind 38
subst 34947 31018 1 31022 4272
subst 5340 18477 1 35402 34234
intro 35403
mp 35400 35401 35404
= 34270 9
inj 25 8
law 35407
+ 112 6
= 35409 1
subst 35410 33985 9 34002 4272
= 1 35409
addS 17 1
law 35413
refl 35394
law 35415
subst 35412 35394 34270 35414 35416
subst 34272 35394 9 35411 35417
mp 35406 35408 35418
mp 36 4272 35419
intro 35420
intro 35421
gen 35422
mp 35398 35405 35423
gen 35424
gen 35425
mp 41 35393 35426
intro 35427
+ 112 18
= 35429 1
+ 13875 5
= 35431 1
+ 28505 1
+ 17 112
+ 35434 1
= 35435 29193
spec 28455 17 28456
spec 35436 1 35437
= 35431 13
spec 26460 5 26461
refl 19
law 35441
subst 35439 18 28505 35440 35442
subst 35432 35433 31 35438 35443
= 1 35431
+ 13875 1
= 35446 3888
spec 20959 5 20960
spec 35447 1 35448
subst 35445 19 20 35449 35442
subst 35430 19 31 35444 35450
gen 35451
gen 35452
gen 35453
mp 35 35428 35454
intro 35455
+ 17 13
+ 135 17
= 1 35458
spec 20959 1 20960
spec 28454 5 35460
refl 26
law 35462
subst 35459 26 35457 35461 35463
= 35429 113
refl 20
law 35466
subst 35465 8 13 28735 35467
subst 35430 35457 26 35464 35468
subst 35432 20 26 35469 35449
gen 35470
gen 35471
gen 35472
mp 30 35456 35473
intro 35474
+ 18 193
+ 17 33985
= 35476 35477
imp 21 35478
all 35479
+ 8 0
+ 5 31018
= 35481 35482
ind 21
+ 18 0
= 35485 1
= 18 25
= 1 18477
refl 31018
law 35489
subst 35488 31018 1 31022 35490
subst 35487 1 31018 35491 18283
add0 8
law 35493
subst 35486 8 35482 35492 35494
mp 35483 35484 35495
+ 13875 6
= 35497 1
s 19
s 35431
= 35500 1
s 20
s 35429
= 35503 1
+ 17 9
+ 112 661
= 35506 113
refl 35505
law 35508
subst 35507 9 33985 34005 35509
= 1 35506
addS 17 8
law 35512
subst 35511 35505 35502 35513 35509
subst 35504 35505 35477 35510 35514
= 35500 193
refl 35499
law 35517
subst 35516 19 20 4272 35518
subst 35501 35502 35477 35515 35519
addS 18 1
law 35521
subst 35498 35499 35477 35520 35522
intro 35523
gen 35524
mp 35480 35496 35525
gen 35526
gen 35527
mp 24 35475 35528
intro 35529
= 33985 30960
imp 14 35531
all 35532
= 31018 2
ind 14
= 1 24483
refl 2
law 35537
subst 35536 2 1 34967 35538
subst 34945 1 2 35539 31022
mp 35534 35535 35540
s 13
= 1 30963
spec 11 1 4272
spec 10 5 35544
subst 35543 30960 35542 35545 31034
= 661 193
refl 9
law 35548
subst 35547 8 13 4272 35549
subst 33998 35542 30960 35546 35550
subst 34230 9 30960 35551 34002
intro 35552
gen 35553
mp 35533 35541 35554
gen 35555
mp 16 35530 35556
intro 35557
+ 6 193
s 33985
= 35559 35560
imp 10 35561
all 35562
+ 193 0
= 35564 31019
ind 10
+ 6 0
= 35567 1
subst 34172 1 31018 35491 34194
add0 193
law 35570
subst 35568 193 31019 35569 35571
mp 35565 35566 35572
+ 168 6
= 35574 1
s 7
s 30966
= 35577 1
s 9
s 661
= 35580 193
refl 35579
law 35582
subst 35581 9 33985 34005 35583
= 35577 193
refl 35576
law 35586
subst 35585 7 9 4272 35587
subst 35578 35579 35560 35584 35588
addS 6 1
law 35590
subst 35575 35576 35560 35589 35591
intro 35592
gen 35593
mp 35563 35573 35594
gen 35595
mp 12 35558 35596
intro 35597
+ 0 193
= 35599 193
imp 3 35600
all 35601
= 33344 0
ind 3
mp 35603 35604 18379
+ 0 6
= 35606 1
s 2
s 24483
= 35609 193
refl 35608
law 35611
subst 35610 2 1 4272 35612
addS 0 1
law 35614
subst 35607 35608 193 35613 35615
intro 35616
gen 35617
mp 35602 35605 35618
mp 4 35598 35619"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 11
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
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
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 11 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 4 result12 bodyOk)))))))))))))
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
