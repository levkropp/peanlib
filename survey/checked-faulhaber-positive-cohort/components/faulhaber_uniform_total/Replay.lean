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
all 355"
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
s 263
v n9
* 273 274
s 275
= 169 276
imp 277 89
all 278
imp 279 89
v n10
* 1 276
+ 282 17
= 281 283
imp 284 89
all 285
imp 286 89
imp 287 89
imp 280 288
imp 289 89
v n8
s 291
+ 292 1
= 293 263
imp 294 89
all 295
imp 296 89
imp 297 191
+ 263 1
= 299 291
imp 300 89
all 301
imp 302 89
+ 291 112
v n11
= 304 305
s 51
+ 307 1
= 308 238
imp 309 89
all 310
imp 311 89
+ 243 51
= 17 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 312 318
imp 319 89
v n16
= 169 321
imp 322 89
all 323
imp 324 89
* 168 112
s 326
= 7 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 5
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
* 168 5
s 341
+ 342 1
s 168
* 344 112
s 345
= 343 346
imp 347 89
all 348
imp 349 89
* 1 346
+ 351 341
= 127 352
imp 353 89
all 354
imp 355 89
imp 356 89
imp 350 357
imp 358 89
imp 340 359
imp 325 360
all 361
all 362
+ 273 1
v n14
s 365
* 366 5
s 367
= 364 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 263
= 17 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 381 89
imp 363 382
imp 383 89
imp 384 89
imp 320 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
v n13
= 169 394
imp 395 89
all 396
imp 397 89
imp 398 360
all 399
all 400
s 127
+ 402 1
s 305
* 404 5
s 405
= 403 406
imp 407 89
all 408
imp 409 89
* 1 406
+ 411 127
= 17 412
imp 413 89
all 414
imp 415 89
imp 416 89
imp 410 417
imp 418 89
imp 419 89
imp 401 420
imp 421 89
imp 422 89
imp 320 423
imp 424 89
imp 425 89
all 426
imp 427 89
imp 428 89
all 429
imp 430 89
= 169 291
imp 432 89
all 433
imp 434 89
imp 435 360
all 436
all 437
+ 256 1
v n6
s 440
* 441 5
s 442
= 439 443
imp 444 89
all 445
imp 446 89
* 1 443
+ 448 112
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 447 454
imp 455 89
imp 456 89
imp 438 457
imp 458 89
imp 459 89
imp 320 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
* 59 127
= 469 17
imp 470 89
imp 468 471
imp 472 89
imp 473 89
imp 431 474
imp 475 89
imp 476 89
imp 393 477
imp 478 89
imp 479 89
imp 306 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 303 494
imp 495 89
imp 298 496
imp 497 89
= 17 59
imp 499 89
imp 498 500
imp 501 89
imp 502 89
imp 290 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
s 18
+ 512 1
s 256
* 514 127
s 515
= 513 516
imp 517 89
all 518
imp 519 89
* 1 516
+ 521 18
= 263 522
imp 523 89
all 524
imp 525 89
imp 526 89
imp 520 527
imp 528 89
imp 529 89
imp 511 530
imp 531 89
imp 532 89
imp 272 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 255 541
all 542
imp 543 89
imp 251 544
imp 545 89
imp 546 89
imp 251 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 552 89
all 553
imp 554 89
all 555
all 556
all 557
= 7 256
imp 559 89
all 560
imp 561 89
* 256 1
+ 563 5
= 564 17
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
imp 571 89
all 572
imp 573 89
all 574
all 575
* 327 1
+ 577 5
= 578 127
imp 579 89
all 580
imp 581 89
imp 582 89
imp 331 583
imp 584 89
imp 585 340
all 586
all 587
all 588
all 589
imp 340 89
all 591
imp 592 89
all 593
all 594
all 595
= 0 0
imp 186 597
+ 127 112
= 599 263
= 169 281
imp 601 89
all 602
imp 603 89
imp 604 360
all 605
all 606
* 292 5
s 608
= 364 609
imp 610 89
all 611
imp 612 89
* 1 609
+ 614 263
= 17 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 613 620
imp 621 89
imp 622 89
imp 607 623
imp 624 89
imp 625 89
imp 320 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
= 169 274
imp 635 89
all 636
imp 637 89
imp 638 360
all 639
all 640
v n7
s 642
* 643 5
s 644
= 403 645
imp 646 89
all 647
imp 648 89
* 1 645
+ 650 127
= 17 651
imp 652 89
all 653
imp 654 89
imp 655 89
imp 649 656
imp 657 89
imp 658 89
imp 641 659
imp 660 89
imp 661 89
imp 320 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 667 89
all 668
imp 669 89
* 59 0
= 671 17
imp 672 89
imp 468 673
imp 674 89
imp 675 89
imp 670 676
imp 677 89
imp 678 89
imp 634 679
imp 680 89
imp 681 89
imp 600 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
imp 693 89
all 694
imp 695 89
imp 204 696
imp 697 89
imp 598 698
imp 699 89
imp 186 700
all 701
all 702
= 169 0
imp 704 89
all 705
imp 706 89
imp 707 360
all 708
all 709
imp 320 89
imp 710 711
imp 712 89
imp 713 89
imp 320 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
= 231 17
imp 723 89
all 724
imp 725 89
= 231 5
imp 727 89
all 728
imp 729 89
= 231 69
imp 731 89
all 732
imp 733 89
imp 730 734
imp 726 735
all 736
all 737
* 112 1
= 739 17
imp 740 89
all 741
imp 742 89
= 739 69
imp 744 89
all 745
imp 746 89
imp 743 747
all 748
all 749
all 750
imp 173 108
all 752
all 753
= 25 69
imp 755 89
all 756
imp 757 89
imp 730 758
all 759
all 760
= 8 112
imp 762 89
all 763
imp 764 89
= 59 17
imp 766 89
all 767
imp 768 89
imp 765 769
imp 730 770
all 771
imp 121 89
imp 772 773
imp 774 89
imp 775 89
imp 730 776
imp 777 89
imp 778 89
all 779
imp 780 89
all 781
all 782
imp 730 197
all 784
* 5 5
* 5 786
s 787
= 58 788
imp 789 89
all 790
imp 791 89
imp 730 792
all 793
* 112 17
* 795 59
* 148 70
= 796 797
all 798
all 799
all 800
all 801
= 231 127
imp 803 89
all 804
imp 805 89
= 8 127
imp 807 89
all 808
imp 809 89
= 59 263
imp 811 89
all 812
imp 813 89
imp 810 814
imp 730 815
all 816
= 25 112
imp 818 89
all 819
imp 820 89
= 7 17
imp 822 89
all 823
imp 824 89
* 168 263
s 826
* 827 5
* 256 263
s 829
* 830 1
s 831
= 828 832
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 825 839
imp 821 840
imp 817 841
imp 806 842
all 843
all 844
all 845
all 846
s 70
* 5 848
+ 849 1
* 17 850
s 851
s 69
* 853 848
= 852 854
all 855
all 856
all 857
= 59 112
imp 859 89
all 860
imp 861 89
imp 204 862
imp 730 863
all 864
= 7 112
imp 866 89
all 867
imp 868 89
* 6 127
s 870
* 871 1
* 258 17
s 873
= 872 874
imp 875 89
all 876
imp 877 89
imp 869 878
all 879
imp 880 89
all 881
imp 882 89
imp 865 883
imp 726 884
all 885
all 886
s 563
+ 795 5
* 888 889
+ 17 890
* 1 889
+ 892 17
* 893 256
+ 894 5
= 891 895
all 896
all 897
all 898
all 899
* 258 1
= 901 5
imp 902 89
all 903
imp 904 89
+ 263 5
= 906 265
imp 907 89
all 908
imp 909 89
imp 910 89
imp 262 911
imp 912 89
imp 905 913
imp 272 914
all 915
all 916
all 917
all 918
all 919
= 231 112
imp 921 89
all 922
imp 923 89
= 59 127
imp 925 89
all 926
imp 927 89
imp 765 928
imp 730 929
all 930
= 5 265
imp 932 89
all 933
imp 934 89
imp 935 89
imp 262 936
imp 937 89
= 169 263
imp 939 89
all 940
imp 941 89
* 168 440
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 642 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
= 112 950
imp 958 89
all 959
imp 960 89
imp 961 89
imp 948 962
imp 963 89
imp 957 964
imp 942 965
all 966
all 967
imp 968 89
imp 938 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 765 974
imp 931 975
imp 924 976
all 977
all 978
all 979
all 980
imp 340 810
all 982
all 983
all 984
all 985
imp 200 825
all 987
all 988
= 403 273
imp 990 89
all 991
imp 992 89
* 402 5
+ 994 112
= 995 263
* 402 1
+ 997 17
= 998 263
imp 999 204
imp 996 1000
imp 993 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
= 169 256
imp 1009 89
all 1010
imp 1011 89
+ 563 17
= 1013 127
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1012 1018
imp 1019 89
= 564 127
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 562 1025
imp 1026 89
imp 1027 104
imp 1020 1028
all 1029
all 1030
all 1031
all 1032
imp 340 585
all 1034
all 1035
all 1036
all 1037
= 7 258
imp 1039 89
all 1040
imp 1041 89
+ 264 5
= 263 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 104
imp 272 1051
all 1052
all 1053
all 1054
all 1055
all 1056
= 128 5
imp 1058 89
all 1059
imp 1060 89
* 168 127
s 1062
= 7 1063
imp 1064 89
all 1065
imp 1066 89
* 1 1063
+ 1068 5
= 112 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1067 1074
imp 1075 89
imp 957 1076
imp 942 1077
all 1078
all 1079
imp 1080 89
all 1081
imp 1082 89
imp 1061 1083
imp 772 1084
imp 730 1085
all 1086
all 1087
all 1088
all 1089
s 994
= 439 1091
imp 1092 89
all 1093
imp 1094 89
* 1 1091
+ 1096 112
= 17 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1095 1102
imp 1103 89
= 169 440
imp 1105 89
all 1106
imp 1107 89
* 168 642
s 1109
= 7 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 5
= 291 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 340
imp 1108 1124
all 1125
all 1126
imp 1127 89
imp 1104 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
all 1136
all 1137
all 1138
all 1139
* 168 291
s 1141
= 7 1142
imp 1143 89
all 1144
imp 1145 89
* 1 1142
+ 1147 5
= 274 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1146 1153
imp 1154 89
imp 1155 957
imp 942 1156
all 1157
all 1158
= 169 112
imp 1160 89
all 1161
imp 1162 89
= 263 1069
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1067 1168
imp 1169 89
imp 1170 957
imp 1163 1171
imp 1159 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
imp 1108 360
all 1181
all 1182
imp 1104 89
imp 1183 1184
imp 1185 89
imp 1186 89
imp 320 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
= 169 441
imp 1196 89
all 1197
imp 1198 89
imp 1199 360
all 1200
all 1201
* 402 112
s 1203
+ 1204 1
s 402
* 1206 5
s 1207
= 1205 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 1203
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
imp 1221 89
imp 1202 1222
imp 1223 89
imp 1224 89
imp 320 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1195 1233
all 1234
all 1235
imp 1195 89
all 1237
imp 1238 89
all 1239
+ 263 112
= 1241 440
= 169 305
imp 1243 89
all 1244
imp 1245 89
imp 1246 360
all 1247
all 1248
s 274
* 1250 5
s 1251
= 364 1252
imp 1253 89
all 1254
imp 1255 89
* 1 1252
+ 1257 263
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1256 1263
imp 1264 89
imp 1265 89
imp 1249 1266
imp 1267 89
imp 1268 89
imp 320 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
= 403 609
imp 1278 89
all 1279
imp 1280 89
+ 614 127
= 17 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1281 1287
imp 1288 89
imp 1289 89
imp 607 1290
imp 1291 89
imp 1292 89
imp 320 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
+ 643 1
= 1302 440
imp 1303 89
all 1304
imp 1305 89
= 127 0
imp 1306 1307
+ 440 1
= 1309 642
imp 1310 89
all 1311
imp 1312 89
+ 274 112
= 1314 281
v n15
= 169 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 360
all 1321
all 1322
s 394
* 1324 5
s 1325
= 364 1326
imp 1327 89
all 1328
imp 1329 89
* 1 1326
+ 1331 263
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
imp 1339 89
imp 1323 1340
imp 1341 89
imp 1342 89
imp 320 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 169 365
imp 1352 89
all 1353
imp 1354 89
imp 1355 360
all 1356
all 1357
v n12
s 1359
* 1360 5
s 1361
= 403 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 127
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
imp 1375 89
imp 1358 1376
imp 1377 89
imp 1378 89
imp 320 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
* 59 291
= 1388 17
imp 1389 89
imp 468 1390
imp 1391 89
imp 1392 89
imp 1387 1393
imp 1394 89
imp 1395 89
imp 1351 1396
imp 1397 89
imp 1398 89
imp 1315 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1313 1413
imp 1414 89
imp 1308 1415
imp 1416 89
imp 470 1417
imp 468 1418
imp 1301 1419
imp 1277 1420
imp 1242 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428
= 51 0
imp 255 1430
+ 0 112
= 1432 127
= 364 645
imp 1434 89
all 1435
imp 1436 89
+ 650 263
= 17 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1437 1443
imp 1444 89
imp 1445 89
imp 641 1446
imp 1447 89
imp 1448 89
imp 320 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
= 403 238
imp 1458 89
all 1459
imp 1460 89
+ 243 127
= 17 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 1469 89
imp 710 1470
imp 1471 89
imp 1472 89
imp 320 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
* 59 51
= 1482 17
imp 1483 89
imp 468 1484
imp 1485 89
imp 1486 89
imp 1481 1487
imp 1488 89
imp 1489 89
imp 1457 1490
imp 1491 89
imp 1492 89
imp 1433 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 97 1507
imp 1508 89
imp 1431 1509
imp 1510 89
all 1511
imp 186 89
imp 1513 204
all 1514
all 1515
= 439 238
imp 1517 89
all 1518
imp 1519 89
+ 243 112
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 89
imp 710 1529
imp 1530 89
imp 1531 89
imp 320 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
= 1 51
imp 1540 1541
all 1542
= 439 1208
imp 1544 89
all 1545
imp 1546 89
+ 1213 112
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 1555 89
imp 1202 1556
imp 1557 89
imp 1558 89
imp 320 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
= 169 642
imp 1568 89
all 1569
imp 1570 89
imp 1571 360
all 1572
all 1573
* 273 5
s 1575
= 439 1576
imp 1577 89
all 1578
imp 1579 89
* 1 1576
+ 1581 112
= 17 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1580 1587
imp 1588 89
imp 1589 89
imp 1574 1590
imp 1591 89
imp 1592 89
imp 320 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
* 168 1
= 5 1602
imp 1603 89
imp 1601 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1567 1609
all 1610
all 1611
= 403 1576
imp 1613 89
all 1614
imp 1615 89
+ 1581 127
= 17 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1616 1622
imp 1623 89
imp 1624 89
imp 1574 1625
imp 1626 89
imp 1627 89
imp 320 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1601 104
imp 1636 1637
all 1638
all 1639
all 1640
imp 468 470
imp 1301 1642
imp 1277 1643
imp 1242 1644
imp 1417 1645
all 1646
all 1647
all 1648
all 1649
all 1650
all 1651
all 1652
+ 256 17
= 1654 127
= 364 127
imp 1656 89
all 1657
imp 1658 89
= 5 0
imp 1659 1660
= 128 263
imp 1662 89
all 1663
imp 1664 89
+ 642 112
= 1666 291
= 364 406
imp 1668 89
all 1669
imp 1670 89
+ 411 263
= 17 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 1679 89
imp 401 1680
imp 1681 89
imp 1682 89
imp 320 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
= 169 1359
imp 1692 89
all 1693
imp 1694 89
imp 1695 360
all 1696
all 1697
s 281
* 1699 5
s 1700
= 403 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 127
= 17 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
imp 1714 89
imp 1698 1715
imp 1716 89
imp 1717 89
imp 320 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
* 59 263
= 1727 17
imp 1728 89
imp 468 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
imp 1734 89
imp 1691 1735
imp 1736 89
imp 1737 89
imp 1667 1738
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
imp 1665 1752
imp 1753 89
imp 1661 1754
imp 1755 89
= 364 402
imp 1757 89
all 1758
imp 1759 89
imp 1760 191
= 403 263
imp 1762 89
all 1763
imp 1764 89
+ 643 112
= 1766 291
= 169 1360
imp 1768 89
all 1769
imp 1770 89
imp 1771 360
all 1772
all 1773
s 1699
* 1775 5
s 1776
= 403 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 127
= 17 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
imp 1790 89
imp 1774 1791
imp 1792 89
imp 1793 89
imp 320 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 474
imp 1803 89
imp 1804 89
imp 1691 1805
imp 1806 89
imp 1807 89
imp 1767 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1765 1822
imp 1823 89
imp 1761 1824
imp 1825 89
s 273
+ 1827 1
= 1828 402
imp 1829 89
all 1830
imp 1831 89
imp 1832 216
= 1766 292
= 169 1324
imp 1835 89
all 1836
imp 1837 89
imp 1838 360
all 1839
all 1840
s 404
* 1842 5
s 1843
= 364 1844
imp 1845 89
all 1846
imp 1847 89
* 1 1844
+ 1849 263
= 17 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1848 1855
imp 1856 89
imp 1857 89
imp 1841 1858
imp 1859 89
imp 1860 89
imp 320 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
+ 263 127
* 59 1870
= 1871 17
imp 1872 89
imp 468 1873
imp 1874 89
imp 1875 89
imp 1802 1876
imp 1877 89
imp 1878 89
imp 1869 1879
imp 1880 89
imp 1881 89
imp 1834 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 993 1896
imp 1897 89
imp 1833 1898
imp 1899 89
imp 1826 1900
imp 1756 1901
imp 1655 1902
all 1903
all 1904
all 1905
all 1906
all 1907
imp 1195 730
all 1909
all 1910
= 439 17
imp 1912 89
all 1913
imp 1914 89
imp 1915 191
imp 1301 474
imp 1917 89
imp 1918 89
imp 1277 1919
imp 1920 89
imp 1921 89
imp 1242 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 821 1936
imp 1937 89
imp 1916 1938
imp 1939 89
imp 1940 191
imp 1915 1941
all 1942
all 1943
all 1944
= 403 112
imp 1946 89
all 1947
imp 1948 89
imp 1949 1660
= 113 127
imp 1951 89
all 1952
imp 1953 89
+ 440 112
= 1955 642
= 364 1701
imp 1957 89
all 1958
imp 1959 89
+ 1706 263
= 17 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 1968 89
imp 1698 1969
imp 1970 89
imp 1971 89
imp 320 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
= 403 1252
imp 1981 89
all 1982
imp 1983 89
+ 1257 127
= 17 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1984 1990
imp 1991 89
imp 1992 89
imp 1249 1993
imp 1994 89
imp 1995 89
imp 320 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 1732
imp 2005 89
imp 2006 89
imp 1980 2007
imp 2008 89
imp 2009 89
imp 1956 2010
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
imp 2021 89
all 2022
imp 2023 89
imp 1954 2024
imp 2025 89
imp 1950 2026
imp 2027 89
imp 1949 191
imp 2004 474
imp 2030 89
imp 2031 89
imp 1980 2032
imp 2033 89
imp 2034 89
imp 1956 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 1954 2049
imp 2050 89
imp 2029 2051
imp 2052 89
imp 2053 104
imp 2028 2054
all 2055
all 2056
all 2057
all 2058
imp 180 1430
= 599 127
imp 670 1487
imp 2062 89
imp 2063 89
imp 1457 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 92 2081
imp 2082 89
imp 2060 2083
imp 2084 89
all 2085
= 403 256
imp 2087 89
all 2088
imp 2089 89
imp 2090 191
= 439 127
imp 2092 89
all 2093
imp 2094 89
+ 441 112
= 2096 642
= 169 404
imp 2098 89
all 2099
imp 2100 89
imp 2101 360
all 2102
all 2103
s 1250
* 2105 5
s 2106
= 403 2107
imp 2108 89
all 2109
imp 2110 89
* 1 2107
+ 2112 127
= 17 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2111 2118
imp 2119 89
imp 2120 89
imp 2104 2121
imp 2122 89
imp 2123 89
imp 320 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 474
imp 2133 89
imp 2134 89
imp 1980 2135
imp 2136 89
imp 2137 89
imp 2097 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2095 2152
imp 2153 89
imp 2091 2154
imp 2155 89
+ 1206 1
= 2157 256
imp 2158 89
all 2159
imp 2160 89
imp 2161 216
= 439 402
imp 2163 89
all 2164
imp 2165 89
= 2096 643
= 364 1777
imp 2168 89
all 2169
imp 2170 89
+ 1782 263
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
imp 2179 89
imp 1774 2180
imp 2181 89
imp 2182 89
imp 320 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2132 1876
imp 2192 89
imp 2193 89
imp 2191 2194
imp 2195 89
imp 2196 89
imp 2167 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2166 2211
imp 2212 89
imp 2162 2213
imp 2214 89
imp 2156 2215
imp 2028 2216
all 2217
all 2218
all 2219
all 2220
imp 1940 89
all 2222
imp 2223 89
all 2224
all 2225
* 402 440
s 2227
= 169 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 17
= 642 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 1659 191
imp 1726 474
imp 2243 89
imp 2244 89
imp 1691 2245
imp 2246 89
imp 2247 89
imp 1667 2248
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
imp 1665 2262
imp 2263 89
imp 2242 2264
imp 2265 89
imp 2266 500
imp 2267 89
imp 2268 89
imp 2241 2269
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
all 2280
all 2281
all 2282
all 2283
= 7 440
imp 2285 89
all 2286
imp 2287 89
* 273 1359
s 2289
= 169 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 17
= 394 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
+ 404 1
= 2304 263
imp 2305 89
all 2306
imp 2307 89
imp 2308 191
= 299 305
imp 2310 89
all 2311
imp 2312 89
= 304 365
v n19
= 169 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 360
all 2320
all 2321
v n17
s 2323
* 2324 5
s 2325
= 364 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 263
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
imp 2339 89
imp 2322 2340
imp 2341 89
imp 2342 89
imp 320 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 477
imp 2352 89
imp 2353 89
imp 2314 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2313 2368
imp 2369 89
imp 2309 2370
imp 2371 89
imp 2372 500
imp 2373 89
imp 2374 89
imp 2303 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 530
imp 2384 89
imp 2385 89
imp 272 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2288 2394
all 2395
imp 2396 89
imp 1624 2397
imp 2398 89
imp 2399 89
imp 251 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
* 273 642
s 2409
= 169 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 17
= 291 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
+ 441 1
= 2424 263
imp 2425 89
all 2426
imp 2427 89
imp 2428 191
= 299 440
imp 2430 89
all 2431
imp 2432 89
= 304 274
= 364 1362
imp 2435 89
all 2436
imp 2437 89
+ 1367 263
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 2446 89
imp 1358 2447
imp 2448 89
imp 2449 89
imp 320 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 477
imp 2459 89
imp 2460 89
imp 2434 2461
imp 2462 89
imp 2463 89
all 2464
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
imp 2433 2475
imp 2476 89
imp 2429 2477
imp 2478 89
imp 2479 500
imp 2480 89
imp 2481 89
imp 2423 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
s 599
+ 2491 1
* 1827 5
s 2493
= 2492 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 599
= 17 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
= 7 441
imp 2508 89
all 2509
imp 2510 89
imp 2511 2394
all 2512
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 89
imp 251 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2490 2525
imp 2408 2526
all 2527
all 2528
all 2529
all 2530
all 2531
all 2532
= 7 263
imp 2534 89
all 2535
imp 2536 89
* 273 305
s 2538
= 169 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 17
= 1359 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
+ 1699 1
= 2553 263
imp 2554 89
all 2555
imp 2556 89
imp 2557 191
= 299 281
imp 2559 89
all 2560
imp 2561 89
= 304 394
v n18
= 169 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 360
all 2569
all 2570
s 321
* 2572 5
s 2573
= 364 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 263
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
imp 2587 89
imp 2571 2588
imp 2589 89
imp 2590 89
imp 320 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 477
imp 2600 89
imp 2601 89
imp 2563 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2562 2616
imp 2617 89
imp 2558 2618
imp 2619 89
imp 2620 500
imp 2621 89
imp 2622 89
imp 2552 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 530
imp 2632 89
imp 2633 89
imp 272 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2537 2642
all 2643
imp 2644 89
imp 1104 2645
imp 2646 89
imp 2647 89
imp 251 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
= 7 273
imp 2660 89
all 2661
imp 2662 89
imp 2663 2642
all 2664
imp 2665 89
imp 1555 2666
imp 2667 89
imp 2668 89
imp 251 2669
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
imp 2659 2680
all 2681
* 273 281
s 2683
= 169 2684
imp 2685 89
all 2686
imp 2687 89
* 1 2684
+ 2689 17
= 305 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2688 2695
imp 2696 89
+ 1250 1
= 2698 263
imp 2699 89
all 2700
imp 2701 89
imp 2702 191
= 299 274
imp 2704 89
all 2705
imp 2706 89
= 304 1359
= 169 2323
imp 2709 89
all 2710
imp 2711 89
imp 2712 360
all 2713
all 2714
s 1316
* 2716 5
s 2717
= 364 2718
imp 2719 89
all 2720
imp 2721 89
* 1 2718
+ 2723 263
= 17 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2722 2729
imp 2730 89
imp 2731 89
imp 2715 2732
imp 2733 89
imp 2734 89
imp 320 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 477
imp 2744 89
imp 2745 89
imp 2708 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2707 2760
imp 2761 89
imp 2703 2762
imp 2763 89
imp 2764 500
imp 2765 89
imp 2766 89
imp 2697 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 530
imp 2776 89
imp 2777 89
imp 272 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 255 2786
all 2787
imp 2788 89
imp 1528 2789
imp 2790 89
imp 2791 89
imp 251 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
ind 2659
hyp
spec 2801 0 2805
imp 2697 503
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 530
imp 2815 89
imp 2816 89
imp 272 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 255 2825
all 2826
imp 2827 89
imp 251 2828
imp 2829 89
imp 2830 89
imp 251 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
= 1359 283
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 280 2844
imp 2845 89
imp 2846 503
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 530
imp 2855 89
imp 2856 89
imp 272 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 255 2865
all 2866
imp 2867 89
imp 251 2868
imp 2869 89
imp 2870 89
imp 251 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
all 2879
spec 557 17 2805
spec 2880 5 2881
spec 2839 1 2882
mp 555 2806 2883
intro 2884
mp 2803 2804 2885
= 439 2494
imp 2887 89
all 2888
imp 2889 89
+ 2499 112
= 17 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2890 2896
imp 2897 89
imp 2898 2514
imp 2899 89
imp 2900 89
imp 251 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2490 89
all 2913
* 402 291
s 2915
= 169 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 17
= 274 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
= 1302 127
imp 2930 89
all 2931
imp 2932 89
imp 2933 191
= 128 642
imp 2935 89
all 2936
imp 2937 89
= 1666 281
imp 1351 2245
imp 2940 89
imp 2941 89
imp 2939 2942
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
imp 2938 2956
imp 2957 89
imp 2934 2958
imp 2959 89
imp 2960 500
imp 2961 89
imp 2962 89
imp 2929 2963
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
* 402 274
s 2975
= 169 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 17
= 281 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2989 2269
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
all 3000
= 305 2234
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2232 3006
imp 3007 89
imp 3008 2269
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
all 3019
all 3020
spec 2283 127 2805
spec 3021 112 3022
spec 3001 17 3023
spec 2974 5 3024
s 441
* 3026 5
s 3027
= 439 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 112
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
= 7 643
imp 3042 89
all 3043
imp 3044 89
* 273 394
s 3046
= 169 3047
imp 3048 89
all 3049
imp 3050 89
* 1 3047
+ 3052 17
= 365 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3051 3058
imp 3059 89
+ 1360 1
= 3061 263
imp 3062 89
all 3063
imp 3064 89
imp 3065 191
= 299 1359
imp 3067 89
all 3068
imp 3069 89
= 304 1316
v n20
= 169 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 360
all 3077
all 3078
s 2564
* 3080 5
s 3081
= 364 3082
imp 3083 89
all 3084
imp 3085 89
* 1 3082
+ 3087 263
= 17 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
imp 3095 89
imp 3079 3096
imp 3097 89
imp 3098 89
imp 320 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 477
imp 3108 89
imp 3109 89
imp 3071 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3070 3124
imp 3125 89
imp 3066 3126
imp 3127 89
imp 3128 500
imp 3129 89
imp 3130 89
imp 3060 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 530
imp 3140 89
imp 3141 89
imp 272 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3045 3150
all 3151
imp 3152 89
imp 3041 3153
imp 3154 89
imp 3155 89
imp 251 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
spec 3165 8 2805
= 364 443
imp 3169 89
all 3170
imp 3171 89
+ 448 263
= 17 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3172 3178
imp 3179 89
= 7 642
imp 3181 89
all 3182
imp 3183 89
imp 3184 3150
all 3185
imp 3186 89
imp 3180 3187
imp 3188 89
imp 3189 89
imp 251 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
* 441 291
s 3199
= 169 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 17
= 274 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
imp 1306 191
imp 1387 474
imp 3215 89
imp 3216 89
imp 1351 3217
imp 3218 89
imp 3219 89
imp 1315 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 1313 3234
imp 3235 89
imp 3214 3236
imp 3237 89
imp 3238 500
imp 3239 89
imp 3240 89
imp 3213 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
s 1241
+ 3250 1
= 3251 3028
imp 3252 89
all 3253
imp 3254 89
+ 3033 1241
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 3263 3153
imp 3264 89
imp 3265 89
imp 251 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3249 3274
imp 3198 3275
= 7 291
imp 3277 89
all 3278
imp 3279 89
* 273 365
s 3281
= 169 3282
imp 3283 89
all 3284
imp 3285 89
* 1 3282
+ 3287 17
= 1316 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3286 3293
imp 3294 89
+ 1324 1
= 3296 263
imp 3297 89
all 3298
imp 3299 89
imp 3300 191
= 299 394
imp 3302 89
all 3303
imp 3304 89
= 304 321
v n21
= 169 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 360
all 3312
all 3313
s 2315
* 3315 5
s 3316
= 364 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 263
= 17 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
imp 3330 89
imp 3314 3331
imp 3332 89
imp 3333 89
imp 320 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 477
imp 3343 89
imp 3344 89
imp 3306 3345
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
imp 3305 3359
imp 3360 89
imp 3301 3361
imp 3362 89
imp 3363 500
imp 3364 89
imp 3365 89
imp 3295 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 530
imp 3375 89
imp 3376 89
imp 272 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3280 3385
all 3386
imp 3387 89
imp 658 3388
imp 3389 89
imp 3390 89
imp 251 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
* 643 274
s 3400
= 169 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 17
= 281 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
= 293 642
imp 3415 89
all 3416
imp 3417 89
imp 3418 191
+ 642 1
= 3420 291
imp 3421 89
all 3422
imp 3423 89
+ 281 112
= 3425 305
= 403 1326
imp 3427 89
all 3428
imp 3429 89
+ 1331 127
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
imp 3438 89
imp 1323 3439
imp 3440 89
imp 3441 89
imp 320 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 474
imp 3451 89
imp 3452 89
imp 393 3453
imp 3454 89
imp 3455 89
imp 3426 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3424 3470
imp 3471 89
imp 3419 3472
imp 3473 89
imp 3474 500
imp 3475 89
imp 3476 89
imp 3414 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
s 643
* 3486 5
s 3487
= 2492 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 599
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
= 7 292
imp 3502 89
all 3503
imp 3504 89
imp 3505 3385
all 3506
imp 3507 89
imp 3501 3508
imp 3509 89
imp 3510 89
imp 251 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3485 3519
imp 3399 3520
all 3521
* 273 1316
s 3523
= 169 3524
imp 3525 89
all 3526
imp 3527 89
* 1 3524
+ 3529 17
= 321 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3528 3535
imp 3536 89
+ 366 1
= 3538 263
imp 3539 89
all 3540
imp 3541 89
imp 3542 191
= 299 365
imp 3544 89
all 3545
imp 3546 89
= 304 2323
v n22
= 169 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 360
all 3554
all 3555
s 3072
* 3557 5
s 3558
= 364 3559
imp 3560 89
all 3561
imp 3562 89
* 1 3559
+ 3564 263
= 17 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3563 3570
imp 3571 89
imp 3572 89
imp 3556 3573
imp 3574 89
imp 3575 89
imp 320 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 477
imp 3585 89
imp 3586 89
imp 3548 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3547 3601
imp 3602 89
imp 3543 3603
imp 3604 89
imp 3605 500
imp 3606 89
imp 3607 89
imp 3537 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 530
imp 3617 89
imp 3618 89
imp 272 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 2288 3627
all 3628
imp 3629 89
imp 1624 3630
imp 3631 89
imp 3632 89
imp 251 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 2511 3627
all 3642
imp 3643 89
imp 2507 3644
imp 3645 89
imp 3646 89
imp 251 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 2775 3655
imp 3641 3656
all 3657
all 3658
* 273 321
s 3660
= 169 3661
imp 3662 89
all 3663
imp 3664 89
* 1 3661
+ 3666 17
= 2323 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3665 3672
imp 3673 89
imp 3674 2375
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 530
imp 3683 89
imp 3684 89
imp 272 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 2288 3693
all 3694
imp 3695 89
imp 1624 3696
imp 3697 89
imp 3698 89
imp 251 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 2552 2482
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 2511 3693
all 3716
imp 3717 89
imp 2507 3718
imp 3719 89
imp 3720 89
imp 251 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3715 3729
imp 3707 3730
all 3731
all 3732
all 3733
= 2564 2296
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 2294 3739
imp 3740 89
imp 3741 2375
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 530
imp 3750 89
imp 3751 89
imp 272 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 2288 3760
all 3761
imp 3762 89
imp 1624 3763
imp 3764 89
imp 3765 89
imp 251 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
= 394 2416
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 2414 3779
imp 3780 89
imp 3781 2482
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 2511 3760
all 3790
imp 3791 89
imp 2507 3792
imp 3793 89
imp 3794 89
imp 251 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3789 3803
imp 3774 3804
all 3805
all 3806
all 3807
all 3808
spec 2532 263 2805
spec 3809 127 3810
spec 3734 112 3811
spec 3659 17 3812
spec 3522 5 3813
spec 3276 1 3814
mp 2408 3815 2805
mp 2490 3816 2805
mp 2525 3168 3817
intro 3818
mp 3167 2805 3819
intro 3820
gen 3821
mp 2914 3025 3822
intro 3823
dne 3824
mp 2912 2805 3825
intro 3826
gen 3827
mp 2658 2805 3828
intro 3829
dne 3830
intro 3831
gen 3832
mp 2682 2886 3833
gen 3834
gen 3835
gen 3836
intro 3837
s 1870
+ 3839 1
= 3840 3028
imp 3841 89
all 3842
imp 3843 89
+ 3033 1870
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3844 3850
imp 3851 89
imp 3852 3153
imp 3853 89
imp 3854 89
imp 251 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
+ 440 263
s 3864
+ 3865 1
= 3866 3488
imp 3867 89
all 3868
imp 3869 89
+ 3493 3864
= 17 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3870 3876
imp 3877 89
imp 3878 3508
imp 3879 89
imp 3880 89
imp 251 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
= 169 1250
imp 3890 89
all 3891
imp 3892 89
= 7 827
imp 3894 89
all 3895
imp 3896 89
* 1 827
+ 3898 5
= 440 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 340
imp 3893 3907
all 3908
all 3909
imp 3910 89
imp 3878 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
s 292
* 3919 5
s 3920
= 439 3921
imp 3922 89
all 3923
imp 3924 89
* 1 3921
+ 3926 112
= 17 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3925 3932
imp 3933 89
= 169 1699
imp 3935 89
all 3936
imp 3937 89
imp 957 340
imp 3938 3939
all 3940
all 3941
imp 3942 89
imp 3934 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
+ 112 17
= 274 1116
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 1114 3957
imp 3958 89
imp 3959 340
imp 1108 3960
all 3961
all 3962
imp 3963 89
imp 1104 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
all 3972
all 3973
spec 1139 5 2805
spec 3974 1 3975
spec 1137 402 3976
spec 3951 3952 3977
+ 642 440
s 3979
+ 3980 1
= 3981 3921
imp 3982 89
all 3983
imp 3984 89
+ 3926 3979
= 17 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3985 3991
imp 3992 89
= 7 1250
imp 3994 89
all 3995
imp 3996 89
imp 3997 3627
all 3998
imp 3999 89
imp 3993 4000
imp 4001 89
imp 4002 89
imp 251 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
+ 291 642
s 4012
+ 4013 1
= 4014 2107
imp 4015 89
all 4016
imp 4017 89
+ 2112 4012
= 17 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4018 4024
imp 4025 89
= 7 1699
imp 4027 89
all 4028
imp 4029 89
+ 2716 1
= 4031 263
imp 4032 89
all 4033
imp 4034 89
imp 4035 191
= 299 1316
imp 4037 89
all 4038
imp 4039 89
= 304 2564
v n23
= 169 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 360
all 4047
all 4048
s 3307
* 4050 5
s 4051
= 364 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 263
= 17 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
imp 4065 89
imp 4049 4066
imp 4067 89
imp 4068 89
imp 320 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 477
imp 4078 89
imp 4079 89
imp 4041 4080
imp 4081 89
imp 4082 89
all 4083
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
imp 4040 4094
imp 4095 89
imp 4036 4096
imp 4097 89
imp 4098 500
imp 4099 89
imp 4100 89
imp 3674 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 530
imp 4110 89
imp 4111 89
imp 272 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4030 4120
all 4121
imp 4122 89
imp 4026 4123
imp 4124 89
imp 4125 89
imp 251 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
= 112 244
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 242 4139
imp 4140 89
= 112 3986
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 3985 4146
imp 4147 89
= 440 265
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 262 4153
imp 4154 89
= 440 522
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 520 4160
imp 4161 89
imp 4162 89
imp 3616 4163
imp 4164 89
imp 4165 89
imp 4155 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 3997 4174
all 4175
imp 4176 89
imp 4148 4177
imp 4178 89
imp 4179 89
imp 4141 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
spec 4132 5 2805
spec 4183 1 2805
* 51 112
s 4188
= 231 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 0
= 127 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
= 231 643
imp 4203 89
all 4204
imp 4205 89
= 231 292
imp 4207 89
all 4208
imp 4209 89
* 51 127
s 4211
= 7 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 5
= 263 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
* 51 17
s 4226
= 7 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 5
= 112 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
imp 4225 4240
imp 4210 4241
spec 3909 0 2805
spec 4242 0 4243
spec 235 440 2805
mp 4206 4244 4245
mp 4202 4246 2805
mp 251 2805 4247
mp 3878 2805 2805
= 1 642
imp 4250 89
* 256 440
s 4252
= 169 4253
imp 4254 89
all 4255
imp 4256 89
* 1 4253
+ 4258 17
= 642 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4257 4264
imp 4265 89
* 514 440
s 4267
= 513 4268
imp 4269 89
all 4270
imp 4271 89
* 1 4268
+ 4273 18
= 642 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4272 4279
imp 4280 89
imp 4281 89
imp 3374 4282
imp 4283 89
imp 4284 89
imp 4266 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
= 7 274
imp 4293 89
all 4294
imp 4295 89
* 256 642
s 4297
= 169 4298
imp 4299 89
all 4300
imp 4301 89
* 1 4298
+ 4303 17
= 291 4304
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 4302 4309
imp 4310 89
* 514 642
s 4312
= 513 4313
imp 4314 89
all 4315
imp 4316 89
* 1 4313
+ 4318 18
= 291 4319
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 4317 4324
imp 4325 89
imp 4326 89
imp 3616 4327
imp 4328 89
imp 4329 89
imp 4311 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4296 4338
spec 4339 1 2805
mp 3280 4340 2805
* 402 263
s 4342
= 169 4343
imp 4344 89
all 4345
imp 4346 89
* 1 4343
+ 4348 17
= 440 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4347 4354
imp 4355 89
* 441 1316
s 4357
= 169 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 17
= 321 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
= 3538 440
imp 4372 89
all 4373
imp 4374 89
imp 4375 191
= 1309 365
imp 4377 89
all 4378
imp 4379 89
= 1314 2323
imp 3584 3217
imp 4382 89
imp 4383 89
imp 4381 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4380 4398
imp 4399 89
imp 4376 4400
imp 4401 89
imp 4402 500
imp 4403 89
imp 4404 89
imp 4371 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
* 1206 263
s 4414
= 513 4415
imp 4416 89
all 4417
imp 4418 89
* 1 4415
+ 4420 18
= 440 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4419 4426
imp 4427 89
imp 4428 89
imp 4413 4429
imp 4430 89
imp 4431 89
imp 4356 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
* 273 440
s 4441
= 169 4442
imp 4443 89
all 4444
imp 4445 89
* 1 4442
+ 4447 17
= 642 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4446 4453
imp 4454 89
* 643 321
s 4456
= 169 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 17
= 2323 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
= 4031 642
imp 4471 89
all 4472
imp 4473 89
imp 4474 191
= 3420 1316
imp 4476 89
all 4477
imp 4478 89
= 3425 2564
imp 4077 3453
imp 4481 89
imp 4482 89
imp 4480 4483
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
imp 4479 4497
imp 4498 89
imp 4475 4499
imp 4500 89
imp 4501 500
imp 4502 89
imp 4503 89
imp 4470 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
* 1827 440
s 4513
= 513 4514
imp 4515 89
all 4516
imp 4517 89
* 1 4514
+ 4519 18
= 642 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4518 4525
imp 4526 89
imp 4527 89
imp 4512 4528
imp 4529 89
imp 4530 89
imp 4455 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 439 4343
imp 4540 89
all 4541
imp 4542 89
+ 4348 112
= 440 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
s 135
+ 4552 1
= 4553 4415
imp 4554 89
all 4555
imp 4556 89
+ 4420 135
= 440 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 4565 89
imp 4413 4566
imp 4567 89
imp 4568 89
imp 4551 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
spec 4537 5 2805
spec 4572 1 2805
= 439 1699
imp 4577 89
all 4578
imp 4579 89
= 403 404
imp 4581 89
all 4582
imp 4583 89
* 402 642
s 4585
= 7 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 5
= 291 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
= 7 4343
imp 4600 89
all 4601
imp 4602 89
+ 4348 5
= 440 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4599 4611
imp 4584 4612
imp 1771 1156
all 4614
spec 4615 17 2805
spec 4613 5 4616
mp 4580 4617 2805
mp 4266 4618 2805
mp 272 2805 4619
mp 3374 2805 2805
+ 514 1
= 4622 1699
imp 4623 89
all 4624
imp 4625 89
= 2157 404
imp 4627 89
all 4628
imp 4629 89
* 1206 642
s 4631
= 7 4632
imp 4633 89
all 4634
imp 4635 89
* 1 4632
+ 4637 5
= 291 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 4636 4643
imp 4644 89
= 7 4415
imp 4646 89
all 4647
imp 4648 89
+ 4420 5
= 440 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4649 4655
imp 4656 89
imp 4645 4657
imp 4630 4658
spec 4615 168 2805
spec 4659 8 4660
= 439 281
imp 4662 89
all 4663
imp 4664 89
= 403 5
imp 4666 89
all 4667
imp 4668 89
= 2157 6
imp 4670 89
all 4671
imp 4672 89
imp 4669 4673
spec 175 168 2805
spec 4674 274 4675
mp 4665 4676 2805
mp 4626 4661 4677
mp 4281 4678 2805
mp 529 4621 4679
intro 4680
mp 3376 4620 4681
intro 4682
mp 3379 4576 4683
intro 4684
mp 4574 4575 4685
intro 4686
intro 4687
mp 4281 2805 2805
intro 4689
intro 4690
mp 4283 2805 4691
intro 4692
dne 4693
mp 4281 4688 4694
intro 4695
intro 4621
intro 4697
mp 4283 2805 4698
intro 4699
dne 4700
mp 3374 4696 4701
intro 4702
mp 4284 2805 2805
intro 4704
intro 4705
mp 4286 2805 4706
intro 4707
dne 4708
mp 4284 4703 4709
intro 4710
mp 4266 2805 2805
intro 4712
intro 4713
mp 4286 2805 4714
intro 4715
dne 4716
mp 4266 4711 4717
intro 4718
mp 4287 4719 2805
mp 4539 2805 4720
intro 4721
gen 4722
mp 4289 2805 4723
intro 4724
dne 4725
mp 4440 2805 4726
intro 4727
gen 4728
mp 4292 4341 4729
intro 4730
dne 4731
intro 4732
= 8 291
imp 4734 89
all 4735
imp 4736 89
spec 210 1 2805
spec 209 642 4738
spec 753 1 2805
spec 752 642 4740
mp 3505 4741 2805
mp 4737 4739 4742
mp 4251 4743 2805
mp 3280 4733 4744
mp 3385 2805 4745
intro 4746
= 169 830
imp 4748 89
all 4749
imp 4750 89
* 1 830
+ 4752 17
= 440 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
* 514 263
s 4761
= 513 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 18
= 440 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 89
imp 3616 4776
imp 4777 89
imp 4778 89
imp 4760 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
= 1 5
refl 1
law 4789
subst 4788 1 642 2805 4790
* 1250 112
s 4792
= 293 4793
imp 4794 89
all 4795
imp 4796 89
* 1 4793
+ 4798 291
= 127 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4797 4804
imp 4805 89
* 404 394
s 4807
= 169 4808
imp 4809 89
all 4810
imp 4811 89
* 1 4808
+ 4813 17
= 365 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4812 4819
imp 4820 89
= 3061 305
imp 4822 89
all 4823
imp 4824 89
imp 4825 191
+ 305 1
= 4827 1359
imp 4828 89
all 4829
imp 4830 89
+ 365 112
= 4832 1316
= 403 2326
imp 4834 89
all 4835
imp 4836 89
+ 2331 127
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 89
imp 2322 4846
imp 4847 89
imp 4848 89
imp 320 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 474
imp 4858 89
imp 4859 89
imp 3107 4860
imp 4861 89
imp 4862 89
imp 4833 4863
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
imp 4874 89
all 4875
imp 4876 89
imp 4831 4877
imp 4878 89
imp 4826 4879
imp 4880 89
imp 4881 500
imp 4882 89
imp 4883 89
imp 4821 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
+ 291 5
s 4893
+ 4894 1
* 2105 112
s 4896
= 4895 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 4893
= 127 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
imp 4910 89
imp 4892 4911
imp 4912 89
imp 4913 89
imp 4806 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
* 1699 127
s 4920
= 169 4921
imp 4922 89
all 4923
imp 4924 89
* 1 4921
+ 4926 17
= 263 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4925 4932
imp 4933 89
* 1360 365
s 4935
= 169 4936
imp 4937 89
all 4938
imp 4939 89
* 1 4936
+ 4941 17
= 1316 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4940 4947
imp 4948 89
= 3296 1359
imp 4950 89
all 4951
imp 4952 89
imp 4953 191
+ 1359 1
= 4955 394
imp 4956 89
all 4957
imp 4958 89
+ 1316 112
= 4960 321
= 403 3082
imp 4962 89
all 4963
imp 4964 89
+ 3087 127
= 17 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4965 4971
imp 4972 89
imp 4973 89
imp 3079 4974
imp 4975 89
imp 4976 89
imp 320 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 474
imp 4986 89
imp 4987 89
imp 3342 4988
imp 4989 89
imp 4990 89
imp 4961 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 4959 5005
imp 5006 89
imp 4954 5007
imp 5008 89
imp 5009 500
imp 5010 89
imp 5011 89
imp 4949 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
* 1775 127
s 5021
= 513 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 18
= 263 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
imp 5035 89
imp 5020 5036
imp 5037 89
imp 5038 89
imp 4934 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
spec 5045 440 2805
* 292 17
s 5047
= 1302 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 642
= 112 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
* 1699 1359
s 5062
= 169 5063
imp 5064 89
all 5065
imp 5066 89
* 1 5063
+ 5068 17
= 394 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5067 5074
imp 5075 89
= 2304 281
imp 5077 89
all 5078
imp 5079 89
imp 5080 191
+ 281 1
= 5082 305
imp 5083 89
all 5084
imp 5085 89
+ 394 112
= 5087 365
= 403 2574
imp 5089 89
all 5090
imp 5091 89
+ 2579 127
= 17 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5092 5098
imp 5099 89
imp 5100 89
imp 2571 5101
imp 5102 89
imp 5103 89
imp 320 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 474
imp 5113 89
imp 5114 89
imp 2351 5115
imp 5116 89
imp 5117 89
imp 5088 5118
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
imp 5086 5132
imp 5133 89
imp 5081 5134
imp 5135 89
= 642 59
imp 5137 89
imp 5136 5138
imp 5139 89
imp 5140 89
imp 5076 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
* 3919 17
s 5150
= 3981 5151
imp 5152 89
all 5153
imp 5154 89
* 1 5151
+ 5156 3979
= 112 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5155 5162
imp 5163 89
imp 5164 89
imp 5149 5165
imp 5166 89
imp 5167 89
imp 5061 5168
imp 5169 89
spec 4917 263 2805
* 292 127
s 5172
= 1302 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 642
= 263 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
= 293 292
imp 5187 89
all 5188
imp 5189 89
= 2698 1250
imp 5191 89
all 5192
imp 5193 89
* 1250 263
s 5195
= 7 5196
imp 5197 89
all 5198
imp 5199 89
* 1 5196
+ 5201 5
= 440 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5200 5207
imp 5208 89
= 7 4793
imp 5210 89
all 5211
imp 5212 89
+ 4798 5
= 127 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
imp 5209 5221
imp 5194 5222
imp 957 1170
imp 3938 5224
all 5225
spec 5226 642 2805
spec 5223 440 5227
spec 92 643 2805
mp 5190 5228 5229
mp 5186 5230 2805
mp 5061 2805 5231
mp 5149 2805 2805
mp 5164 5233 2805
intro 5234
mp 5167 5232 5235
intro 5236
mp 5170 5171 5237
intro 5238
mp 4919 5046 5239
intro 5240
subst 4787 642 1 4791 5241
mp 3385 2805 5242
intro 5243
mp 4251 4747 5244
intro 5245
dne 5246
intro 5247
gen 5248
mp 3507 4249 5249
intro 5250
mp 3880 4248 5251
intro 5252
mp 3883 4187 5253
intro 5254
mp 4185 4186 5255
intro 5256
intro 5257
mp 3910 2805 2805
intro 5259
intro 5260
mp 3912 2805 5261
intro 5262
dne 5263
mp 3910 5258 5264
intro 5265
intro 4249
intro 5267
mp 3912 2805 5268
intro 5269
dne 5270
mp 3878 5266 5271
intro 5272
mp 3913 5273 2805
mp 4134 2805 5274
intro 5275
gen 5276
mp 3915 2805 5277
intro 5278
dne 5279
mp 4011 2805 5280
intro 5281
gen 5282
mp 3918 3978 5283
intro 5284
dne 5285
intro 5286
mp 2396 2805 2805
intro 5288
intro 5289
mp 2398 2805 5290
intro 5291
dne 5292
mp 2396 5287 5293
intro 5294
mp 1624 2805 2805
intro 5296
intro 5297
mp 2398 2805 5298
intro 5299
dne 5300
mp 1624 5295 5301
intro 5302
mp 2399 2805 2805
intro 5304
intro 5305
mp 2401 2805 5306
intro 5307
dne 5308
mp 2399 5303 5309
intro 5310
mp 251 2805 2805
intro 5312
intro 5313
mp 2401 2805 5314
intro 5315
dne 5316
mp 251 5311 5317
intro 5318
mp 2402 5319 2805
mp 3889 2805 5320
intro 5321
gen 5322
mp 2404 2805 5323
intro 5324
dne 5325
mp 3863 2805 5326
intro 5327
gen 5328
mp 2407 2805 5329
intro 5330
dne 5331
intro 5332
intro 5333
gen 5334
gen 5335
gen 5336
gen 5337
gen 5338
gen 5339
mp 2533 3838 5340
intro 5341
imp 1170 89
all 5343
imp 3906 89
all 5345
imp 5346 89
= 642 333
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 331 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
all 5357
spec 595 112 2805
spec 5358 17 5359
spec 5347 1 5360
imp 2914 89
imp 2053 89
all 5363
= 364 17
imp 5365 89
all 5366
imp 5367 89
imp 5368 191
= 25 263
imp 5370 89
all 5371
imp 5372 89
= 1241 291
imp 1691 1919
imp 5375 89
imp 5376 89
imp 5374 5377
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
imp 5373 5391
imp 5392 89
imp 5369 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
spec 2225 17 2805
spec 5398 5 5399
imp 3249 89
all 5401
imp 5402 89
= 795 59
imp 5404 89
imp 2479 5405
imp 5406 89
imp 5407 89
imp 2423 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
spec 5401 59 2805
= 439 2228
imp 5418 89
all 5419
imp 5420 89
+ 2233 112
= 642 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5421 5427
imp 5428 89
= 69 70
imp 5430 89
imp 2266 5431
imp 5432 89
imp 5433 89
imp 5429 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
spec 5414 5 2805
= 59 59
imp 5441 89
imp 2053 5442
imp 5443 89
imp 5444 89
imp 4760 5445
imp 5446 89
spec 5437 1 2805
mp 4760 2805 2805
mp 2053 2805 2805
refl 59
law 5451
mp 5441 5450 5452
intro 5453
mp 5444 5449 5454
intro 5455
mp 5447 5448 5456
intro 5457
mp 5439 5440 5458
intro 5459
mp 5416 5417 5460
intro 5461
mp 5403 2805 5462
intro 5463
gen 5464
mp 5364 5400 5465
intro 5466
dne 5467
mp 5362 2805 5468
intro 5469
gen 5470
mp 5344 5361 5471
intro 5472
dne 5473
gen 5474
gen 5475
gen 5476
gen 5477
mp 2284 5342 5478
intro 5479
= 4622 17
imp 5481 89
all 5482
imp 5483 89
imp 5484 191
= 25 256
imp 5486 89
all 5487
imp 5488 89
= 1241 441
= 364 2107
imp 5491 89
all 5492
imp 5493 89
+ 2112 263
= 17 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
imp 5502 89
imp 2104 5503
imp 5504 89
imp 5505 89
imp 320 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 1919
imp 5515 89
imp 5516 89
imp 5490 5517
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
imp 5528 89
all 5529
imp 5530 89
imp 5489 5531
imp 5532 89
imp 5485 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
all 5538
imp 2225 5539
all 5540
imp 726 191
= 25 0
imp 5543 89
all 5544
imp 5545 89
= 1241 0
= 364 238
imp 5548 89
all 5549
imp 5550 89
+ 243 263
= 17 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5551 5557
imp 5558 89
imp 5559 89
imp 710 5560
imp 5561 89
imp 5562 89
imp 320 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 1919
imp 5572 89
imp 5573 89
imp 5547 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5546 5588
imp 5589 89
imp 5542 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
all 5595
ind 2225
imp 730 597
imp 216 89
all 5599
imp 5600 89
= 599 0
imp 5571 679
imp 5603 89
imp 5604 89
imp 5602 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5601 5619
imp 5620 89
imp 5598 5621
imp 5622 89
spec 5593 0 2805
imp 730 5623
spec 702 0 2805
spec 5625 1 5626
= 0 1
imp 5628 89
imp 5629 730
imp 97 5630
spec 210 0 2805
spec 5631 1 5632
spec 97 1 2805
mp 97 5633 5634
refl 0
law 5636
subst 191 0 1 2805 5637
mp 191 2805 5638
intro 5639
mp 5629 5635 5640
mp 730 5627 5641
mp 5623 5624 5642
intro 5643
mp 5595 2805 5644
intro 5645
imp 730 1430
imp 5571 2064
imp 5648 89
imp 5649 89
imp 5602 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5601 5664
imp 5665 89
imp 5647 5666
imp 5667 89
spec 5593 51 2805
subst 4788 1 0 2805 4790
spec 1511 0 2805
subst 5668 0 1 5670 5671
mp 5668 5669 5672
intro 5673
mp 5595 2805 5674
intro 5675
mp 192 5646 5676
intro 5677
dne 5678
gen 5679
mp 5596 5597 5680
spec 198 1 2805
mp 192 5682 2805
= 2157 112
imp 5684 89
all 5685
imp 5686 89
imp 5687 191
= 113 402
imp 5689 89
all 5690
imp 5691 89
= 1955 643
imp 2191 2032
imp 5694 89
imp 5695 89
imp 5693 5696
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
imp 5707 89
all 5708
imp 5709 89
imp 5692 5710
imp 5711 89
imp 5688 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
= 403 17
imp 5718 89
all 5719
imp 5720 89
imp 5721 191
= 25 127
imp 5723 89
all 5724
imp 5725 89
= 1241 642
imp 1980 1919
imp 5728 89
imp 5729 89
imp 5727 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5726 5744
imp 5745 89
imp 5722 5746
imp 5747 89
imp 5748 89
all 5749
spec 5398 1 2805
= 1828 127
imp 5752 89
all 5753
imp 5754 89
imp 5755 191
= 128 273
imp 5757 89
all 5758
imp 5759 89
= 1666 292
imp 1869 2245
imp 5762 89
imp 5763 89
imp 5761 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5760 5778
imp 5779 89
imp 5756 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
= 364 256
imp 5786 89
all 5787
imp 5788 89
imp 5789 191
= 439 263
imp 5791 89
all 5792
imp 5793 89
= 2096 291
imp 1691 2135
imp 5796 89
imp 5797 89
imp 5795 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5794 5812
imp 5813 89
imp 5790 5814
imp 5815 89
imp 5816 89
all 5817
= 2424 17
imp 5819 89
all 5820
imp 5821 89
imp 5822 191
= 25 440
imp 5824 89
all 5825
imp 5826 89
= 1241 274
imp 2458 1919
imp 5829 89
imp 5830 89
imp 5828 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5827 5845
imp 5846 89
imp 5823 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
spec 5852 6 2805
+ 3026 1
= 5854 263
imp 5855 89
all 5856
imp 5857 89
imp 5858 191
= 299 441
imp 5860 89
all 5861
imp 5862 89
= 304 1250
= 169 366
imp 5865 89
all 5866
imp 5867 89
imp 5868 360
all 5869
all 5870
s 1360
* 5872 5
s 5873
= 364 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 263
= 17 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
imp 5887 89
imp 5871 5888
imp 5889 89
imp 5890 89
imp 320 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 477
imp 5900 89
imp 5901 89
imp 5864 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5863 5916
imp 5917 89
imp 5859 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5755 216
imp 1726 1876
imp 5925 89
imp 5926 89
imp 1869 5927
imp 5928 89
imp 5929 89
imp 5761 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5760 5944
imp 5945 89
imp 5924 5946
imp 5947 89
spec 5921 8 2805
= 5854 5
imp 5950 89
all 5951
imp 5952 89
= 18 0
imp 5953 5954
= 8 441
imp 5956 89
all 5957
imp 5958 89
= 599 1250
* 59 3864
= 5961 17
imp 5962 89
imp 468 5963
imp 5964 89
imp 5965 89
imp 670 5966
imp 5967 89
imp 5968 89
imp 5899 5969
imp 5970 89
imp 5971 89
imp 5960 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5959 5986
imp 5987 89
imp 5955 5988
imp 5989 89
= 1 127
refl 112
law 5992
subst 5991 112 168 2805 5993
= 364 112
imp 5995 89
all 5996
imp 5997 89
imp 5998 1660
= 113 263
imp 6000 89
all 6001
imp 6002 89
= 1955 291
imp 1691 2007
imp 6005 89
imp 6006 89
imp 6004 6007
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
imp 6018 89
all 6019
imp 6020 89
imp 6003 6021
imp 6022 89
imp 5999 6023
imp 6024 89
= 2424 127
imp 6026 89
all 6027
imp 6028 89
= 17 0
imp 6029 6030
= 128 440
imp 6032 89
all 6033
imp 6034 89
= 1666 274
* 59 440
= 6037 17
imp 6038 89
imp 468 6039
imp 6040 89
imp 6041 89
imp 1726 6042
imp 6043 89
imp 6044 89
imp 2458 6045
imp 6046 89
imp 6047 89
imp 6036 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6035 6062
imp 6063 89
imp 6031 6064
imp 6065 89
= 2424 402
imp 6067 89
all 6068
imp 6069 89
imp 6070 191
= 403 440
imp 6072 89
all 6073
imp 6074 89
= 1766 274
imp 2458 1805
imp 6077 89
imp 6078 89
imp 6076 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6075 6093
imp 6094 89
imp 6071 6095
imp 6096 89
= 5854 402
imp 6098 89
all 6099
imp 6100 89
imp 6101 5543
= 403 441
imp 6103 89
all 6104
imp 6105 89
= 1766 1250
+ 440 127
* 59 6108
= 6109 17
imp 6110 89
imp 468 6111
imp 6112 89
imp 6113 89
imp 1802 6114
imp 6115 89
imp 6116 89
imp 5899 6117
imp 6118 89
imp 6119 89
imp 6107 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6106 6134
imp 6135 89
imp 6102 6136
imp 6137 89
imp 6097 6138
imp 6066 6139
= 1302 263
imp 6141 89
all 6142
imp 6143 89
imp 6144 1660
= 299 642
imp 6146 89
all 6147
imp 6148 89
= 304 281
imp 431 1732
imp 6151 89
imp 6152 89
imp 1351 6153
imp 6154 89
imp 6155 89
imp 6150 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6149 6170
imp 6171 89
imp 6145 6172
imp 6173 89
= 1302 273
imp 6175 89
all 6176
imp 6177 89
imp 6178 191
= 364 642
imp 6180 89
all 6181
imp 6182 89
+ 292 112
= 6184 281
= 403 1844
imp 6186 89
all 6187
imp 6188 89
+ 1849 127
= 17 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 6189 6195
imp 6196 89
imp 6197 89
imp 1841 6198
imp 6199 89
imp 6200 89
imp 320 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 474
imp 6210 89
imp 6211 89
imp 1351 6212
imp 6213 89
imp 6214 89
imp 6185 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6183 6229
imp 6230 89
imp 6179 6231
imp 6232 89
+ 3486 1
= 6234 273
imp 6235 89
all 6236
imp 6237 89
imp 6238 216
= 364 643
imp 6240 89
all 6241
imp 6242 89
= 6184 1699
= 169 2716
imp 6245 89
all 6246
imp 6247 89
imp 6248 360
all 6249
all 6250
s 1324
* 6252 5
s 6253
= 364 6254
imp 6255 89
all 6256
imp 6257 89
* 1 6254
+ 6259 263
= 17 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6258 6265
imp 6266 89
imp 6267 89
imp 6251 6268
imp 6269 89
imp 6270 89
imp 320 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6209 1876
imp 6280 89
imp 6281 89
imp 6279 6282
imp 6283 89
imp 6284 89
imp 6244 6285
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
imp 6296 89
all 6297
imp 6298 89
imp 6243 6299
imp 6300 89
imp 6239 6301
imp 6302 89
imp 6233 6303
imp 6174 6304
all 6305
= 293 112
imp 6307 89
all 6308
imp 6309 89
imp 6310 1660
= 113 291
imp 6312 89
all 6313
imp 6314 89
= 1955 305
imp 393 2007
imp 6317 89
imp 6318 89
imp 6316 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6315 6333
imp 6334 89
imp 6311 6335
imp 6336 89
= 293 256
imp 6338 89
all 6339
imp 6340 89
imp 6341 191
= 439 291
imp 6343 89
all 6344
imp 6345 89
= 2096 305
imp 393 2135
imp 6348 89
imp 6349 89
imp 6347 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6346 6364
imp 6365 89
imp 6342 6366
imp 6367 89
+ 3919 1
= 6369 256
imp 6370 89
all 6371
imp 6372 89
imp 6373 216
= 439 292
imp 6375 89
all 6376
imp 6377 89
= 2096 404
= 169 2572
imp 6380 89
all 6381
imp 6382 89
imp 6383 360
all 6384
all 6385
s 366
* 6387 5
s 6388
= 364 6389
imp 6390 89
all 6391
imp 6392 89
* 1 6389
+ 6394 263
= 17 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6393 6400
imp 6401 89
imp 6402 89
imp 6386 6403
imp 6404 89
imp 6405 89
imp 320 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 2194
imp 6415 89
imp 6416 89
imp 6379 6417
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
imp 6428 89
all 6429
imp 6430 89
imp 6378 6431
imp 6432 89
imp 6374 6433
imp 6434 89
imp 6368 6435
imp 6337 6436
all 6437
all 6438
spec 2220 127 2805
spec 6439 17 6440
spec 6306 5 6441
spec 6140 1 6442
mp 6025 6443 2805
mp 5816 6444 2805
subst 5990 168 112 5994 6445
mp 5948 5949 6446
intro 6447
mp 5923 2805 6448
intro 6449
gen 6450
mp 5818 5853 6451
intro 6452
dne 6453
mp 5785 2805 6454
intro 6455
gen 6456
mp 5750 5751 6457
intro 6458
dne 6459
mp 5717 2805 6460
intro 6461
gen 6462
mp 196 5683 6463
intro 6464
dne 6465
mp 5538 2805 6466
intro 6467
+ 344 1
= 6469 5
imp 6470 89
all 6471
imp 6472 89
imp 6473 1430
= 8 168
imp 6475 89
all 6476
imp 6477 89
= 599 273
imp 3938 360
all 6480
all 6481
= 364 3921
imp 6483 89
all 6484
imp 6485 89
+ 3926 263
= 17 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6486 6492
imp 6493 89
imp 6494 89
imp 6482 6495
imp 6496 89
imp 6497 89
imp 320 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 2064
imp 6507 89
imp 6508 89
imp 6479 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6478 6523
imp 6524 89
imp 6474 6525
imp 6526 89
spec 5536 51 2805
= 4622 5
imp 6529 89
all 6530
imp 6531 89
imp 6532 1430
= 8 256
imp 6534 89
all 6535
imp 6536 89
= 599 441
imp 5514 2064
imp 6539 89
imp 6540 89
imp 6538 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6537 6555
imp 6556 89
imp 6533 6557
imp 6558 89
spec 1511 6 2805
subst 6559 0 1 5670 6560
mp 6527 6528 6561
intro 6562
mp 5538 2805 6563
intro 6564
mp 192 6468 6565
intro 6566
dne 6567
gen 6568
intro 6569
gen 6570
mp 5541 5681 6571
mp 2226 5480 6572
intro 6573
imp 1949 89
= 112 17
imp 6576 89
= 17 112
imp 6578 89
= 112 1
imp 6580 89
imp 6581 4669
imp 1061 6582
spec 210 17 2805
spec 6583 112 6584
= 364 5
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
= 8 263
imp 6591 89
all 6592
imp 6593 89
imp 6590 6594
spec 1515 112 2805
spec 6595 17 6596
mp 6575 6597 2805
mp 1954 6585 6598
= 1 112
refl 17
law 6601
subst 6600 17 112 2805 6602
mp 6576 2805 6603
intro 6604
mp 6579 6599 6605
imp 1832 5954
imp 1802 5966
imp 6608 89
imp 6609 89
imp 1869 6610
imp 6611 89
imp 6612 89
imp 1834 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 993 6627
imp 6628 89
imp 6607 6629
imp 6630 89
imp 1760 1660
imp 1802 1732
imp 6633 89
imp 6634 89
imp 1691 6635
imp 6636 89
imp 6637 89
imp 1767 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 1765 6652
imp 6653 89
imp 6632 6654
imp 6655 89
imp 1659 6030
imp 1691 6045
imp 6658 89
imp 6659 89
imp 1667 6660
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
imp 1665 6674
imp 6675 89
imp 6657 6676
imp 6677 89
+ 402 5
= 6679 263
= 112 0
imp 2428 6681
* 59 642
= 6683 17
imp 6684 89
imp 468 6685
imp 6686 89
imp 6687 89
imp 431 6688
imp 6689 89
imp 6690 89
imp 2458 6691
imp 6692 89
imp 6693 89
imp 2434 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 2433 6708
imp 6709 89
imp 6682 6710
imp 6711 89
= 2424 273
imp 6713 89
all 6714
imp 6715 89
imp 6716 191
= 364 440
imp 6718 89
all 6719
imp 6720 89
= 6184 274
imp 2458 6212
imp 6723 89
imp 6724 89
imp 6722 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6721 6739
imp 6740 89
imp 6717 6741
imp 6742 89
= 5854 273
imp 6744 89
all 6745
imp 6746 89
= 113 0
imp 6747 6748
= 364 441
imp 6750 89
all 6751
imp 6752 89
= 6184 1250
+ 642 127
* 59 6755
= 6756 17
imp 6757 89
imp 468 6758
imp 6759 89
imp 6760 89
imp 6209 6761
imp 6762 89
imp 6763 89
imp 5899 6764
imp 6765 89
imp 6766 89
imp 6754 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6753 6781
imp 6782 89
imp 6749 6783
imp 6784 89
imp 6743 6785
imp 6712 6786
imp 6680 6787
+ 273 17
= 6789 440
imp 1306 1660
imp 1387 1732
imp 6792 89
imp 6793 89
imp 1351 6794
imp 6795 89
imp 6796 89
imp 1315 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 1313 6811
imp 6812 89
imp 6791 6813
imp 6814 89
= 1302 441
imp 6816 89
all 6817
imp 6818 89
imp 6819 191
= 2424 642
imp 6821 89
all 6822
imp 6823 89
+ 1250 112
= 6825 281
= 403 5874
imp 6827 89
all 6828
imp 6829 89
+ 5879 127
= 17 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
imp 6838 89
imp 5871 6839
imp 6840 89
imp 6841 89
imp 320 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 474
imp 6851 89
imp 6852 89
imp 1351 6853
imp 6854 89
imp 6855 89
imp 6826 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6824 6870
imp 6871 89
imp 6820 6872
imp 6873 89
= 6234 441
imp 6875 89
all 6876
imp 6877 89
imp 6878 216
= 2424 643
imp 6880 89
all 6881
imp 6882 89
= 6825 1699
imp 6850 1876
imp 6885 89
imp 6886 89
imp 6279 6887
imp 6888 89
imp 6889 89
imp 6884 6890
imp 6891 89
imp 6892 89
all 6893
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
imp 6883 6904
imp 6905 89
imp 6879 6906
imp 6907 89
imp 6874 6908
imp 6815 6909
imp 6790 6910
all 6911
+ 441 17
= 6913 642
imp 3418 1660
imp 3450 1732
imp 6916 89
imp 6917 89
imp 393 6918
imp 6919 89
imp 6920 89
imp 3426 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 3424 6935
imp 6936 89
imp 6915 6937
imp 6938 89
= 293 643
imp 6940 89
all 6941
imp 6942 89
imp 6943 191
= 1302 291
imp 6945 89
all 6946
imp 6947 89
+ 1699 112
= 6949 305
= 403 6254
imp 6951 89
all 6952
imp 6953 89
+ 6259 127
= 17 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6954 6960
imp 6961 89
imp 6962 89
imp 6251 6963
imp 6964 89
imp 6965 89
imp 320 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 474
imp 6975 89
imp 6976 89
imp 393 6977
imp 6978 89
imp 6979 89
imp 6950 6980
imp 6981 89
imp 6982 89
all 6983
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
imp 6948 6994
imp 6995 89
imp 6944 6996
imp 6997 89
= 6369 643
imp 6999 89
all 7000
imp 7001 89
imp 7002 216
= 1302 292
imp 7004 89
all 7005
imp 7006 89
= 6949 404
imp 6974 1876
imp 7009 89
imp 7010 89
imp 6414 7011
imp 7012 89
imp 7013 89
imp 7008 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7007 7028
imp 7029 89
imp 7003 7030
imp 7031 89
imp 6998 7032
imp 6939 7033
imp 6914 7034
all 7035
all 7036
= 1654 291
= 2698 127
imp 7039 89
all 7040
imp 7041 89
imp 7042 1660
= 128 274
imp 7044 89
all 7045
imp 7046 89
= 1666 1359
imp 2743 1735
imp 7049 89
imp 7050 89
imp 7048 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7047 7065
imp 7066 89
imp 7043 7067
imp 7068 89
= 2698 402
imp 7070 89
all 7071
imp 7072 89
imp 7073 191
= 403 274
imp 7075 89
all 7076
imp 7077 89
= 1766 1359
imp 2743 1805
imp 7080 89
imp 7081 89
imp 7079 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7078 7096
imp 7097 89
imp 7074 7098
imp 7099 89
+ 2105 1
= 7101 402
imp 7102 89
all 7103
imp 7104 89
imp 7105 216
= 403 1250
imp 7107 89
all 7108
imp 7109 89
= 1766 1360
= 169 2324
imp 7112 89
all 7113
imp 7114 89
imp 7115 360
all 7116
all 7117
s 2716
* 7119 5
s 7120
= 364 7121
imp 7122 89
all 7123
imp 7124 89
* 1 7121
+ 7126 263
= 17 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7125 7132
imp 7133 89
imp 7134 89
imp 7118 7135
imp 7136 89
imp 7137 89
imp 320 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 1879
imp 7147 89
imp 7148 89
imp 7111 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7110 7163
imp 7164 89
imp 7106 7165
imp 7166 89
imp 7100 7167
imp 7069 7168
imp 7038 7169
all 7170
all 7171
all 7172
spec 1907 127 2805
spec 7173 112 7174
spec 7037 1 7175
spec 6912 17 7176
spec 6788 5 7177
mp 2092 7178 2805
mp 6678 7179 2805
mp 6656 7180 2805
mp 6631 2805 7181
intro 7182
gen 7183
mp 2094 6606 7184
intro 7185
dne 7186
mp 2215 2805 7187
intro 7188
imp 1832 191
imp 1869 1805
imp 7191 89
imp 7192 89
imp 1834 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 993 7207
imp 7208 89
imp 7190 7209
imp 7210 89
= 1 18
= 13 51
= 1 17
= 439 112
imp 7215 89
all 7216
imp 7217 89
imp 7218 1430
= 113 112
imp 7220 89
all 7221
imp 7222 89
= 1955 440
imp 2004 1487
imp 7225 89
imp 7226 89
imp 1277 7227
imp 7228 89
imp 7229 89
imp 7224 7230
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
imp 7223 7244
imp 7245 89
imp 7219 7246
imp 7247 89
imp 7218 1660
imp 1277 2007
imp 7250 89
imp 7251 89
imp 7224 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7223 7266
imp 7267 89
imp 7249 7268
imp 7269 89
= 403 127
imp 7271 89
all 7272
imp 7273 89
imp 7274 6030
= 128 127
imp 7276 89
all 7277
imp 7278 89
= 1666 642
imp 1980 6045
imp 7281 89
imp 7282 89
imp 7280 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7279 7297
imp 7298 89
imp 7275 7299
imp 7300 89
imp 7274 191
imp 1980 2245
imp 7303 89
imp 7304 89
imp 7280 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7279 7319
imp 7320 89
imp 7302 7321
imp 7322 89
= 17 1
imp 7323 7324
imp 7301 7325
= 364 263
imp 7327 89
all 7328
imp 7329 89
imp 7330 1660
= 299 263
imp 7332 89
all 7333
imp 7334 89
= 304 291
imp 1691 6153
imp 7337 89
imp 7338 89
imp 7336 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7335 7353
imp 7354 89
imp 7331 7355
imp 7356 89
imp 7330 191
imp 1691 477
imp 7359 89
imp 7360 89
imp 7336 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7335 7375
imp 7376 89
imp 7358 7377
imp 7378 89
imp 7379 104
imp 7357 7380
all 7381
= 2424 112
imp 7383 89
all 7384
imp 7385 89
imp 7386 1660
= 113 440
imp 7388 89
all 7389
imp 7390 89
= 1955 274
imp 2458 2007
imp 7393 89
imp 7394 89
imp 7392 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7391 7409
imp 7410 89
imp 7387 7411
imp 7412 89
imp 7386 191
imp 2458 2032
imp 7415 89
imp 7416 89
imp 7392 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7391 7431
imp 7432 89
imp 7414 7433
imp 7434 89
imp 7435 104
imp 7413 7436
all 7437
all 7438
spec 2058 17 2805
spec 7439 17 7440
spec 7382 5 7441
spec 7326 51 7442
= 7 127
imp 7444 89
all 7445
imp 7446 89
imp 7447 6030
= 1666 127
imp 1457 6045
imp 7450 89
imp 7451 89
imp 7449 7452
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
imp 7463 89
all 7464
imp 7465 89
imp 1061 7466
imp 7467 89
imp 7448 7468
imp 7469 89
subst 7470 112 17 2805 2805
mp 7270 7443 7471
spec 2085 17 2805
mp 7248 7472 7473
refl 5
law 7475
subst 7214 5 51 7474 7476
= 231 51
imp 1826 191
imp 1760 7479
imp 5849 191
imp 5822 7481
all 7482
spec 1944 112 2805
spec 7483 168 7484
spec 7480 1 7485
= 7 402
imp 7487 89
all 7488
imp 7489 89
subst 5991 112 17 2805 5993
spec 92 168 2805
subst 7490 17 112 7491 7492
mp 2090 7486 7493
mp 2156 7494 2805
subst 4788 1 0 7495 4790
add0 51
law 7497
subst 7478 0 1 7496 7498
subst 7213 51 5 7477 7499
refl 8
law 7501
subst 7212 8 51 7500 7502
imp 7490 1430
= 1766 127
imp 1802 1487
imp 7506 89
imp 7507 89
imp 1457 7508
imp 7509 89
imp 7510 89
imp 7505 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 4669 7525
imp 7526 89
imp 7504 7527
imp 7528 89
= 256 193
refl 168
law 7531
subst 7530 17 112 7491 7532
spec 2085 168 2805
subst 7529 168 256 7533 7534
subst 7211 51 8 7503 7535
mp 2215 2805 7536
intro 7537
mp 6577 7189 7538
intro 7539
dne 7540
mp 2215 2805 7541
intro 7542
= 13 0
imp 2266 191
imp 1659 7545
spec 7483 17 7484
spec 7546 5 7547
mp 1949 7548 2805
mp 2028 7549 2805
subst 7214 5 0 7550 7476
= 2 0
= 113 256
imp 7553 89
all 7554
imp 7555 89
imp 1061 6589
imp 1659 7557
= 2424 5
imp 7559 89
all 7560
imp 7561 89
imp 108 7562
imp 5822 7563
all 7564
spec 125 256 2805
spec 7565 17 7566
spec 7558 168 7567
mp 1949 7568 2805
spec 102 17 2805
mp 7556 7569 7570
mp 2090 7486 7571
mp 2156 7572 2805
subst 4788 1 0 7573 4790
add0 0
law 7575
subst 7552 0 1 7574 7576
subst 7544 0 5 7551 7577
subst 7212 8 0 7578 7502
= 1828 5
imp 7580 89
all 7581
imp 7582 89
imp 7583 597
= 8 273
imp 7585 89
all 7586
imp 7587 89
= 599 292
imp 1869 679
imp 7590 89
imp 7591 89
imp 7589 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7588 7606
imp 7607 89
imp 7584 7608
imp 7609 89
imp 7583 7610
spec 702 256 2805
spec 7611 168 7612
= 1828 6
imp 7614 89
all 7615
imp 7616 89
imp 6589 7617
spec 175 256 2805
spec 7618 17 7619
mp 1949 7620 2805
mp 2161 7613 7621
subst 7211 0 8 7579 7622
mp 2215 2805 7623
intro 7624
mp 6575 7543 7625
intro 7626
dne 7627
intro 7628
intro 7629
gen 7630
gen 7631
gen 7632
gen 7633
mp 2221 6574 7634
intro 7635
spec 1239 1 2805
= 169 17
imp 7638 89
all 7639
imp 7640 89
imp 7641 1430
= 25 17
imp 7643 89
all 7644
imp 7645 89
= 1241 263
imp 1301 1487
imp 7648 89
imp 7649 89
imp 634 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7646 7667
imp 7668 89
imp 7642 7669
imp 7670 89
* 52 51
= 7672 1
+ 5 0
= 7674 5
+ 17 0
= 7676 17
= 1482 5
imp 7678 7248
imp 1540 7679
imp 1636 7680
imp 1636 7681
imp 7677 7682
+ 112 0
= 7684 112
imp 3180 89
imp 438 7686
imp 7687 89
imp 7688 89
imp 320 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
= 403 443
imp 7698 89
all 7699
imp 7700 89
+ 448 127
= 17 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7701 7707
imp 7708 89
imp 7709 89
imp 438 7710
imp 7711 89
imp 7712 89
imp 320 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7274 1430
imp 1726 1487
imp 7723 89
imp 7724 89
imp 1980 7725
imp 7726 89
imp 7727 89
imp 7280 7728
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
imp 7279 7742
imp 7743 89
imp 7722 7744
imp 7745 89
imp 1483 7746
imp 1540 7747
imp 7721 7748
imp 7697 7749
imp 7685 7750
all 7751
+ 127 0
= 7753 127
imp 7330 1430
imp 431 1487
imp 7756 89
imp 7757 89
imp 1691 7758
imp 7759 89
imp 7760 89
imp 7336 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7335 7775
imp 7776 89
imp 7755 7777
imp 7778 89
imp 1483 7779
imp 1540 7780
imp 670 7781
imp 1457 7782
imp 7754 7783
all 7784
all 7785
= 2424 440
imp 7787 89
all 7788
imp 7789 89
imp 7790 1430
= 1309 440
imp 7792 89
all 7793
imp 7794 89
= 1314 274
imp 1387 1487
imp 7797 89
imp 7798 89
imp 2458 7799
imp 7800 89
imp 7801 89
imp 7796 7802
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
imp 7813 89
all 7814
imp 7815 89
imp 7795 7816
imp 7817 89
imp 7791 7818
imp 7819 89
imp 1483 7820
imp 468 7821
imp 1301 7822
imp 634 7823
imp 7647 7824
all 7825
all 7826
all 7827
= 1302 642
imp 7829 89
all 7830
imp 7831 89
imp 7832 1307
= 3420 642
imp 7834 89
all 7835
imp 7836 89
= 3425 281
imp 3450 1393
imp 7839 89
imp 7840 89
imp 1351 7841
imp 7842 89
imp 7843 89
imp 7838 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7837 7858
imp 7859 89
imp 7833 7860
imp 7861 89
imp 470 7862
imp 468 7863
imp 2004 7864
imp 1277 7865
imp 7224 7866
all 7867
all 7868
all 7869
all 7870
= 293 440
imp 7872 89
all 7873
imp 7874 89
imp 7875 1307
= 1309 291
imp 7877 89
all 7878
imp 7879 89
= 1314 305
imp 393 1396
imp 7882 89
imp 7883 89
imp 7881 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7880 7898
imp 7899 89
imp 7876 7900
imp 7901 89
imp 470 7902
imp 468 7903
imp 1301 7904
imp 1980 7905
imp 5727 7906
all 7907
all 7908
all 7909
all 7910
all 7911
spec 1428 5 2805
spec 7912 5 7913
spec 7871 51 7914
spec 7828 0 7915
spec 7786 1 7916
spec 7752 1 7917
spec 7683 51 7918
add0 5
law 7920
mp 7675 7919 7921
mp 1195 7922 2805
mp 1195 7923 2805
mp 722 7924 2805
* 5 51
* 7926 51
= 7927 1
spec 53 1 2805
= 7927 52
refl 7672
law 7931
subst 7930 52 1 7929 7932
subst 7928 52 1 7929 7933
mp 7673 7925 7934
mp 7671 2805 7935
intro 7936
gen 7937
mp 1238 7637 7938
intro 7939
dne 7940
gen 7941
mp 2086 7636 7942
intro 7943
= 439 609
imp 7945 89
all 7946
imp 7947 89
+ 614 112
= 17 7949
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
imp 7948 7954
imp 7955 89
imp 7956 89
imp 607 7957
imp 7958 89
imp 7959 89
imp 320 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
spec 1239 127 2805
= 127 112
imp 468 89
all 7973
spec 1239 17 2805
= 263 127
= 69 193
imp 7977 89
all 7978
= 59 0
imp 7980 89
spec 198 59 2805
= 0 59
imp 730 5629
spec 189 0 2805
spec 7984 59 7985
= 231 148
imp 7987 89
all 7988
imp 7989 89
imp 730 7990
imp 924 7991
spec 737 5 2805
spec 7992 1 7993
= 439 1701
imp 7995 89
all 7996
imp 7997 89
+ 1706 112
= 17 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7998 8004
imp 8005 89
imp 8006 89
imp 1698 8007
imp 8008 89
imp 8009 89
imp 320 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 730
spec 1910 440 2805
spec 8019 5 8020
mp 2004 8021 2805
mp 726 7994 8022
= 439 645
imp 8024 89
all 8025
imp 8026 89
+ 650 112
= 17 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8027 8033
imp 8034 89
imp 8035 89
imp 641 8036
imp 8037 89
imp 8038 89
imp 320 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 730
spec 1910 112 2805
spec 8048 1 8049
mp 468 8050 2805
mp 730 8023 8051
mp 734 7986 8052
= 1 69
subst 8054 59 0 2805 5452
mp 7983 8053 8055
intro 8056
mp 7981 7982 8057
= 440 263
* 440 193
* 263 193
= 8060 8061
* 642 193
= 8063 8060
= 642 440
imp 8064 8065
* 291 193
= 8067 221
= 291 5
imp 8068 8069
all 8070
spec 229 440 2805
spec 8071 263 8072
spec 8066 1 8073
* 642 1
* 440 1
= 8075 8076
* 642 795
= 8078 1
* 69 440
* 263 69
* 795 642
= 8082 1
= 127 1
* 69 263
* 795 440
= 8086 1
* 17 263
* 5 8088
* 440 795
= 1 8090
= 8090 1
* 5 17
* 263 8093
* 17 112
* 440 8095
= 8096 1
* 263 17
* 5 8098
* 440 112
* 17 8100
= 8101 70
* 1 440
= 8076 8103
spec 66 263 2805
spec 8104 17 8105
refl 8099
law 8107
subst 8102 8098 8088 8106 8108
* 5 263
* 8110 17
* 17 440
* 8112 1
* 17 8076
= 8113 8114
* 148 1
* 112 59
= 8116 8117
all 8118
spec 86 5 2805
spec 8119 263 8120
spec 8115 17 8121
* 263 5
* 8123 17
* 440 17
* 8125 112
* 1 112
= 8126 8127
spec 8104 5 8105
refl 8124
law 8130
subst 8128 8123 8110 8129 8131
= 1 8126
* 8125 1
* 440 70
= 8134 8135
* 642 5
* 8137 1
* 642 59
= 8138 8139
all 8140
spec 86 263 2805
spec 8141 5 8142
spec 8136 17 8143
subst 8133 8124 8094 8144 8131
subst 8097 8124 8111 8132 8145
subst 8097 8111 8099 8122 8146
subst 8097 8099 8089 8109 8147
= 8090 8076
= 739 8127
spec 66 17 2805
spec 8150 5 8151
refl 8081
law 8153
subst 8149 69 8093 8152 8154
subst 8092 8094 8089 8148 8155
subst 8091 8081 8089 8156 8154
* 8093 263
* 8095 1
* 17 739
= 8159 8160
spec 8119 17 8120
spec 8161 263 8162
= 8086 8103
refl 8085
law 8165
subst 8164 69 8093 8152 8166
subst 8087 8158 8089 8163 8167
subst 8087 8089 8081 8157 8168
= 1 8086
= 2424 406
imp 8171 89
all 8172
imp 8173 89
+ 411 440
= 17 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8174 8180
imp 8181 89
imp 8182 89
imp 401 8183
imp 8184 89
imp 8185 89
imp 320 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
= 6755 291
= 2698 291
imp 8196 89
all 8197
imp 8198 89
= 263 0
imp 8199 8200
+ 291 1
= 8202 274
imp 8203 89
all 8204
imp 8205 89
+ 305 112
= 8207 1359
= 403 368
imp 8209 89
all 8210
imp 8211 89
+ 373 127
= 17 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8212 8218
imp 8219 89
imp 8220 89
imp 363 8221
imp 8222 89
imp 8223 89
imp 320 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
* 59 274
= 8233 17
imp 8234 89
imp 468 8235
imp 8236 89
imp 8237 89
imp 8232 8238
imp 8239 89
imp 8240 89
imp 2743 8241
imp 8242 89
imp 8243 89
imp 8208 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8206 8258
imp 8259 89
imp 8201 8260
imp 8261 89
= 2553 274
imp 8263 89
all 8264
imp 8265 89
= 440 0
imp 8266 8267
+ 274 1
= 8269 281
imp 8270 89
all 8271
imp 8272 89
+ 1359 112
= 8274 394
= 403 2718
imp 8276 89
all 8277
imp 8278 89
+ 2723 127
= 17 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8279 8285
imp 8286 89
imp 8287 89
imp 2715 8288
imp 8289 89
imp 8290 89
imp 320 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
* 59 281
= 8300 17
imp 8301 89
imp 468 8302
imp 8303 89
imp 8304 89
imp 8299 8305
imp 8306 89
imp 8307 89
imp 2599 8308
imp 8309 89
imp 8310 89
imp 8275 8311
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
imp 8322 89
all 8323
imp 8324 89
imp 8273 8325
imp 8326 89
imp 8268 8327
imp 8328 89
+ 291 263
= 8330 274
= 1302 1362
imp 8332 89
all 8333
imp 8334 89
+ 1367 642
= 17 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
imp 8343 89
imp 1358 8344
imp 8345 89
imp 8346 89
imp 320 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
* 739 440
= 8356 127
imp 7968 8357
imp 8194 8358
imp 8355 8359
imp 8331 8360
imp 8329 8361
= 642 0
imp 5080 8363
* 59 305
= 8365 17
imp 8366 89
imp 468 8367
imp 8368 89
imp 8369 89
imp 5112 8370
imp 8371 89
imp 8372 89
imp 2351 8373
imp 8374 89
imp 8375 89
imp 5088 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 5086 8390
imp 8391 89
imp 8364 8392
imp 8393 89
+ 274 440
= 8395 281
= 293 1326
imp 8397 89
all 8398
imp 8399 89
+ 1331 291
= 17 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8400 8406
imp 8407 89
imp 8408 89
imp 1323 8409
imp 8410 89
imp 8411 89
imp 320 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
= 439 1252
imp 8421 89
all 8422
imp 8423 89
+ 1257 112
= 17 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8424 8430
imp 8431 89
imp 8432 89
imp 1249 8433
imp 8434 89
imp 8435 89
imp 320 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
= 6683 263
imp 8444 8445
imp 1387 8446
imp 8420 8447
imp 8396 8448
imp 8394 8449
all 8450
= 291 0
imp 4825 8452
* 59 1359
= 8454 17
imp 8455 89
imp 468 8456
imp 8457 89
imp 8458 89
imp 4857 8459
imp 8460 89
imp 8461 89
imp 3107 8462
imp 8463 89
imp 8464 89
imp 4833 8465
imp 8466 89
imp 8467 89
all 8468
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
imp 4831 8479
imp 8480 89
imp 8453 8481
imp 8482 89
+ 281 642
= 8484 305
imp 8018 1389
imp 3450 8486
imp 393 8487
imp 8485 8488
imp 8483 8489
all 8490
all 8491
= 274 0
imp 4953 8493
* 59 394
= 8495 17
imp 8496 89
imp 468 8497
imp 8498 89
imp 8499 89
imp 4985 8500
imp 8501 89
imp 8502 89
imp 3342 8503
imp 8504 89
imp 8505 89
imp 4961 8506
imp 8507 89
imp 8508 89
all 8509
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
imp 4959 8520
imp 8521 89
imp 8494 8522
imp 8523 89
imp 468 8234
imp 8232 8525
imp 2743 8526
imp 8208 8527
imp 8524 8528
all 8529
all 8530
all 8531
= 3538 394
imp 8533 89
all 8534
imp 8535 89
imp 8536 1307
+ 394 1
= 8538 365
imp 8539 89
all 8540
imp 8541 89
+ 321 112
= 8543 2323
= 403 3317
imp 8545 89
all 8546
imp 8547 89
+ 3322 127
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 89
imp 3314 8557
imp 8558 89
imp 8559 89
imp 320 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 1393
imp 8569 89
imp 8570 89
imp 3584 8571
imp 8572 89
imp 8573 89
imp 8544 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8542 8588
imp 8589 89
imp 8537 8590
imp 8591 89
imp 8299 1642
imp 2599 8593
imp 8275 8594
imp 8592 8595
all 8596
all 8597
all 8598
all 8599
= 4031 440
imp 8601 89
all 8602
imp 8603 89
imp 8604 1307
= 1309 1316
imp 8606 89
all 8607
imp 8608 89
= 1314 2564
imp 4077 1396
imp 8611 89
imp 8612 89
imp 8610 8613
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
imp 8609 8627
imp 8628 89
imp 8605 8629
imp 8630 89
= 1241 365
imp 2351 1643
imp 8632 8633
imp 8631 8634
all 8635
all 8636
all 8637
all 8638
all 8639
spec 1652 291 2805
spec 8640 642 8641
spec 8600 263 8642
spec 8532 127 8643
spec 8492 112 8644
spec 8451 17 8645
spec 8362 5 8646
mp 8262 8647 2805
mp 8195 8648 2805
mp 8194 8649 2805
mp 1980 8650 2805
mp 670 8651 2805
subst 8170 8085 112 8652 8166
subst 8084 8085 8081 8169 8653
imp 8199 8267
imp 8232 8305
imp 8656 89
imp 8657 89
imp 2743 8658
imp 8659 89
imp 8660 89
imp 8208 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8206 8675
imp 8676 89
imp 8655 8677
imp 8678 89
imp 8266 8363
imp 8299 8370
imp 8681 89
imp 8682 89
imp 2599 8683
imp 8684 89
imp 8685 89
imp 8275 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8273 8700
imp 8701 89
imp 8680 8702
imp 8703 89
* 739 642
= 8705 127
imp 7968 8706
imp 8194 8707
imp 8355 8708
imp 8331 8709
imp 8704 8710
imp 5080 8452
imp 5112 8459
imp 8713 89
imp 8714 89
imp 2351 8715
imp 8716 89
imp 8717 89
imp 5088 8718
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
imp 8729 89
all 8730
imp 8731 89
imp 5086 8732
imp 8733 89
imp 8712 8734
imp 8735 89
= 1388 263
imp 8444 8737
imp 1387 8738
imp 8420 8739
imp 8396 8740
imp 8736 8741
all 8742
imp 4825 8493
imp 4857 8500
imp 8745 89
imp 8746 89
imp 3107 8747
imp 8748 89
imp 8749 89
imp 4833 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 4831 8764
imp 8765 89
imp 8744 8766
imp 8767 89
imp 8018 8234
imp 3450 8769
imp 393 8770
imp 8485 8771
imp 8768 8772
all 8773
all 8774
= 281 0
imp 4953 8776
* 59 365
= 8778 17
imp 8779 89
imp 468 8780
imp 8781 89
imp 8782 89
imp 4985 8783
imp 8784 89
imp 8785 89
imp 3342 8786
imp 8787 89
imp 8788 89
imp 4961 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 4959 8803
imp 8804 89
imp 8777 8805
imp 8806 89
imp 468 8301
imp 8232 8808
imp 2743 8809
imp 8208 8810
imp 8807 8811
all 8812
all 8813
all 8814
spec 8600 440 8642
spec 8815 127 8816
spec 8775 112 8817
spec 8743 17 8818
spec 8711 5 8819
mp 8679 8820 2805
mp 8195 8821 2805
mp 8194 8822 2805
mp 1980 8823 2805
mp 670 8824 2805
subst 8083 112 8081 8654 8825
* 5 8112
= 1 8082
* 8093 440
spec 8161 440 8162
* 1 642
= 8082 8831
refl 8080
law 8833
subst 8832 69 8093 8152 8834
subst 8083 8829 8827 8830 8835
subst 8828 8080 8827 8836 8834
* 440 8093
* 642 8095
= 8839 1
* 5 8125
* 642 112
* 17 8842
= 8843 70
= 8075 8831
spec 66 440 2805
spec 8845 17 8846
refl 8841
law 8848
subst 8844 8125 8112 8847 8849
* 5 440
* 8851 17
* 17 642
* 8853 1
* 17 8075
= 8854 8855
spec 8119 440 8120
spec 8856 17 8857
* 440 5
* 8859 17
* 642 17
* 8861 112
= 8862 8127
spec 8845 5 8846
refl 8860
law 8865
subst 8863 8859 8851 8864 8866
= 1 8862
* 8861 1
* 642 70
= 8869 8870
* 291 5
* 8872 1
* 291 59
= 8873 8874
all 8875
spec 86 440 2805
spec 8876 5 8877
spec 8871 17 8878
subst 8868 8860 8838 8879 8866
subst 8840 8860 8852 8867 8880
subst 8840 8852 8841 8858 8881
subst 8840 8841 8827 8850 8882
= 8078 8075
* 440 69
refl 8885
law 8886
subst 8884 69 8093 8152 8887
subst 8079 8838 8827 8883 8888
subst 8079 8827 8080 8837 8889
subst 8079 8080 8081 8826 8890
subst 8077 69 193 2805 8891
mp 8062 8074 8892
mp 8059 2805 8893
intro 8894
gen 8895
mp 7979 8058 8896
intro 8897
dne 8898
mp 7976 2805 8899
intro 8900
gen 8901
mp 7974 7975 8902
intro 8903
dne 8904
mp 7972 2805 8905
intro 8906
gen 8907
mp 7970 7971 8908
intro 8909
dne 8910
mp 6576 2805 8911
intro 8912
gen 8913
mp 7970 7971 8914
intro 8915
dne 8916
mp 37 2805 8917
intro 8918
gen 8919
mp 1953 6598 8920
intro 8921
dne 8922
mp 104 2805 8923
intro 8924
spec 7546 1 7547
mp 1949 8926 2805
mp 2053 8927 2805
subst 4788 1 0 8928 4790
subst 7324 0 1 8929 7550
mp 104 2805 8930
intro 8931
mp 6575 8925 8932
intro 8933
dne 8934
intro 8935
intro 8936
gen 8937
gen 8938
gen 8939
gen 8940
mp 2059 7944 8941
intro 8942
mp 1916 2805 2805
intro 8944
intro 8945
mp 1939 2805 8946
intro 8947
dne 8948
mp 1915 8949 2805
intro 8950
intro 8951
gen 8952
gen 8953
gen 8954
mp 1945 8943 8955
intro 8956
imp 1567 730
all 8958
imp 1910 8959
all 8960
imp 1540 730
all 8962
ind 1910
spec 1542 1 2805
mp 1540 8965 2805
subst 4788 1 51 8966 4790
spec 235 0 2805
subst 730 51 1 8967 8968
intro 8969
gen 8970
mp 8963 8964 8971
= 169 643
imp 8973 89
all 8974
imp 8975 89
imp 8976 360
all 8977
all 8978
imp 2898 89
imp 8979 8980
imp 8981 89
imp 8982 89
imp 320 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
= 5 563
imp 8992 89
imp 468 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8991 8998
spec 1611 5 2805
spec 8999 1 9000
mp 1567 9001 2805
subst 7214 5 1602 2805 7476
= 231 256
imp 9004 89
all 9005
imp 9006 89
= 231 402
imp 9008 89
all 9009
imp 9010 89
= 231 994
imp 9012 89
all 9013
imp 9014 89
imp 730 9015
imp 9011 9016
spec 737 168 2805
spec 9017 1 9018
spec 235 17 2805
mp 9007 9019 9020
imp 468 730
spec 9022 1 2805
mp 1601 9023 2805
mp 730 9021 9024
subst 730 1602 5 9003 9025
intro 9026
mp 1603 2805 2805
intro 9028
intro 9029
mp 1605 2805 9030
intro 9031
dne 9032
mp 1603 9027 9033
intro 9034
mp 1601 2805 2805
intro 9036
intro 9037
mp 1605 2805 9038
intro 9039
dne 9040
mp 1601 9035 9041
intro 9042
mp 1606 9043 2805
mp 726 2805 9044
intro 9045
gen 9046
mp 1608 9002 9047
intro 9048
dne 9049
intro 9050
gen 9051
intro 9052
gen 9053
mp 8961 8972 9054
mp 1911 8957 9055
intro 9056
imp 6747 5954
imp 6209 5966
imp 9059 89
imp 9060 89
imp 5899 9061
imp 9062 89
imp 9063 89
imp 6754 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 6753 9078
imp 9079 89
imp 9058 9080
imp 9081 89
= 3952 0
imp 6878 9083
* 59 3979
= 9085 17
imp 9086 89
imp 468 9087
imp 9088 89
imp 9089 89
imp 6850 9090
imp 9091 89
imp 9092 89
imp 6279 9093
imp 9094 89
imp 9095 89
imp 6884 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 6883 9110
imp 9111 89
imp 9084 9112
imp 9113 89
imp 7002 5602
* 59 4012
= 9116 17
imp 9117 89
imp 468 9118
imp 9119 89
imp 9120 89
imp 6974 9121
imp 9122 89
imp 9123 89
imp 6414 9124
imp 9125 89
imp 9126 89
imp 7008 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 7007 9141
imp 9142 89
imp 9115 9143
imp 9144 89
* 273 1
* 442 9146
* 9147 599
* 643 17
= 9148 9149
* 292 112
s 9151
+ 9152 1
= 9153 3921
imp 9154 89
all 9155
imp 9156 89
+ 3926 9151
= 17 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9157 9163
imp 9164 89
imp 9165 89
imp 6482 9166
imp 9167 89
imp 9168 89
imp 320 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
* 1250 127
s 9178
+ 9179 1
= 9180 2107
imp 9181 89
all 9182
imp 9183 89
+ 2112 9178
= 17 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9184 9190
imp 9191 89
imp 9192 89
imp 2104 9193
imp 9194 89
imp 9195 89
imp 320 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
* 1699 263
s 9205
+ 9206 1
= 9207 1777
imp 9208 89
all 9209
imp 9210 89
+ 1782 9205
= 17 9212
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 9211 9217
imp 9218 89
imp 9219 89
imp 1774 9220
imp 9221 89
imp 9222 89
imp 320 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
+ 441 273
= 9232 643
+ 643 441
= 9234 292
* 404 440
s 9236
+ 9237 1
= 9238 1844
imp 9239 89
all 9240
imp 9241 89
+ 1849 9236
= 17 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9242 9248
imp 9249 89
imp 9250 89
imp 1841 9251
imp 9252 89
imp 9253 89
imp 320 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
= 439 2107
imp 9263 89
all 9264
imp 9265 89
+ 2112 112
= 17 9267
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
imp 9266 9272
imp 9273 89
imp 9274 89
imp 2104 9275
imp 9276 89
imp 9277 89
imp 320 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
* 9149 1
* 9287 1870
= 9288 9151
= 7101 292
imp 9290 89
all 9291
imp 9292 89
= 1870 0
imp 9293 9294
= 293 1250
imp 9296 89
all 9297
imp 9298 89
+ 404 112
= 9300 1360
= 403 6389
imp 9302 89
all 9303
imp 9304 89
+ 6394 127
= 17 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 9313 89
imp 6386 9314
imp 9315 89
imp 9316 89
imp 320 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
+ 274 291
* 59 9326
= 9327 17
imp 9328 89
imp 468 9329
imp 9330 89
imp 9331 89
imp 9325 9332
imp 9333 89
imp 9334 89
imp 7146 9335
imp 9336 89
imp 9337 89
imp 9301 9338
imp 9339 89
imp 9340 89
all 9341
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
imp 9299 9352
imp 9353 89
imp 9295 9354
imp 9355 89
imp 9289 9356
imp 9286 9357
imp 9231 9358
imp 9262 9359
imp 9235 9360
+ 292 643
= 9362 1250
* 1360 642
s 9364
+ 9365 1
= 9366 5874
imp 9367 89
all 9368
imp 9369 89
+ 5879 9364
= 17 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9370 9376
imp 9377 89
imp 9378 89
imp 5871 9379
imp 9380 89
imp 9381 89
imp 320 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
= 439 1777
imp 9391 89
all 9392
imp 9393 89
+ 1782 112
= 17 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9394 9400
imp 9401 89
imp 9402 89
imp 1774 9403
imp 9404 89
imp 9405 89
imp 320 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
= 5961 9178
+ 1775 1
= 9416 1250
imp 9417 89
all 9418
imp 9419 89
= 3864 0
imp 9420 9421
= 2698 1699
imp 9423 89
all 9424
imp 9425 89
+ 1360 112
= 9427 1324
= 169 3080
imp 9429 89
all 9430
imp 9431 89
imp 9432 360
all 9433
all 9434
s 2572
* 9436 5
s 9437
= 364 9438
imp 9439 89
all 9440
imp 9441 89
* 1 9438
+ 9443 263
= 17 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9442 9449
imp 9450 89
imp 9451 89
imp 9435 9452
imp 9453 89
imp 9454 89
imp 320 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
= 403 7121
imp 9464 89
all 9465
imp 9466 89
+ 7126 127
= 17 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9467 9473
imp 9474 89
imp 9475 89
imp 7118 9476
imp 9477 89
imp 9478 89
imp 320 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
+ 281 274
* 59 9488
= 9489 17
imp 9490 89
imp 468 9491
imp 9492 89
imp 9493 89
imp 9487 9494
imp 9495 89
imp 9496 89
imp 9463 9497
imp 9498 89
imp 9499 89
imp 9428 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9426 9514
imp 9515 89
imp 9422 9516
imp 9517 89
imp 9415 9518
imp 9414 9519
imp 6209 9520
imp 9390 9521
imp 9363 9522
all 9523
+ 1250 292
= 9525 1699
= 439 1844
imp 9527 89
all 9528
imp 9529 89
+ 1849 112
= 17 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9530 9536
imp 9537 89
imp 9538 89
imp 1841 9539
imp 9540 89
imp 9541 89
imp 320 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
+ 1842 1
= 9551 1699
imp 9552 89
all 9553
imp 9554 89
= 3979 0
imp 9555 9556
= 2553 404
imp 9558 89
all 9559
imp 9560 89
+ 1324 112
= 9562 366
= 169 3315
imp 9564 89
all 9565
imp 9566 89
imp 9567 360
all 9568
all 9569
s 2324
* 9571 5
s 9572
= 364 9573
imp 9574 89
all 9575
imp 9576 89
* 1 9573
+ 9578 263
= 17 9579
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 9577 9584
imp 9585 89
imp 9586 89
imp 9570 9587
imp 9588 89
imp 9589 89
imp 320 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
= 403 9438
imp 9599 89
all 9600
imp 9601 89
+ 9443 127
= 17 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
imp 9610 89
imp 9435 9611
imp 9612 89
imp 9613 89
imp 320 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
+ 305 281
* 59 9623
= 9624 17
imp 9625 89
imp 468 9626
imp 9627 89
imp 9628 89
imp 9622 9629
imp 9630 89
imp 9631 89
imp 9598 9632
imp 9633 89
imp 9634 89
imp 9563 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9561 9649
imp 9650 89
imp 9557 9651
imp 9652 89
imp 9086 9653
imp 9550 9654
imp 6850 9655
imp 6279 9656
imp 9526 9657
all 9658
all 9659
+ 5872 1
= 9661 404
imp 9662 89
all 9663
imp 9664 89
= 4012 0
imp 9665 9666
= 2304 1360
imp 9668 89
all 9669
imp 9670 89
+ 366 112
= 9672 2716
= 169 3557
imp 9674 89
all 9675
imp 9676 89
imp 9677 360
all 9678
all 9679
s 3080
* 9681 5
s 9682
= 364 9683
imp 9684 89
all 9685
imp 9686 89
* 1 9683
+ 9688 263
= 17 9689
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
imp 9687 9694
imp 9695 89
imp 9696 89
imp 9680 9697
imp 9698 89
imp 9699 89
imp 320 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
= 403 9573
imp 9709 89
all 9710
imp 9711 89
+ 9578 127
= 17 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9712 9718
imp 9719 89
imp 9720 89
imp 9570 9721
imp 9722 89
imp 9723 89
imp 320 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
+ 1359 305
* 59 9733
= 9734 17
imp 9735 89
imp 468 9736
imp 9737 89
imp 9738 89
imp 9732 9739
imp 9740 89
imp 9741 89
imp 9708 9742
imp 9743 89
imp 9744 89
imp 9673 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9671 9759
imp 9760 89
imp 9667 9761
imp 9762 89
imp 9117 9763
imp 468 9764
imp 6974 9765
imp 6414 9766
imp 7008 9767
all 9768
all 9769
all 9770
+ 6252 1
= 9772 1360
imp 9773 89
all 9774
imp 9775 89
imp 9776 1307
= 3061 1324
imp 9778 89
all 9779
imp 9780 89
+ 2716 112
= 9782 2572
= 169 4050
imp 9784 89
all 9785
imp 9786 89
imp 9787 360
all 9788
all 9789
s 3315
* 9791 5
s 9792
= 364 9793
imp 9794 89
all 9795
imp 9796 89
* 1 9793
+ 9798 263
= 17 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9797 9804
imp 9805 89
imp 9806 89
imp 9790 9807
imp 9808 89
imp 9809 89
imp 320 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
= 403 9683
imp 9819 89
all 9820
imp 9821 89
+ 9688 127
= 17 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9822 9828
imp 9829 89
imp 9830 89
imp 9680 9831
imp 9832 89
imp 9833 89
imp 320 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 1393
imp 9843 89
imp 9844 89
imp 9818 9845
imp 9846 89
imp 9847 89
imp 9783 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9781 9862
imp 9863 89
imp 9777 9864
imp 9865 89
imp 470 9866
imp 468 9867
imp 9325 9868
imp 7146 9869
imp 9301 9870
all 9871
all 9872
all 9873
all 9874
= 1241 1324
+ 6387 1
= 9877 440
imp 9878 89
all 9879
imp 9880 89
imp 9881 1307
= 1309 366
imp 9883 89
all 9884
imp 9885 89
= 1314 2324
s 3549
= 169 9888
imp 9889 89
all 9890
imp 9891 89
imp 9892 360
all 9893
all 9894
s 3557
* 9896 5
s 9897
= 364 9898
imp 9899 89
all 9900
imp 9901 89
* 1 9898
+ 9903 263
= 17 9904
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
imp 9902 9909
imp 9910 89
imp 9911 89
imp 9895 9912
imp 9913 89
imp 9914 89
imp 320 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 1396
imp 9924 89
imp 9925 89
imp 9887 9926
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
imp 9937 89
all 9938
imp 9939 89
imp 9886 9940
imp 9941 89
imp 9882 9942
imp 9943 89
imp 470 9944
imp 468 9945
imp 1301 9946
imp 9463 9947
imp 9876 9948
all 9949
all 9950
all 9951
all 9952
all 9953
spec 1428 643 2805
spec 9954 441 9955
spec 9875 599 9956
spec 9771 273 9957
spec 9660 9149 9958
spec 9524 442 9959
spec 9361 9146 9960
= 9234 1
+ 441 263
s 9963
+ 643 440
s 9965
= 9966 193
refl 9964
law 9968
subst 9967 9963 642 2805 9969
+ 263 440
+ 51 9971
+ 51 9972
= 1 9966
= 9966 1
+ 9972 51
+ 440 642
+ 51 9977
+ 9978 51
= 9979 1
+ 9971 51
+ 51 9981
+ 9977 51
+ 51 9983
= 9984 231
= 9983 1
+ 51 440
+ 263 9987
+ 440 231
+ 51 1309
= 9989 9990
+ 642 8
+ 5 3420
= 9992 9993
all 9994
spec 34 263 2805
spec 9995 51 9996
spec 9991 440 9997
+ 440 51
+ 263 9999
+ 642 51
+ 440 10001
= 10002 1309
+ 1 642
= 3420 10004
spec 15 440 2805
spec 10005 51 10006
refl 10000
law 10008
subst 10003 9999 9987 10007 10009
+ 9977 1
+ 440 3420
= 10011 10012
+ 642 5
+ 10014 1
= 10015 9992
all 10016
spec 23 263 2805
spec 10017 440 10018
spec 10013 51 10019
subst 9986 10000 9988 10010 10020
subst 9986 9988 9972 9998 10021
refl 9982
law 10023
subst 9985 9981 9972 10022 10024
+ 9978 1
+ 51 10011
= 10026 10027
+ 51 5
+ 10029 1
+ 51 8
= 10030 10031
all 10032
spec 23 51 2805
spec 10033 9971 10034
spec 10028 51 10035
subst 9980 9982 9973 10025 10036
s 9972
= 1 9979
+ 9972 0
s 10040
+ 9978 0
s 10042
= 10043 193
add0 9972
law 10045
refl 10041
law 10047
subst 10044 10040 9972 10046 10048
addS 9972 0
law 10050
subst 9980 10041 10038 10049 10051
refl 9976
law 10053
subst 10039 9976 10038 10052 10054
= 9965 1
+ 9987 263
+ 51 642
+ 10058 440
= 10059 1
+ 51 3864
+ 51 3979
= 10062 231
spec 10005 263 10006
refl 10061
law 10065
subst 10063 3864 9971 10064 10066
+ 10058 1
+ 51 3420
= 10068 10069
spec 10033 440 10034
spec 10070 263 10071
subst 10060 10061 9972 10067 10072
+ 1 440
= 9965 10074
= 643 1
= 1 10001
= 10001 1
+ 440 0
s 10079
+ 642 0
s 10081
= 10082 193
add0 440
law 10084
refl 10080
law 10086
subst 10083 10079 440 10085 10087
addS 440 0
law 10089
subst 10078 10080 441 10088 10090
refl 9999
law 10092
subst 10077 9999 441 10091 10093
subst 10076 9999 9987 10007 10094
refl 9963
law 10096
subst 10075 441 9987 10095 10097
subst 10056 10057 9972 10073 10098
subst 9967 9963 9972 10099 9969
subst 9975 10038 9976 10055 10100
subst 9975 9976 9973 10037 10101
subst 9974 9964 9973 10102 9969
+ 51 263
+ 9987 10104
+ 10058 9987
= 10106 1
+ 440 10104
+ 51 10108
+ 642 9987
+ 51 10110
= 10111 231
= 10110 1
+ 642 231
= 10114 10069
+ 291 8
+ 5 8202
= 10116 10117
all 10118
spec 34 440 2805
spec 10119 51 10120
spec 10115 263 10121
subst 10113 10061 9972 10067 10122
refl 10109
law 10124
subst 10112 10108 9972 10123 10125
spec 10070 10104 10071
subst 10107 10109 9973 10126 10127
+ 9987 273
+ 10058 441
= 10130 10068
= 441 1
+ 263 51
= 1309 10074
spec 15 263 2805
spec 10134 51 10135
= 1 9999
= 9999 1
+ 263 0
s 10139
= 10080 193
add0 263
law 10142
refl 10140
law 10144
subst 10141 10139 263 10143 10145
addS 263 0
law 10147
subst 10138 10140 273 10146 10148
refl 10133
law 10150
subst 10137 10133 273 10149 10151
subst 10132 10133 10104 10136 10152
refl 10129
law 10154
subst 10131 273 10104 10153 10155
+ 1 441
= 9234 10157
refl 9232
law 10159
subst 10158 441 9987 10095 10160
subst 9962 10129 10105 10156 10161
subst 9962 10105 9973 10128 10162
subst 9962 9973 9964 10103 10163
subst 9962 9964 643 9970 10164
mp 9233 9961 10165
= 439 406
imp 10167 89
all 10168
imp 10169 89
+ 411 112
= 17 10171
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 10170 10176
imp 10177 89
imp 10178 89
imp 401 10179
imp 10180 89
imp 10181 89
imp 320 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
* 404 112
s 10191
+ 10192 1
= 10193 1844
imp 10194 89
all 10195
imp 10196 89
+ 1849 10191
= 17 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 10197 10203
imp 10204 89
imp 10205 89
imp 1841 10206
imp 10207 89
imp 10208 89
imp 320 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10190 10217
spec 1235 642 2805
spec 10218 17 10219
mp 1980 10220 2805
mp 9231 10166 10221
* 1699 112
s 10223
+ 10224 1
= 10225 1777
imp 10226 89
all 10227
imp 10228 89
+ 1782 10223
= 17 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10229 10235
imp 10236 89
imp 10237 89
imp 1774 10238
imp 10239 89
imp 10240 89
imp 320 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 8018 10249
spec 1235 440 2805
spec 10250 5 10251
mp 2004 10252 2805
mp 9204 10222 10253
+ 4793 1
= 10255 2107
imp 10256 89
all 10257
imp 10258 89
+ 2112 4792
= 17 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10259 10265
imp 10266 89
imp 10267 89
imp 2104 10268
imp 10269 89
imp 10270 89
imp 320 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 8444 10279
spec 1235 263 2805
spec 10280 1 10281
mp 7968 10282 2805
mp 9177 10254 10283
* 9149 442
* 10285 1870
= 10286 1
* 5 9146
* 10288 127
* 441 10289
* 442 1
* 10291 112
* 273 10292
+ 10290 10293
* 17 442
* 10295 263
* 643 10296
* 9149 5
* 10298 127
* 441 10299
+ 10297 10300
= 10301 1
* 441 17
* 273 17
+ 10303 10304
* 643 112
* 441 112
+ 10306 10307
* 193 112
= 10308 10309
= 1 291
= 1 9965
subst 10312 9963 642 2805 10097
refl 642
law 10314
subst 10311 642 9963 10313 10315
= 10308 1
+ 8088 8112
+ 17 10318
+ 17 10319
* 9964 17
* 9966 112
= 1 10322
= 10322 1
* 9973 17
+ 51 9978
* 10326 112
= 10327 1
* 9972 17
+ 4226 10329
* 9978 112
+ 4188 10331
= 10332 1
+ 17 10329
+ 112 10331
= 10335 113
= 10331 1
* 9971 17
+ 4226 10338
* 9977 112
+ 4188 10340
= 10341 1
+ 17 10338
+ 112 10340
= 10344 113
= 10340 1
+ 8098 8125
+ 8100 8842
= 10348 1
+ 8088 8125
* 112 440
+ 10351 8842
+ 10351 1
= 10352 10353
refl 10350
law 10355
subst 10354 8125 8112 8847 10356
+ 1 8842
= 10348 10358
refl 10347
law 10360
subst 10359 8098 8088 8106 10361
subst 10349 10350 10318 10357 10362
* 9977 1
+ 8076 8075
= 10364 10365
* 10014 1
+ 8075 59
= 10367 10368
all 10369
spec 80 263 2805
spec 10370 440 10371
spec 10366 17 10372
subst 10346 10347 10318 10363 10373
refl 10343
law 10375
subst 10345 10338 10318 10374 10376
+ 1 10340
= 10341 10378
spec 56 17 2805
refl 10339
law 10381
subst 10379 4226 17 10380 10382
subst 10342 10343 10319 10377 10383
* 9978 1
+ 55 10364
= 10385 10386
* 10029 1
+ 55 59
= 10388 10389
all 10390
spec 80 51 2805
spec 10391 9971 10392
spec 10387 17 10393
subst 10337 10339 10319 10384 10394
refl 10334
law 10396
subst 10336 10329 10319 10395 10397
+ 1 10331
= 10332 10399
refl 10330
law 10401
subst 10400 4226 17 10380 10402
subst 10333 10334 10320 10398 10403
* 10326 1
+ 55 10385
= 10405 10406
spec 10391 9972 10392
spec 10407 17 10408
subst 10328 10330 10320 10404 10409
= 10322 8127
refl 10321
law 10412
subst 10411 9964 9973 10102 10413
subst 10324 10325 10320 10410 10414
subst 10323 10321 10320 10415 10413
+ 17 8112
+ 17 8088
+ 10417 10418
* 112 642
+ 112 10420
+ 112 10351
+ 10421 10422
= 10423 1
+ 8112 10418
+ 17 10425
+ 10420 10422
+ 112 10427
= 10428 113
= 10427 1
+ 8112 8088
+ 17 10431
+ 10420 10351
+ 112 10433
= 10434 113
+ 10420 1
+ 1 10420
= 10436 10437
spec 15 8112 2805
spec 10438 8088 10439
refl 10432
law 10441
subst 10435 10431 10318 10440 10442
+ 10420 113
+ 112 10436
= 10444 10445
* 127 291
+ 10447 8
+ 10447 1
+ 5 10449
= 10448 10450
all 10451
spec 34 8112 2805
spec 10452 17 10453
spec 10446 8088 10454
subst 10430 10432 10319 10443 10455
refl 10426
law 10457
subst 10429 10425 10319 10456 10458
+ 10421 1
= 10460 10445
+ 127 5
+ 10462 1
+ 127 8
= 10463 10464
all 10465
spec 23 17 2805
spec 10466 8112 10467
spec 10461 10418 10468
subst 10424 10426 10320 10459 10469
+ 10417 10304
+ 10421 10307
= 10472 10460
= 10307 1
* 10104 17
* 9987 112
= 10476 1
+ 4226 8098
+ 4188 8100
= 10479 1
+ 17 8098
+ 112 8100
= 10482 113
refl 10481
law 10484
subst 10483 8098 8088 8106 10485
+ 1 8100
= 10479 10487
refl 10478
law 10489
subst 10488 4226 17 10380 10490
subst 10480 10481 10418 10486 10491
* 9987 1
+ 55 8076
= 10493 10494
spec 10391 263 10392
spec 10495 17 10496
subst 10477 10478 10418 10492 10497
= 10307 8127
refl 10304
law 10500
subst 10499 273 10104 10153 10501
subst 10474 10475 10418 10498 10502
refl 10471
law 10504
subst 10473 10304 10418 10503 10505
+ 1 10307
= 10308 10507
= 10306 1
* 9987 17
* 10058 112
= 10511 1
+ 4226 8125
+ 4188 8842
= 10514 1
+ 17 8125
+ 112 8842
= 10517 113
refl 10516
law 10519
subst 10518 8125 8112 8847 10520
= 10514 10358
refl 10513
law 10523
subst 10522 4226 17 10380 10524
subst 10515 10516 10417 10521 10525
* 10058 1
+ 55 8075
= 10527 10528
spec 10391 440 10392
spec 10529 17 10530
subst 10512 10513 10417 10526 10531
= 10306 8127
refl 10303
law 10534
subst 10533 441 9987 10095 10535
subst 10509 10510 10417 10532 10536
refl 10305
law 10538
subst 10508 10303 10417 10537 10539
subst 10317 10471 10419 10506 10540
subst 10317 10419 10320 10470 10541
subst 10317 10320 10321 10416 10542
subst 10310 9963 642 10316 10543
* 643 1
+ 10545 10300
= 10546 10308
= 1 10296
+ 440 273
= 10549 642
imp 3418 1307
imp 393 7841
imp 10552 89
imp 10553 89
imp 3426 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 3424 10568
imp 10569 89
imp 10551 10570
imp 10571 89
+ 642 441
= 10573 291
* 70 263
= 10575 112
imp 9286 10576
imp 1980 10577
imp 8194 10578
imp 10574 10579
imp 8262 10580
+ 291 643
= 10582 274
= 6037 127
imp 9414 10584
imp 431 10585
imp 8355 10586
imp 10583 10587
imp 8329 10588
all 10589
+ 274 292
= 10591 281
imp 9550 6684
imp 1387 10593
imp 1351 10594
imp 10592 10595
imp 8394 10596
all 10597
all 10598
imp 468 1389
imp 3450 10600
imp 393 10601
imp 3426 10602
imp 8483 10603
all 10604
all 10605
all 10606
imp 4953 1307
imp 4985 1393
imp 10609 89
imp 10610 89
imp 3342 10611
imp 10612 89
imp 10613 89
imp 4961 10614
imp 10615 89
imp 10616 89
all 10617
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
imp 4959 10628
imp 10629 89
imp 10608 10630
imp 10631 89
imp 8232 1642
imp 2743 10633
imp 8208 10634
imp 10632 10635
all 10636
all 10637
all 10638
all 10639
imp 4375 1307
imp 3584 1396
imp 10642 89
imp 10643 89
imp 4381 10644
imp 10645 89
imp 10646 89
all 10647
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
imp 4380 10658
imp 10659 89
imp 10641 10660
imp 10661 89
= 1241 394
imp 2599 1643
imp 10663 10664
imp 10662 10665
all 10666
all 10667
all 10668
all 10669
all 10670
spec 1652 642 2805
spec 10671 440 10672
spec 10640 127 10673
spec 10607 273 10674
spec 10599 17 10675
spec 10590 5 10676
spec 10581 9146 10677
mp 10572 10678 2805
= 10573 1
subst 10312 9963 9972 10099 10097
= 10573 3420
refl 10549
law 10683
subst 10682 273 10104 10153 10684
subst 10680 10108 9972 10123 10685
subst 10680 9972 9963 10681 10686
subst 10680 9963 642 2805 10687
mp 10550 10679 10688
mp 1980 10689 2805
mp 2004 10690 2805
mp 9177 10691 10283
refl 10289
law 10693
subst 10548 10289 17 10692 10694
* 441 1
+ 10306 10696
= 10697 10308
= 1 10299
= 9963 642
imp 6943 6681
imp 6974 6688
imp 10702 89
imp 10703 89
imp 393 10704
imp 10705 89
imp 10706 89
imp 6950 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 6948 10721
imp 10722 89
imp 10701 10723
imp 10724 89
= 2698 292
imp 10726 89
all 10727
imp 10728 89
imp 10729 1307
= 293 274
imp 10731 89
all 10732
imp 10733 89
= 9300 1359
imp 9325 1393
imp 10736 89
imp 10737 89
imp 2743 10738
imp 10739 89
imp 10740 89
imp 10735 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10734 10755
imp 10756 89
imp 10730 10757
imp 10758 89
= 9965 291
* 9287 127
= 10761 112
imp 8444 10762
imp 9231 10763
imp 8194 10764
imp 10760 10765
imp 10759 10766
= 2553 1250
imp 10768 89
all 10769
imp 10770 89
imp 10771 8200
= 2698 281
imp 10773 89
all 10774
imp 10775 89
= 9427 394
imp 9487 8238
imp 10778 89
imp 10779 89
imp 2599 10780
imp 10781 89
imp 10782 89
imp 10777 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 10776 10797
imp 10798 89
imp 10772 10799
imp 10800 89
+ 292 642
= 10802 274
= 1727 127
imp 8018 10804
imp 6209 10805
imp 8355 10806
imp 10803 10807
imp 10801 10808
all 10809
= 2304 1699
imp 10811 89
all 10812
imp 10813 89
imp 10814 8267
= 2553 305
imp 10816 89
all 10817
imp 10818 89
= 9562 365
imp 9622 8305
imp 10821 89
imp 10822 89
imp 2351 10823
imp 10824 89
imp 10825 89
imp 10820 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 10819 10840
imp 10841 89
imp 10815 10842
imp 10843 89
+ 1250 291
= 10845 281
imp 10190 6038
imp 6850 10847
imp 1351 10848
imp 10846 10849
imp 10844 10850
all 10851
all 10852
= 3061 404
imp 10854 89
all 10855
imp 10856 89
imp 10857 8363
= 2304 1359
imp 10859 89
all 10860
imp 10861 89
= 9672 1316
imp 9732 8370
imp 10864 89
imp 10865 89
imp 3107 10866
imp 10867 89
imp 10868 89
imp 10863 10869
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
imp 10862 10883
imp 10884 89
imp 10858 10885
imp 10886 89
imp 468 6684
imp 6974 10888
imp 393 10889
imp 6950 10890
imp 10887 10891
all 10892
all 10893
all 10894
= 3296 1360
imp 10896 89
all 10897
imp 10898 89
imp 10899 1307
= 3061 394
imp 10901 89
all 10902
imp 10903 89
= 9782 321
imp 3342 9845
imp 10906 89
imp 10907 89
imp 10905 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10904 10922
imp 10923 89
imp 10900 10924
imp 10925 89
imp 9325 1642
imp 2743 10927
imp 10735 10928
imp 10926 10929
all 10930
all 10931
all 10932
all 10933
spec 10671 441 10672
spec 10934 112 10935
spec 10895 263 10936
spec 10853 17 10937
spec 10810 442 10938
spec 10767 1 10939
mp 10725 10940 2805
mp 10700 10941 2805
mp 1980 10942 2805
mp 9204 10943 10253
mp 7968 10944 2805
refl 10292
law 10946
subst 10699 10292 17 10945 10947
subst 10698 17 10292 10948 10539
subst 10547 17 10289 10695 10949
subst 10302 10305 9149 10544 10950
* 5 112
* 1 10952
* 112 263
* 5 10954
* 1 10955
* 263 440
* 112 10957
* 5 10958
* 1 10959
* 5 10351
* 1 10961
* 5 127
* 1 10963
* 127 263
* 5 10965
* 1 10966
* 127 10957
* 5 10968
* 1 10969
* 127 440
* 5 10971
* 1 10972
+ 10970 10973
+ 10967 10974
+ 10964 10975
+ 10962 10976
+ 10960 10977
+ 10956 10978
+ 10953 10979
= 1 10301
+ 10960 10962
+ 10956 10982
+ 10953 10983
+ 10976 10984
* 17 10957
* 5 10986
* 440 642
* 263 10988
* 17 10989
* 5 10990
* 263 642
* 17 10992
* 5 10993
+ 10991 10994
+ 10987 10995
+ 8089 10996
* 17 127
* 5 10998
* 17 10971
* 5 11000
* 127 10988
* 17 11002
* 5 11003
* 127 642
* 17 11005
* 5 11006
+ 11004 11007
+ 11001 11008
+ 10999 11009
+ 10997 11010
= 11011 1
+ 10962 10975
+ 10960 11013
+ 10956 11014
+ 10953 11015
+ 10964 11016
+ 11007 10996
+ 11004 11018
+ 11001 11019
+ 10999 11020
+ 8089 11021
= 11022 1
+ 10964 11015
+ 10953 11024
+ 8089 11020
+ 10999 11026
+ 10999 1
= 11027 11028
= 11026 1
+ 10964 11014
+ 10956 11031
+ 8089 11019
+ 11001 11033
+ 11001 1
= 11034 11035
= 11033 1
+ 10964 11013
+ 10960 11038
+ 8089 11018
+ 11004 11040
+ 11004 1
= 11041 11042
+ 11007 1
+ 8089 11044
+ 8089 1
+ 11007 11046
= 11045 11047
* 17 10351
+ 11049 8
+ 11049 1
+ 5 11051
= 11050 11052
all 11053
spec 34 10964 2805
spec 11054 10962 11055
spec 11048 10975 11056
refl 11039
law 11058
subst 11043 11038 10977 11057 11059
+ 8089 11042
+ 11004 11046
= 11061 11062
spec 11054 10960 11055
spec 11063 11013 11064
subst 11037 11039 10978 11060 11065
refl 11032
law 11067
subst 11036 11031 10978 11066 11068
+ 8089 11035
+ 11001 11046
= 11070 11071
spec 11054 10956 11055
spec 11072 11014 11073
subst 11030 11032 10979 11069 11074
refl 11025
law 11076
subst 11029 11024 10979 11075 11077
+ 8089 11028
+ 10999 11046
= 11079 11080
spec 11054 10953 11055
spec 11081 11015 11082
subst 11023 11025 10980 11078 11083
+ 10975 10984
+ 10964 11085
+ 10996 11010
+ 8089 11087
= 11088 11046
= 11087 1
+ 10962 10974
+ 10960 11091
+ 10956 11092
+ 10953 11093
+ 10967 11094
+ 11007 10995
+ 11004 11096
+ 11001 11097
+ 10999 11098
+ 10987 11099
= 11100 1
+ 10967 11093
+ 10953 11102
+ 10987 11098
+ 10999 11104
= 11105 11028
= 11104 1
+ 10967 11092
+ 10956 11108
+ 10987 11097
+ 11001 11110
= 11111 11035
= 11110 1
+ 10967 11091
+ 10960 11114
+ 10987 11096
+ 11004 11116
= 11117 11042
+ 10987 11044
+ 10987 1
+ 11007 11120
= 11119 11121
* 112 10988
* 17 11123
+ 11124 8
+ 11124 1
+ 5 11126
= 11125 11127
all 11128
spec 34 10967 2805
spec 11129 10962 11130
spec 11122 10974 11131
refl 11115
law 11133
subst 11118 11114 11013 11132 11134
+ 10987 11042
+ 11004 11120
= 11136 11137
spec 11129 10960 11130
spec 11138 11091 11139
subst 11113 11115 11014 11135 11140
refl 11109
law 11142
subst 11112 11108 11014 11141 11143
+ 10987 11035
+ 11001 11120
= 11145 11146
spec 11129 10956 11130
spec 11147 11092 11148
subst 11107 11109 11015 11144 11149
refl 11103
law 11151
subst 11106 11102 11015 11150 11152
+ 10987 11028
+ 10999 11120
= 11154 11155
spec 11129 10953 11130
spec 11156 11093 11157
subst 11101 11103 11016 11153 11158
+ 10974 10984
+ 10967 11160
+ 10995 11010
+ 10987 11162
= 11163 11120
= 11162 1
+ 10962 10973
+ 10960 11166
+ 10956 11167
+ 10953 11168
+ 10970 11169
+ 11007 10994
+ 11004 11171
+ 11001 11172
+ 10999 11173
+ 10991 11174
= 11175 1
+ 10970 11168
+ 10953 11177
+ 10991 11173
+ 10999 11179
= 11180 11028
= 11179 1
+ 10970 11167
+ 10956 11183
+ 10991 11172
+ 11001 11185
= 11186 11035
= 11185 1
+ 10970 11166
+ 10960 11189
+ 10991 11171
+ 11004 11191
= 11192 11042
+ 10991 11044
+ 10991 1
+ 11007 11195
= 11194 11196
* 642 291
* 440 11198
* 112 11199
* 17 11200
+ 11201 8
+ 11201 1
+ 5 11203
= 11202 11204
all 11205
spec 34 10970 2805
spec 11206 10962 11207
spec 11197 10973 11208
refl 11190
law 11210
subst 11193 11189 11091 11209 11211
+ 10991 11042
+ 11004 11195
= 11213 11214
spec 11206 10960 11207
spec 11215 11166 11216
subst 11188 11190 11092 11212 11217
refl 11184
law 11219
subst 11187 11183 11092 11218 11220
+ 10991 11035
+ 11001 11195
= 11222 11223
spec 11206 10956 11207
spec 11224 11167 11225
subst 11182 11184 11093 11221 11226
refl 11178
law 11228
subst 11181 11177 11093 11227 11229
+ 10991 11028
+ 10999 11195
= 11231 11232
spec 11206 10953 11207
spec 11233 11168 11234
subst 11176 11178 11094 11230 11235
+ 10973 10984
+ 10970 11237
+ 10994 11010
+ 10991 11239
= 11240 11195
= 11239 1
+ 10973 10983
+ 10953 11243
+ 10994 11009
+ 10999 11245
= 11246 11028
= 11245 1
+ 10973 10982
+ 10956 11249
+ 10994 11008
+ 11001 11251
= 11252 11035
= 11251 1
+ 10973 10962
+ 10960 11255
+ 10994 11007
+ 11004 11257
= 11258 11042
+ 10994 1
+ 1 10994
= 11260 11261
spec 15 10973 2805
spec 11262 10962 11263
refl 11256
law 11265
subst 11259 11255 11166 11264 11266
+ 10994 11042
+ 11004 11260
= 11268 11269
* 440 291
* 112 11271
* 17 11272
+ 11273 8
+ 11273 1
+ 5 11275
= 11274 11276
all 11277
spec 34 10973 2805
spec 11278 10960 11279
spec 11270 10962 11280
subst 11254 11256 11167 11267 11281
refl 11250
law 11283
subst 11253 11249 11167 11282 11284
+ 10994 11035
+ 11001 11260
= 11286 11287
spec 11278 10956 11279
spec 11288 10982 11289
subst 11248 11250 11168 11285 11290
refl 11244
law 11292
subst 11247 11243 11168 11291 11293
+ 10994 11028
+ 10999 11260
= 11295 11296
spec 11278 10953 11279
spec 11297 10983 11298
subst 11242 11244 11169 11294 11299
refl 11238
law 11301
subst 11241 11237 11169 11300 11302
+ 10995 1
+ 10991 11260
= 11304 11305
+ 11201 5
+ 11307 1
= 11308 11202
all 11309
spec 23 10970 2805
spec 11310 10973 11311
spec 11306 10984 11312
subst 11165 11238 11170 11303 11313
subst 11165 11170 11094 11236 11314
refl 11161
law 11316
subst 11164 11160 11094 11315 11317
+ 10996 1
+ 10987 11304
= 11319 11320
+ 11124 5
+ 11322 1
= 11323 11125
all 11324
spec 23 10967 2805
spec 11325 10974 11326
spec 11321 10984 11327
subst 11090 11161 11095 11318 11328
subst 11090 11095 11016 11159 11329
refl 11086
law 11331
subst 11089 11085 11016 11330 11332
+ 10997 1
+ 8089 11319
= 11334 11335
+ 11049 5
+ 11337 1
= 11338 11050
all 11339
spec 23 10964 2805
spec 11340 10975 11341
spec 11336 10984 11342
subst 11012 11086 11017 11333 11343
subst 11012 11017 10980 11084 11344
+ 10976 10293
+ 10997 10300
= 11347 11334
= 10300 1
+ 10953 10962
* 10104 11350
+ 10999 11007
* 9987 11352
= 11353 1
+ 10956 10960
+ 11350 11355
+ 11001 11004
+ 11352 11357
= 11358 1
+ 10962 11355
+ 10953 11360
+ 11007 11357
+ 10999 11362
= 11363 11028
= 11362 1
+ 10962 10960
+ 10956 11366
+ 11007 11004
+ 11001 11368
= 11369 11035
+ 1 11007
= 11044 11371
spec 15 10962 2805
spec 11372 10960 11373
refl 11367
law 11375
subst 11370 11366 10982 11374 11376
+ 11007 11035
+ 11001 11044
= 11378 11379
* 263 291
* 112 11381
* 17 11382
+ 11383 8
+ 11383 1
+ 5 11385
= 11384 11386
all 11387
spec 34 10962 2805
spec 11388 10956 11389
spec 11380 10960 11390
subst 11365 11367 10983 11377 11391
refl 11361
law 11393
subst 11364 11360 10983 11392 11394
+ 11352 1
+ 10999 11044
= 11396 11397
* 17 10954
+ 11399 5
+ 11400 1
+ 11399 8
= 11401 11402
all 11403
spec 23 10953 2805
spec 11404 10962 11405
spec 11398 11355 11406
subst 11359 11361 10984 11395 11407
* 51 11350
* 263 11350
+ 11409 11410
* 51 11352
* 440 11352
+ 11412 11413
= 11414 1
+ 11350 11410
+ 11352 11413
= 11417 11396
= 11413 1
* 263 10953
* 263 10962
+ 11420 11421
* 440 10999
* 440 11007
+ 11423 11424
= 11425 1
+ 10956 11421
+ 11001 11424
= 11428 11035
= 11424 1
* 263 10961
* 1 11431
* 440 11006
* 5 11433
= 11434 59
= 11433 1
* 263 10351
* 5 11437
* 440 11005
* 17 11439
= 11440 70
= 11439 1
* 10954 440
* 10971 1
* 127 8076
= 11444 11445
* 8123 1
* 263 59
= 11447 11448
all 11449
spec 86 112 2805
spec 11450 263 11451
spec 11446 440 11452
* 263 112
* 11454 440
* 440 127
* 11456 642
= 11457 8831
spec 8104 112 8105
refl 11455
law 11460
subst 11458 11454 10954 11459 11461
= 1 11457
* 11456 1
* 127 1
* 440 11465
= 11464 11466
spec 8141 112 8142
spec 11467 440 11468
subst 11463 11455 11437 11469 11461
subst 11442 11455 11443 11462 11470
subst 11442 11443 10958 11453 11471
refl 11438
law 11473
subst 11441 11437 10958 11472 11474
* 8110 10351
spec 8115 10351 8121
* 8123 10351
* 8125 11005
* 1 11005
= 11479 11480
refl 11478
law 11482
subst 11481 8123 8110 8129 11483
= 1 11479
spec 8136 10351 8143
subst 11485 11478 11431 11486 11483
subst 11436 11478 11476 11484 11487
subst 11436 11476 11438 11477 11488
subst 11436 11438 10959 11475 11489
refl 11432
law 11491
subst 11435 11431 10959 11490 11492
* 1 263
* 11494 10961
* 8851 1
* 5 8076
= 11496 11497
spec 86 1 2805
spec 85 263 11499
spec 11498 10961 11500
* 263 1
* 11502 10961
* 8859 11006
* 1 11006
= 11504 11505
spec 8104 1 8105
refl 11503
law 11508
subst 11506 11502 11494 11507 11509
= 1 11504
* 8859 1
* 440 59
= 11512 11513
spec 8141 1 8142
spec 11514 10961 11515
subst 11511 11503 11421 11516 11509
subst 11430 11503 11495 11510 11517
subst 11430 11495 11432 11501 11518
subst 11430 11432 10960 11493 11519
refl 11427
law 11521
subst 11429 11421 10960 11520 11522
+ 1 11424
= 11425 11524
= 11423 1
* 263 10952
* 1 11527
* 440 10998
* 5 11529
= 11530 59
= 11529 1
* 5 11454
* 17 11456
= 11534 70
refl 11533
law 11536
subst 11535 11454 10954 11459 11537
* 8110 112
spec 8115 112 8121
* 8123 112
* 8125 127
* 1 127
= 11542 11543
refl 11541
law 11545
subst 11544 8123 8110 8129 11546
= 1 11542
spec 8136 112 8143
subst 11548 11541 11527 11549 11546
subst 11532 11541 11539 11547 11550
subst 11532 11539 11533 11540 11551
subst 11532 11533 10955 11538 11552
refl 11528
law 11554
subst 11531 11527 10955 11553 11555
* 11494 10952
spec 11498 10952 11500
* 11502 10952
* 8859 10998
* 1 10998
= 11560 11561
refl 11559
law 11563
subst 11562 11502 11494 11507 11564
= 1 11560
spec 11514 10952 11515
subst 11566 11559 11420 11567 11564
subst 11526 11559 11557 11565 11568
subst 11526 11557 11528 11558 11569
subst 11526 11528 10956 11556 11570
refl 11422
law 11572
subst 11525 11420 10956 11571 11573
subst 11426 11427 11355 11523 11574
* 440 11028
+ 11423 8076
= 11576 11577
* 642 8
+ 8137 8075
= 11579 11580
all 11581
spec 74 263 2805
spec 11582 10953 11583
spec 11578 10962 11584
subst 11419 11422 11355 11575 11585
refl 11416
law 11587
subst 11418 11410 11355 11586 11588
+ 1 11413
= 11414 11590
= 11412 1
* 51 10953
* 51 10962
+ 11593 11594
* 51 10999
* 51 11007
+ 11596 11597
= 11598 1
+ 10953 11594
+ 10999 11597
= 11601 11028
spec 56 10962 2805
refl 11600
law 11604
subst 11602 11594 10962 11603 11605
+ 1 11597
= 11598 11607
spec 56 10953 2805
refl 11595
law 11610
subst 11608 11593 10953 11609 11611
subst 11599 11600 11350 11606 11612
* 51 11028
+ 11596 55
= 11614 11615
* 51 8
+ 237 55
= 11617 11618
all 11619
spec 74 51 2805
spec 11620 10953 11621
spec 11616 10962 11622
subst 11592 11595 11350 11613 11623
refl 11411
law 11625
subst 11591 11409 11350 11624 11626
subst 11415 11416 11356 11589 11627
spec 10495 11350 10496
subst 11354 11411 11356 11628 11629
subst 11354 11356 10984 11408 11630
* 10104 10292
* 9987 10299
= 11633 10493
= 10299 1
* 1 8851
+ 64 11636
* 11637 112
* 5 8853
+ 8093 11639
* 11640 127
= 11641 1
* 64 112
* 11636 112
+ 11643 11644
* 8093 127
* 11639 127
+ 11646 11647
= 11648 1
+ 10953 11644
+ 10999 11647
= 11651 11028
= 11647 1
* 8851 112
* 1 11654
* 8853 127
* 5 11656
= 11657 59
= 11656 1
* 5 8100
* 642 127
* 17 11661
= 11662 70
spec 8845 112 8846
refl 11660
law 11665
subst 11663 8100 10351 11664 11666
spec 8856 112 8857
subst 11659 11660 10961 11667 11668
refl 11655
law 11670
subst 11658 11654 10961 11669 11671
* 11639 1
* 5 8854
= 11673 11674
spec 85 8851 11499
spec 11675 112 11676
subst 11653 11655 10962 11672 11677
refl 11650
law 11679
subst 11652 11644 10962 11678 11680
+ 1 11647
= 11648 11682
* 8093 1
* 5 70
= 11684 11685
spec 85 5 11499
spec 11686 112 11687
refl 11645
law 11689
subst 11683 11643 10953 11688 11690
subst 11649 11650 11350 11681 11691
* 11640 1
+ 11684 11673
= 11693 11694
+ 8095 5
* 11696 1
+ 8159 59
= 11697 11698
all 11699
spec 80 64 2805
spec 11700 11636 11701
spec 11695 112 11702
subst 11642 11645 11350 11692 11703
= 10299 11543
= 10298 1
+ 5 8851
* 11707 1
+ 17 8853
* 11709 5
= 11710 1
+ 59 11496
* 8853 5
+ 69 11713
= 11714 1
+ 64 11496
+ 8093 11713
+ 8093 1
= 11717 11718
= 11713 1
* 5 8103
* 5 642
* 17 11722
= 11723 1
* 64 440
spec 11686 440 11687
* 69 642
= 11727 8831
* 1 17
= 70 11729
spec 66 5 2805
spec 11730 1 11731
refl 6037
law 11733
subst 11728 59 64 11732 11734
= 1 11727
spec 8119 1 8120
spec 84 440 11737
subst 11736 6037 11721 11738 11734
subst 11724 6037 11725 11735 11739
subst 11724 11725 11636 11726 11740
* 17 8137
= 11742 70
spec 8845 1 8846
refl 11497
law 11745
subst 11743 8076 8103 11744 11746
spec 8856 1 8857
subst 11720 11497 11721 11747 11748
subst 11720 11721 11636 11741 11749
refl 11716
law 11751
subst 11719 11496 11636 11750 11752
+ 1 11713
= 11714 11754
refl 11712
law 11756
subst 11755 59 64 11732 11757
subst 11715 11716 11637 11753 11758
* 11709 1
+ 70 8854
= 11760 11761
* 135 1
+ 739 59
= 11763 11764
all 11765
spec 80 5 2805
spec 11766 8851 11767
spec 11762 1 11768
subst 11711 11712 11637 11759 11769
= 10298 64
= 9149 1
* 9987 5
* 10058 17
= 11774 1
+ 237 8859
+ 4226 8861
= 11777 1
+ 5 8859
+ 17 8861
= 11780 25
refl 11779
law 11782
subst 11781 8859 8851 8864 11783
+ 1 8861
= 11777 11785
spec 56 5 2805
refl 11776
law 11788
subst 11786 237 5 11787 11789
subst 11778 11779 11707 11784 11790
spec 10529 5 10530
subst 11775 11776 11707 11791 11792
= 9149 11729
refl 442
law 11795
subst 11794 441 9987 10095 11796
subst 11772 11773 11707 11793 11797
refl 10291
law 11799
subst 11771 442 11707 11798 11800
subst 11706 11708 11637 11770 11801
subst 11705 10291 11637 11802 10947
subst 11635 11638 11350 11704 11803
refl 11632
law 11805
subst 11634 10292 11350 11804 11806
* 1 10299
= 10300 11808
refl 10293
law 11810
subst 11809 273 10104 10153 11811
subst 11349 11632 11351 11807 11812
subst 11349 11351 10984 11631 11813
refl 11346
law 11815
subst 11348 10293 10984 11814 11816
+ 1 10300
= 10301 11818
= 10297 1
+ 10964 10967
* 9987 11821
+ 8089 10987
* 10058 11823
= 11824 1
+ 11821 10974
+ 11823 1
+ 8089 11120
= 11827 11828
spec 11340 10967 11341
spec 11829 10974 11830
* 51 11821
* 440 11821
+ 11832 11833
* 51 11823
* 642 11823
+ 11835 11836
= 11837 1
+ 11821 11833
+ 11823 11836
= 11840 11827
= 11836 1
+ 10973 10970
spec 11262 10970 11263
* 440 10964
* 440 10967
+ 11845 11846
* 642 8089
* 642 10987
+ 11848 11849
= 11850 1
+ 10973 11846
+ 10994 11849
= 11853 11260
= 11849 1
* 440 10966
* 1 11856
* 642 10986
* 5 11858
= 11859 59
= 11858 1
* 440 10965
* 5 11862
* 642 10957
* 17 11864
= 11865 70
= 11864 1
* 440 263
* 127 11868
* 642 440
* 263 11870
= 11871 11502
spec 8845 263 8846
refl 11869
law 11874
subst 11872 11868 10957 11873 11875
* 10971 263
* 10992 1
* 263 8075
= 11878 11879
all 11514
spec 86 127 2805
spec 11881 440 11882
spec 11880 263 11883
* 11456 263
* 642 263
* 11886 440
= 11887 8103
spec 8845 127 8846
refl 11885
law 11890
subst 11888 11456 10971 11889 11891
= 1 11887
* 11886 1
* 642 11502
= 11894 11895
spec 8876 127 8877
spec 11896 263 11897
subst 11893 11885 11862 11898 11891
subst 11867 11885 11877 11892 11899
subst 11867 11877 11869 11884 11900
subst 11867 11869 10968 11876 11901
refl 11863
law 11903
subst 11866 11862 10968 11902 11904
* 8851 10965
spec 8856 10965 8857
* 8859 10965
* 8861 10957
* 1 10957
= 11909 11910
refl 11908
law 11912
subst 11911 8859 8851 8864 11913
= 1 11909
spec 8871 10965 8878
subst 11915 11908 11856 11916 11913
subst 11861 11908 11906 11914 11917
subst 11861 11906 11863 11907 11918
subst 11861 11863 10969 11905 11919
refl 11857
law 11921
subst 11860 11856 10969 11920 11922
* 8103 10966
* 11722 1
* 5 8075
= 11925 11926
spec 85 440 11499
spec 11927 10966 11928
* 8076 10966
* 8137 10986
* 1 10986
= 11931 11932
refl 11930
law 11934
subst 11933 8076 8103 11744 11935
= 1 11931
spec 8876 1 8877
spec 8140 10966 11938
subst 11937 11930 11846 11939 11935
subst 11855 11930 11924 11936 11940
subst 11855 11924 11857 11929 11941
subst 11855 11857 10970 11923 11942
refl 11852
law 11944
subst 11854 11846 10970 11943 11945
+ 1 11849
= 11850 11947
= 11848 1
* 440 10963
* 1 11950
* 642 8088
* 5 11952
= 11953 59
= 11952 1
* 5 11456
* 17 11886
= 11957 70
refl 11956
law 11959
subst 11958 11456 10971 11889 11960
* 8851 127
spec 8856 127 8857
* 8859 127
* 8861 263
= 11965 11494
refl 11964
law 11967
subst 11966 8859 8851 8864 11968
= 1 11965
spec 8871 127 8878
subst 11970 11964 11950 11971 11968
subst 11955 11964 11962 11969 11972
subst 11955 11962 11956 11963 11973
subst 11955 11956 10972 11961 11974
refl 11951
law 11976
subst 11954 11950 10972 11975 11977
* 8103 10963
spec 11927 10963 11928
* 8076 10963
* 8137 8088
* 1 8088
= 11982 11983
refl 11981
law 11985
subst 11984 8076 8103 11744 11986
= 1 11982
spec 8140 10963 11938
subst 11988 11981 11845 11989 11986
subst 11949 11981 11979 11987 11990
subst 11949 11979 11951 11980 11991
subst 11949 11951 10973 11978 11992
refl 11847
law 11994
subst 11948 11845 10973 11993 11995
subst 11851 11852 11843 11946 11996
* 642 11046
+ 11848 8075
= 11998 11999
* 291 8
* 291 1
+ 8872 12002
= 12001 12003
all 12004
spec 74 440 2805
spec 12005 10964 12006
spec 12000 10967 12007
subst 11842 11847 11843 11997 12008
subst 11842 11843 10974 11844 12009
refl 11839
law 12011
subst 11841 11833 10974 12010 12012
+ 1 11836
= 11837 12014
= 11835 1
* 51 10964
* 51 10967
+ 12017 12018
* 51 8089
* 51 10987
+ 12020 12021
= 12022 1
+ 10964 12018
+ 8089 12021
= 12025 11046
spec 56 10967 2805
refl 12024
law 12028
subst 12026 12018 10967 12027 12029
+ 1 12021
= 12022 12031
spec 56 10964 2805
refl 12019
law 12034
subst 12032 12017 10964 12033 12035
subst 12023 12024 11821 12030 12036
* 51 11046
+ 12020 55
= 12038 12039
spec 11620 10964 11621
spec 12040 10967 12041
subst 12016 12019 11821 12037 12042
refl 11834
law 12044
subst 12015 11832 11821 12043 12045
subst 11838 11839 11826 12013 12046
spec 10529 11821 10530
subst 11825 11834 11826 12047 12048
subst 11825 11826 10976 11831 12049
* 9987 10289
* 10058 10296
= 12052 10527
= 10296 1
* 1 8110
+ 64 12055
* 12056 127
+ 8093 8827
* 12058 263
= 12059 1
* 64 127
* 12055 127
+ 12061 12062
* 8827 263
+ 8158 12064
= 12065 1
+ 10964 12062
+ 8089 12064
= 12068 11046
= 12064 1
* 8110 127
* 1 12071
* 8112 263
* 5 12073
= 12074 59
= 12073 1
* 263 127
* 5 12077
* 17 11868
= 12079 70
spec 8104 127 8105
refl 12078
law 12082
subst 12080 12077 10965 12081 12083
spec 8115 127 8121
subst 12076 12078 10966 12084 12085
refl 12072
law 12087
subst 12075 12071 10966 12086 12088
* 8827 1
* 5 8113
= 12090 12091
spec 85 8110 11499
spec 12092 127 12093
subst 12070 12072 10967 12089 12094
refl 12067
law 12096
subst 12069 12062 10967 12095 12097
+ 1 12064
= 12065 12099
spec 11686 127 11687
refl 12063
law 12102
subst 12100 12061 10964 12101 12103
subst 12066 12067 11821 12098 12104
* 12058 1
+ 11684 12090
= 12106 12107
spec 11700 12055 11701
spec 12108 127 12109
subst 12060 12063 11821 12105 12110
= 10296 11494
= 10295 1
+ 1 11494
* 5 12114
* 17 11707
= 12116 1
* 5 11494
+ 59 12118
* 17 8851
+ 69 12120
= 12121 1
+ 64 12118
+ 8093 12120
= 12124 11718
= 12120 1
* 64 263
spec 11686 263 11687
= 8080 8103
refl 1727
law 12130
subst 12129 59 64 11732 12131
= 1 8080
spec 84 263 11737
subst 12133 1727 12118 12134 12131
subst 12126 1727 12127 12132 12135
subst 12126 12127 12055 12128 12136
refl 12123
law 12138
subst 12125 12118 12055 12137 12139
+ 1 12120
= 12121 12141
refl 12119
law 12143
subst 12142 59 64 11732 12144
subst 12122 12123 12056 12140 12145
* 112 8
+ 148 739
= 12147 12148
all 12149
spec 74 5 2805
spec 12150 1 12151
spec 72 11494 12152
subst 12117 12119 12056 12146 12153
= 10295 70
= 442 1
* 10104 1
= 11773 1
+ 55 11502
= 11776 1
+ 1 11502
= 11779 8
refl 12161
law 12163
subst 12162 11502 11494 11507 12164
+ 1 8859
= 11776 12166
spec 56 1 2805
refl 12159
law 12169
subst 12167 55 1 12168 12170
subst 12160 12161 12114 12165 12171
spec 10495 1 10496
subst 12158 12159 12114 12172 12173
= 442 64
refl 9146
law 12176
subst 12175 273 10104 10153 12177
subst 12156 12157 12114 12174 12178
refl 10288
law 12180
subst 12155 9146 12114 12179 12181
subst 12113 12115 12056 12154 12182
subst 12112 10288 12056 12183 10694
subst 12054 12057 11821 12111 12184
refl 12051
law 12186
subst 12053 10289 11821 12185 12187
* 1 10296
= 10297 12189
refl 10290
law 12191
subst 12190 441 9987 10095 12192
subst 11820 12051 11822 12188 12193
subst 11820 11822 10976 12050 12194
refl 10294
law 12196
subst 11819 10290 10976 12195 12197
subst 10302 11346 10985 11817 12198
subst 10302 10985 10980 11345 12199
subst 10981 10294 10980 12200 12197
* 5 10957
* 1 12202
+ 12203 11636
+ 12055 12204
+ 64 12205
+ 112 127
* 12206 12207
* 17 10988
* 5 12209
+ 12210 11639
+ 8827 12211
+ 8093 12212
+ 127 263
* 12213 12214
= 12215 1
+ 10953 10964
+ 12217 11015
+ 10999 8089
+ 12219 11020
= 12220 1
+ 12219 1
= 12222 11080
spec 11404 10964 11405
spec 12223 11015 12224
subst 12221 11025 10980 11078 12225
* 64 12207
* 12205 12207
+ 12227 12228
* 8093 12214
* 12212 12214
+ 12230 12231
= 12232 1
+ 12217 12228
+ 12219 12231
= 12235 12222
= 12231 1
+ 10956 10967
+ 12238 11092
+ 11001 10987
+ 12240 11097
= 12241 1
+ 12240 1
= 12243 11146
* 112 10992
* 17 12245
+ 12246 5
+ 12247 1
+ 12246 8
= 12248 12249
all 12250
spec 23 10956 2805
spec 12251 10967 12252
spec 12244 11092 12253
subst 12242 11109 11015 11144 12254
* 12055 12207
* 12204 12207
+ 12256 12257
* 8827 12214
* 12211 12214
+ 12259 12260
= 12261 1
+ 12238 12257
+ 12240 12260
= 12264 12243
= 12260 1
+ 10960 10970
+ 12267 11166
+ 11004 10991
+ 12269 11171
= 12270 1
+ 12269 1
= 12272 11214
* 263 11198
* 112 12274
* 17 12275
+ 12276 5
+ 12277 1
+ 12276 8
= 12278 12279
all 12280
spec 23 10960 2805
spec 12281 10970 12282
spec 12273 11166 12283
subst 12271 11190 11092 11212 12284
* 12203 12207
* 11636 12207
+ 12286 12287
* 12210 12214
* 11639 12214
+ 12289 12290
= 12291 1
+ 12267 12287
+ 12269 12290
= 12294 12272
= 12290 1
* 11636 127
+ 11644 12297
* 11639 263
+ 11647 12299
= 12300 1
+ 10962 12297
+ 11007 12299
= 12303 11044
= 12299 1
* 1 11962
* 8853 263
* 5 12307
= 12308 59
= 12307 1
subst 12310 11956 10972 11961 11963
refl 12306
law 12312
subst 12309 11962 10972 12311 12313
spec 11675 127 11676
subst 12305 12306 10973 12314 12315
refl 12302
law 12317
subst 12304 12297 10973 12316 12318
+ 1 12299
= 12300 12320
refl 12298
law 12322
subst 12321 11644 10962 11678 12323
subst 12301 12302 11166 12319 12324
* 11639 128
+ 11647 11673
= 12326 12327
* 112 291
* 17 12329
* 12330 8
* 12330 5
* 12330 1
+ 12332 12333
= 12331 12334
all 12335
spec 74 11636 2805
spec 12336 112 12337
spec 12328 127 12338
subst 12296 12298 11166 12325 12339
refl 12293
law 12341
subst 12295 12287 11166 12340 12342
+ 1 12290
= 12291 12344
= 12289 1
* 12203 112
* 12203 127
+ 12347 12348
* 12210 127
* 12210 263
+ 12350 12351
= 12352 1
+ 10960 12348
+ 11004 12351
= 12355 11042
= 12351 1
* 12202 127
* 1 12358
* 12209 263
* 5 12360
= 12361 59
= 12360 1
* 10957 127
* 5 12364
* 10988 263
* 17 12366
= 12367 70
= 12366 1
* 263 10971
* 440 10992
= 12371 1
* 10965 440
* 10957 1
* 263 8076
= 12374 12375
spec 11881 263 11882
spec 12376 440 12377
* 12077 440
* 11868 642
= 12380 8831
refl 12379
law 12382
subst 12381 12077 10965 12081 12383
= 1 12380
* 11868 1
* 440 11502
= 12386 12387
spec 8141 127 8142
spec 12388 440 12389
subst 12385 12379 12370 12390 12383
subst 12372 12379 12373 12384 12391
subst 12372 12373 10968 12378 12392
* 263 11456
* 440 11886
= 12395 8076
refl 12394
law 12397
subst 12396 11456 10971 11889 12398
* 10988 1
* 440 8075
= 12400 12401
spec 8141 440 8142
spec 12402 127 12403
subst 12369 12394 12370 12399 12404
subst 12369 12370 10968 12393 12405
refl 12365
law 12407
subst 12368 12364 10968 12406 12408
* 12209 1
* 17 12400
= 12410 12411
spec 8119 10957 8120
spec 12412 127 12413
subst 12363 12365 10969 12409 12414
refl 12359
law 12416
subst 12362 12358 10969 12415 12417
* 12210 1
* 5 12410
= 12419 12420
spec 85 12202 11499
spec 12421 127 12422
subst 12357 12359 10970 12418 12423
refl 12354
law 12425
subst 12356 12348 10970 12424 12426
+ 1 12351
= 12352 12428
= 12350 1
* 12202 112
* 1 12431
* 12209 127
* 5 12433
= 12434 59
= 12433 1
* 10957 112
* 5 12437
* 10988 127
* 17 12439
= 12440 70
= 12439 1
* 263 8100
* 440 11661
= 12444 8076
refl 12443
law 12446
subst 12445 8100 10351 11664 12447
spec 12402 112 12403
subst 12442 12443 11437 12448 12449
subst 12442 11437 10958 11472 12450
refl 12438
law 12452
subst 12441 12437 10958 12451 12453
spec 12412 112 12413
subst 12436 12438 10959 12454 12455
refl 12432
law 12457
subst 12435 12431 10959 12456 12458
spec 12421 112 12422
subst 12430 12432 10960 12459 12460
refl 12349
law 12462
subst 12429 12347 10960 12461 12463
subst 12353 12354 12267 12427 12464
* 12210 128
+ 12350 12419
= 12466 12467
* 112 11198
* 17 12469
* 12470 8
* 12470 5
* 12470 1
+ 12472 12473
= 12471 12474
all 12475
spec 74 12203 2805
spec 12476 112 12477
spec 12468 127 12478
subst 12346 12349 12267 12465 12479
refl 12288
law 12481
subst 12345 12286 12267 12480 12482
subst 12292 12293 12268 12343 12483
* 12211 1
+ 12419 11673
= 12485 12486
+ 12470 5
* 12488 1
+ 12473 59
= 12489 12490
all 12491
spec 80 12203 2805
spec 12492 11636 12493
spec 12487 12207 12494
subst 12266 12288 12268 12484 12495
subst 12266 12268 11092 12285 12496
refl 12263
law 12498
subst 12265 12257 11092 12497 12499
+ 1 12260
= 12261 12501
= 12259 1
* 12055 112
+ 12504 12062
* 8827 127
+ 12506 12064
= 12507 1
+ 10956 12062
+ 11001 12064
= 12510 11035
refl 12509
law 12512
subst 12511 12062 10967 12095 12513
= 12507 12099
= 12506 1
* 1 11539
* 8112 127
* 5 12518
= 12519 59
= 12518 1
subst 12521 11533 10955 11538 11540
refl 12517
law 12523
subst 12520 11539 10955 12522 12524
spec 12092 112 12093
subst 12516 12517 10956 12525 12526
refl 12505
law 12528
subst 12515 12504 10956 12527 12529
subst 12508 12509 12238 12514 12530
* 8827 128
+ 12506 12090
= 12532 12533
* 17 10420
* 12535 8
* 12535 5
* 12535 1
+ 12537 12538
= 12536 12539
all 12540
spec 74 12055 2805
spec 12541 112 12542
spec 12534 127 12543
subst 12503 12505 12238 12531 12544
refl 12258
law 12546
subst 12502 12256 12238 12545 12547
subst 12262 12263 12239 12500 12548
* 12212 1
+ 12090 12485
= 12550 12551
+ 12535 5
* 12553 1
+ 12538 59
= 12554 12555
all 12556
spec 80 12055 2805
spec 12557 12204 12558
spec 12552 12207 12559
subst 12237 12258 12239 12549 12560
subst 12237 12239 11015 12255 12561
refl 12234
law 12563
subst 12236 12228 11015 12562 12564
+ 1 12231
= 12232 12566
= 12230 1
+ 11643 12061
+ 11646 8158
= 12570 1
+ 10953 12061
+ 10999 8158
= 12573 11028
refl 12572
law 12575
subst 12574 12061 10964 12101 12576
+ 1 8158
= 12570 12578
refl 12569
law 12580
subst 12579 11643 10953 11688 12581
subst 12571 12572 12217 12577 12582
* 8093 128
+ 11646 11684
= 12584 12585
* 8095 8
* 8095 5
+ 12588 8159
= 12587 12589
all 12590
spec 74 64 2805
spec 12591 112 12592
spec 12586 127 12593
subst 12568 12569 12217 12583 12594
refl 12229
law 12596
subst 12567 12227 12217 12595 12597
subst 12233 12234 12218 12565 12598
* 12213 1
+ 11684 12550
= 12600 12601
spec 11700 12205 11701
spec 12602 12207 12603
subst 12216 12229 12218 12599 12604
subst 12216 12218 10980 12226 12605
* 12206 599
* 12213 1870
= 12608 12600
+ 1 263
= 299 12610
spec 15 127 2805
spec 12611 112 12612
refl 12607
law 12614
subst 12609 599 12207 12613 12615
* 1 1870
= 10286 12617
= 10285 1
* 11707 12114
* 11709 11707
= 12621 1
+ 12056 12204
+ 12058 1
+ 8827 1
+ 8093 12625
= 12624 12626
+ 11696 1
+ 8095 8
= 12628 12629
all 12630
spec 23 64 2805
spec 12631 12055 12632
spec 12627 12204 12633
* 8851 12114
+ 12115 12635
* 8853 11707
+ 12116 12637
= 12638 1
+ 12056 12635
+ 12058 12637
= 12641 12624
= 12637 1
+ 11636 12203
+ 11639 1
+ 1 11639
= 12645 12646
spec 15 11636 2805
spec 12647 12203 12648
* 8851 11494
+ 11496 12650
* 8853 8851
+ 11713 12652
= 12653 1
+ 11636 12650
+ 11639 12652
= 12656 12645
= 12652 1
* 5 11910
* 5 10988
* 17 12660
= 12661 1
* 64 10957
spec 11686 10957 11687
* 59 10957
* 69 10988
* 1 10988
= 12666 12667
refl 12665
law 12669
subst 12668 59 64 11732 12670
= 1 12666
spec 84 10957 11737
subst 12672 12665 12659 12673 12670
subst 12662 12665 12663 12671 12674
subst 12662 12663 12203 12664 12675
* 440 11494
* 5 12677
* 642 8851
* 17 12679
= 12680 70
= 12679 1
* 1 11868
* 5 11870
= 12684 59
refl 12683
law 12686
subst 12685 11868 10957 11873 12687
* 8103 263
spec 11927 263 11928
* 8076 263
* 8137 440
= 12692 8103
refl 12691
law 12694
subst 12693 8076 8103 11744 12695
= 1 12692
spec 8140 263 11938
subst 12697 12691 12677 12698 12695
subst 12682 12691 12689 12696 12699
subst 12682 12689 12683 12690 12700
subst 12682 12683 11910 12688 12701
refl 12678
law 12703
subst 12681 12677 11910 12702 12704
spec 8856 11494 8857
subst 12658 12678 12659 12705 12706
subst 12658 12659 12203 12676 12707
refl 12655
law 12709
subst 12657 12650 12203 12708 12710
+ 1 12652
= 12653 12712
refl 12651
law 12714
subst 12713 11496 11636 11750 12715
subst 12654 12655 12644 12711 12716
* 8853 8
+ 11713 8854
= 12718 12719
* 12329 8
* 12329 5
* 12329 1
+ 12722 12723
= 12721 12724
all 12725
spec 74 8851 2805
spec 12726 1 12727
spec 12720 11494 12728
subst 12643 12651 12644 12717 12729
subst 12643 12644 12204 12649 12730
refl 12640
law 12732
subst 12642 12635 12204 12731 12733
+ 1 12637
= 12638 12735
refl 12636
law 12737
subst 12736 12115 12056 12154 12738
subst 12639 12640 12623 12734 12739
spec 11762 12114 11768
subst 12622 12636 12623 12740 12741
subst 12622 12623 12206 12634 12742
* 11707 9146
* 11709 442
= 12745 11760
refl 12744
law 12747
subst 12746 9146 12114 12179 12748
* 1 442
= 10285 12750
refl 9147
law 12752
subst 12751 442 11707 11798 12753
subst 12619 12744 12620 12749 12754
subst 12619 12620 12206 12743 12755
refl 9148
law 12757
subst 12618 9147 12206 12756 12758
subst 10287 12607 12208 12616 12759
subst 10287 12208 10980 12606 12760
subst 10287 10980 10294 12201 12761
subst 10287 10294 9149 10951 12762
mp 9150 10284 12763
mp 9145 2805 12764
intro 12765
gen 12766
mp 7970 7971 12767
intro 12768
dne 12769
mp 9114 2805 12770
intro 12771
gen 12772
mp 7970 7971 12773
intro 12774
dne 12775
mp 9082 2805 12776
intro 12777
gen 12778
mp 7970 7971 12779
intro 12780
dne 12781
intro 12782
intro 12783
intro 12784
gen 12785
gen 12786
gen 12787
gen 12788
gen 12789
mp 1908 9057 12790
intro 12791
mp 1414 2805 2805
intro 12793
intro 12794
mp 1416 2805 12795
intro 12796
dne 12797
spec 1311 112 2805
mp 1242 12799 2805
intro 12800
mp 1313 12798 12801
= 8085 112
= 8086 127
* 127 112
* 12805 642
= 12806 263
* 12077 291
= 12808 440
* 11868 274
= 12810 1
= 2698 1326
imp 12812 89
all 12813
imp 12814 89
+ 1331 274
= 17 12816
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
imp 12815 12821
imp 12822 89
imp 12823 89
imp 1323 12824
imp 12825 89
imp 12826 89
imp 320 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
= 2553 368
imp 12836 89
all 12837
imp 12838 89
+ 373 281
= 17 12840
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 12839 12845
imp 12846 89
imp 12847 89
imp 363 12848
imp 12849 89
imp 12850 89
imp 320 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
= 439 368
imp 12860 89
all 12861
imp 12862 89
+ 373 112
= 17 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
imp 12871 89
imp 363 12872
imp 12873 89
imp 12874 89
imp 320 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
= 642 1
imp 12883 12884
imp 12859 12885
= 439 2718
imp 12887 89
all 12888
imp 12889 89
+ 2723 112
= 17 12891
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
imp 12890 12896
imp 12897 89
imp 12898 89
imp 2715 12899
imp 12900 89
imp 12901 89
imp 320 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 104
imp 8299 12911
all 12912
spec 1640 281 2805
spec 12913 440 12914
spec 12886 17 12915
mp 12835 12916 2805
mp 1351 12917 2805
refl 440
law 12919
subst 4250 440 17 12918 12920
* 11494 274
= 12922 112
= 1 440
= 293 1362
imp 12925 89
all 12926
imp 12927 89
+ 1367 291
= 17 12929
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 12928 12934
imp 12935 89
imp 12936 89
imp 1358 12937
imp 12938 89
imp 12939 89
imp 320 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
= 439 1326
imp 12949 89
all 12950
imp 12951 89
+ 1331 112
= 17 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12952 12958
imp 12959 89
imp 12960 89
imp 1323 12961
imp 12962 89
imp 12963 89
imp 320 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
= 440 1
imp 12972 12973
imp 12835 12974
imp 12883 104
imp 8232 12976
all 12977
spec 1640 274 2805
spec 12978 263 12979
spec 12975 5 12980
mp 12948 12981 2805
mp 1387 12982 2805
refl 263
law 12984
subst 12924 263 5 12983 12985
* 70 274
= 12987 112
= 1 263
= 1302 1701
imp 12990 89
all 12991
imp 12992 89
+ 1706 642
= 17 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
imp 13001 89
imp 1698 13002
imp 13003 89
imp 13004 89
imp 320 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
= 293 406
imp 13014 89
all 13015
imp 13016 89
+ 411 291
= 17 13018
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 13017 13023
imp 13024 89
imp 13025 89
imp 401 13026
imp 13027 89
imp 13028 89
imp 320 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
= 263 1
imp 10190 13038
imp 13037 13039
= 439 1362
imp 13041 89
all 13042
imp 13043 89
+ 1367 112
= 17 13045
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 13044 13050
imp 13051 89
imp 13052 89
imp 1358 13053
imp 13054 89
imp 13055 89
imp 320 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 104
imp 1387 13065
all 13066
spec 1640 642 2805
spec 13067 127 13068
spec 13040 1 13069
mp 13013 13070 2805
imp 942 360
all 13072
all 13073
* 256 5
s 13075
= 403 13076
imp 13077 89
all 13078
imp 13079 89
* 1 13076
+ 13081 127
= 17 13082
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13080 13087
imp 13088 89
imp 13089 89
imp 13074 13090
imp 13091 89
imp 13092 89
imp 320 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
+ 274 642
= 1314 13102
+ 1 127
+ 1 291
= 13104 13105
= 127 291
imp 13106 13107
= 12610 13
= 263 5
imp 13109 13110
all 13111
spec 46 112 2805
spec 13112 642 13113
spec 13108 274 13114
+ 281 127
= 13116 1
+ 281 291
= 1 13118
refl 13102
law 13120
subst 13119 13102 281 2805 13121
subst 13117 281 13102 13122 2805
mp 13103 13115 13123
subst 13101 112 642 13124 2805
mp 8018 13071 13125
refl 127
law 13127
subst 12989 127 1 13126 13128
subst 12988 1 127 13129 2805
subst 12923 5 263 12986 13130
subst 12811 17 440 12921 13131
intro 13132
mp 1389 2805 2805
intro 13134
intro 13135
mp 1391 2805 13136
intro 13137
dne 13138
mp 1389 13133 13139
intro 13140
mp 468 2805 2805
intro 13142
intro 13143
mp 1391 2805 13144
intro 13145
dne 13146
mp 468 13141 13147
intro 13148
mp 1392 2805 2805
intro 13150
intro 13151
mp 1394 2805 13152
intro 13153
dne 13154
mp 1392 13149 13155
intro 13156
mp 1387 2805 2805
intro 13158
intro 13159
mp 1394 2805 13160
intro 13161
dne 13162
mp 1387 13157 13163
intro 13164
mp 1395 2805 2805
intro 13166
intro 13167
mp 1397 2805 13168
intro 13169
dne 13170
mp 1395 13165 13171
intro 13172
mp 1351 2805 2805
intro 13174
intro 13175
mp 1397 2805 13176
intro 13177
dne 13178
mp 1351 13173 13179
intro 13180
mp 1398 2805 2805
intro 13182
intro 13183
mp 1400 2805 13184
intro 13185
dne 13186
mp 1398 13181 13187
intro 13188
mp 1315 2805 2805
intro 13190
intro 13191
mp 1400 2805 13192
intro 13193
dne 13194
mp 1315 13189 13195
intro 13196
mp 1401 13197 2805
mp 12809 2805 13198
intro 13199
gen 13200
mp 1403 2805 13201
intro 13202
dne 13203
mp 12807 2805 13204
intro 13205
gen 13206
mp 1406 2805 13207
intro 13208
dne 13209
mp 12804 2805 13210
intro 13211
gen 13212
mp 1409 2805 13213
intro 13214
dne 13215
mp 12803 2805 13216
intro 13217
gen 13218
mp 1412 12802 13219
intro 13220
dne 13221
intro 13222
intro 13223
intro 13224
intro 13225
intro 13226
gen 13227
gen 13228
gen 13229
gen 13230
gen 13231
gen 13232
gen 13233
mp 1653 12792 13234
intro 13235
= 403 2494
imp 13237 89
all 13238
imp 13239 89
+ 2499 127
= 17 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13240 13246
imp 13247 89
imp 13248 89
imp 8979 13249
imp 13250 89
imp 13251 89
imp 320 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 8991 104
imp 13260 13261
all 13262
all 13263
imp 1640 13264
all 13265
imp 1540 104
imp 1481 13267
all 13268
all 13269
ind 1640
spec 1542 5 2805
mp 1481 13272 2805
subst 7324 51 1 8967 13273
intro 13274
intro 13275
gen 13276
gen 13277
mp 13270 13271 13278
= 17 563
imp 13280 89
imp 468 13281
imp 13282 89
imp 13283 89
all 13284
= 169 292
imp 13286 89
all 13287
imp 13288 89
imp 13289 360
all 13290
all 13291
imp 3041 89
imp 13292 13293
imp 13294 89
imp 13295 89
imp 320 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
= 5 997
imp 13305 89
imp 8047 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13304 13311
spec 1611 17 2805
spec 13312 5 13313
mp 13260 13314 2805
= 17 997
imp 13316 89
imp 8047 13317
imp 13318 89
imp 13319 89
all 13320
= 403 3028
imp 13322 89
all 13323
imp 13324 89
+ 3033 127
= 17 13326
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
imp 13325 13331
imp 13332 89
imp 13333 89
imp 13292 13334
imp 13335 89
imp 13336 89
imp 320 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 3893 360
all 13346
all 13347
= 439 3488
imp 13349 89
all 13350
imp 13351 89
+ 3493 112
= 17 13353
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 13352 13358
imp 13359 89
imp 13360 89
imp 13348 13361
imp 13362 89
imp 13363 89
imp 320 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
= 5 9146
imp 13373 89
imp 7968 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13372 13379
spec 1611 112 2805
spec 13380 5 13381
mp 13345 13382 2805
= 10304 1
mp 13316 2805 2805
intro 13385
intro 13386
mp 13318 2805 13387
intro 13388
dne 13389
subst 6600 17 997 13390 6602
= 10304 9146
imp 7968 7324
imp 634 13393
imp 8444 104
imp 2004 13395
all 13396
spec 13397 5 2805
spec 13394 1 13398
= 112 994
imp 13400 89
imp 670 13401
mp 670 2805 2805
intro 13403
intro 13404
mp 13402 2805 13405
intro 13406
dne 13407
mp 670 13399 13408
mp 8047 2805 2805
intro 13410
intro 13411
mp 13318 2805 13412
intro 13413
dne 13414
mp 8047 13409 13415
refl 994
law 13417
subst 13392 5 1 13416 13418
subst 13384 997 17 13391 13419
mp 13400 2805 2805
intro 13421
intro 13422
mp 13402 2805 13423
intro 13424
dne 13425
subst 8084 994 17 13420 13426
mp 6576 2805 13427
intro 13428
gen 13429
mp 13321 13383 13430
intro 13431
dne 13432
mp 37 2805 13433
intro 13434
gen 13435
mp 13285 13315 13436
intro 13437
dne 13438
intro 13439
intro 13440
gen 13441
gen 13442
intro 13443
gen 13444
mp 13266 13279 13445
mp 1641 13236 13446
intro 13447
imp 13285 89
= 112 997
imp 13450 89
imp 8047 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
s 10304
= 7 13457
imp 13458 89
all 13459
imp 13460 89
* 1 13457
+ 13462 5
= 112 13463
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 13461 13468
imp 13469 89
imp 13470 89
all 13471
= 263 333
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 331 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
all 13482
spec 595 5 2805
spec 13483 1 13484
spec 593 112 13485
= 127 9146
imp 13487 89
imp 7968 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
spec 13491 1 2805
= 127 313
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 312 13499
imp 13500 89
= 440 333
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 331 13506
imp 13507 89
= 440 352
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 350 13513
imp 13514 89
imp 13508 13515
imp 435 13516
all 13517
all 13518
= 169 443
imp 13520 89
all 13521
imp 13522 89
+ 448 17
= 127 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13523 13529
imp 13530 89
imp 13531 89
imp 13519 13532
imp 13533 89
imp 13534 89
imp 13501 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
spec 8045 17 2805
= 308 4227
imp 13542 89
all 13543
imp 13544 89
+ 4232 51
= 112 13546
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
imp 13545 13551
imp 13552 89
* 344 127
s 13554
= 343 13555
imp 13556 89
all 13557
imp 13558 89
* 1 13555
+ 13560 341
= 263 13561
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 13559 13566
imp 13567 89
imp 1170 13568
imp 1571 13569
all 13570
all 13571
imp 13572 13471
imp 13573 89
imp 13574 89
imp 13553 13575
imp 13576 89
spec 13538 5 2805
mp 13553 2805 2805
= 7 830
imp 13580 89
all 13581
imp 13582 89
+ 4752 5
= 440 13584
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 13583 13589
imp 13590 89
+ 13076 1
= 13592 4762
imp 13593 89
all 13594
imp 13595 89
+ 4767 13075
= 440 13597
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 13596 13602
imp 13603 89
imp 13591 13604
imp 6378 13605
* 344 440
s 13607
= 343 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 341
= 642 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
imp 957 13621
imp 3893 13622
all 13623
spec 13624 5 2805
spec 13606 1 13625
= 3420 643
imp 13627 89
all 13628
imp 13629 89
= 8202 5
imp 13631 89
all 13632
imp 13633 89
= 439 5
imp 13635 89
all 13636
imp 13637 89
imp 13634 13638
imp 6346 13639
imp 108 4669
imp 5721 13641
all 13642
spec 125 6 2805
spec 13643 440 13644
spec 13640 441 13645
mp 1571 13646 2805
spec 102 440 2805
mp 13630 13647 13648
mp 8976 13626 13649
mp 1170 13650 2805
intro 13651
intro 13652
gen 13653
gen 13654
mp 13572 2805 13655
mp 13470 13656 2805
intro 13657
mp 13574 13579 13658
intro 13659
mp 13577 13578 13660
intro 13661
mp 13540 13541 13662
intro 13663
mp 8047 2805 13664
+ 1576 1
* 1827 17
s 13667
= 13666 13668
imp 13669 89
all 13670
imp 13671 89
* 1 13668
+ 13673 1575
= 112 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 13672 13679
imp 13680 89
= 403 13668
imp 13682 89
all 13683
imp 13684 89
+ 13673 127
= 112 13686
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 13685 13691
imp 13692 89
* 3026 112
s 13694
= 364 13695
imp 13696 89
all 13697
imp 13698 89
* 1 13695
+ 13700 263
= 127 13701
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 13699 13706
imp 13707 89
= 7 13695
imp 13709 89
all 13710
imp 13711 89
+ 13700 5
= 127 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13712 13718
imp 13719 89
imp 13720 8084
imp 13708 13721
* 3486 127
s 13723
= 169 13724
imp 13725 89
all 13726
imp 13727 89
* 1 13724
+ 13729 17
= 263 13730
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 13728 13735
imp 13736 89
= 7 13724
imp 13738 89
all 13739
imp 13740 89
+ 13729 5
= 263 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13741 13747
imp 13748 89
imp 13749 104
imp 13737 13750
all 13751
imp 13591 104
imp 4760 13753
all 13754
all 13755
= 642 265
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 262 13761
imp 13762 89
= 642 1043
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 1042 13768
imp 13769 89
imp 13770 104
imp 13763 13771
all 13772
all 13773
all 13774
spec 1056 17 2805
spec 13775 5 13776
spec 13756 402 13777
spec 13752 112 13778
spec 13722 997 13779
mp 13693 13780 2805
= 364 273
imp 13782 89
all 13783
imp 13784 89
= 2424 441
imp 13786 89
all 13787
imp 13788 89
s 10307
= 7 13790
imp 13791 89
all 13792
imp 13793 89
* 1 13790
+ 13795 5
= 127 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13794 13801
imp 13802 89
+ 443 1
= 13804 13695
imp 13805 89
all 13806
imp 13807 89
+ 13700 442
= 127 13809
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
imp 13808 13814
imp 13815 89
imp 13803 13816
imp 13789 13817
imp 8976 13569
all 13819
spec 13820 127 2805
spec 13818 1 13821
spec 92 402 2805
mp 13785 13822 13823
mp 13470 13824 2805
mp 13681 13781 13825
mp 13450 13665 13826
intro 13827
mp 13453 13494 13828
intro 13829
mp 13493 2805 13830
intro 13831
gen 13832
mp 13472 13486 13833
intro 13834
dne 13835
intro 13836
mp 1555 2805 2805
intro 13838
intro 13839
mp 1557 2805 13840
intro 13841
dne 13842
mp 1555 13837 13843
intro 13844
mp 1202 2805 2805
intro 13846
intro 13847
mp 1557 2805 13848
intro 13849
dne 13850
mp 1202 13845 13851
intro 13852
mp 1558 2805 2805
intro 13854
intro 13855
mp 1560 2805 13856
intro 13857
dne 13858
mp 1558 13853 13859
intro 13860
mp 320 2805 2805
intro 13862
intro 13863
mp 1560 2805 13864
intro 13865
dne 13866
mp 320 13861 13867
intro 13868
mp 1561 13869 2805
mp 13456 2805 13870
intro 13871
gen 13872
mp 1563 2805 13873
intro 13874
dne 13875
mp 13449 2805 13876
intro 13877
gen 13878
mp 1566 2805 13879
intro 13880
dne 13881
intro 13882
gen 13883
gen 13884
mp 1612 13448 13885
intro 13886
= 5 51
= 17 51
= 403 4227
imp 13890 89
all 13891
imp 13892 89
+ 4232 127
= 112 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
imp 4240 6580
imp 13901 13902
= 169 4189
imp 13904 89
all 13905
imp 13906 89
+ 4194 17
= 127 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13907 13913
imp 13914 89
= 7 4189
imp 13916 89
all 13917
imp 13918 89
+ 4194 5
= 127 13920
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
imp 13919 13925
imp 13926 89
imp 13927 104
imp 13915 13928
all 13929
= 440 1043
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 1042 13935
imp 13936 89
imp 13937 104
imp 4155 13938
all 13939
all 13940
all 13941
spec 1056 5 2805
spec 13942 1 13943
spec 1054 0 13944
spec 13930 17 13945
spec 13903 51 13946
mp 1528 13947 2805
mp 320 13948 2805
intro 13949
mp 1528 2805 2805
intro 13951
intro 13952
mp 1530 2805 13953
intro 13954
dne 13955
mp 1528 13950 13956
intro 13957
mp 710 2805 2805
intro 13959
intro 13960
mp 1530 2805 13961
intro 13962
dne 13963
mp 710 13958 13964
intro 13965
mp 1531 2805 2805
intro 13967
intro 13968
mp 1533 2805 13969
intro 13970
dne 13971
mp 1531 13966 13972
intro 13973
mp 1533 2805 13864
intro 13975
dne 13976
mp 320 13974 13977
intro 13978
mp 1534 13979 2805
mp 13889 2805 13980
intro 13981
gen 13982
mp 1536 2805 13983
intro 13984
dne 13985
mp 13888 2805 13986
intro 13987
gen 13988
mp 1539 2805 13989
intro 13990
dne 13991
intro 13992
gen 13993
mp 1543 13887 13994
intro 13995
imp 204 89
spec 988 1 2805
spec 987 5 13998
mp 13997 13999 2805
mp 186 2805 14000
intro 14001
dne 14002
intro 14003
gen 14004
gen 14005
mp 1516 13996 14006
intro 14007
imp 707 1430
= 2 17
imp 14010 89
all 14011
imp 14012 89
= 1432 263
imp 634 1490
imp 14015 89
imp 14016 89
imp 14014 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14013 14031
imp 14032 89
imp 14009 14033
imp 14034 89
* 55 51
= 14036 1
+ 0 5
= 14038 5
+ 0 17
= 14040 17
= 14036 5
= 439 0
imp 14043 89
all 14044
imp 14045 89
imp 14046 1430
= 2 112
imp 14048 89
all 14049
imp 14050 89
= 1432 440
imp 1277 1490
imp 14053 89
imp 14054 89
imp 14052 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 14051 14069
imp 14070 89
imp 14047 14071
imp 14072 89
imp 14042 14073
imp 1601 14074
imp 722 14075
imp 1636 14076
imp 14041 14077
= 1432 112
= 403 0
imp 14080 89
all 14081
imp 14082 89
imp 14083 1430
= 2 127
imp 14085 89
all 14086
imp 14087 89
= 1432 642
imp 1980 1490
imp 14090 89
imp 14091 89
imp 14089 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 14088 14106
imp 14107 89
imp 14084 14108
imp 14109 89
imp 1483 14110
imp 468 14111
imp 1481 14112
imp 7697 14113
imp 14079 14114
all 14115
+ 0 127
= 14117 127
= 364 0
imp 14119 89
all 14120
imp 14121 89
imp 14122 1430
= 2 263
imp 14124 89
all 14125
imp 14126 89
= 1432 291
imp 1691 1490
imp 14129 89
imp 14130 89
imp 14128 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14127 14145
imp 14146 89
imp 14123 14147
imp 14148 89
imp 1483 14149
imp 8047 14150
imp 1481 14151
imp 1457 14152
imp 14118 14153
all 14154
all 14155
= 2424 0
imp 14157 89
all 14158
imp 14159 89
imp 14160 1430
= 2 440
imp 14162 89
all 14163
imp 14164 89
= 1432 274
imp 2458 1490
imp 14167 89
imp 14168 89
imp 14166 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14165 14183
imp 14184 89
imp 14161 14185
imp 14186 89
imp 1483 14187
imp 468 14188
imp 1481 14189
imp 634 14190
imp 14014 14191
all 14192
all 14193
all 14194
= 1302 0
imp 14196 89
all 14197
imp 14198 89
imp 14199 1307
= 2 642
imp 14201 89
all 14202
imp 14203 89
= 1432 281
imp 1481 1393
imp 14206 89
imp 14207 89
imp 1351 14208
imp 14209 89
imp 14210 89
imp 14205 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
imp 14204 14225
imp 14226 89
imp 14200 14227
imp 14228 89
imp 470 14229
imp 468 14230
imp 1481 14231
imp 1277 14232
imp 14052 14233
all 14234
all 14235
all 14236
all 14237
spec 7912 0 7913
spec 14238 51 14239
spec 14195 5 14240
spec 14156 1 14241
spec 14116 51 14242
spec 14078 1 14243
spec 3 5 2805
mp 14039 14244 14245
mp 1195 14246 2805
mp 722 14247 2805
mp 1195 14248 2805
* 237 51
= 14250 1
= 14250 52
refl 14036
law 14253
subst 14252 55 1 12168 14254
subst 14251 52 1 7929 14255
mp 14037 14249 14256
mp 14035 2805 14257
intro 14258
gen 14259
mp 1238 7637 14260
intro 14261
dne 14262
gen 14263
mp 1512 14008 14264
intro 14265
spec 181 440 2805
= 3420 5
imp 14268 89
all 14269
imp 14270 89
= 293 5
imp 14272 89
all 14273
imp 14274 89
imp 14271 14275
imp 3418 14276
= 2698 17
imp 14278 89
all 14279
imp 14280 89
= 2698 5
imp 14282 89
all 14283
imp 14284 89
imp 108 14285
imp 14281 14286
all 14287
spec 125 441 2805
spec 14288 263 14289
spec 14277 440 14290
mp 1306 14291 2805
mp 1313 14292 12801
mp 7832 14267 14293
intro 14294
dne 14295
intro 14296
mp 1308 2805 14297
+ 291 440
= 14299 274
imp 8444 6685
imp 14301 89
imp 14302 89
imp 431 14303
imp 14304 89
imp 14305 89
imp 2458 14306
imp 14307 89
imp 14308 89
imp 14300 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
spec 1411 112 2805
+ 642 263
= 14322 291
= 1302 406
imp 14324 89
all 14325
imp 14326 89
+ 411 642
= 17 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14327 14333
imp 14334 89
imp 14335 89
imp 401 14336
imp 14337 89
imp 14338 89
imp 320 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 10584 89
imp 7968 14348
imp 14349 89
imp 14350 89
imp 1726 14351
imp 14352 89
imp 14353 89
imp 14347 14354
imp 14355 89
imp 14356 89
imp 14323 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
spec 14318 17 2805
= 6108 642
= 2424 1701
imp 14368 89
all 14369
imp 14370 89
+ 1706 440
= 17 14372
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
imp 14371 14377
imp 14378 89
imp 14379 89
imp 1698 14380
imp 14381 89
imp 14382 89
imp 320 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 10576 89
imp 8047 14392
imp 14393 89
imp 14394 89
imp 1277 14395
imp 14396 89
imp 14397 89
imp 14391 14398
imp 14399 89
imp 14400 89
imp 14367 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
spec 14363 5 2805
spec 14404 1 2805
mp 1242 2805 2805
mp 1277 2805 2805
mp 1301 2805 2805
mp 470 13142 2805
intro 14412
mp 473 14411 14413
intro 14414
mp 1918 14410 14415
intro 14416
mp 1921 14409 14417
intro 14418
mp 1924 14408 14419
intro 14420
mp 14406 14407 14421
intro 14422
mp 14365 14366 14423
intro 14424
mp 14320 14321 14425
intro 14426
intro 14427
mp 1414 14298 14428
intro 14429
intro 14430
intro 14431
intro 14432
intro 14433
intro 14434
gen 14435
gen 14436
gen 14437
gen 14438
gen 14439
gen 14440
gen 14441
mp 1429 14266 14442
intro 14443
imp 1567 89
all 14445
imp 14446 89
imp 1239 14447
all 14448
imp 1540 89
all 14450
imp 14451 89
ind 1239
spec 14450 51 2805
mp 722 14454 2805
intro 14455
mp 14452 14453 14456
imp 8991 89
all 14458
imp 14459 89
spec 14458 58 2805
* 273 112
s 14462
+ 14463 1
= 14464 2494
imp 14465 89
all 14466
imp 14467 89
+ 2499 14462
= 17 14469
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 14468 14474
imp 14475 89
imp 14476 89
imp 8979 14477
imp 14478 89
imp 14479 89
imp 320 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 1601 14488
spec 1235 5 2805
spec 14489 1 14490
mp 1195 14491 2805
mp 1233 14461 14492
intro 14493
mp 14460 2805 14494
intro 14495
gen 14496
mp 1238 2805 14497
intro 14498
dne 14499
intro 14500
gen 14501
mp 14449 14457 14502
mp 1240 14444 14503
intro 14504
* 273 127
s 14506
+ 14507 1
= 14508 2494
imp 14509 89
all 14510
imp 14511 89
+ 2499 14506
= 17 14513
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 14512 14518
imp 14519 89
imp 14520 89
imp 8979 14521
imp 14522 89
imp 14523 89
imp 320 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
* 441 263
s 14533
+ 14534 1
= 14535 3028
imp 14536 89
all 14537
imp 14538 89
+ 3033 14533
= 17 14540
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 14539 14545
imp 14546 89
imp 14547 89
imp 13292 14548
imp 14549 89
imp 14550 89
imp 320 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 13289 3907
all 14560
all 14561
imp 14562 89
imp 14547 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 3893 3939
all 14571
all 14572
imp 14573 89
imp 13360 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
* 256 17
spec 1137 256 3976
spec 14582 14583 14584
* 643 440
s 14586
+ 14587 1
= 14588 3488
imp 14589 89
all 14590
imp 14591 89
+ 3493 14586
= 17 14593
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 14592 14598
imp 14599 89
imp 14600 89
imp 13348 14601
imp 14602 89
imp 14603 89
imp 320 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
* 292 642
s 14613
+ 14614 1
= 14615 3921
imp 14616 89
all 14617
imp 14618 89
+ 3926 14613
= 17 14620
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 14619 14625
imp 14626 89
imp 14627 89
imp 6482 14628
imp 14629 89
imp 14630 89
imp 320 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
= 112 313
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 312 14644
imp 14645 89
= 263 352
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 350 14651
imp 14652 89
imp 13479 14653
imp 3893 14654
all 14655
all 14656
= 112 14593
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 14592 14662
imp 14663 89
imp 14664 89
imp 14657 14665
imp 14666 89
imp 14667 89
imp 14646 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
spec 14637 5 2805
spec 14671 1 2805
= 308 4189
imp 14676 89
all 14677
imp 14678 89
+ 4194 51
= 127 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14679 14685
imp 14686 89
= 231 441
imp 14688 89
all 14689
imp 14690 89
imp 4206 4241
spec 14561 0 2805
spec 14692 51 14693
spec 235 263 2805
mp 14691 14694 14695
mp 14687 14696 2805
mp 320 2805 14697
= 5 642
imp 14699 89
* 344 263
s 14701
= 343 14702
imp 14703 89
all 14704
imp 14705 89
* 1 14702
+ 14707 341
= 440 14708
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
imp 14706 14713
imp 14714 89
= 6469 292
imp 14716 89
all 14717
imp 14718 89
= 4622 1250
imp 14720 89
all 14721
imp 14722 89
= 7 4268
imp 14724 89
all 14725
imp 14726 89
+ 4273 5
= 642 14728
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 14727 14733
imp 14734 89
= 7 516
imp 14736 89
all 14737
imp 14738 89
+ 521 5
= 263 14740
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
imp 14739 14745
imp 14746 89
imp 14735 14747
imp 14723 14748
imp 1123 3906
imp 3938 14750
all 14751
spec 14752 6 2805
spec 14749 58 14753
= 4622 6
imp 14755 89
all 14756
imp 14757 89
imp 13638 14758
spec 175 6 2805
spec 14759 642 14760
mp 435 14761 2805
mp 14719 14754 14762
= 439 274
imp 14764 89
all 14765
imp 14766 89
= 7 4253
imp 14768 89
all 14769
imp 14770 89
+ 4258 5
= 642 14772
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 14771 14777
imp 14778 89
= 13592 4268
imp 14780 89
all 14781
imp 14782 89
+ 4273 13075
= 642 14784
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 14783 14789
imp 14790 89
imp 14779 14791
imp 14767 14792
* 344 642
s 14794
= 343 14795
imp 14796 89
all 14797
imp 14798 89
* 1 14795
+ 14800 341
= 291 14801
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 14799 14806
imp 14807 89
imp 1123 14808
imp 604 14809
all 14810
spec 14811 5 2805
spec 14793 1 14812
mp 435 14813 2805
all 14752
imp 2101 1156
all 14816
all 14817
= 439 1250
imp 14819 89
all 14820
imp 14821 89
imp 1050 14779
imp 14822 14823
imp 14818 14824
* 168 274
s 14826
= 7 14827
imp 14828 89
all 14829
imp 14830 89
* 1 14827
+ 14832 5
= 281 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14831 14838
imp 14839 89
imp 14840 1123
imp 1771 14841
all 14842
all 14843
imp 3906 1123
imp 3938 14845
imp 14844 14846
all 14847
* 168 281
s 14849
= 7 14850
imp 14851 89
all 14852
imp 14853 89
* 1 14850
+ 14855 5
= 305 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14854 14861
imp 14862 89
imp 14863 1155
imp 942 14864
all 14865
all 14866
imp 957 1155
imp 1163 14868
imp 14867 14869
all 14870
all 14871
* 168 305
s 14873
= 7 14874
imp 14875 89
all 14876
imp 14877 89
* 1 14874
+ 14879 5
= 1359 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 14878 14885
imp 14886 89
= 281 950
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 948 14892
imp 14893 89
imp 14887 14894
imp 942 14895
all 14896
all 14897
= 291 1069
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 1067 14903
imp 14904 89
imp 14905 14840
imp 1163 14906
imp 14898 14907
all 14908
all 14909
all 14910
* 168 1359
s 14912
= 7 14913
imp 14914 89
all 14915
imp 14916 89
* 1 14913
+ 14918 5
= 394 14919
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14917 14924
imp 14925 89
imp 14926 957
imp 942 14927
all 14928
all 14929
imp 1170 14863
imp 1163 14931
imp 14930 14932
all 14933
all 14934
all 14935
all 14936
= 365 1148
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 1146 14942
imp 14943 89
imp 14944 957
imp 942 14945
all 14946
all 14947
= 1359 950
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
imp 948 14953
imp 14954 89
imp 1170 14955
imp 1163 14956
imp 14948 14957
all 14958
all 14959
all 14960
all 14961
all 14962
spec 1179 263 2805
spec 14963 127 14964
spec 14937 112 14965
spec 14911 17 14966
spec 14872 643 14967
spec 14848 5 14968
spec 14825 1 14969
mp 14815 14970 2805
mp 13289 14971 2805
mp 340 14972 2805
mp 3906 14814 14973
mp 14715 14763 14974
intro 14975
= 25 291
imp 14977 89
all 14978
imp 14979 89
imp 7324 89
imp 14981 13638
imp 121 14982
spec 210 5 2805
spec 14983 642 14984
= 439 6
imp 14986 89
all 14987
imp 14988 89
imp 14989 121
spec 753 5 2805
spec 14990 642 14991
mp 13289 14992 2805
mp 14980 14985 14993
mp 14700 14994 2805
mp 435 14976 14995
mp 359 2805 14996
intro 14997
* 6 17
s 14999
+ 15000 1
s 6
* 15002 127
s 15003
= 15001 15004
imp 15005 89
all 15006
imp 15007 89
* 1 15004
+ 15009 14999
= 263 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15008 15015
imp 15016 89
subst 7214 5 642 2805 7476
+ 1252 1
* 2105 127
s 15020
= 15019 15021
imp 15022 89
all 15023
imp 15024 89
* 1 15021
+ 15026 1251
= 263 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15025 15032
imp 15033 89
= 7 9152
imp 15035 89
all 15036
imp 15037 89
* 1 9152
+ 15039 5
= 127 15040
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 15038 15045
imp 15046 89
= 1302 9152
imp 15048 89
all 15049
imp 15050 89
+ 15039 642
= 127 15052
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
imp 15051 15057
imp 15058 89
= 293 9179
imp 15060 89
all 15061
imp 15062 89
* 1 9179
+ 15064 291
= 263 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15063 15070
imp 15071 89
= 7 9179
imp 15073 89
all 15074
imp 15075 89
+ 15064 5
= 263 15077
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
imp 15076 15082
imp 15083 89
imp 15084 12884
imp 15072 15085
= 169 9206
imp 15087 89
all 15088
imp 15089 89
* 1 9206
+ 15091 17
= 440 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15090 15097
imp 15098 89
= 7 9206
imp 15100 89
all 15101
imp 15102 89
+ 15091 5
= 440 15104
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15103 15109
imp 15110 89
imp 15111 104
imp 15099 15112
all 15113
imp 14779 104
imp 4266 15115
all 15116
all 15117
= 291 265
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 262 15123
imp 15124 89
= 291 1043
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 1042 15130
imp 15131 89
imp 15132 104
imp 15125 15133
all 15134
all 15135
all 15136
spec 1056 112 2805
spec 15137 17 15138
spec 15118 642 15139
spec 15114 440 15140
spec 15086 1 15141
* 292 263
s 15143
= 1302 15144
imp 15145 89
all 15146
imp 15147 89
* 1 15144
+ 15149 642
= 440 15150
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 15148 15155
imp 15156 89
* 1250 440
s 15158
= 7 15159
imp 15160 89
all 15161
imp 15162 89
* 1 15159
+ 15164 5
= 642 15165
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
imp 15163 15170
imp 15171 89
imp 15172 15084
imp 5194 15173
spec 14752 642 2805
spec 15174 440 15175
mp 5190 15176 5229
mp 15157 15177 2805
mp 15059 15142 15178
= 169 871
imp 15180 89
all 15181
imp 15182 89
* 1 871
+ 15184 17
= 263 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 15183 15190
imp 15191 89
subst 15192 5 642 2805 2805
mp 15047 15179 15193
subst 15034 440 1 15194 2805
subst 15017 642 5 15018 15195
mp 359 2805 15196
intro 15197
mp 14700 14998 15198
intro 15199
dne 15200
intro 15201
intro 15202
gen 15203
gen 15204
mp 13292 2805 15205
mp 14547 15206 2805
intro 15207
mp 14550 14698 15208
intro 15209
mp 14553 14675 15210
intro 15211
mp 14673 14674 15212
intro 15213
intro 15214
mp 14562 2805 2805
intro 15216
intro 15217
mp 14564 2805 15218
intro 15219
dne 15220
mp 14562 15215 15221
intro 15222
mp 14547 2805 2805
intro 15224
intro 15225
mp 14564 2805 15226
intro 15227
dne 15228
mp 14547 15223 15229
intro 15230
mp 14565 15231 2805
mp 14639 2805 15232
intro 15233
gen 15234
mp 14567 2805 15235
intro 15236
dne 15237
mp 14612 2805 15238
intro 15239
gen 15240
mp 14570 14585 15241
intro 15242
dne 15243
intro 15244
mp 1104 2805 2805
intro 15246
intro 15247
mp 1185 2805 15248
intro 15249
dne 15250
mp 1104 15245 15251
intro 15252
mp 1183 2805 2805
intro 15254
intro 15255
mp 1185 2805 15256
intro 15257
dne 15258
mp 1183 15253 15259
intro 15260
mp 1186 2805 2805
intro 15262
intro 15263
mp 1188 2805 15264
intro 15265
dne 15266
mp 1186 15261 15267
intro 15268
mp 1188 2805 13864
intro 15270
dne 15271
mp 320 15269 15272
intro 15273
mp 1189 15274 2805
mp 14559 2805 15275
intro 15276
gen 15277
mp 1191 2805 15278
intro 15279
dne 15280
mp 14532 2805 15281
intro 15282
gen 15283
mp 1194 2805 15284
intro 15285
dne 15286
intro 15287
gen 15288
gen 15289
mp 1236 14505 15290
intro 15291
= 7 4298
imp 15293 89
all 15294
imp 15295 89
+ 4303 5
= 291 15297
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 15296 15302
imp 15303 89
imp 15304 89
all 15305
imp 1155 89
all 15307
imp 15308 89
= 281 333
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
imp 331 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
all 15319
spec 595 440 2805
spec 15320 263 15321
spec 15309 5 15322
= 7 2916
imp 15324 89
all 15325
imp 15326 89
+ 2921 5
= 274 15328
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 15327 15333
imp 15334 89
= 7 2228
imp 15336 89
all 15337
imp 15338 89
+ 2233 5
= 642 15340
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
imp 15339 15345
imp 15346 89
imp 15347 104
imp 2241 15348
= 7 2410
imp 15350 89
all 15351
imp 15352 89
+ 2415 5
= 291 15354
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
imp 15353 15359
imp 15360 89
imp 15361 104
imp 2423 15362
all 15363
* 256 291
s 15365
= 169 15366
imp 15367 89
all 15368
imp 15369 89
* 1 15366
+ 15371 17
= 274 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 15370 15377
imp 15378 89
= 7 15366
imp 15380 89
all 15381
imp 15382 89
+ 15371 5
= 274 15384
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
imp 15383 15389
imp 15390 89
imp 15391 104
imp 15379 15392
all 15393
all 15394
= 281 265
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
imp 262 15400
imp 15401 89
= 281 1043
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 1042 15407
imp 15408 89
imp 15409 104
imp 15402 15410
all 15411
all 15412
all 15413
spec 1056 263 2805
spec 15414 127 15415
spec 15395 17 15416
spec 15364 1 15417
spec 15349 5 15418
imp 15335 15347
imp 1765 15420
imp 1108 14841
all 15422
spec 15423 17 2805
spec 15421 1 15424
mp 2095 15425 2805
mp 15304 15426 2805
mp 13591 15419 15427
mp 4760 15428 2805
subst 15335 1 5 15429 2805
mp 4311 2805 15430
intro 15431
gen 15432
mp 15306 15323 15433
intro 15434
dne 15435
intro 15436
intro 15437
intro 15438
gen 15439
gen 15440
gen 15441
gen 15442
gen 15443
gen 15444
gen 15445
mp 1180 15292 15446
intro 15447
imp 810 769
imp 730 15449
all 15450
+ 263 17
+ 15452 1
= 15453 5
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15451 15458
imp 15459 89
imp 15460 89
imp 730 15461
imp 15462 89
imp 15463 89
all 15464
+ 1955 1
= 15466 5
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 772 15471
imp 15472 89
imp 15473 89
imp 730 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
spec 782 113 2805
spec 15479 5 15480
imp 1155 340
imp 1571 15482
all 15483
all 15484
imp 15485 89
imp 1624 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 1123 1076
imp 1108 15495
all 15496
all 15497
imp 15498 89
all 15499
= 299 5
imp 15501 89
all 15502
imp 15503 89
imp 6594 769
imp 730 15505
all 15506
= 1309 5
imp 15508 89
all 15509
imp 15510 89
imp 1155 1076
imp 1571 15512
all 15513
all 15514
imp 15515 89
all 15516
imp 15517 89
imp 15511 15518
imp 15507 15519
imp 730 15520
imp 14840 1076
imp 942 15522
all 15523
all 15524
imp 15525 89
all 15526
imp 15527 89
imp 14271 15528
imp 772 15529
imp 730 15530
all 15531
= 305 950
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 948 15537
imp 15538 89
imp 15539 1076
imp 942 15540
all 15541
all 15542
imp 15543 89
all 15544
imp 15545 89
imp 13634 15546
imp 772 15547
imp 730 15548
all 15549
all 15550
spec 1089 127 2805
spec 15551 112 15552
spec 15532 17 15553
spec 15521 1 15554
mp 730 15555 2805
mp 15451 15556 2805
= 299 15452
imp 15558 89
all 15559
imp 15560 89
= 1309 1955
imp 15562 89
all 15563
imp 15564 89
imp 15470 15511
imp 15565 15566
= 3420 17
imp 15568 89
all 15569
imp 15570 89
imp 108 14271
imp 15571 15572
all 15573
spec 125 127 2805
spec 15574 10462 15575
spec 15567 1 15576
= 10462 10462
spec 15559 5 2805
refl 10462
law 15580
mp 15578 15579 15581
intro 15582
mp 15561 15577 15583
mp 15457 15584 2805
mp 15504 15557 15585
imp 14840 340
imp 435 15587
all 15588
all 15589
imp 15590 89
imp 3180 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
= 403 14463
imp 15600 89
all 15601
imp 15602 89
* 1 14463
+ 15604 127
= 5 15605
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 15603 15610
imp 15611 89
= 127 3899
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 3897 15617
imp 15618 89
= 112 3899
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
imp 3897 15624
imp 15625 89
imp 15619 15626
imp 1571 15627
all 15628
all 15629
imp 15630 89
imp 15612 15631
imp 15632 89
imp 15633 89
all 15634
imp 6594 862
imp 730 15636
all 15637
= 8 440
imp 15639 89
all 15640
imp 15641 89
imp 15642 928
imp 730 15643
all 15644
* 441 127
s 15646
= 169 15647
imp 15648 89
all 15649
imp 15650 89
* 1 15647
+ 15652 17
= 5 15653
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 15651 15658
imp 15659 89
= 263 950
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 948 15665
imp 15666 89
imp 15667 964
imp 435 15668
all 15669
all 15670
imp 15671 89
imp 15660 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 765 15677
imp 15645 15678
imp 924 15679
imp 765 814
imp 730 15681
all 15682
= 5 4753
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 4751 15688
imp 15689 89
= 440 1116
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
imp 1114 15695
imp 15696 89
= 112 1116
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
imp 1114 15702
imp 15703 89
imp 15697 15704
imp 942 15705
all 15706
all 15707
imp 15708 89
imp 15690 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 810 15714
imp 15683 15715
imp 806 15716
all 15717
spec 980 1 2805
spec 979 5 15719
spec 15718 112 15720
spec 15680 17 15721
mp 726 15722 2805
mp 15638 15723 2805
= 15466 17
imp 15725 89
all 15726
imp 15727 89
= 113 1955
imp 15729 89
all 15730
imp 15731 89
= 128 6755
imp 15733 89
all 15734
imp 15735 89
+ 6755 1
= 15737 5
imp 15738 89
all 15739
imp 15740 89
imp 15741 1061
imp 15736 15742
= 299 17
imp 15744 89
all 15745
imp 15746 89
imp 108 15504
imp 15747 15748
all 15749
spec 125 17 2805
spec 15750 15452 15751
spec 15743 5 15752
+ 17 263
= 15754 15452
spec 15730 263 2805
+ 1 112
= 113 15757
spec 15 17 2805
spec 15758 263 15759
mp 15755 15756 15760
intro 15761
mp 15732 15753 15762
mp 15728 15763 2805
mp 117 15724 15764
= 2424 645
imp 15766 89
all 15767
imp 15768 89
+ 650 440
= 17 15770
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
imp 15769 15775
imp 15776 89
imp 14863 340
imp 638 15778
all 15779
all 15780
imp 15781 89
imp 15777 15782
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
spec 15788 1 2805
imp 1155 15626
imp 1571 15792
all 15793
all 15794
imp 15795 89
imp 15612 15796
imp 15797 89
spec 15594 17 2805
mp 15612 2805 2805
= 263 14772
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 14771 15805
imp 15806 89
= 127 14772
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
imp 14771 15812
imp 15813 89
imp 15807 15814
imp 6346 15815
= 263 1116
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 1114 15821
imp 15822 89
imp 15697 15823
imp 638 15824
all 15825
spec 15826 5 2805
spec 15816 1 15827
mp 1571 15828 2805
* 256 274
s 15830
= 7 15831
imp 15832 89
all 15833
imp 15834 89
* 1 15831
+ 15836 5
= 281 15837
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15835 15842
imp 15843 89
imp 15844 15807
imp 6346 15845
imp 14863 15697
imp 638 15847
all 15848
spec 15849 5 2805
spec 15846 1 15850
mp 1571 15851 2805
mp 1155 15852 2805
mp 15619 15829 15853
intro 15854
intro 15855
gen 15856
gen 15857
mp 15795 15800 15858
intro 15859
mp 15798 15799 15860
intro 15861
mp 15596 15791 15862
intro 15863
intro 15864
mp 15630 2805 2805
intro 15866
intro 15867
mp 15632 2805 15868
intro 15869
dne 15870
mp 15630 15865 15871
intro 15872
intro 15800
intro 15874
mp 15632 2805 15875
intro 15876
dne 15877
mp 15612 15873 15878
intro 15879
mp 15633 15880 2805
mp 15790 2805 15881
intro 15882
gen 15883
mp 15635 15765 15884
intro 15885
dne 15886
mp 15599 2805 15887
intro 15888
gen 15889
mp 15500 15586 15890
intro 15891
dne 15892
intro 15893
mp 15457 2805 2805
intro 15895
intro 15896
mp 15459 2805 15897
intro 15898
dne 15899
mp 15457 15894 15900
intro 15901
mp 15451 2805 2805
intro 15903
intro 15904
mp 15459 2805 15905
intro 15906
dne 15907
mp 15451 15902 15908
intro 15909
mp 15460 2805 2805
intro 15911
intro 15912
mp 15462 2805 15913
intro 15914
dne 15915
mp 15460 15910 15916
intro 15917
mp 730 2805 2805
intro 15919
intro 15920
mp 15462 2805 15921
intro 15922
dne 15923
mp 730 15918 15924
intro 15925
mp 15463 15926 2805
mp 15494 2805 15927
intro 15928
gen 15929
mp 15465 15481 15930
intro 15931
dne 15932
gen 15933
gen 15934
gen 15935
gen 15936
mp 1140 15448 15937
intro 15938
= 169 127
imp 15940 89
all 15941
imp 15942 89
imp 1123 15626
imp 15943 15944
all 15945
all 15946
imp 15947 89
all 15948
imp 15949 89
imp 765 15950
all 15951
spec 15951 5 2805
spec 92 5 2805
mp 7646 15953 15954
intro 15955
= 169 402
imp 15957 89
all 15958
imp 15959 89
imp 15960 15944
all 15961
all 15962
imp 15963 89
all 15964
imp 15965 89
imp 869 15966
imp 15951 15967
all 15968
imp 707 1077
all 15970
all 15971
imp 15972 89
all 15973
imp 15974 89
imp 14013 15975
ind 15951
= 0 333
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 331 15982
imp 15983 89
imp 3906 15984
imp 707 15985
all 15986
all 15987
spec 15973 0 2805
spec 181 5 2805
imp 97 13638
imp 14046 15991
spec 13643 0 13644
spec 15992 5 15993
mp 707 15994 2805
spec 97 5 2805
mp 14013 15995 15996
mp 7641 15990 15997
intro 15998
dne 15999
intro 16000
intro 16001
gen 16002
gen 16003
mp 15988 15989 16004
intro 16005
intro 16006
mp 15976 15977 16007
mp 765 2805 2805
= 169 273
imp 16010 89
all 16011
imp 16012 89
imp 1155 964
imp 16013 16014
all 16015
all 16016
imp 16017 89
all 16018
imp 16019 89
imp 14779 89
all 16021
imp 1123 89
all 16023
imp 16024 89
= 274 333
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 331 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
all 16035
spec 595 263 2805
spec 16036 127 16037
spec 16025 5 16038
imp 14840 15704
imp 1199 16040
all 16041
all 16042
imp 16043 89
all 16044
imp 16045 89
= 5 4349
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 4347 16051
imp 16052 89
imp 15823 15704
imp 1108 16054
all 16055
all 16056
imp 16057 89
imp 16053 16058
imp 16059 89
imp 16060 89
all 16061
= 231 263
imp 16063 89
all 16064
imp 16065 89
= 59 440
imp 16067 89
all 16068
imp 16069 89
imp 6594 16070
imp 730 16071
all 16072
= 5 4448
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
imp 4446 16078
imp 16079 89
= 440 1148
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 1146 16085
imp 16086 89
= 112 1148
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 1146 16092
imp 16093 89
imp 16087 16094
imp 1571 16095
all 16096
all 16097
imp 16098 89
imp 16080 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 6594 16104
imp 16073 16105
imp 16066 16106
= 231 440
imp 16108 89
all 16109
imp 16110 89
= 59 642
imp 16112 89
all 16113
imp 16114 89
imp 765 16115
imp 730 16116
all 16117
= 5 4304
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 4302 16123
imp 16124 89
= 642 14833
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 14831 16130
imp 16131 89
= 112 14833
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
imp 14831 16137
imp 16138 89
imp 16132 16139
imp 942 16140
all 16141
all 16142
imp 16143 89
imp 16125 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 15642 16149
imp 16118 16150
imp 16111 16151
all 16152
= 291 950
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 948 16158
imp 16159 89
imp 16160 964
imp 942 16161
all 16162
all 16163
imp 16164 89
imp 938 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 765 16170
imp 931 16171
imp 924 16172
all 16173
all 16174
spec 980 5 2805
spec 16175 112 16176
spec 16153 17 16177
spec 16107 1 16178
mp 806 16179 2805
= 8 642
imp 16181 89
all 16182
imp 16183 89
imp 16184 16070
imp 730 16185
spec 16186 1 2805
mp 730 16187 2805
imp 15504 108
imp 5373 16189
spec 125 1 2805
spec 124 112 16191
spec 16190 263 16192
mp 810 16193 2805
mp 6035 16194 2805
mp 15642 16188 16195
intro 16196
intro 16197
gen 16198
mp 817 16180 16199
= 3420 127
imp 16201 89
all 16202
imp 16203 89
imp 13634 108
imp 14980 16205
spec 124 440 16191
spec 16206 112 16207
imp 4599 4737
= 8 274
imp 16210 89
all 16211
imp 16212 89
imp 1155 16213
all 16214
= 8 281
imp 16216 89
all 16217
imp 16218 89
imp 15316 16219
all 16220
all 16221
spec 985 440 2805
spec 16222 263 16223
spec 16215 17 16224
spec 16209 1 16225
mp 14779 16226 2805
mp 16184 16208 16227
mp 16204 16228 2805
mp 810 16200 16229
imp 14863 16094
imp 8976 16231
all 16232
all 16233
imp 16234 89
all 16235
imp 16236 89
spec 16235 1 2805
= 5 263
imp 16239 89
= 439 642
imp 16241 89
all 16242
imp 16243 89
= 440 15384
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 15383 16249
imp 16250 89
= 127 15384
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
imp 15383 16256
imp 16257 89
imp 16251 16258
imp 16244 16259
= 263 14833
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 14831 16265
imp 16266 89
imp 16132 16267
imp 435 16268
all 16269
spec 16270 5 2805
spec 16260 1 16271
mp 1108 16272 2805
* 256 281
s 16274
= 7 16275
imp 16276 89
all 16277
imp 16278 89
* 1 16275
+ 16280 5
= 305 16281
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
imp 16279 16286
imp 16287 89
imp 16288 16251
imp 16244 16289
imp 14887 16132
imp 435 16291
all 16292
spec 16293 5 2805
spec 16290 1 16294
mp 1108 16295 2805
mp 14840 16296 2805
mp 15823 16273 16297
intro 16298
spec 14983 263 14984
spec 14990 263 14991
mp 1199 16301 2805
mp 5827 16300 16302
mp 16240 16303 2805
mp 1108 16299 16304
mp 15704 2805 16305
intro 16306
* 6 291
s 16308
= 169 16309
imp 16310 89
all 16311
imp 16312 89
* 1 16309
+ 16314 17
= 127 16315
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
imp 16313 16320
imp 16321 89
subst 7214 5 263 2805 7476
* 441 274
s 16324
= 7 16325
imp 16326 89
all 16327
imp 16328 89
* 1 16325
+ 16330 5
= 281 16331
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 16329 16336
imp 16337 89
* 643 291
s 16339
= 7 16340
imp 16341 89
all 16342
imp 16343 89
* 1 16340
+ 16345 5
= 127 16346
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
imp 16344 16351
imp 16352 89
= 403 16325
imp 16354 89
all 16355
imp 16356 89
+ 16330 127
= 281 16358
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
imp 16357 16363
imp 16364 89
* 643 281
s 16366
= 364 16367
imp 16368 89
all 16369
imp 16370 89
* 1 16367
+ 16372 263
= 305 16373
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
imp 16371 16378
imp 16379 89
= 7 16367
imp 16381 89
all 16382
imp 16383 89
+ 16372 5
= 305 16385
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 16384 16390
imp 16391 89
imp 16392 8084
imp 16380 16393
* 292 305
s 16395
= 169 16396
imp 16397 89
all 16398
imp 16399 89
* 1 16396
+ 16401 17
= 1359 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 16400 16407
imp 16408 89
= 7 16396
imp 16410 89
all 16411
imp 16412 89
+ 16401 5
= 1359 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 16413 16419
imp 16420 89
imp 16421 104
imp 16409 16422
all 16423
* 256 1359
s 16425
= 169 16426
imp 16427 89
all 16428
imp 16429 89
* 1 16426
+ 16431 17
= 394 16432
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
imp 16430 16437
imp 16438 89
= 7 16426
imp 16440 89
all 16441
imp 16442 89
+ 16431 5
= 394 16444
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
imp 16443 16449
imp 16450 89
imp 16451 104
imp 16439 16452
all 16453
all 16454
= 365 265
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 262 16460
imp 16461 89
= 365 1043
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 1042 16467
imp 16468 89
imp 16469 104
imp 16462 16470
all 16471
all 16472
all 16473
spec 1056 274 2805
spec 16474 291 16475
spec 16455 263 16476
spec 16424 112 16477
spec 16394 1 16478
mp 16365 16479 2805
mp 16338 16480 2805
subst 16353 112 1 16481 2805
intro 16482
* 6 281
s 16484
= 169 16485
imp 16486 89
all 16487
imp 16488 89
* 1 16485
+ 16490 17
= 305 16491
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 16489 16496
imp 16497 89
subst 12924 263 5 16323 12985
subst 16498 5 263 16499 2805
mp 16338 16483 16500
subst 16322 263 5 16323 16501
mp 15704 2805 16502
intro 16503
mp 16240 16307 16504
intro 16505
dne 16506
intro 16507
intro 16508
gen 16509
gen 16510
mp 16043 16238 16511
intro 16512
intro 16513
mp 16057 2805 2805
intro 16515
intro 16516
mp 16059 2805 16517
intro 16518
dne 16519
mp 16057 16514 16520
intro 16521
mp 16053 2805 2805
intro 16523
intro 16524
mp 16059 2805 16525
intro 16526
dne 16527
mp 16053 16522 16528
intro 16529
mp 16060 16530 2805
mp 16237 2805 16531
intro 16532
gen 16533
mp 16062 16230 16534
intro 16535
dne 16536
mp 16046 2805 16537
intro 16538
gen 16539
mp 16022 16039 16540
intro 16541
dne 16542
mp 16020 2805 16543
intro 16544
gen 16545
mp 15949 16009 16546
intro 16547
dne 16548
intro 16549
= 25 168
imp 16551 89
all 16552
imp 16553 89
imp 186 108
imp 16554 16555
spec 124 193 16191
spec 16556 17 16557
spec 102 1 2805
mp 102 16558 16559
mp 869 16560 2805
mp 765 16550 16561
intro 16562
intro 16563
gen 16564
mp 15969 16008 16565
mp 15952 15956 16566
intro 16567
intro 16568
intro 16569
gen 16570
gen 16571
gen 16572
gen 16573
mp 1090 15939 16574
intro 16575
+ 901 5
= 16577 263
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 1042 16582
imp 16583 89
+ 901 17
= 16585 263
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
imp 262 16590
imp 16591 89
* 4343 1
+ 16593 112
= 16594 440
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 4543 16599
imp 16600 89
+ 16593 5
= 16602 440
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
imp 4603 16607
imp 16608 89
imp 16609 7324
imp 16601 16610
* 4442 1
+ 16612 17
= 16613 642
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
imp 4446 16618
imp 16619 89
= 7 4442
imp 16621 89
all 16622
imp 16623 89
+ 16612 5
= 16625 642
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 16624 16630
imp 16631 89
imp 16632 104
imp 16620 16633
all 16634
= 1013 291
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
imp 1012 16640
imp 16641 89
= 564 291
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 562 16647
imp 16648 89
imp 16649 104
imp 16642 16650
all 16651
all 16652
spec 1032 127 2805
spec 16653 326 16654
spec 16635 5 16655
spec 16611 1 16656
imp 4611 16609
* 944 1
+ 16659 5
= 16660 642
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
imp 948 16665
imp 16666 89
imp 957 16667
all 16668
= 291 333
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
imp 331 16674
imp 16675 89
= 578 291
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 331 16681
imp 16682 89
imp 16676 16683
all 16684
all 16685
spec 1037 127 2805
spec 16686 112 16687
spec 16669 17 16688
spec 16658 5 16689
mp 272 16690 2805
mp 16592 16657 16691
spec 16658 1 16689
mp 1050 16693 2805
mp 16584 16692 16694
intro 16695
intro 16696
gen 16697
gen 16698
gen 16699
gen 16700
gen 16701
mp 1057 16576 16702
intro 16703
mp 331 2805 2805
intro 16705
intro 16706
mp 339 2805 16707
intro 16708
dne 16709
mp 331 2805 16710
mp 337 2805 2805
intro 16712
intro 16713
mp 339 2805 16714
intro 16715
dne 16716
spec 16587 1 2805
* 258 5
+ 16719 17
= 16720 1
subst 12989 127 333 2805 13128
= 16720 42
= 901 264
spec 66 327 2805
spec 16724 1 16725
refl 578
law 16727
subst 16723 577 332 16726 16728
subst 16721 333 127 16722 16729
mp 579 16718 16730
intro 16731
mp 16589 2805 16732
intro 16733
gen 16734
mp 336 16717 16735
intro 16736
dne 16737
mp 582 16711 16738
intro 16739
intro 16740
gen 16741
gen 16742
gen 16743
gen 16744
mp 1038 16704 16745
intro 16746
imp 999 89
all 16748
+ 994 17
= 995 16750
= 13104 15757
imp 16752 7972
spec 13112 17 13113
spec 16753 994 16754
+ 10304 127
= 16756 1
+ 9146 112
+ 10304 112
= 16758 16759
imp 765 7324
imp 121 16761
spec 214 5 2805
spec 16762 1 16763
= 439 273
imp 16765 89
all 16766
imp 16767 89
+ 1575 112
= 16769 440
+ 9146 127
= 16771 440
imp 16772 204
imp 16770 16773
imp 6106 16774
+ 442 127
= 16776 642
+ 10696 263
= 16778 642
imp 16779 204
imp 16777 16780
imp 6243 16781
all 16782
= 2424 292
imp 16784 89
all 16785
imp 16786 89
+ 644 263
= 16788 291
+ 10545 17
= 16790 291
imp 16791 204
imp 16789 16792
imp 16787 16793
all 16794
all 16795
+ 608 112
= 16797 274
* 292 1
+ 16799 17
= 16800 274
imp 16801 204
imp 16798 16802
imp 7110 16803
all 16804
all 16805
all 16806
= 995 281
= 998 281
imp 16809 204
imp 16808 16810
imp 993 16811
all 16812
all 16813
all 16814
all 16815
spec 1007 263 2805
spec 16816 127 16817
spec 16807 17 16818
spec 16796 112 16819
spec 16783 1 16820
spec 16775 5 16821
mp 16768 16822 2805
mp 999 16823 2805
mp 996 16824 2805
mp 108 16764 16825
= 16756 440
= 16758 440
imp 16828 765
imp 16827 16829
imp 6753 16830
+ 442 263
= 16832 642
+ 10696 127
= 16834 642
imp 16835 204
imp 16833 16836
imp 6883 16837
all 16838
+ 644 440
= 16840 291
imp 16841 16792
imp 7007 16842
all 16843
all 16844
spec 16807 112 16818
spec 16845 17 16846
spec 16839 5 16847
spec 16831 1 16848
mp 993 16849 2805
mp 996 16850 2805
mp 999 16851 2805
mp 204 16826 16852
subst 7214 5 1 16853 7476
subst 4788 1 5 16854 4790
refl 16750
law 16856
subst 16760 5 1 16855 16857
= 1 16769
refl 998
law 16860
subst 16859 998 263 2805 16861
subst 12973 998 16750 16858 16862
subst 16757 263 16750 16863 2805
mp 16751 16755 16864
mp 6576 2805 16865
intro 16866
gen 16867
mp 16749 2805 16868
intro 16869
dne 16870
mp 37 2805 16871
intro 16872
gen 16873
mp 1016 2805 16874
intro 16875
dne 16876
intro 16877
mp 1024 2805 2805
intro 16879
intro 16880
mp 1026 2805 16881
intro 16882
dne 16883
mp 1024 16878 16884
intro 16885
mp 562 2805 2805
intro 16887
intro 16888
mp 1026 2805 16889
intro 16890
dne 16891
mp 562 16886 16892
intro 16893
mp 1027 16894 2805
intro 16895
mp 1017 2805 2805
intro 16897
intro 16898
mp 1019 2805 16899
intro 16900
dne 16901
mp 1017 16896 16902
intro 16903
mp 1012 2805 2805
intro 16905
intro 16906
mp 1019 2805 16907
intro 16908
dne 16909
mp 1012 16904 16910
intro 16911
mp 1020 16912 2805
intro 16913
intro 16914
gen 16915
gen 16916
gen 16917
gen 16918
mp 1033 16747 16919
intro 16920
s 16756
+ 16922 1
= 16923 16756
imp 16924 89
all 16925
imp 16926 89
spec 181 995 2805
+ 16769 1
= 16929 16756
imp 16930 89
all 16931
imp 16932 89
= 16923 16769
imp 16934 89
all 16935
imp 16936 89
+ 10307 263
s 16938
+ 16939 1
+ 10303 127
= 16940 16941
imp 16942 89
all 16943
imp 16944 89
+ 16941 1
= 16946 5
imp 16947 89
all 16948
imp 16949 89
= 16940 5
imp 16951 89
all 16952
imp 16953 89
imp 16950 16954
imp 16945 16955
* 643 127
+ 16957 440
s 16958
+ 16959 1
= 16960 17
imp 16961 89
all 16962
imp 16963 89
= 16960 5
imp 16965 89
all 16966
imp 16967 89
imp 108 16968
imp 16964 16969
all 16970
s 995
spec 125 16972 2805
spec 16971 998 16973
spec 16956 995 16974
+ 10304 273
+ 16976 1
= 16977 16769
imp 16978 89
all 16979
imp 16980 89
= 16923 16976
imp 16982 89
all 16983
imp 16984 89
+ 10307 441
= 16940 16986
imp 16987 89
all 16988
imp 16989 89
+ 16986 1
= 16991 5
imp 16992 89
all 16993
imp 16994 89
imp 16995 16954
imp 16990 16996
+ 994 402
spec 16971 16998 16973
spec 16997 998 16999
+ 10304 402
+ 17001 1
= 17002 16976
imp 17003 89
all 17004
imp 17005 89
= 16923 17001
imp 17007 89
all 17008
imp 17009 89
+ 10307 273
= 16940 17011
imp 17012 89
all 17013
imp 17014 89
+ 17011 1
= 17016 5
imp 17017 89
all 17018
imp 17019 89
imp 17020 16954
imp 17015 17021
+ 994 256
spec 16971 17023 16973
spec 17022 16998 17024
= 16972 17023
= 16922 1
imp 17027 16954
spec 110 16972 2805
spec 17028 17023 17029
= 1 17001
addS 994 112
law 17032
refl 17023
law 17034
subst 17031 17023 16972 17033 17035
mp 17026 17030 17036
mp 17010 17025 17037
+ 10304 1
= 17039 10304
imp 17040 89
all 17041
imp 17042 89
+ 10307 1
= 17044 10307
imp 17045 89
all 17046
imp 17047 89
+ 10307 5
= 17016 17049
imp 17050 89
all 17051
imp 17052 89
imp 6589 17053
imp 17048 17054
+ 16957 1
= 17056 16957
imp 17057 89
all 17058
imp 17059 89
+ 16957 17
+ 17061 1
+ 16957 5
= 17062 17063
imp 17064 89
all 17065
imp 17066 89
imp 108 17067
imp 17060 17068
all 17069
+ 15143 1
= 17071 112
imp 17072 89
all 17073
imp 17074 89
+ 15143 17
+ 17076 1
= 17077 135
imp 17078 89
all 17079
imp 17080 89
imp 108 17081
imp 17075 17082
all 17083
all 17084
spec 144 994 2805
spec 17085 994 17086
spec 17070 256 17087
spec 17055 402 17088
spec 92 994 2805
mp 17043 17089 17090
mp 993 17091 2805
mp 17006 17038 17092
mp 16985 17000 17093
+ 1575 1
= 17095 16769
imp 17096 89
all 17097
imp 17098 89
= 16977 1575
imp 17100 89
all 17101
imp 17102 89
= 16991 10303
imp 17104 89
all 17105
imp 17106 89
+ 10303 1
= 17108 5
imp 17109 89
all 17110
imp 17111 89
imp 17112 16995
imp 17107 17113
+ 16957 643
+ 17115 1
= 17116 17
imp 17117 89
all 17118
imp 17119 89
= 17116 5
imp 17121 89
all 17122
imp 17123 89
imp 108 17124
imp 17120 17125
all 17126
spec 125 16998 2805
spec 17127 997 17128
spec 17114 998 17129
* 273 168
+ 17131 1
= 17132 1575
imp 17133 89
all 17134
imp 17135 89
= 16977 17131
imp 17137 89
all 17138
imp 17139 89
* 441 256
= 16991 17141
imp 17142 89
all 17143
imp 17144 89
+ 17141 1
= 17146 5
imp 17147 89
all 17148
imp 17149 89
imp 17150 16995
imp 17145 17151
* 402 6
spec 17127 17153 17128
spec 17152 997 17154
= 16998 17153
= 16976 1
imp 17157 16995
spec 110 16998 2805
spec 17158 17153 17159
= 1 17131
mulS 402 5
law 17162
refl 17153
law 17164
subst 17161 17153 16998 17163 17165
mp 17156 17160 17166
mp 17140 17155 17167
= 17146 442
imp 17169 89
all 17170
imp 17171 89
imp 13638 17172
imp 13789 17173
= 1302 643
imp 17175 89
all 17176
imp 17177 89
+ 9149 1
= 17179 644
imp 17180 89
all 17181
imp 17182 89
imp 108 17183
imp 17178 17184
all 17185
+ 5047 1
= 17187 148
imp 17188 89
all 17189
imp 17190 89
imp 108 17191
imp 6310 17192
all 17193
all 17194
spec 157 402 2805
spec 17195 402 17196
spec 17186 6 17197
spec 17174 1 17198
mp 13785 17199 13823
mp 186 17200 2805
mp 17136 17168 17201
mp 17103 17130 17202
= 998 998
spec 17097 17 2805
mp 17204 17205 16861
intro 17206
mp 17099 17203 17207
mp 16981 17094 17208
mp 16937 16975 17209
= 998 995
= 16769 1
imp 17212 16950
spec 110 998 2805
spec 17213 995 17214
= 1 16756
refl 995
law 17217
subst 17216 995 263 2805 17218
subst 17212 263 995 17219 2805
mp 17211 17215 17220
mp 16933 17210 17221
mp 16927 16928 17222
intro 17223
mp 186 17224 14000
intro 17225
dne 17226
intro 17227
intro 17228
intro 17229
gen 17230
gen 17231
gen 17232
gen 17233
gen 17234
gen 17235
mp 1008 16921 17236
intro 17237
imp 4788 89
spec 209 5 4738
imp 773 765
spec 206 5 2805
spec 17241 1 17242
mp 200 17243 2805
mp 204 17240 17244
imp 7324 121
spec 110 5 2805
spec 17246 1 17247
subst 4788 1 5 2805 4790
mp 104 17248 17249
mp 108 2805 17250
intro 17251
mp 17239 17245 17252
intro 17253
gen 17254
gen 17255
mp 989 17238 17256
intro 17257
+ 5 332
= 17259 127
spec 5371 332 2805
* 5 258
+ 17 17262
= 17263 1
= 25 42
spec 15 5 2805
spec 17265 332 17266
subst 17264 333 127 16722 17267
mp 17260 17261 17268
intro 17269
mp 5373 2805 17270
intro 17271
gen 17272
mp 336 16717 17273
intro 17274
dne 17275
intro 17276
gen 17277
gen 17278
gen 17279
gen 17280
mp 986 17258 17281
intro 17282
* 6 263
s 17284
* 17285 1
* 4343 17
s 17287
= 17286 17288
imp 17289 89
all 17290
imp 17291 89
imp 7447 17292
all 17293
imp 17294 89
all 17295
imp 204 814
imp 730 17297
all 17298
* 6 440
s 17300
* 17301 1
* 4253 17
s 17303
= 17302 17304
imp 17305 89
all 17306
imp 17307 89
imp 869 17308
all 17309
imp 17310 89
all 17311
imp 17312 89
imp 17299 17313
imp 806 17314
spec 886 17 2805
spec 17315 5 17316
mp 924 17317 2805
mp 931 17318 2805
= 5 4544
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
imp 4543 17324
imp 17325 89
imp 1123 15704
imp 1108 17327
all 17328
all 17329
imp 17330 89
imp 17326 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
s 16719
* 257 263
+ 17338 17
* 17337 17339
+ 263 17340
= 17341 265
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
imp 262 17346
imp 17347 89
* 4442 112
s 17349
* 4441 642
+ 17351 127
* 17350 17352
+ 642 17353
= 17354 950
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
imp 948 17359
imp 17360 89
imp 957 17361
imp 942 17362
all 17363
all 17364
imp 17365 89
imp 17348 17366
imp 17367 89
s 577
* 326 127
+ 17370 5
* 17369 17371
+ 127 17372
spec 17334 17373 2805
= 25 257
imp 17375 89
all 17376
imp 17377 89
imp 121 14989
spec 175 5 2805
spec 17379 326 17380
= 128 257
imp 17382 89
all 17383
imp 17384 89
imp 15504 121
imp 6003 17386
= 128 17
imp 17388 89
all 17389
imp 17390 89
imp 108 1061
imp 17391 17392
all 17393
spec 125 5 2805
spec 17394 112 17395
spec 17387 326 17396
mp 5726 17397 2805
+ 4211 1
= 17399 257
imp 17400 89
all 17401
imp 17402 89
= 128 4211
imp 17404 89
all 17405
imp 17406 89
* 51 263
= 299 17408
imp 17409 89
all 17410
imp 17411 89
+ 17408 1
= 17413 5
imp 17414 89
all 17415
imp 17416 89
imp 17417 15504
imp 17412 17418
= 1309 17
imp 17420 89
all 17421
imp 17422 89
imp 108 15511
imp 17423 17424
all 17425
spec 125 112 2805
spec 17426 4188 17427
spec 17419 326 17428
= 112 4188
imp 8084 15504
spec 110 112 2805
spec 17431 4188 17432
= 1 4211
spec 56 112 2805
refl 4188
law 17436
subst 17434 4188 112 17435 17437
mp 17430 17433 17438
mp 17407 17429 17439
= 17413 994
imp 17441 89
all 17442
imp 17443 89
imp 15504 17444
imp 9011 17445
= 231 273
imp 17447 89
all 17448
imp 17449 89
+ 4226 1
= 17451 1575
imp 17452 89
all 17453
imp 17454 89
imp 108 17455
imp 17450 17456
all 17457
= 17451 148
imp 17459 89
all 17460
imp 17461 89
imp 108 17462
imp 924 17463
all 17464
all 17465
spec 157 51 2805
spec 17466 168 17467
spec 17458 112 17468
spec 17446 112 17469
mp 9007 17470 9020
spec 92 112 2805
mp 7279 17471 17472
mp 17403 17440 17473
mp 17385 17398 17474
mp 17378 17381 17475
mp 262 2805 17476
* 1 17371
+ 17478 127
* 17479 327
+ 17480 5
= 17373 17481
spec 17343 17479 2805
s 901
* 17484 17339
+ 263 17485
* 1 17339
+ 17487 263
* 17488 258
+ 17489 17
= 17486 17490
s 16593
* 4342 440
+ 17493 5
* 17492 17494
+ 440 17495
* 1 17494
+ 17497 440
* 17498 4343
+ 17499 5
= 17496 17500
all 17501
s 16612
* 4441 17
+ 17504 5
* 17503 17505
+ 17 17506
* 1 17505
+ 17508 17
* 17509 4442
+ 17510 5
= 17507 17511
all 17512
all 17513
spec 899 326 2805
spec 17514 127 17515
spec 17502 5 17516
spec 17491 1 17517
mp 17482 17483 17518
intro 17519
mp 17345 17477 17520
intro 17521
mp 17348 2805 17522
= 16659 17353
imp 17524 89
all 17525
imp 17526 89
* 4298 1
= 17528 5
imp 17529 89
all 17530
imp 17531 89
= 4893 4304
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
imp 4302 17537
imp 17538 89
imp 17532 17539
imp 4311 17540
+ 17493 112
* 17288 17542
* 2916 1
= 17544 5
imp 17545 89
all 17546
imp 17547 89
+ 274 5
= 17549 2922
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
imp 2920 17554
imp 17555 89
imp 17548 17556
imp 2929 17557
all 17558
= 169 15831
imp 17560 89
all 17561
imp 17562 89
+ 15836 17
= 281 17564
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
imp 17563 17569
imp 17570 89
* 15831 1
= 17572 5
imp 17573 89
all 17574
imp 17575 89
+ 281 5
= 17577 17564
imp 17578 89
all 17579
imp 17580 89
imp 17581 89
imp 17563 17582
imp 17583 89
imp 17576 17584
imp 17571 17585
all 17586
all 17587
= 305 265
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
imp 262 17593
imp 17594 89
+ 305 5
= 17596 265
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
imp 262 17601
imp 17602 89
imp 905 17603
imp 17595 17604
all 17605
all 17606
all 17607
spec 919 440 2805
spec 17608 263 17609
spec 17588 5 17610
spec 17559 1 17611
spec 17541 17543 17612
mp 957 17613 2805
= 16659 17350
imp 17615 89
all 17616
imp 17617 89
* 441 642
s 17619
* 17620 127
s 17621
= 17528 17622
imp 17623 89
all 17624
imp 17625 89
* 17622 5
= 17528 17627
imp 17628 89
all 17629
imp 17630 89
imp 17626 17631
= 17544 17
imp 17633 89
all 17634
imp 17635 89
= 17544 69
imp 17637 89
all 17638
imp 17639 89
imp 17636 17640
all 17641
spec 750 17285 2805
spec 17642 17288 17643
spec 17632 17542 17644
* 6 642
s 17646
* 17647 1
= 17648 17622
imp 17649 89
all 17650
imp 17651 89
imp 2288 17652
spec 17653 5 2805
mp 942 17654 2805
mp 17618 17645 17655
mp 17527 17614 17656
intro 17657
intro 17658
gen 17659
gen 17660
mp 17365 17523 17661
intro 17662
mp 17368 17374 17663
intro 17664
mp 17336 2805 17665
intro 17666
gen 17667
mp 17296 17319 17668
intro 17669
dne 17670
intro 17671
intro 17672
intro 17673
gen 17674
gen 17675
gen 17676
gen 17677
mp 981 17283 17678
intro 17679
mp 262 2805 2805
intro 17681
intro 17682
mp 271 2805 17683
intro 17684
dne 17685
mp 262 2805 17686
mp 269 2805 2805
intro 17688
intro 17689
mp 271 2805 17690
intro 17691
dne 17692
+ 440 17
= 17694 4544
imp 17695 89
all 17696
imp 17697 89
= 16593 17
imp 17699 89
all 17700
+ 4447 127
= 1666 17702
imp 17703 89
all 17704
imp 17705 89
* 8 4343
+ 17707 112
= 17694 17708
spec 17704 8 2805
* 18 4442
+ 17711 127
= 15757 17712
* 5 4343
+ 17714 112
subst 4250 440 17715 2805 12920
* 17 4442
+ 17717 127
+ 17718 1
= 17719 17712
* 4442 5
= 1 17721
refl 16593
law 17723
subst 17722 16593 17 2805 17724
subst 6600 17 16593 17725 6602
+ 17718 17721
= 17727 1
* 1 10965
+ 8110 112
+ 10966 17730
+ 5 17731
+ 11494 17732
+ 17729 17733
+ 1 17734
= 1 17712
= 17712 1
+ 10966 8110
+ 5 17738
+ 11494 17739
+ 17729 17740
+ 1 17741
+ 17742 112
+ 10986 8112
+ 17 17744
+ 8851 17745
+ 12202 17746
+ 5 17747
+ 17748 127
= 17749 1
+ 17741 112
+ 1 17751
+ 17747 127
+ 5 17753
= 17754 8
= 17753 1
+ 17740 112
+ 17729 17757
+ 17746 127
+ 12202 17759
+ 12202 1
= 17760 17761
= 17759 1
+ 17739 112
+ 11494 17764
+ 17745 127
+ 8851 17766
+ 8851 1
= 17767 17768
= 17766 1
+ 17738 112
+ 5 17771
+ 17744 127
+ 17 17773
= 17774 25
+ 17744 1
+ 8112 1
+ 10986 17777
= 17776 17778
+ 11123 5
+ 17780 1
+ 11123 8
= 17781 17782
all 17783
spec 23 10966 2805
spec 17784 8110 17785
spec 17779 112 17786
refl 17772
law 17788
subst 17775 17771 17731 17787 17789
+ 17745 1
+ 17 17776
= 17791 17792
+ 112 8
= 159 17794
all 17795
spec 23 5 2805
spec 17796 17738 17797
spec 17793 112 17798
subst 17770 17772 17732 17790 17799
refl 17765
law 17801
subst 17769 17764 17732 17800 17802
+ 17746 1
+ 8851 17791
= 17804 17805
+ 8853 5
+ 17807 1
+ 8853 8
= 17808 17809
all 17810
spec 23 11494 2805
spec 17811 17739 17812
spec 17806 112 17813
subst 17763 17765 17733 17803 17814
refl 17758
law 17816
subst 17762 17757 17733 17815 17817
+ 17747 1
+ 12202 17804
= 17819 17820
+ 12209 5
+ 17822 1
+ 12209 8
= 17823 17824
all 17825
spec 23 17729 2805
spec 17826 17740 17827
spec 17821 112 17828
subst 17756 17758 17734 17818 17829
refl 17752
law 17831
subst 17755 17751 17734 17830 17832
+ 17748 1
+ 5 17819
= 17834 17835
spec 23 1 2805
spec 22 17741 17837
spec 17836 112 17838
subst 17750 17752 17735 17833 17839
= 17712 13104
= 17711 1
+ 10965 263
+ 51 17843
* 13 17844
+ 5 17
+ 10957 440
+ 51 17847
* 17846 17848
= 17849 1
+ 17729 11494
+ 1 17851
+ 17852 17739
+ 12202 8851
+ 5 17854
+ 17855 17745
= 17856 1
+ 17851 17739
+ 1 17858
+ 17854 17745
+ 5 17860
= 17861 8
+ 17854 1
+ 12202 17768
= 17863 17864
spec 17826 11494 17827
spec 17865 17739 17866
refl 17859
law 17868
subst 17862 17858 17741 17867 17869
+ 17855 1
+ 5 17863
= 17871 17872
spec 22 17851 17837
spec 17873 17739 17874
subst 17857 17859 17742 17870 17875
* 1 17844
* 5 17844
+ 17877 17878
* 5 17848
* 17 17848
+ 17880 17881
= 17882 1
+ 17852 17878
+ 17855 17881
= 17885 17871
= 17881 1
* 5 17843
+ 7926 17888
* 17 51
* 17 17847
+ 17890 17891
= 17892 1
+ 5 17888
+ 17 17891
= 17895 25
+ 10957 1
* 17 17897
+ 10986 70
= 17898 17899
spec 12150 10965 12151
spec 17900 263 17901
refl 17894
law 17903
subst 17896 17888 17738 17902 17904
+ 1 17891
= 17892 17906
spec 53 5 2805
refl 17889
law 17909
subst 17907 7926 5 17908 17910
subst 17893 17894 17739 17905 17911
* 17 231
+ 17890 70
= 17913 17914
spec 12150 51 12151
spec 17915 17843 17916
subst 17887 17889 17739 17912 17917
refl 17884
law 17919
subst 17886 17878 17739 17918 17920
+ 1 17881
= 17882 17922
= 17880 1
* 1 17843
+ 52 17925
* 5 17847
+ 7926 17927
= 17928 1
+ 1 17925
+ 5 17927
= 17931 8
* 5 17897
+ 12202 59
= 17933 17934
spec 74 1 2805
spec 73 10965 17936
spec 17935 263 17937
refl 17930
law 17939
subst 17932 17925 17851 17938 17940
+ 1 17927
= 17928 17942
refl 17926
law 17944
subst 17943 52 1 7929 17945
subst 17929 17930 17852 17941 17946
* 5 231
+ 7926 59
= 17948 17949
spec 73 51 17936
spec 17950 17843 17951
subst 17924 17926 17852 17947 17952
refl 17879
law 17954
subst 17923 17877 17852 17953 17955
subst 17883 17884 17853 17921 17956
* 17846 1
+ 59 70
= 17958 17959
spec 80 1 2805
spec 79 5 17961
spec 17960 17844 17962
subst 17850 17879 17853 17957 17963
subst 17850 17853 17742 17876 17964
* 13 4343
* 17846 4442
= 17967 17958
= 4442 1
+ 17843 51
+ 17847 51
= 17971 1
+ 10965 10104
+ 10957 231
+ 51 17897
= 17974 17975
+ 10988 8
+ 10988 1
+ 5 17978
= 17977 17979
all 17980
spec 34 10965 2805
spec 17981 51 17982
spec 17976 263 17983
+ 10965 10133
+ 10957 9999
= 17986 17897
refl 17985
law 17988
subst 17987 10133 10104 10136 17989
+ 17847 1
+ 10957 1309
= 17991 17992
+ 10988 5
+ 17994 1
= 17995 17977
all 17996
spec 23 10965 2805
spec 17997 263 17998
spec 17993 51 17999
subst 17972 17985 17973 17990 18000
subst 17972 17973 17844 17984 18001
s 17843
= 1 17971
+ 17843 0
s 18005
+ 17847 0
s 18007
= 18008 193
add0 17843
law 18010
refl 18006
law 18012
subst 18009 18005 17843 18011 18013
addS 17843 0
law 18015
subst 17972 18006 18003 18014 18016
refl 17970
law 18018
subst 18004 17970 18003 18017 18019
= 4442 193
= 4441 1
+ 51 127
* 18023 263
* 10104 440
= 18025 1
+ 263 10965
spec 10134 10965 10135
+ 17408 10965
* 51 440
+ 18030 10957
+ 1 10957
= 18031 18032
spec 56 263 2805
refl 18029
law 18035
subst 18033 17408 263 18034 18036
= 12157 12159
spec 10391 127 10392
spec 18038 263 18039
subst 18026 18029 18027 18037 18040
subst 18026 18027 17843 18028 18041
= 4441 8103
= 273 1
+ 127 51
spec 12611 51 12612
= 1 10133
= 10133 1
s 7753
= 10140 193
add0 127
law 18051
refl 18049
law 18053
subst 18050 7753 127 18052 18054
addS 127 0
law 18056
subst 18048 18049 402 18055 18057
refl 18045
law 18059
subst 18047 18045 402 18058 18060
subst 18044 18045 18023 18046 18061
refl 4342
law 18063
subst 18043 402 18023 18062 18064
subst 18022 18024 17843 18042 18065
refl 4343
law 18067
subst 18021 4342 17843 18066 18068
subst 17969 18003 17970 18020 18069
subst 17969 17970 17844 18002 18070
refl 17966
law 18072
subst 17968 4343 17844 18071 18073
= 17711 4447
spec 17265 1 17266
refl 17707
law 18077
subst 18075 8 13 18076 18078
subst 17842 17966 17845 18074 18079
subst 17842 17845 17742 17965 18080
refl 17708
law 18082
subst 17841 17707 17742 18081 18083
subst 17737 17743 17735 17840 18084
subst 17736 17708 17735 18085 18083
+ 17732 17852
+ 8112 127
+ 10986 18088
+ 17 18089
+ 18090 17855
= 18091 1
+ 11494 17731
+ 17729 18093
+ 1 18094
+ 5 18095
+ 8851 18089
+ 12202 18097
+ 5 18098
+ 17 18099
= 18100 1
+ 5 18094
+ 1 18102
+ 17 18098
+ 5 18104
= 18105 8
= 18104 1
+ 5 18093
+ 17729 18108
+ 17 18097
+ 12202 18110
= 18111 17761
+ 17 17768
+ 8851 25
= 18113 18114
+ 5 113
= 17794 18116
all 18117
spec 34 5 2805
spec 18118 11494 18119
spec 18115 17731 18120
refl 18109
law 18122
subst 18112 18108 17733 18121 18123
+ 17 17761
+ 12202 25
= 18125 18126
spec 18118 17729 18119
spec 18127 18093 18128
subst 18107 18109 17734 18124 18129
refl 18103
law 18131
subst 18106 18102 17734 18130 18132
spec 18118 1 18119
spec 32 18094 18134
subst 18101 18103 17735 18133 18135
+ 17731 17852
+ 5 18137
+ 18089 17855
+ 17 18139
= 18140 25
= 18139 1
+ 11494 17730
+ 17729 18143
+ 1 18144
+ 10966 18145
+ 8851 18088
+ 12202 18147
+ 5 18148
+ 10986 18149
= 18150 1
+ 10966 18144
+ 1 18152
+ 10986 18148
+ 5 18154
= 18155 8
= 18154 1
+ 10966 18143
+ 17729 18158
+ 10986 18147
+ 12202 18160
= 18161 17761
+ 10986 17768
+ 10986 1
+ 8851 18164
= 18163 18165
+ 11123 1
+ 5 18167
= 17782 18168
all 18169
spec 34 10966 2805
spec 18170 11494 18171
spec 18166 17730 18172
refl 18159
law 18174
subst 18162 18158 18093 18173 18175
+ 10986 17761
+ 12202 18164
= 18177 18178
spec 18170 17729 18171
spec 18179 18143 18180
subst 18157 18159 18094 18176 18181
refl 18153
law 18183
subst 18156 18152 18094 18182 18184
+ 10986 8
+ 5 18164
= 18186 18187
spec 18170 1 18171
spec 18188 18144 18189
subst 18151 18153 18095 18185 18190
+ 17730 17852
+ 10966 18192
+ 18088 17855
+ 10986 18194
= 18195 18164
= 18194 1
+ 11494 112
+ 17729 18198
+ 1 18199
+ 8110 18200
+ 8851 127
+ 12202 18202
+ 5 18203
+ 8112 18204
= 18205 1
+ 8110 18199
+ 1 18207
+ 8112 18203
+ 5 18209
= 18210 8
= 18209 1
+ 8110 18198
+ 17729 18213
+ 8112 18202
+ 12202 18215
= 18216 17761
+ 8112 17768
+ 8851 17777
= 18218 18219
+ 10420 8
+ 5 10436
= 18221 18222
all 18223
spec 34 8110 2805
spec 18224 11494 18225
spec 18220 112 18226
refl 18214
law 18228
subst 18217 18213 18143 18227 18229
+ 8112 17761
+ 12202 17777
= 18231 18232
spec 18224 17729 18225
spec 18233 18198 18234
subst 18212 18214 18144 18230 18235
refl 18208
law 18237
subst 18211 18207 18144 18236 18238
+ 8112 8
+ 5 17777
= 18240 18241
spec 18224 1 18225
spec 18242 18199 18243
subst 18206 18208 18145 18239 18244
+ 112 17852
+ 8110 18246
+ 127 17855
+ 8112 18248
= 18249 17777
= 18248 1
+ 112 17851
+ 1 18252
+ 127 17854
+ 5 18254
= 18255 8
= 18254 1
+ 112 11494
+ 17729 18258
+ 127 8851
+ 12202 18260
= 18261 17761
= 128 13104
spec 15 112 2805
spec 18263 11494 18264
refl 18259
law 18266
subst 18262 18258 18198 18265 18267
+ 127 17761
+ 12202 128
= 18269 18270
+ 263 8
+ 5 299
= 18272 18273
all 18274
spec 34 112 2805
spec 18275 17729 18276
spec 18271 11494 18277
subst 18257 18259 18199 18268 18278
refl 18253
law 18280
subst 18256 18252 18199 18279 18281
+ 5 128
= 10464 18283
spec 18275 1 18276
spec 18284 17851 18285
subst 18251 18253 18200 18282 18286
refl 18247
law 18288
subst 18250 18246 18200 18287 18289
+ 18088 1
+ 8112 128
= 18291 18292
+ 10420 5
+ 18294 1
= 18295 18221
all 18296
spec 23 8110 2805
spec 18297 112 18298
spec 18293 17852 18299
subst 18197 18247 18201 18290 18300
subst 18197 18201 18145 18245 18301
refl 18193
law 18303
subst 18196 18192 18145 18302 18304
+ 18089 1
+ 10986 18291
= 18306 18307
spec 17784 17730 17785
spec 18308 17852 18309
subst 18142 18193 18146 18305 18310
subst 18142 18146 18095 18191 18311
refl 18138
law 18313
subst 18141 18137 18095 18312 18314
+ 18090 1
+ 17 18306
= 18316 18317
spec 17796 17731 17797
spec 18318 17852 18319
subst 18092 18138 18096 18315 18320
subst 18092 18096 17735 18136 18321
+ 17732 16593
+ 18090 17721
= 18324 18316
= 17721 1
* 17844 1
* 17848 5
= 18328 1
* 17843 1
+ 55 18330
* 17847 5
+ 237 18332
= 18333 1
+ 1 18330
+ 5 18332
= 18336 8
= 18332 1
* 10965 1
+ 18339 11502
* 10957 5
+ 18341 8859
= 18342 1
+ 17729 11502
+ 12202 8859
= 18345 17761
refl 18344
law 18347
subst 18346 11502 11494 11507 18348
= 18342 12166
= 18341 1
* 127 11494
* 263 8851
= 18353 1
* 11543 263
* 8110 1
* 5 11502
= 18356 18357
spec 85 127 11499
spec 18358 263 18359
* 11465 263
* 8123 440
= 18362 8103
= 11502 11494
spec 66 127 2805
spec 18364 1 18365
refl 18361
law 18367
subst 18363 11465 11543 18366 18368
= 1 18362
spec 11881 1 11882
spec 11449 263 18371
subst 18370 18361 18352 18372 18368
subst 18354 18361 18355 18369 18373
subst 18354 18355 17729 18360 18374
* 127 11502
* 263 8859
= 18377 11502
refl 18376
law 18379
subst 18378 11502 11494 11507 18380
spec 12376 1 12377
subst 18351 18376 18352 18381 18382
subst 18351 18352 17729 18375 18383
refl 18340
law 18385
subst 18350 18339 17729 18384 18386
subst 18343 18344 17851 18349 18387
* 17847 1
+ 12374 8076
= 18389 18390
* 17994 1
+ 12400 59
= 18392 18393
all 18394
spec 80 10965 2805
spec 18395 263 18396
spec 18391 1 18397
subst 18338 18340 17851 18388 18398
refl 18335
law 18400
subst 18337 18330 17851 18399 18401
+ 1 18332
= 18333 18403
refl 18331
law 18405
subst 18404 55 1 12168 18406
subst 18334 18335 17852 18402 18407
* 17848 1
+ 55 18389
= 18409 18410
spec 10391 17843 10392
spec 18411 1 18412
subst 18329 18331 17852 18408 18413
= 17721 64
subst 18415 4343 17844 18071 17724
subst 18326 18327 17852 18414 18416
refl 18323
law 18418
subst 18325 16593 17852 18417 18419
+ 1 17721
= 17727 18421
= 17718 1
= 17718 13104
= 17717 1
= 17717 70
refl 17714
law 18427
subst 18426 4343 17844 18071 18428
subst 18425 17878 17739 17918 18429
refl 17715
law 18431
subst 18424 17714 17739 18430 18432
subst 18423 17764 17732 17800 18433
+ 17715 16593
refl 18435
law 18436
subst 18422 17715 17732 18434 18437
subst 17728 18323 18087 18420 18438
subst 17728 18087 17735 18322 18439
subst 17728 17735 17708 18086 18440
subst 17720 16593 17 17726 18441
subst 17713 17715 440 17716 18442
mp 17709 17710 18443
intro 18444
mp 17706 2805 18445
intro 18446
gen 18447
mp 17701 2805 18448
intro 18449
dne 18450
mp 17698 2805 18451
intro 18452
gen 18453
mp 268 17693 18454
intro 18455
dne 18456
mp 910 17687 18457
intro 18458
intro 18459
intro 18460
gen 18461
gen 18462
gen 18463
gen 18464
gen 18465
mp 920 17680 18466
intro 18467
+ 12805 17
* 1091 18469
+ 112 18470
= 18471 1
* 1 8095
* 112 112
* 17 18474
* 1 18475
+ 17 8095
+ 5 18477
+ 18476 18478
+ 18473 18479
+ 10953 18480
+ 64 18481
* 5 18469
+ 18483 112
* 18484 402
+ 18485 17
= 1 18486
= 18486 1
+ 18476 18477
+ 18473 18489
+ 10953 18490
+ 64 18491
+ 18492 5
* 112 127
* 5 18494
* 127 127
* 112 18496
* 5 18497
+ 112 18494
+ 18498 18499
+ 18495 18500
+ 10999 18501
+ 8093 18502
+ 18503 17
= 18504 1
+ 18491 5
+ 64 18506
+ 18502 17
+ 8093 18508
= 18509 11718
= 18508 1
+ 18490 5
+ 10953 18512
+ 18501 17
+ 10999 18514
= 18515 11028
= 18514 1
+ 18489 5
+ 18473 18518
+ 18500 17
+ 18495 18520
+ 18495 1
= 18521 18522
= 18520 1
+ 18477 5
+ 18476 18525
+ 18499 17
+ 18498 18527
+ 18498 1
= 18528 18529
= 18527 1
+ 5 8095
+ 17 18532
+ 112 25
+ 17 113
= 18534 18535
all 18284
spec 34 17 2805
spec 18537 5 18538
spec 18536 8095 18539
+ 17 11696
+ 18494 17
+ 112 18542
= 18543 113
+ 18494 1
+ 1 18494
= 18545 18546
spec 15 8095 2805
spec 18547 5 18548
refl 18541
law 18550
subst 18544 11696 18532 18549 18551
+ 18499 1
+ 112 18545
= 18553 18554
spec 10466 8095 10467
spec 18555 5 18556
subst 18531 18541 18533 18552 18557
subst 18531 18533 18478 18540 18558
refl 18526
law 18560
subst 18530 18525 18478 18559 18561
+ 18500 1
+ 18498 18553
= 18563 18564
* 263 263
* 127 18566
* 17 18567
+ 18568 5
+ 18569 1
+ 18568 8
= 18570 18571
all 18572
spec 23 18476 2805
spec 18573 18477 18574
spec 18565 5 18575
subst 18524 18526 18479 18562 18576
refl 18519
law 18578
subst 18523 18518 18479 18577 18579
+ 18501 1
+ 18495 18563
= 18581 18582
* 17 10965
+ 18584 5
+ 18585 1
+ 18584 8
= 18586 18587
all 18588
spec 23 18473 2805
spec 18589 18489 18590
spec 18583 5 18591
subst 18517 18519 18480 18580 18592
refl 18513
law 18594
subst 18516 18512 18480 18593 18595
+ 18502 1
+ 10999 18581
= 18597 18598
spec 11404 18490 11405
spec 18599 5 18600
subst 18511 18513 18481 18596 18601
refl 18507
law 18603
subst 18510 18506 18481 18602 18604
+ 18503 1
+ 8093 18597
= 18606 18607
spec 12631 18491 12632
spec 18608 5 18609
subst 18505 18507 18482 18605 18610
= 18486 42
= 18485 1
+ 18473 17
+ 64 18614
+ 51 112
* 18615 18616
+ 18495 112
+ 8093 18618
* 18619 18023
= 18620 1
+ 64 10953
+ 18622 18490
+ 8093 10999
+ 18624 1
+ 8093 11028
= 18625 18626
spec 12631 10953 12632
spec 18627 18490 18628
* 64 18616
* 18614 18616
+ 18630 18631
* 8093 18023
* 18618 18023
+ 18633 18634
= 18635 1
+ 18622 18631
+ 18624 18634
= 18638 18625
= 18634 1
+ 18473 18476
+ 18641 18477
+ 18495 18498
+ 18643 1
+ 18495 18529
= 18644 18645
spec 18589 18476 18590
spec 18646 18477 18647
* 18473 18616
* 17 18616
+ 18649 18650
* 18495 18023
* 112 18023
+ 18652 18653
= 18654 1
+ 18641 18650
+ 18643 18653
= 18657 18644
= 18653 1
+ 17890 8095
* 112 51
+ 18661 18494
= 18662 18546
spec 53 17 2805
refl 18660
law 18665
subst 18663 17890 17 18664 18666
* 112 231
+ 18661 739
= 18668 18669
* 127 8
* 127 5
+ 18672 11465
= 18671 18673
all 18674
spec 74 17 2805
spec 18675 51 18676
spec 18670 112 18677
subst 18659 18660 18477 18667 18678
refl 18656
law 18680
subst 18658 18650 18477 18679 18681
+ 1 18653
= 18654 18683
= 18652 1
* 18473 51
* 18473 112
+ 18686 18687
* 18495 51
* 18495 127
+ 18689 18690
= 18691 1
+ 18473 18687
+ 18495 18690
= 18694 18522
= 18690 1
* 8095 112
* 1 18697
* 18494 127
* 5 18699
= 18700 59
* 18494 1
* 112 11465
= 18702 18703
* 18672 1
* 127 59
= 18705 18706
all 18707
spec 86 17 2805
spec 18708 112 18709
spec 18704 112 18710
refl 18698
law 18712
subst 18701 18697 18475 18711 18713
* 18495 1
* 5 18702
= 18715 18716
spec 85 8095 11499
spec 18717 112 18718
subst 18696 18698 18476 18714 18719
refl 18693
law 18721
subst 18695 18687 18476 18720 18722
+ 1 18690
= 18691 18724
spec 53 18473 2805
refl 18688
law 18727
subst 18725 18686 18473 18726 18728
subst 18692 18693 18641 18723 18729
* 18495 231
+ 18689 18715
= 18731 18732
* 18584 8
* 18584 5
* 18584 1
+ 18735 18736
= 18734 18737
all 18738
spec 74 18473 2805
spec 18739 51 18740
spec 18733 112 18741
subst 18685 18688 18641 18730 18742
refl 18651
law 18744
subst 18684 18649 18641 18743 18745
subst 18655 18656 18642 18682 18746
* 18618 1
+ 18715 739
= 18748 18749
* 18585 1
+ 18736 59
= 18751 18752
all 18753
spec 80 18473 2805
spec 18754 17 18755
spec 18750 18616 18756
subst 18640 18651 18642 18747 18757
subst 18640 18642 18490 18648 18758
refl 18637
law 18760
subst 18639 18631 18490 18759 18761
+ 1 18634
= 18635 18763
= 18633 1
* 64 51
+ 18766 11643
* 8093 51
+ 18768 11646
= 18769 1
+ 64 11643
+ 8093 11646
= 18772 11718
refl 18771
law 18774
subst 18773 11643 10953 11688 18775
+ 1 11646
= 18769 18777
spec 53 64 2805
refl 18767
law 18780
subst 18778 18766 64 18779 18781
subst 18770 18771 18622 18776 18782
* 8093 231
+ 18768 11684
= 18784 18785
spec 12591 51 12592
spec 18786 112 18787
subst 18765 18767 18622 18783 18788
refl 18632
law 18790
subst 18764 18630 18622 18789 18791
subst 18636 18637 18623 18762 18792
* 18619 1
+ 11684 18748
= 18794 18795
spec 11700 18614 11701
spec 18796 18616 18797
subst 18621 18632 18623 18793 18798
subst 18621 18623 18492 18629 18799
* 18615 256
* 18619 402
= 18802 18794
= 402 1
+ 112 51
spec 18263 51 18264
= 1 18045
= 18045 1
s 7684
= 18049 193
add0 112
law 18811
refl 18809
law 18813
subst 18810 7684 112 18812 18814
addS 112 0
law 18816
subst 18808 18809 256 18815 18817
refl 18805
law 18819
subst 18807 18805 256 18818 18820
subst 18804 18805 18616 18806 18821
refl 18801
law 18823
subst 18803 256 18616 18822 18824
* 1 402
= 18485 18826
= 18484 1
+ 64 18473
+ 18829 17
+ 8093 18495
+ 18831 1
+ 8093 18522
= 18832 18833
spec 12631 18473 12632
spec 18834 17 18835
= 18484 15757
= 18483 1
* 1 18532
* 5 25
+ 8093 59
= 18840 18841
spec 73 5 17936
spec 18842 8095 18843
= 18483 59
= 18469 1
= 18469 42
= 11465 11543
spec 66 112 2805
spec 18848 17 18849
refl 889
law 18851
subst 18847 795 8095 18850 18852
subst 18846 11696 18532 18549 18853
refl 892
law 18855
subst 18845 889 18532 18854 18856
subst 18838 18839 18829 18844 18857
refl 893
law 18859
subst 18837 892 18829 18858 18860
subst 18828 18830 18615 18836 18861
refl 894
law 18863
subst 18827 893 18615 18862 18864
subst 18613 18801 18617 18825 18865
subst 18613 18617 18492 18800 18866
refl 895
law 18868
subst 18612 894 18492 18867 18869
subst 18488 18493 18482 18611 18870
subst 18487 895 18482 18871 18869
+ 18476 18532
+ 18473 18873
+ 10953 18874
+ 64 18875
+ 17 18876
+ 17 18494
+ 18498 18878
+ 18495 18879
+ 10999 18880
+ 8093 18881
+ 112 18882
= 18883 1
+ 17 18875
+ 64 18885
+ 112 18881
+ 8093 18887
= 18888 11718
= 18887 1
+ 17 18874
+ 10953 18891
+ 112 18880
+ 10999 18893
= 18894 11028
= 18893 1
+ 17 18873
+ 18473 18897
+ 112 18879
+ 18495 18899
= 18900 18522
= 18899 1
+ 18476 18533
+ 112 18878
+ 18498 18904
= 18905 18529
refl 18903
law 18907
subst 18906 18533 18478 18540 18908
+ 112 18529
+ 18498 113
= 18910 18911
spec 18537 18476 18538
spec 18912 18532 18913
subst 18902 18903 18479 18909 18914
refl 18898
law 18916
subst 18901 18897 18479 18915 18917
+ 112 18522
+ 18495 113
= 18919 18920
spec 18537 18473 18538
spec 18921 18873 18922
subst 18896 18898 18480 18918 18923
refl 18892
law 18925
subst 18895 18891 18480 18924 18926
+ 112 11028
+ 10999 113
= 18928 18929
spec 18537 10953 18538
spec 18930 18874 18931
subst 18890 18892 18481 18927 18932
refl 18886
law 18934
subst 18889 18885 18481 18933 18935
+ 112 11718
+ 8093 113
= 18937 18938
spec 18537 64 18538
spec 18939 18875 18940
subst 18884 18886 18482 18936 18941
= 18471 113
= 18470 1
+ 1 8127
+ 51 18945
* 18946 18532
+ 5 10963
+ 51 18948
* 18949 18878
= 18950 1
+ 10953 18641
+ 64 18952
+ 18532 18953
+ 10999 18643
+ 8093 18955
+ 18878 18956
= 18957 1
+ 18476 8095
+ 18473 18959
+ 10953 18960
+ 64 18961
+ 5 18962
+ 18498 18494
+ 18495 18964
+ 10999 18965
+ 8093 18966
+ 17 18967
= 18968 1
+ 5 18961
+ 64 18970
+ 17 18966
+ 8093 18972
= 18973 11718
= 18972 1
+ 5 18960
+ 10953 18976
+ 17 18965
+ 10999 18978
= 18979 11028
= 18978 1
+ 5 18959
+ 18473 18982
+ 17 18964
+ 18495 18984
= 18985 18522
+ 17 18529
+ 18498 25
= 18987 18988
spec 18118 18476 18119
spec 18989 8095 18990
refl 18983
law 18992
subst 18986 18982 18873 18991 18993
+ 17 18522
+ 18495 25
= 18995 18996
spec 18118 18473 18119
spec 18997 18959 18998
subst 18981 18983 18874 18994 18999
refl 18977
law 19001
subst 18980 18976 18874 19000 19002
+ 17 11028
+ 10999 25
= 19004 19005
spec 18118 10953 18119
spec 19006 18960 19007
subst 18975 18977 18875 19003 19008
refl 18971
law 19010
subst 18974 18970 18875 19009 19011
+ 17 11718
+ 8093 25
= 19013 19014
spec 18118 64 18119
spec 19015 18961 19016
subst 18969 18971 18876 19012 19017
+ 8095 18953
+ 5 19019
+ 18494 18956
+ 17 19021
= 19022 25
= 19021 1
+ 8095 18952
+ 64 19025
+ 18494 18955
+ 8093 19027
= 19028 11718
= 19027 1
+ 8095 18641
+ 10953 19031
+ 18494 18643
+ 10999 19033
= 19034 11028
= 19033 1
+ 8095 18476
+ 18473 19037
+ 18494 18498
+ 18495 19039
= 19040 18522
spec 18547 18476 18548
refl 19038
law 19043
subst 19041 19037 18959 19042 19044
+ 18494 18522
+ 18495 18545
= 19046 19047
+ 10965 8
+ 10965 1
+ 5 19050
= 19049 19051
all 19052
spec 34 8095 2805
spec 19053 18473 19054
spec 19048 18476 19055
subst 19036 19038 18960 19045 19056
refl 19032
law 19058
subst 19035 19031 18960 19057 19059
+ 18494 11028
+ 10999 18545
= 19061 19062
spec 19053 10953 19054
spec 19063 18641 19064
subst 19030 19032 18961 19060 19065
refl 19026
law 19067
subst 19029 19025 18961 19066 19068
+ 18494 11718
+ 8093 18545
= 19070 19071
spec 19053 64 19054
spec 19072 18952 19073
subst 19024 19026 18962 19069 19074
refl 19020
law 19076
subst 19023 19019 18962 19075 19077
+ 18878 1
+ 17 18545
= 19079 19080
spec 17796 8095 17797
spec 19081 18953 19082
subst 18958 19020 18963 19078 19083
subst 18958 18963 18876 19018 19084
* 51 18532
* 18945 18532
+ 19086 19087
* 51 18878
* 18948 18878
+ 19089 19090
= 19091 1
+ 18532 19087
+ 18878 19090
= 19094 19079
= 19090 1
+ 10953 18476
+ 18829 19097
+ 10999 18498
+ 18831 19099
= 19100 1
+ 18473 19097
+ 64 19102
+ 18495 19099
+ 8093 19104
= 19105 11718
+ 18495 11028
+ 10999 18522
= 19107 19108
+ 18584 1
+ 5 19110
= 18587 19111
all 19112
spec 34 18473 2805
spec 19113 10953 19114
spec 19109 18476 19115
refl 19103
law 19117
subst 19106 19102 18952 19116 19118
spec 18834 19097 18835
subst 19101 19103 18953 19119 19120
* 8127 18532
+ 18839 19122
* 5 18878
* 10963 18878
+ 19124 19125
= 19126 1
+ 18829 19122
+ 18831 19125
= 19129 18832
= 19125 1
* 8127 5
* 8127 8095
+ 19132 19133
* 10963 17
* 10963 18494
+ 19135 19136
= 19137 1
+ 10953 19133
+ 10999 19136
= 19140 11028
= 19136 1
* 112 8095
* 1 19143
* 127 18494
* 5 19145
= 19146 59
= 19145 1
* 795 112
* 12805 127
= 19150 11543
refl 19149
law 19152
subst 19151 795 8095 18850 19153
= 1 19150
* 12805 1
* 127 739
= 19156 19157
spec 11450 17 11451
spec 19158 112 19159
subst 19155 19149 19143 19160 19153
subst 19148 19149 18697 19154 19161
subst 19148 18697 18475 18711 19162
refl 19144
law 19164
subst 19147 19143 18475 19163 19165
* 10963 1
* 5 11465
= 19167 19168
spec 85 112 11499
spec 19169 8095 19170
subst 19142 19144 18476 19166 19171
refl 19139
law 19173
subst 19141 19133 18476 19172 19174
+ 1 19136
= 19137 19176
= 19135 1
* 1 148
* 5 146
= 19180 59
spec 18848 5 18849
refl 19179
law 19183
subst 19181 148 10952 19182 19184
spec 19169 5 19170
subst 19178 19179 10953 19185 19186
refl 19134
law 19188
subst 19177 19132 10953 19187 19189
subst 19138 19139 19097 19175 19190
* 10963 25
+ 19135 19167
= 19192 19193
* 8088 8
* 8088 5
* 8088 1
+ 19196 19197
= 19195 19198
all 19199
spec 74 8127 2805
spec 19200 5 19201
spec 19194 8095 19202
subst 19131 19134 19097 19191 19203
refl 19128
law 19205
subst 19130 19122 19097 19204 19206
+ 1 19125
= 19126 19208
refl 19123
law 19210
subst 19209 18839 18829 18844 19211
subst 19127 19128 19098 19207 19212
* 18948 1
+ 59 19167
= 19214 19215
spec 79 8127 17961
spec 19216 18532 19217
subst 19096 19123 19098 19213 19218
subst 19096 19098 18953 19121 19219
refl 19093
law 19221
subst 19095 19087 18953 19220 19222
+ 1 19090
= 19091 19224
= 19089 1
* 51 8095
+ 237 19227
* 51 18494
+ 4226 19229
= 19230 1
+ 5 19227
+ 17 19229
= 19233 25
spec 56 8095 2805
refl 19232
law 19236
subst 19234 19227 8095 19235 19237
+ 1 19229
= 19230 19239
refl 19228
law 19241
subst 19240 237 5 11787 19242
subst 19231 19232 18532 19238 19243
* 51 25
+ 4226 55
= 19245 19246
spec 11620 5 11621
spec 19247 8095 19248
subst 19226 19228 18532 19244 19249
refl 19088
law 19251
subst 19225 19086 18532 19250 19252
subst 19092 19093 18954 19223 19253
* 18949 1
+ 55 19214
= 19255 19256
spec 10391 18945 10392
spec 19257 18532 19258
subst 18951 19088 18954 19254 19259
subst 18951 18954 18876 19085 19260
* 18946 889
* 18949 18469
= 19263 19255
refl 19262
law 19265
subst 19264 889 18532 18854 19266
* 1 18469
= 18470 19268
= 1091 1
+ 18945 51
+ 18948 51
= 19272 1
+ 51 8127
+ 1 19274
+ 5 231
= 19276 10031
spec 34 1 2805
spec 33 51 19278
spec 19277 8127 19279
+ 8127 51
+ 1 19281
+ 10963 51
+ 5 19283
= 19284 8
+ 10963 1
+ 1 10963
= 19286 19287
spec 15 8127 2805
spec 19288 51 19289
refl 19282
law 19291
subst 19285 19281 19274 19290 19292
+ 18948 1
+ 5 19286
= 19294 19295
spec 22 8127 17837
spec 19296 51 19297
subst 19273 19282 19275 19293 19298
subst 19273 19275 18946 19280 19299
s 18945
= 1 19272
+ 18945 0
s 19303
+ 18948 0
s 19305
= 19306 193
add0 18945
law 19308
refl 19304
law 19310
subst 19307 19303 18945 19309 19311
addS 18945 0
law 19313
subst 19273 19304 19301 19312 19314
refl 19271
law 19316
subst 19302 19271 19301 19315 19317
= 1091 193
= 994 1
* 18616 1
* 18023 5
= 19322 1
+ 55 739
+ 237 18672
= 19325 1
+ 1 739
+ 5 18672
= 19328 8
spec 18848 1 18849
refl 19327
law 19331
subst 19329 739 8127 19330 19332
+ 1 18672
= 19325 19334
refl 19324
law 19336
subst 19335 55 1 12168 19337
subst 19326 19327 18945 19333 19338
* 18023 1
+ 55 11465
= 19340 19341
spec 10391 112 10392
spec 19342 1 19343
subst 19323 19324 18945 19339 19344
= 994 64
refl 563
law 19347
subst 19346 256 18616 18822 19348
subst 19320 19321 18945 19345 19349
refl 888
law 19351
subst 19319 563 18945 19350 19352
subst 19270 19301 19271 19318 19353
subst 19270 19271 18946 19300 19354
refl 890
law 19356
subst 19269 888 18946 19355 19357
subst 18944 19262 18947 19267 19358
subst 18944 18947 18876 19261 19359
refl 891
law 19361
subst 18943 890 18876 19360 19362
subst 18472 18877 18482 18942 19363
subst 18472 18482 895 18872 19364
gen 19365
gen 19366
gen 19367
gen 19368
mp 900 18468 19369
intro 19370
imp 869 17292
all 19372
imp 19373 89
all 19374
imp 19375 89
imp 204 19376
all 19377
spec 19377 1 2805
spec 92 1 2805
mp 92 19379 19380
intro 19381
imp 562 17292
all 19383
imp 19384 89
all 19385
imp 19386 89
imp 825 19387
imp 19377 19388
all 19389
imp 255 878
all 19391
imp 19392 89
all 19393
imp 19394 89
imp 97 19395
ind 19377
* 6 112
s 19398
* 19399 1
* 327 0
s 19401
= 19400 19402
imp 19403 89
all 19404
imp 19405 89
imp 255 19406
all 19407
spec 19393 0 2805
spec 181 1 2805
imp 97 186
imp 707 19411
imp 108 13638
imp 1915 19413
all 19414
spec 125 193 2805
spec 19415 0 19416
spec 19412 1 19417
mp 255 19418 2805
mp 97 19419 5634
mp 180 19410 19420
intro 19421
dne 19422
intro 19423
gen 19424
mp 19408 19409 19425
intro 19426
intro 19427
mp 19396 19397 19428
spec 16556 5 16557
mp 102 19430 16559
mp 825 19431 2805
mp 204 2805 19432
* 4442 17
s 19434
= 17302 19435
imp 19436 89
all 19437
imp 19438 89
imp 7490 19439
all 19440
imp 19441 89
all 19442
imp 19443 89
* 830 5
= 19445 17492
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
all 19450
* 944 5
= 19452 17503
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 7447 19459
imp 7279 19460
imp 16073 19461
imp 16066 19462
imp 15642 16115
imp 730 19464
all 19465
* 1110 5
s 17528
= 19467 19468
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 825 19475
imp 5373 19476
imp 19466 19477
imp 16111 19478
all 19479
= 231 642
imp 19481 89
all 19482
imp 19483 89
= 59 291
imp 19485 89
all 19486
imp 19487 89
imp 810 19488
imp 730 19489
all 19490
* 1142 5
* 15366 1
s 19493
= 19492 19494
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 825 19501
imp 821 19502
imp 19491 19503
imp 19484 19504
all 19505
all 19506
spec 846 112 2805
spec 19507 17 19508
spec 19480 17 19509
spec 19463 5 19510
mp 806 19511 2805
mp 817 19512 2805
spec 92 17 2805
mp 7223 19513 19514
mp 1163 19515 2805
* 17620 17
s 19517
= 17648 19518
imp 19519 89
all 19520
imp 19521 89
imp 2663 19522
all 19523
imp 19524 89
all 19525
imp 19526 89
* 16309 1
* 16340 17
s 19529
= 19528 19530
imp 19531 89
all 19532
imp 19533 89
imp 2511 19534
all 19535
imp 19536 89
all 19537
imp 19538 89
* 127 19518
+ 19540 17
* 17620 19541
s 19542
= 17648 19543
imp 19544 89
all 19545
imp 19546 89
imp 2663 19547
all 19548
* 17 17492
+ 19550 1
spec 19537 19551 2805
* 1142 1
= 19553 5
imp 19554 89
all 19555
imp 19556 89
s 17721
* 17350 19558
* 112 19558
+ 19560 5
* 4442 19561
s 19562
= 1 19543
* 17620 1
s 19565
* 127 19566
+ 19567 1
* 17620 19568
s 19569
* 17622 19566
= 19570 19571
* 16340 1
s 19573
* 5 19574
+ 19575 1
* 16340 19576
s 19577
* 16340 5
s 19579
* 19580 19574
= 19578 19581
all 19582
spec 857 4442 2805
spec 19583 112 19584
spec 19572 5 19585
refl 19563
law 19587
subst 19564 19563 19559 19586 19588
imp 5991 89
* 17622 19518
= 17648 19591
imp 19592 89
all 19593
imp 19594 89
* 16340 263
s 19596
= 19553 19597
imp 19598 89
all 19599
imp 19600 89
* 19597 5
= 19553 19602
imp 19603 89
all 19604
imp 19605 89
imp 19601 19606
= 17572 17
imp 19608 89
all 19609
imp 19610 89
= 17572 69
imp 19612 89
all 19613
imp 19614 89
imp 19611 19615
all 19616
* 193 440
s 19618
spec 750 19619 2805
spec 19617 17350 19620
spec 19607 19558 19621
= 19528 19597
imp 19623 89
all 19624
imp 19625 89
imp 2288 19626
spec 19627 1 2805
spec 209 127 4738
spec 752 127 4740
mp 2663 19630 2805
mp 6594 19629 19631
mp 19590 19632 2805
mp 2537 19628 19633
mp 17652 19622 19634
mp 19595 2805 19635
intro 19636
* 16340 112
s 19638
* 19597 19639
= 19528 19640
imp 19641 89
all 19642
imp 19643 89
subst 4788 1 127 2805 4790
* 3200 1
= 19646 5
imp 19647 89
all 19648
imp 19649 89
* 19558 17350
= 1 19591
* 17622 1
* 1 17622
= 19653 19654
spec 66 17350 2805
spec 19655 19558 19656
refl 19559
law 19658
subst 19652 19559 19651 19657 19659
* 2410 1
= 19661 19518
imp 19662 89
all 19663
imp 19664 89
= 19646 19639
imp 19666 89
all 19667
imp 19668 89
* 19639 5
= 19646 19670
imp 19671 89
all 19672
imp 19673 89
imp 19669 19674
* 3401 1
= 19676 17
imp 19677 89
all 19678
imp 19679 89
= 19676 69
imp 19681 89
all 19682
imp 19683 89
imp 19680 19684
all 19685
spec 750 2228 2805
spec 19686 19558 19687
spec 19675 17350 19688
* 2228 17
= 19690 19558
spec 19663 17 2805
mp 19691 19692 2805
intro 19693
mp 19665 19689 19694
subst 19650 19651 19559 19660 19695
subst 19644 127 1 19645 19696
mp 19595 2805 19697
intro 19698
mp 19590 19637 19699
intro 19700
dne 19701
subst 19557 19559 19563 19589 19702
intro 19703
gen 19704
mp 19549 19552 19705
intro 19706
mp 19539 2805 19707
intro 19708
gen 19709
mp 19448 2805 19710
intro 19711
dne 19712
mp 19527 2805 19713
intro 19714
gen 19715
mp 19451 19516 19716
intro 19717
dne 19718
mp 19444 2805 19719
intro 19720
gen 19721
mp 19375 19433 19722
intro 19723
dne 19724
intro 19725
intro 19726
gen 19727
mp 19390 19429 19728
mp 19378 19382 19729
intro 19730
intro 19731
gen 19732
gen 19733
mp 887 19371 19734
intro 19735
s 148
* 17 19737
+ 19738 5
* 112 19739
s 19740
= 19741 1
* 17 17
* 5 19743
* 1 19744
+ 11729 8093
+ 19745 19746
+ 51 19747
s 795
* 19749 19737
= 1 19750
= 19750 1
+ 51 8093
+ 51 11729
* 19753 19754
+ 51 8095
+ 51 10952
* 19756 19757
= 19758 1
+ 19745 8093
+ 19754 19760
* 5 18475
+ 19762 8095
+ 19757 19763
= 19764 1
+ 11729 19760
+ 51 19766
+ 10952 19763
+ 51 19768
= 19769 231
+ 19762 1
+ 10952 19771
+ 10952 1
+ 19762 19773
= 19772 19774
+ 10998 8
+ 10998 1
+ 5 19777
= 19776 19778
all 19779
spec 34 11729 2805
spec 19780 19745 19781
spec 19775 8093 19782
refl 19767
law 19784
subst 19770 19766 19747 19783 19785
+ 19757 1
+ 51 19773
= 19787 19788
spec 10033 11729 10034
spec 19789 19760 19790
subst 19765 19767 19748 19786 19791
* 51 19754
* 8093 19754
+ 19793 19794
* 51 19757
* 8095 19757
+ 19796 19797
= 19798 1
+ 19754 19794
+ 19757 19797
= 19801 19787
= 19797 1
+ 8093 19745
+ 8095 1
+ 1 8095
= 19805 19806
spec 15 8093 2805
spec 19807 19745 19808
* 8093 11729
+ 18768 19810
* 8095 51
* 8095 10952
+ 19812 19813
= 19814 1
+ 8093 19810
+ 8095 19813
= 19817 19805
= 19813 1
* 1 19743
* 5 19820
* 5 18474
* 17 19822
= 19823 1
* 64 19743
spec 11686 19743 11687
* 59 19743
* 69 18474
* 1 18474
= 19828 19829
refl 19827
law 19831
subst 19830 59 64 11732 19832
= 1 19828
spec 84 19743 11737
subst 19834 19827 19821 19835 19832
subst 19824 19827 19825 19833 19836
subst 19824 19825 19745 19826 19837
* 17 11729
* 5 19839
* 112 10952
* 17 19841
= 19842 70
= 19841 1
* 11729 17
* 10952 1
* 5 739
= 19846 19847
spec 85 17 11499
spec 19848 17 19849
* 70 17
* 148 112
= 19852 8127
spec 8150 1 8151
refl 19851
law 19855
subst 19853 70 11729 19854 19856
= 1 19852
spec 18708 1 18709
spec 8118 17 19859
subst 19858 19851 19839 19860 19856
subst 19844 19851 19845 19857 19861
subst 19844 19845 19820 19850 19862
refl 19840
law 19864
subst 19843 19839 19820 19863 19865
spec 8161 11729 8162
subst 19819 19840 19821 19866 19867
subst 19819 19821 19745 19838 19868
refl 19816
law 19870
subst 19818 19810 19745 19869 19871
+ 1 19813
= 19814 19873
spec 53 8093 2805
refl 19811
law 19876
subst 19874 18768 8093 19875 19877
subst 19815 19816 19804 19872 19878
* 8095 231
+ 19812 8159
= 19880 19881
* 18494 8
* 18494 5
+ 19884 18702
= 19883 19885
all 19886
spec 74 8093 2805
spec 19887 51 19888
spec 19882 11729 19889
subst 19803 19811 19804 19879 19890
subst 19803 19804 19760 19809 19891
refl 19800
law 19893
subst 19802 19794 19760 19892 19894
+ 1 19797
= 19798 19896
= 19796 1
* 51 51
* 51 11729
+ 19899 19900
* 51 10952
+ 19899 19902
= 19903 1
+ 51 19900
+ 51 19902
= 19906 231
spec 56 11729 2805
refl 19905
law 19909
subst 19907 19900 11729 19908 19910
+ 1 19902
= 19903 19912
spec 56 51 2805
refl 19901
law 19915
subst 19913 19899 51 19914 19916
subst 19904 19905 19754 19911 19917
* 51 231
+ 19899 55
= 19919 19920
spec 11620 51 11621
spec 19921 11729 19922
subst 19898 19901 19754 19918 19923
refl 19795
law 19925
subst 19897 19793 19754 19924 19926
subst 19799 19800 19761 19895 19927
* 19756 1
+ 55 8159
= 19929 19930
spec 10391 8093 10392
spec 19931 19754 19932
subst 19759 19795 19761 19928 19933
subst 19759 19761 19748 19792 19934
* 19753 848
* 19756 19737
= 19937 19929
= 19737 1
+ 11729 51
+ 1 10952
= 19773 19941
spec 15 11729 2805
spec 19942 51 19943
s 11729
+ 10952 51
= 1 19946
= 19946 1
+ 11729 0
s 19949
+ 10952 0
s 19951
= 19952 193
add0 11729
law 19954
refl 19950
law 19956
subst 19953 19949 11729 19955 19957
addS 11729 0
law 19959
subst 19948 19950 19945 19958 19960
refl 19940
law 19962
subst 19947 19940 19945 19961 19963
= 19737 193
refl 848
law 19966
subst 19965 70 11729 19854 19967
subst 19939 19945 19940 19964 19968
subst 19939 19940 19754 19944 19969
refl 19936
law 19971
subst 19938 848 19754 19970 19972
* 1 19737
= 19750 19974
= 19749 1
+ 8093 51
spec 19807 51 19808
s 8093
+ 8095 51
= 1 19980
= 19980 1
+ 8093 0
s 19983
+ 8095 0
s 19985
= 19986 193
add0 8093
law 19988
refl 19984
law 19990
subst 19987 19983 8093 19989 19991
addS 8093 0
law 19993
subst 19982 19984 19979 19992 19994
refl 19977
law 19996
subst 19981 19977 19979 19995 19997
= 19749 193
refl 853
law 20000
subst 19999 69 8093 8152 20001
subst 19976 19979 19977 19998 20002
subst 19976 19977 19753 19978 20003
refl 854
law 20005
subst 19975 853 19753 20004 20006
subst 19752 19936 19755 19973 20007
subst 19752 19755 19748 19935 20008
subst 19751 854 19748 20009 20006
+ 19747 51
+ 10952 8095
+ 19762 20012
+ 20013 51
= 20014 1
+ 51 19746
+ 19745 20016
+ 19762 231
+ 51 19771
= 20018 20019
* 17 18497
+ 20021 8
+ 20021 1
+ 5 20023
= 20022 20024
all 20025
spec 34 19745 2805
spec 20026 51 20027
spec 20020 19746 20028
+ 19746 51
+ 19745 20030
+ 20012 51
+ 19762 20032
= 20033 19771
= 20032 1
+ 11729 19753
+ 10952 231
= 20037 19788
spec 19780 51 19781
spec 20038 8093 20039
+ 11729 19977
+ 10952 19980
= 20042 19773
refl 20041
law 20044
subst 20043 19977 19753 19978 20045
+ 20012 1
+ 10952 19805
= 20047 20048
+ 10998 5
+ 20050 1
= 20051 19776
all 20052
spec 23 11729 2805
spec 20053 8093 20054
spec 20049 51 20055
subst 20035 20041 20036 20046 20056
subst 20035 20036 20016 20040 20057
refl 20031
law 20059
subst 20034 20030 20016 20058 20060
+ 20013 1
+ 19762 20047
= 20062 20063
+ 20021 5
+ 20065 1
= 20066 20022
all 20067
spec 23 19745 2805
spec 20068 19746 20069
spec 20064 51 20070
subst 20015 20031 20017 20061 20071
subst 20015 20017 19748 20029 20072
s 19747
= 1 20014
+ 19747 0
s 20076
+ 20013 0
s 20078
= 20079 193
add0 19747
law 20081
refl 20077
law 20083
subst 20080 20076 19747 20082 20084
addS 19747 0
law 20086
subst 20015 20077 20074 20085 20087
refl 20011
law 20089
subst 20075 20011 20074 20088 20090
= 19741 193
= 19740 1
* 1 8093
+ 20094 5
+ 1 20095
* 17 20096
* 5 8095
+ 20098 17
+ 5 20099
* 112 20100
= 20101 1
* 17 20095
+ 70 20103
* 112 20099
+ 148 20105
= 20106 1
+ 11729 20103
+ 10952 20105
= 20109 19773
= 20105 1
* 17 20094
+ 20112 69
* 112 20098
+ 20114 795
= 20115 1
+ 19745 69
+ 19762 795
= 20118 19771
refl 20117
law 20120
subst 20119 69 8093 8152 20121
+ 1 795
= 20115 20123
= 20114 1
* 17 8093
* 1 20126
* 5 19143
= 20128 59
= 19143 1
* 8093 17
spec 8161 17 8162
* 69 17
= 19149 8127
refl 20133
law 20135
subst 20134 69 8093 8152 20136
= 1 19149
* 795 1
* 112 70
= 20139 20140
spec 18708 5 18709
spec 20141 17 20142
subst 20138 20133 20126 20143 20136
subst 20130 20133 20131 20137 20144
subst 20130 20131 19744 20132 20145
refl 20127
law 20147
subst 20129 20126 19744 20146 20148
* 11729 8093
spec 19848 8093 19849
* 70 8093
* 148 8095
= 20153 18473
refl 20152
law 20155
subst 20154 70 11729 19854 20156
= 1 20153
spec 8118 8093 19859
subst 20158 20152 20112 20159 20156
subst 20125 20152 20150 20157 20160
subst 20125 20150 20127 20151 20161
subst 20125 20127 19745 20149 20162
refl 20113
law 20164
subst 20124 20112 19745 20163 20165
subst 20116 20117 19760 20122 20166
+ 20098 1
* 112 20168
+ 20114 739
= 20169 20170
spec 18675 20094 18676
spec 20171 5 20172
subst 20111 20113 19760 20167 20173
refl 20108
law 20175
subst 20110 20103 19760 20174 20176
+ 1 20105
= 20106 20178
refl 20104
law 20180
subst 20179 70 11729 19854 20181
subst 20107 20108 19766 20177 20182
spec 18675 1 18676
spec 12149 20095 20184
subst 20102 20104 19766 20183 20185
subst 20102 19766 19747 19783 20186
= 19740 739
= 19739 1
+ 20095 1
+ 20099 5
= 20191 1
+ 20094 13
+ 20098 8
+ 5 20168
= 20194 20195
* 17 18494
+ 20197 8
+ 20197 1
+ 5 20199
= 20198 20200
all 20201
spec 34 20094 2805
spec 20202 1 20203
spec 20196 5 20204
+ 20094 8
+ 20098 18
= 20207 20168
refl 20206
law 20209
subst 20208 8 13 18076 20210
+ 20099 1
+ 20098 25
= 20212 20213
+ 20197 5
+ 20215 1
= 20216 20198
all 20217
spec 23 20094 2805
spec 20218 5 20219
spec 20214 1 20220
subst 20192 20206 20193 20211 20221
subst 20192 20193 20096 20205 20222
= 19739 13
= 19738 1
* 5 19754
* 17 19757
= 20227 1
+ 5 20094
spec 17265 20094 17266
* 5 11729
+ 7926 20231
* 17 10952
+ 17890 20233
= 20234 1
+ 5 20231
+ 17 20233
= 20237 25
= 20233 1
* 64 17
spec 11686 17 11687
* 59 17
* 69 112
= 20243 8127
refl 20242
law 20245
subst 20244 59 64 11732 20246
= 1 20243
spec 84 17 11737
subst 20248 20242 20231 20249 20246
subst 20239 20242 20240 20247 20250
subst 20239 20240 20094 20241 20251
refl 20236
law 20253
subst 20238 20231 20094 20252 20254
+ 1 20233
= 20234 20256
refl 20232
law 20258
subst 20257 7926 5 17908 20259
subst 20235 20236 20229 20255 20260
spec 17915 11729 17916
subst 20228 20232 20229 20261 20262
subst 20228 20229 20095 20230 20263
= 19738 70
refl 849
law 20266
subst 20265 848 19754 19970 20267
subst 20225 20226 20095 20264 20268
refl 850
law 20270
subst 20224 849 20095 20269 20271
subst 20189 20190 20096 20223 20272
refl 851
law 20274
subst 20188 850 20096 20273 20275
subst 20093 20097 19747 20187 20276
refl 852
law 20278
subst 20092 851 19747 20277 20279
subst 19742 20074 20011 20091 20280
subst 19742 20011 19748 20073 20281
subst 19742 19748 854 20010 20282
gen 20283
gen 20284
gen 20285
mp 858 19736 20286
intro 20287
* 4253 5
* 2228 1
s 20290
= 20289 20291
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
all 20296
imp 20297 89
= 58 263
imp 20299 89
all 20300
spec 16072 193 2805
spec 235 1 2805
mp 235 20302 20303
imp 1061 186
imp 15943 20305
spec 19415 17 19416
spec 20306 112 20307
+ 193 5
= 20309 17
spec 867 5 2805
+ 6 17
= 20312 1
+ 51 13
+ 168 5
= 1 20315
= 20315 1
+ 51 17
+ 20318 5
= 20319 1
+ 51 18
= 20321 231
refl 10031
law 20323
subst 20322 8 13 18076 20324
+ 20318 1
+ 51 25
= 20326 20327
spec 10033 5 10034
spec 20328 1 20329
subst 20320 10031 20314 20325 20330
= 20315 13
= 168 1
+ 5 51
spec 17265 51 17266
+ 17 51
= 1 20336
= 20336 1
s 7674
s 7676
= 20340 193
refl 20339
law 20342
subst 20341 7674 5 7921 20343
addS 5 0
law 20345
subst 20338 20339 6 20344 20346
refl 20334
law 20348
subst 20337 20334 6 20347 20349
subst 20333 20334 10029 20335 20350
refl 7
law 20352
subst 20332 6 10029 20351 20353
subst 20317 10030 20314 20331 20354
subst 20316 7 20314 20355 20353
+ 231 5
spec 10033 1 10034
spec 10032 5 20358
= 20312 42
= 6 1
+ 1 51
spec 15 1 2805
spec 14 51 20363
= 1 20334
= 20334 1
+ 1 0
s 20367
= 20339 193
add0 1
law 20370
refl 20368
law 20372
subst 20369 20367 1 20371 20373
addS 1 0
law 20375
subst 20366 20368 193 20374 20376
refl 20362
law 20378
subst 20365 20362 193 20377 20379
subst 20361 20362 231 20364 20380
refl 20309
law 20382
subst 20360 193 231 20381 20383
subst 20313 20357 20314 20359 20384
subst 20313 20314 7 20356 20385
subst 20313 7 17 2805 20386
mp 20310 20311 20387
intro 20388
mp 869 20308 20389
mp 1954 20390 2805
mp 7447 20304 20391
* 4586 5
s 19661
= 20393 20394
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
all 20399
imp 20400 89
* 4253 1
* 4252 4252
* 4252 20403
s 20404
= 20402 20405
imp 20406 89
all 20407
= 231 4252
imp 20409 89
all 20410
imp 20411 89
spec 793 826 2805
spec 9017 263 9018
mp 9007 20414 9020
mp 16111 20415 2805
mp 20412 20413 20416
* 273 291
s 20418
* 20419 5
s 19646
= 20420 20421
imp 20422 89
all 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
* 402 17
* 402 4585
* 20429 20430
+ 20431 5
* 4586 20432
= 20433 20394
imp 20434 89
all 20435
imp 20436 89
* 256 4252
* 13075 20438
+ 20439 1
spec 20426 20440 2805
* 4253 20440
* 2228 20439
s 20443
= 20442 20444
spec 20435 20439 2805
= 20433 1
* 4253 20439
+ 20448 20402
* 4586 20431
+ 20450 20393
= 20451 1
+ 20448 20405
* 4585 4585
* 4585 20454
s 20455
+ 20450 20456
= 20457 1
* 943 20439
s 20459
+ 20448 20460
* 4297 20431
s 20462
+ 20450 20463
= 20464 1
+ 4253 943
* 20466 20439
s 20467
+ 4586 4297
* 20469 20431
s 20470
* 1 20431
s 20472
= 20471 20473
= 1 2410
= 2410 1
+ 256 168
* 20477 440
s 20478
+ 402 256
* 20480 642
s 20481
= 20482 1
+ 4252 943
s 20484
= 1 20469
+ 4586 1
+ 4585 1
s 20488
= 20487 20489
spec 11 4252 2805
spec 20490 943 20491
refl 20466
law 20493
subst 20486 20466 20485 20492 20494
= 20482 193
* 20480 1
+ 997 563
= 20497 20498
+ 273 5
* 20500 1
+ 9146 59
= 20501 20502
all 20503
spec 80 256 2805
spec 20504 168 20505
spec 20499 440 20506
refl 20479
law 20508
subst 20496 20478 20484 20507 20509
subst 20483 20485 20466 20495 20510
s 8831
= 2410 20512
s 1654
= 1 20480
addS 256 17
law 20516
refl 20477
law 20518
subst 20515 20477 20514 20517 20519
= 273 193
+ 402 112
= 1 20522
refl 1654
law 20524
subst 20523 1654 127 2805 20525
refl 402
law 20527
subst 20521 127 1654 20526 20528
subst 18044 20514 20477 20520 20529
refl 2228
law 20531
subst 20513 402 20477 20530 20532
subst 20476 20479 20466 20511 20533
subst 20475 2228 20466 20534 20532
refl 20468
law 20536
subst 20474 20466 2228 20535 20537
+ 20448 20459
s 20539
+ 20450 20462
s 20541
= 20542 193
= 1 20470
* 20469 1
* 4586 1
* 4297 1
+ 20546 20547
= 20545 20548
+ 20419 5
* 20550 1
* 20419 1
+ 20552 59
= 20551 20553
all 20554
spec 80 4253 2805
spec 20555 943 20556
spec 20549 20439 20557
refl 20467
law 20559
subst 20544 20467 20539 20558 20560
refl 20540
law 20562
subst 20543 20539 20467 20561 20563
addS 20448 20459
law 20565
subst 20465 20540 20468 20564 20566
subst 20465 20468 20444 20538 20567
+ 20450 193
= 20457 20569
= 1 20462
= 20462 1
* 168 13075
* 440 20438
* 20573 20574
* 642 20430
* 1 20576
= 20577 20455
* 256 20429
= 1 20579
= 20579 1
* 256 341
* 402 14583
= 20583 997
refl 20582
law 20585
subst 20584 341 440 2805 20586
+ 20098 10952
+ 8093 20588
+ 5 20589
= 1 20583
= 20583 1
+ 5 8093
* 18616 20593
* 18023 18477
= 20595 1
+ 20593 20588
+ 18477 1
+ 17 19805
= 20598 20599
spec 17796 8093 17797
spec 20600 20588 20601
* 51 20593
* 112 20593
+ 20603 20604
* 51 18477
* 127 18477
+ 20606 20607
= 20608 1
+ 20593 20604
+ 18477 20607
= 20611 20598
= 20607 1
+ 10952 20098
+ 1 10998
= 19777 20615
spec 15 10952 2805
spec 20616 20098 20617
* 112 8093
+ 148 20619
* 127 8095
+ 146 20621
= 20622 1
+ 10952 20619
+ 10998 20621
= 20625 19777
= 20621 1
* 5 795
* 17 12805
= 20629 70
refl 20628
law 20631
subst 20630 795 8095 18850 20632
* 10952 17
* 10998 1
* 17 11465
= 20635 20636
spec 8119 112 8120
spec 20637 17 20638
* 148 17
* 146 112
= 20641 8127
refl 20640
law 20643
subst 20642 148 10952 19182 20644
= 1 20641
* 146 1
* 127 70
= 20647 20648
spec 11450 5 11451
spec 20649 17 20650
subst 20646 20640 20619 20651 20644
subst 20627 20640 20634 20645 20652
subst 20627 20634 20628 20639 20653
subst 20627 20628 20098 20633 20654
refl 20624
law 20656
subst 20626 20619 20098 20655 20657
+ 1 20621
= 20622 20659
refl 20620
law 20661
subst 20660 148 10952 19182 20662
subst 20623 20624 20614 20658 20663
* 127 25
+ 146 11465
= 20665 20666
* 263 8
+ 8123 11502
= 20668 20669
all 20670
spec 74 112 2805
spec 20671 5 20672
spec 20667 8093 20673
subst 20613 20620 20614 20664 20674
subst 20613 20614 20588 20618 20675
refl 20610
law 20677
subst 20612 20604 20588 20676 20678
+ 1 20607
= 20608 20680
= 20606 1
* 51 8093
+ 237 20683
+ 4226 19227
= 20685 1
+ 5 20683
+ 17 19227
= 20688 25
spec 56 8093 2805
refl 20687
law 20691
subst 20689 20683 8093 20690 20692
+ 1 19227
= 20685 20694
refl 20684
law 20696
subst 20695 237 5 11787 20697
subst 20686 20687 20593 20693 20698
spec 19247 8093 19248
subst 20682 20684 20593 20699 20700
refl 20605
law 20702
subst 20681 20603 20593 20701 20703
subst 20609 20610 20597 20679 20704
spec 19342 20593 19343
subst 20596 20605 20597 20705 20706
subst 20596 20597 20590 20602 20707
* 18616 341
* 18023 14583
= 20710 19340
= 14583 1
* 20318 5
* 18616 17
= 20714 1
+ 237 69
+ 4226 795
= 20717 1
+ 5 69
+ 17 795
= 20720 25
refl 20719
law 20722
subst 20721 69 8093 8152 20723
= 20717 20123
refl 20716
law 20726
subst 20725 237 5 11787 20727
subst 20718 20719 20593 20724 20728
= 19321 19324
spec 10391 17 10392
spec 20730 5 20731
subst 20715 20716 20593 20729 20732
= 14583 11729
= 256 1
spec 15758 51 15759
= 1 18805
= 18805 1
= 18809 193
add0 17
law 20740
refl 20340
law 20742
subst 20739 7676 17 20741 20743
addS 17 0
law 20745
subst 20738 20340 168 20744 20746
refl 20336
law 20748
subst 20737 20336 168 20747 20749
subst 20735 20336 20318 20736 20750
refl 341
law 20752
subst 20734 168 20318 20751 20753
subst 20712 20713 20593 20733 20754
refl 20709
law 20756
subst 20711 341 20593 20755 20757
* 1 14583
= 20583 20759
subst 20760 256 18616 18822 20586
subst 20592 20709 20594 20758 20761
subst 20592 20594 20590 20708 20762
subst 20591 20582 20590 20763 20586
+ 5 10952
* 20318 20765
+ 17 10998
* 18616 20767
= 20768 1
+ 8093 20098
+ 20765 20770
+ 8095 20197
+ 20767 20772
= 20773 1
+ 10952 20770
+ 5 20775
+ 10998 20772
+ 17 20777
= 20778 25
= 20777 1
+ 8093 20614
+ 10998 20197
+ 8095 20782
= 20783 19805
refl 20781
law 20785
subst 20784 20614 20588 20618 20786
+ 10998 19805
+ 8095 19777
= 20788 20789
+ 10954 8
+ 10954 1
+ 5 20792
= 20791 20793
all 20794
spec 34 10952 2805
spec 20795 8093 20796
spec 20790 20098 20797
subst 20780 20781 20589 20787 20798
refl 20776
law 20800
subst 20779 20775 20589 20799 20801
+ 20767 1
+ 17 19777
= 20803 20804
spec 17796 10952 17797
spec 20805 20770 20806
subst 20774 20776 20590 20802 20807
* 51 20765
* 17 20765
+ 20809 20810
* 51 20767
* 112 20767
+ 20812 20813
= 20814 1
+ 20765 20810
+ 20767 20813
= 20817 20803
= 20813 1
+ 69 20233
* 112 10998
+ 795 20821
= 20822 1
+ 8093 20233
+ 8095 20821
= 20825 19805
= 20821 1
* 8093 112
spec 8161 112 8162
* 795 127
= 20830 11543
refl 20243
law 20832
subst 20831 69 8093 8152 20833
= 1 20830
spec 20141 112 20142
subst 20835 20243 20233 20836 20833
subst 20827 20243 20828 20834 20837
subst 20827 20828 20098 20829 20838
refl 20824
law 20840
subst 20826 20233 20098 20839 20841
+ 1 20821
= 20822 20843
refl 20820
law 20845
subst 20844 69 8093 8152 20846
subst 20823 20824 20770 20842 20847
* 112 25
+ 795 739
= 20849 20850
spec 18675 5 18676
spec 20851 10952 20852
subst 20819 20820 20770 20848 20853
refl 20816
law 20855
subst 20818 20810 20770 20854 20856
+ 1 20813
= 20814 20858
= 20812 1
+ 237 19902
* 51 10998
+ 4226 20862
= 20863 1
+ 5 19902
+ 17 20862
= 20866 25
spec 56 10952 2805
refl 20865
law 20869
subst 20867 19902 10952 20868 20870
+ 1 20862
= 20863 20872
refl 20861
law 20874
subst 20873 237 5 11787 20875
subst 20864 20865 20765 20871 20876
spec 19247 10952 19248
subst 20860 20861 20765 20877 20878
refl 20811
law 20880
subst 20859 20809 20765 20879 20881
subst 20815 20816 20771 20857 20882
spec 20730 20765 20731
subst 20769 20811 20771 20883 20884
subst 20769 20771 20590 20808 20885
* 20318 13075
* 18616 20429
= 20888 19321
= 20429 1
* 18616 5
* 18023 17
= 20892 1
+ 237 148
+ 4226 146
= 20895 1
+ 5 148
+ 17 146
= 20898 25
refl 20897
law 20900
subst 20899 148 10952 19182 20901
+ 1 146
= 20895 20903
refl 20894
law 20905
subst 20904 237 5 11787 20906
subst 20896 20897 20765 20902 20907
spec 19342 5 19343
subst 20893 20894 20765 20908 20909
= 20429 11729
refl 13075
law 20912
subst 20911 256 18616 18822 20913
subst 20890 20891 20765 20910 20914
refl 20887
law 20916
subst 20889 13075 20765 20915 20917
* 1 20429
= 20579 20919
refl 20573
law 20921
subst 20920 168 20318 20751 20922
subst 20581 20887 20766 20918 20923
subst 20581 20766 20590 20886 20924
subst 20581 20590 20582 20764 20925
subst 20581 20582 4252 20587 20926
subst 20580 20573 4252 20927 20922
* 4585 1
= 20929 20455
= 1 20576
= 20576 1
* 440 256
* 20933 4252
* 642 402
* 20935 4585
* 1 4585
= 20936 20937
spec 8845 256 8846
refl 20934
law 20940
subst 20938 20933 4252 20939 20941
= 1 20936
* 20935 1
* 642 997
= 20944 20945
spec 8876 256 8877
spec 20946 4252 20947
subst 20943 20934 20574 20948 20941
subst 20932 20934 20403 20942 20949
refl 20574
law 20951
subst 20931 20574 20403 20950 20952
refl 20404
law 20954
subst 20930 20403 20574 20953 20955
subst 20578 4252 20573 20928 20956
* 20429 1
* 4297 20958
* 20579 8075
= 20959 20960
* 2915 59
* 994 12002
= 20962 20963
all 20964
* 10304 59
* 1575 70
= 20966 20967
all 20968
all 20969
spec 801 168 2805
spec 20970 440 20971
spec 20965 13075 20972
spec 20961 20438 20973
subst 20572 20575 20404 20957 20974
refl 20459
law 20976
subst 20571 20459 20404 20975 20977
refl 20453
law 20979
subst 20570 20404 20459 20978 20980
subst 20458 20461 20444 20568 20981
+ 20450 1
= 20451 20983
refl 20449
law 20985
subst 20984 20402 20405 2805 20986
subst 20452 20453 20444 20982 20987
+ 20431 1
* 4586 20989
+ 20450 20546
= 20990 20991
* 20419 8
+ 20420 20552
= 20993 20994
all 20995
spec 74 4253 2805
spec 20996 20439 20997
spec 20992 1 20998
subst 20447 20449 20444 20988 20999
mp 20445 20446 21000
intro 21001
mp 20437 20441 21002
intro 21003
mp 20428 2805 21004
intro 21005
gen 21006
mp 20408 20417 21007
intro 21008
dne 21009
mp 20401 2805 21010
intro 21011
gen 21012
mp 20301 20392 21013
intro 21014
dne 21015
mp 20298 2805 21016
intro 21017
gen 21018
mp 824 2805 21019
intro 21020
dne 21021
intro 21022
intro 21023
intro 21024
intro 21025
gen 21026
gen 21027
gen 21028
gen 21029
mp 847 20288 21030
intro 21031
* 12805 69
= 21033 1
* 112 83
* 112 69
* 127 21036
= 21037 1
* 112 11685
* 146 148
= 1 21040
spec 20649 70 20650
refl 797
law 21043
subst 21041 797 21039 21042 21044
= 21037 11465
= 21036 1
* 17 148
= 1 21048
= 21048 1
= 21048 70
refl 11685
law 21052
subst 21051 70 11729 19854 21053
subst 21050 20231 20094 20252 21054
subst 21049 11685 20094 21055 21053
* 17 64
= 20619 1
* 1 69
= 20628 59
refl 21059
law 21061
subst 21060 69 8093 8152 21062
* 11729 5
spec 19848 5 19849
* 70 5
= 20640 11729
refl 21066
law 21068
subst 21067 70 11729 19854 21069
= 1 20640
spec 8118 5 19859
subst 21071 21066 21057 21072 21069
subst 21058 21066 21064 21070 21073
subst 21058 21064 21059 21065 21074
subst 21058 21059 20094 21063 21075
= 21036 739
refl 83
law 21078
subst 21077 59 64 11732 21079
subst 21047 21057 20094 21076 21080
subst 21047 20094 11685 21056 21081
refl 21035
law 21083
subst 21046 83 11685 21082 21084
subst 21038 21039 797 21045 21085
spec 19158 59 19159
subst 21034 21035 797 21086 21087
gen 21088
gen 21089
gen 21090
gen 21091
mp 802 21032 21092
intro 21093
spec 784 1 2805
mp 730 21095 2805
* 17 19743
s 21097
= 1602 21098
imp 21099 89
all 21100
imp 21101 89
s 59
* 6 21103
= 21104 788
spec 21100 21103 2805
s 64
* 193 21107
* 1 1
* 1 21109
s 21110
= 21108 21111
subst 7214 5 193 2805 7476
* 6 5
s 21114
* 15002 21115
= 21116 1
+ 21109 21110
+ 21109 21118
+ 21109 21119
+ 1 21120
+ 1 21121
+ 1 21122
+ 51 21123
+ 51 21124
* 193 193
* 193 21126
s 21127
* 6 6
* 6 21129
s 21130
= 1 21131
= 21131 1
+ 21124 51
+ 786 787
+ 786 21135
+ 786 21136
+ 5 21137
+ 5 21138
+ 5 21139
+ 51 21140
+ 21141 51
= 21142 1
+ 21123 51
+ 51 21144
+ 21140 51
+ 51 21146
= 21147 231
= 21146 1
+ 51 21122
+ 1 21150
spec 19277 21122 19279
+ 21122 51
+ 1 21153
+ 21139 51
+ 5 21155
= 21156 8
= 21155 1
+ 51 21121
+ 1 21159
spec 19277 21121 19279
+ 21121 51
+ 1 21162
+ 21138 51
+ 5 21164
= 21165 8
= 21164 1
+ 51 21120
+ 1 21168
spec 19277 21120 19279
+ 21120 51
+ 1 21171
+ 21137 51
+ 5 21173
= 21174 8
= 21173 1
+ 51 21119
+ 21109 21177
+ 786 231
+ 786 1
+ 51 21180
= 21179 21181
+ 19743 8
+ 19743 1
+ 5 21184
= 21183 21185
all 21186
spec 34 21109 2805
spec 21187 51 21188
spec 21182 21119 21189
+ 21119 51
+ 21109 21191
+ 21136 51
+ 786 21193
= 21194 21180
= 21193 1
+ 51 21118
+ 21109 21197
spec 21182 21118 21189
+ 21118 51
+ 21109 21200
+ 21135 51
+ 786 21202
= 21203 21180
= 21202 1
+ 51 21110
+ 21109 21206
spec 21182 21110 21189
+ 21110 51
+ 21109 21209
+ 787 51
+ 786 21211
= 21212 21180
+ 787 1
+ 1 787
= 21214 21215
spec 15 21110 2805
spec 21216 51 21217
refl 21210
law 21219
subst 21213 21209 21206 21218 21220
+ 21135 1
+ 786 21214
= 21222 21223
+ 19743 5
+ 21225 1
= 21226 21183
all 21227
spec 23 21109 2805
spec 21228 21110 21229
spec 21224 51 21230
subst 21205 21210 21207 21221 21231
subst 21205 21207 21197 21208 21232
refl 21201
law 21234
subst 21204 21200 21197 21233 21235
+ 21136 1
+ 786 21222
= 21237 21238
spec 21228 21118 21229
spec 21239 51 21240
subst 21196 21201 21198 21236 21241
subst 21196 21198 21177 21199 21242
refl 21192
law 21244
subst 21195 21191 21177 21243 21245
+ 21137 1
+ 786 21237
= 21247 21248
spec 21228 21119 21229
spec 21249 51 21250
subst 21176 21192 21178 21246 21251
subst 21176 21178 21168 21190 21252
refl 21172
law 21254
subst 21175 21171 21168 21253 21255
+ 21138 1
+ 5 21247
= 21257 21258
spec 22 21120 17837
spec 21259 51 21260
subst 21167 21172 21169 21256 21261
subst 21167 21169 21159 21170 21262
refl 21163
law 21264
subst 21166 21162 21159 21263 21265
+ 21139 1
+ 5 21257
= 21267 21268
spec 22 21121 17837
spec 21269 51 21270
subst 21158 21163 21160 21266 21271
subst 21158 21160 21150 21161 21272
refl 21154
law 21274
subst 21157 21153 21150 21273 21275
+ 21140 1
+ 5 21267
= 21277 21278
spec 22 21122 17837
spec 21279 51 21280
subst 21149 21154 21151 21276 21281
subst 21149 21151 21124 21152 21282
refl 21145
law 21284
subst 21148 21144 21124 21283 21285
+ 21141 1
+ 51 21277
= 21287 21288
spec 10033 21123 10034
spec 21289 51 21290
subst 21143 21145 21125 21286 21291
s 21124
= 1 21142
+ 21124 0
s 21295
+ 21141 0
s 21297
= 21298 193
add0 21124
law 21300
refl 21296
law 21302
subst 21299 21295 21124 21301 21303
addS 21124 0
law 21305
subst 21143 21296 21293 21304 21306
refl 21134
law 21308
subst 21294 21134 21293 21307 21309
= 21131 193
= 21130 1
+ 1 21109
+ 1 21313
+ 51 21314
* 231 21315
+ 5 786
+ 5 21317
+ 51 21318
* 10029 21319
= 21320 1
+ 1 21119
+ 21315 21322
+ 5 21136
+ 21319 21324
= 21325 1
+ 21314 21322
+ 51 21327
+ 21318 21324
+ 51 21329
= 21330 231
= 21329 1
+ 21313 21322
+ 1 21333
+ 21317 21324
+ 5 21335
= 21336 8
= 21335 1
+ 21109 21322
+ 1 21339
+ 786 21324
+ 5 21341
= 21342 8
+ 786 8
+ 5 21180
= 21344 21345
spec 21187 1 21188
spec 21346 21119 21347
refl 21340
law 21349
subst 21343 21339 21121 21348 21350
+ 21317 1
= 21352 21345
spec 22 21109 17837
spec 21353 21322 21354
subst 21338 21340 21122 21351 21355
refl 21334
law 21357
subst 21337 21333 21122 21356 21358
+ 21318 1
+ 5 21352
= 21360 21361
spec 22 21313 17837
spec 21362 21322 21363
subst 21332 21334 21123 21359 21364
refl 21328
law 21366
subst 21331 21327 21123 21365 21367
+ 21319 1
+ 51 21360
= 21369 21370
spec 10033 21314 10034
spec 21371 21322 21372
subst 21326 21328 21124 21368 21373
* 51 21315
* 1 21315
+ 21375 21376
* 51 21319
* 5 21319
+ 21378 21379
= 21380 1
+ 21315 21376
+ 21319 21379
= 21383 21369
= 21379 1
* 1 21314
+ 52 21386
* 5 21318
+ 7926 21388
= 21389 1
+ 1 21386
+ 5 21388
= 21392 8
= 21388 1
* 1 21313
+ 21109 21395
* 5 21317
+ 786 21397
= 21398 21180
* 5 8
+ 786 59
= 21400 21401
spec 73 1 17936
spec 21402 21109 21403
refl 21396
law 21405
subst 21399 21395 21118 21404 21406
spec 21402 21313 21403
subst 21394 21396 21119 21407 21408
refl 21391
law 21410
subst 21393 21386 21119 21409 21411
+ 1 21388
= 21389 21413
refl 21387
law 21415
subst 21414 52 1 7929 21416
subst 21390 21391 21322 21412 21417
spec 17950 21314 17951
subst 21385 21387 21322 21418 21419
refl 21382
law 21421
subst 21384 21376 21322 21420 21422
+ 1 21379
= 21380 21424
= 21378 1
* 51 21314
+ 19899 21427
* 51 21318
+ 19899 21429
= 21430 1
+ 51 21427
+ 51 21429
= 21433 231
= 21429 1
* 51 21313
+ 55 21436
* 51 21317
+ 237 21438
= 21439 1
+ 1 21436
+ 5 21438
= 21442 8
= 21438 1
* 51 21109
+ 55 21445
* 51 786
+ 237 21447
= 21448 1
+ 1 21445
+ 5 21447
= 21451 8
spec 56 21109 2805
refl 21450
law 21454
subst 21452 21445 21109 21453 21455
+ 1 21447
= 21448 21457
refl 21446
law 21459
subst 21458 55 1 12168 21460
subst 21449 21450 21313 21456 21461
spec 11620 1 11621
spec 11619 21109 21463
subst 21444 21446 21313 21462 21464
refl 21441
law 21466
subst 21443 21436 21313 21465 21467
+ 1 21438
= 21439 21469
refl 21437
law 21471
subst 21470 55 1 12168 21472
subst 21440 21441 21314 21468 21473
spec 11619 21313 21463
subst 21435 21437 21314 21474 21475
refl 21432
law 21477
subst 21434 21427 21314 21476 21478
+ 1 21429
= 21430 21480
refl 21428
law 21482
subst 21481 19899 51 19914 21483
subst 21431 21432 21315 21479 21484
spec 19921 21314 19922
subst 21426 21428 21315 21485 21486
refl 21377
law 21488
subst 21425 21375 21315 21487 21489
subst 21381 21382 21323 21423 21490
spec 10391 1 10392
spec 10390 21315 21492
subst 21321 21377 21323 21491 21493
subst 21321 21323 21124 21374 21494
* 231 21126
* 10029 21129
= 21497 10388
= 21129 1
* 231 231
* 10029 10029
= 21501 1
+ 231 21313
spec 10032 21313 20358
* 1 231
+ 19919 21505
* 51 10029
* 5 10029
+ 21507 21508
= 21509 1
+ 231 21505
+ 10029 21508
= 21512 10030
= 21508 1
+ 52 21109
+ 7926 786
+ 1 786
= 21516 21517
refl 21515
law 21519
subst 21518 52 1 7929 21520
spec 17950 1 17951
subst 21514 21515 21313 21521 21522
refl 21511
law 21524
subst 21513 21505 21313 21523 21525
+ 1 21508
= 21509 21527
= 21507 1
+ 19899 237
= 21530 1
+ 51 55
+ 51 237
= 21533 231
refl 21532
law 21535
subst 21534 55 1 12168 21536
+ 1 237
= 21530 21538
refl 19920
law 21540
subst 21539 19899 51 19914 21541
subst 21531 21532 231 21537 21542
spec 19921 1 19922
subst 21529 19920 231 21543 21544
refl 21506
law 21546
subst 21528 19919 231 21545 21547
subst 21510 21511 21503 21526 21548
spec 10390 231 21492
subst 21502 21506 21503 21549 21550
subst 21502 21503 21315 21504 21551
* 231 193
* 10029 6
= 21554 10388
refl 21553
law 21556
subst 21555 193 231 20381 21557
* 1 6
= 21129 21559
refl 21126
law 21561
subst 21560 193 231 20381 21562
subst 21499 21553 21500 21558 21563
subst 21499 21500 21315 21552 21564
refl 21496
law 21566
subst 21498 21126 21315 21565 21567
* 1 21129
= 21130 21569
refl 21127
law 21571
subst 21570 193 231 20381 21572
subst 21312 21496 21316 21568 21573
subst 21312 21316 21124 21495 21574
refl 21128
law 21576
subst 21311 21127 21124 21575 21577
subst 21133 21293 21134 21310 21578
subst 21133 21134 21125 21292 21579
subst 21132 21128 21125 21580 21577
+ 51 231
+ 51 21313
* 21582 21583
+ 51 10029
+ 51 21317
* 21585 21586
= 21587 1
+ 1 21322
+ 51 21589
+ 21583 21590
+ 5 21324
+ 51 21592
+ 21586 21593
= 21594 1
+ 21313 21590
+ 51 21596
+ 21317 21593
+ 51 21598
= 21599 231
= 21598 1
+ 21109 21590
+ 1 21602
+ 786 21593
+ 5 21604
= 21605 8
= 21604 1
+ 21109 21589
+ 51 21608
+ 786 21592
+ 51 21610
= 21611 231
= 21610 1
spec 21346 21322 21347
subst 21613 21340 21122 21351 21614
refl 21609
law 21616
subst 21612 21608 21122 21615 21617
spec 21182 21589 21189
subst 21607 21609 21150 21618 21619
refl 21603
law 21621
subst 21606 21602 21150 21620 21622
spec 21353 21590 21354
subst 21601 21603 21151 21623 21624
subst 21601 21151 21124 21152 21625
refl 21597
law 21627
subst 21600 21596 21124 21626 21628
+ 21586 1
+ 51 21352
= 21630 21631
spec 10033 21313 10034
spec 21632 21590 21633
subst 21595 21597 21125 21629 21634
* 51 21583
* 231 21583
+ 21636 21637
* 51 21586
* 10029 21586
+ 21639 21640
= 21641 1
+ 21583 21637
+ 21586 21640
= 21644 21630
= 21640 1
+ 1 21118
+ 21583 21647
+ 5 21135
+ 21586 21649
= 21650 1
+ 21313 21647
+ 51 21652
+ 21317 21649
+ 51 21654
= 21655 231
= 21654 1
+ 21109 21647
+ 1 21658
+ 786 21649
+ 5 21660
= 21661 8
spec 21346 21118 21347
refl 21659
law 21664
subst 21662 21658 21322 21663 21665
spec 21353 21647 21354
subst 21657 21659 21589 21666 21667
refl 21653
law 21669
subst 21656 21652 21589 21668 21670
spec 21632 21647 21633
subst 21651 21653 21590 21671 21672
* 1 21583
+ 21636 21674
* 5 21586
+ 21639 21676
= 21677 1
+ 21583 21674
+ 21586 21676
= 21680 21630
= 21676 1
+ 52 21395
+ 7926 21397
= 21684 1
+ 1 21395
+ 5 21397
= 21687 8
refl 21686
law 21689
subst 21688 21395 21118 21404 21690
+ 1 21397
= 21684 21692
refl 21683
law 21694
subst 21693 52 1 7929 21695
subst 21685 21686 21647 21691 21696
spec 17950 21313 17951
subst 21682 21683 21647 21697 21698
refl 21679
law 21700
subst 21681 21674 21647 21699 21701
+ 1 21676
= 21677 21703
= 21639 1
+ 19899 21436
+ 19899 21438
= 21707 1
+ 51 21436
+ 51 21438
= 21710 231
refl 21709
law 21712
subst 21711 21436 21313 21465 21713
= 21707 21469
refl 21706
law 21716
subst 21715 19899 51 19914 21717
subst 21708 21709 21583 21714 21718
spec 19921 21313 19922
subst 21705 21706 21583 21719 21720
refl 21675
law 21722
subst 21704 21636 21583 21721 21723
subst 21678 21679 21648 21702 21724
spec 10390 21583 21492
subst 21646 21675 21648 21725 21726
subst 21646 21648 21590 21673 21727
refl 21643
law 21729
subst 21645 21637 21590 21728 21730
+ 1 21640
= 21641 21732
refl 21638
law 21734
subst 21733 21636 21583 21721 21735
subst 21642 21643 21591 21731 21736
* 21585 1
+ 55 10388
= 21738 21739
spec 10391 231 10392
spec 21740 21583 21741
subst 21588 21638 21591 21737 21742
subst 21588 21591 21125 21635 21743
* 193 1
s 21745
* 21582 21746
* 21585 21115
= 21748 21738
= 21115 1
+ 21313 51
+ 21317 51
= 21752 1
+ 51 21109
+ 1 21754
spec 19277 21109 19279
+ 21109 51
+ 1 21757
+ 786 51
+ 5 21759
= 21760 8
= 21180 21517
spec 15 21109 2805
spec 21762 51 21763
refl 21758
law 21765
subst 21761 21757 21754 21764 21766
spec 21353 51 21354
subst 21753 21758 21755 21767 21768
subst 21753 21755 21583 21756 21769
s 21313
= 1 21752
+ 21313 0
s 21773
+ 21317 0
s 21775
= 21776 193
add0 21313
law 21778
refl 21774
law 21780
subst 21777 21773 21313 21779 21781
addS 21313 0
law 21783
subst 21753 21774 21771 21782 21784
refl 21751
law 21786
subst 21772 21751 21771 21785 21787
= 21115 193
= 21114 1
* 231 1
* 10029 5
= 21792 1
+ 55 21109
+ 237 786
= 21795 21517
refl 21794
law 21797
subst 21796 55 1 12168 21798
spec 10390 1 21492
subst 21793 21794 21313 21799 21800
= 21114 64
refl 21745
law 21803
subst 21802 193 231 20381 21804
subst 21790 21791 21313 21801 21805
refl 21746
law 21807
subst 21789 21745 21313 21806 21808
subst 21750 21771 21751 21788 21809
subst 21750 21751 21583 21770 21810
refl 21747
law 21812
subst 21749 21746 21583 21811 21813
* 1 21115
= 21116 21815
s 193
= 15002 1
+ 231 51
+ 10029 51
= 21820 1
+ 51 20362
+ 51 20334
= 21823 231
refl 21822
law 21825
subst 21824 20362 231 20364 21826
spec 10032 51 20358
subst 21821 21822 21582 21827 21828
s 231
= 1 21820
+ 231 0
s 21832
+ 10029 0
s 21834
= 21835 193
add0 231
law 21837
refl 21833
law 21839
subst 21836 21832 231 21838 21840
addS 231 0
law 21842
subst 21821 21833 21830 21841 21843
refl 21819
law 21845
subst 21831 21819 21830 21844 21846
= 15002 193
refl 21817
law 21849
subst 21848 193 231 20381 21850
subst 21818 21830 21819 21847 21851
subst 21818 21819 21582 21829 21852
* 21817 21746
refl 21854
law 21855
subst 21816 21817 21582 21853 21856
subst 21117 21747 21584 21814 21857
subst 21117 21584 21125 21744 21858
subst 21117 21125 21128 21581 21859
subst 21112 193 5 21113 21860
mp 21105 21106 21861
intro 21862
mp 21102 2805 21863
intro 21864
gen 21865
mp 196 21096 21866
intro 21867
dne 21868
intro 21869
gen 21870
mp 794 21094 21871
intro 21872
spec 7984 1 7985
mp 730 21874 2805
mp 5628 21875 5670
intro 21876
mp 192 5682 21877
intro 21878
gen 21879
mp 785 21873 21880
intro 21881
imp 6537 769
imp 730 21883
all 21884
imp 21885 773
imp 21886 89
imp 21887 89
imp 730 21888
imp 21889 89
imp 21890 89
all 21891
imp 21892 89
imp 781 21893
all 21894
imp 5601 769
imp 730 21896
all 21897
imp 21898 200
imp 21899 89
imp 21900 89
imp 730 21901
imp 21902 89
imp 21903 89
all 21904
imp 21905 89
ind 781
= 59 168
imp 21908 89
all 21909
imp 21910 89
imp 5601 21911
imp 730 21912
all 21913
imp 102 89
imp 21914 21915
imp 21916 89
imp 21917 89
imp 235 21918
imp 21919 89
spec 21904 193 2805
mp 235 2805 20303
= 231 0
imp 21923 89
all 21924
imp 21925 89
spec 181 0 2805
imp 108 730
imp 726 21928
all 21929
spec 125 51 2805
spec 21930 1 21931
spec 21929 0 21932
mp 730 21933 2805
mp 5601 21934 2805
mp 21926 21927 21935
intro 21936
dne 21937
intro 21938
intro 21939
gen 21940
mp 21914 2805 21941
mp 102 21942 16559
intro 21943
mp 21917 21922 21944
intro 21945
mp 21920 21921 21946
intro 21947
mp 21906 21907 21948
= 8 402
imp 21950 89
all 21951
imp 21952 89
imp 21953 769
imp 730 21954
all 21955
imp 1061 89
imp 21956 21957
imp 21958 89
imp 21959 89
imp 730 21960
imp 21961 89
imp 21962 89
all 21963
imp 21964 89
* 5 168
= 231 21966
imp 21967 89
all 21968
imp 21969 89
* 17 256
= 59 21971
imp 21972 89
all 21973
imp 21974 89
imp 6537 21975
imp 730 21976
all 21977
= 113 21966
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
imp 21978 21983
imp 21984 89
imp 21985 89
imp 21970 21986
imp 21987 89
spec 21963 21559 2805
= 231 168
imp 21990 89
all 21991
imp 21992 89
spec 737 1 2805
spec 736 6 21994
mp 730 21995 2805
spec 235 5 2805
mp 21993 21996 21997
mp 21970 2805 21998
= 1 168
imp 22000 89
= 70 112
imp 22002 89
all 22003
imp 22004 89
= 70 148
imp 22006 89
all 22007
imp 22008 89
imp 22005 22009
spec 750 1 2805
spec 749 5 22011
spec 22010 168 22012
imp 810 862
imp 730 22014
spec 22015 1 2805
mp 730 22016 2805
spec 752 17 4740
spec 209 168 4738
mp 6537 22019 2805
mp 22001 22020 2805
mp 562 22018 22021
mp 765 22017 22022
mp 769 22013 22023
mp 21975 2805 22024
intro 22025
= 64 21966
spec 21973 5 2805
= 11729 21971
subst 4788 1 168 2805 4790
* 1 256
= 563 22031
spec 66 168 2805
spec 22032 5 22033
subst 22029 168 1 22030 22034
mp 22027 22028 22035
intro 22036
mp 21975 2805 22037
intro 22038
mp 22001 22026 22039
intro 22040
dne 22041
intro 22042
intro 22043
gen 22044
mp 21978 2805 22045
= 8 21966
imp 22047 89
all 22048
imp 22049 89
spec 15750 1 15751
spec 17393 21559 22051
mp 121 22052 2805
spec 760 1 2805
spec 759 6 22054
mp 21993 22055 21997
mp 22050 22053 22056
mp 21982 22046 22057
intro 22058
mp 21985 21999 22059
intro 22060
mp 21988 21989 22061
intro 22062
intro 22063
mp 121 2805 2805
intro 22065
intro 22066
mp 774 2805 22067
intro 22068
dne 22069
mp 121 22064 22070
intro 22071
mp 772 2805 2805
intro 22073
intro 22074
mp 774 2805 22075
intro 22076
dne 22077
mp 772 22072 22078
intro 22079
mp 775 2805 2805
intro 22081
intro 22082
mp 777 2805 22083
intro 22084
dne 22085
mp 775 22080 22086
intro 22087
mp 777 2805 15921
intro 22089
dne 22090
mp 730 22088 22091
intro 22092
mp 778 22093 2805
mp 21965 2805 22094
intro 22095
gen 22096
mp 780 2805 22097
intro 22098
dne 22099
intro 22100
gen 22101
mp 21895 21949 22102
gen 22103
mp 783 21882 22104
intro 22105
+ 17890 1
= 22107 69
imp 22108 89
all 22109
imp 22110 89
= 25 17890
imp 22112 89
all 22113
imp 22114 89
= 113 18661
imp 22116 89
all 22117
imp 22118 89
+ 18661 1
= 22120 5
imp 22121 89
all 22122
imp 22123 89
imp 22124 121
imp 22119 22125
spec 17394 7926 17395
spec 22126 59 22127
= 5 7926
spec 17246 7926 17247
= 1 17890
refl 7926
law 22132
subst 22131 7926 5 17908 22133
mp 22129 22130 22134
mp 22115 22128 22135
= 22120 148
imp 22137 89
all 22138
imp 22139 89
imp 730 22140
imp 7223 22141
= 147 18672
imp 22143 89
all 22144
imp 22145 89
imp 108 22146
imp 7279 22147
all 22148
= 299 112
imp 22150 89
all 22151
imp 22152 89
+ 8098 1
= 22154 148
imp 22155 89
all 22156
imp 22157 89
imp 108 22158
imp 22153 22159
all 22160
all 22161
spec 157 5 2805
spec 22162 5 22163
spec 22149 51 22164
spec 22142 1 22165
mp 7646 22166 15954
mp 730 22167 2805
mp 22111 22136 22168
intro 22169
gen 22170
gen 22171
mp 761 22106 22172
intro 22173
+ 20336 1
= 22175 20334
imp 22176 89
all 22177
imp 22178 89
= 10463 18
imp 22180 89
all 22181
imp 22182 89
imp 22183 17391
all 22184
spec 166 5 2805
spec 22185 1 22186
spec 164 51 22187
= 169 20334
imp 22189 89
all 22190
imp 22191 89
= 22175 168
imp 22193 89
all 22194
imp 22195 89
+ 18805 1
= 22197 256
imp 22198 89
all 22199
imp 22200 89
= 22197 5
imp 22202 89
all 22203
imp 22204 89
imp 13638 22205
imp 22201 22206
+ 18045 1
= 22208 17
imp 22209 89
all 22210
imp 22211 89
= 22208 5
imp 22213 89
all 22214
imp 22215 89
imp 108 22216
imp 22212 22217
all 22218
spec 125 20334 2805
spec 22219 6 22220
spec 22207 20362 22221
= 20334 6
imp 20338 22205
spec 110 20334 2805
spec 22224 6 22225
refl 6
law 22227
subst 22000 6 10029 20351 22228
subst 20338 10029 6 22229 20335
mp 22223 22226 22230
mp 22196 22222 22231
= 7 20334
imp 22233 89
all 22234
imp 22235 89
= 439 168
imp 22237 89
all 22238
imp 22239 89
imp 186 13638
imp 22240 22241
spec 13643 193 13644
spec 22242 20362 22243
mp 173 22244 2805
= 193 20362
imp 20361 186
spec 110 193 2805
spec 22247 20362 22248
subst 20365 20362 231 20364 20379
subst 20361 231 20362 22250 20381
mp 22246 22249 22251
mp 22236 22245 22252
mp 22192 22232 22253
mp 22179 22188 22254
intro 22255
gen 22256
gen 22257
mp 754 22174 22258
intro 22259
= 11465 795
imp 22261 89
all 22262
imp 22263 89
* 112 64
= 22265 69
spec 22262 64 2805
* 127 8093
= 22268 1
* 739 5
* 18672 17
= 22271 11729
refl 22270
law 22273
subst 22272 739 17 2805 22274
= 1 22271
spec 11450 1 11451
spec 18707 5 22277
subst 22276 22270 22265 22278 22274
subst 22269 22270 69 22275 22279
mp 22266 22267 22280
intro 22281
mp 22264 2805 22282
intro 22283
gen 22284
mp 742 2805 22285
intro 22286
dne 22287
intro 22288
gen 22289
gen 22290
gen 22291
mp 751 22260 22292
intro 22293
+ 19899 1
= 22295 69
imp 22296 89
all 22297
imp 22298 89
= 231 19899
imp 22300 89
all 22301
imp 22302 89
= 22295 5
imp 22304 89
all 22305
imp 22306 89
imp 22307 730
imp 22303 22308
spec 21930 19899 21931
spec 22309 59 22310
= 51 19899
= 51 1
imp 22313 730
spec 110 51 2805
spec 22314 19899 22315
= 1 19899
refl 19899
law 22318
subst 22317 19899 51 19914 22319
mp 22312 22316 22320
mp 22303 22311 22321
= 22295 148
imp 22323 89
all 22324
imp 22325 89
imp 730 22326
imp 924 22327
= 17451 18672
imp 22329 89
all 22330
imp 22331 89
imp 108 22332
imp 806 22333
all 22334
spec 17466 5 17467
spec 22335 51 22336
spec 22328 1 22337
mp 726 22338 2805
mp 730 22339 2805
mp 22299 22322 22340
intro 22341
intro 22342
gen 22343
gen 22344
mp 738 22294 22345
intro 22346
= 51 313
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
imp 312 22352
imp 22353 89
= 51 333
imp 22355 89
all 22356
imp 22357 89
imp 22358 89
imp 331 22359
imp 22360 89
= 51 352
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 350 22366
imp 22367 89
imp 22361 22368
imp 707 22369
all 22370
all 22371
imp 22354 89
imp 22372 22373
imp 22374 89
imp 22375 89
imp 22354 22376
imp 22377 89
imp 22378 89
all 22379
imp 22380 89
spec 720 51 2805
s 19899
= 308 22383
imp 22384 89
all 22385
imp 22386 89
* 1 22383
+ 22388 51
= 51 22389
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
imp 22387 22394
imp 22395 89
* 168 51
s 22397
= 7 22398
imp 22399 89
all 22400
imp 22401 89
* 1 22398
+ 22403 5
= 51 22404
imp 22405 89
all 22406
imp 22407 89
imp 22408 89
imp 22402 22409
imp 22410 89
* 344 51
s 22412
= 343 22413
imp 22414 89
all 22415
imp 22416 89
* 1 22413
+ 22418 341
= 51 22419
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
imp 22417 22424
imp 22425 89
imp 22411 22426
imp 707 22427
all 22428
all 22429
imp 22396 89
imp 22430 22431
imp 22432 89
imp 22433 89
imp 22396 22434
imp 22435 89
spec 22379 51 2805
+ 307 0
= 22438 22383
spec 22385 0 2805
= 22438 1
+ 51 51
= 1 22383
= 22383 1
= 1 22442
= 22442 1
+ 51 0
s 22447
= 22448 193
refl 22448
law 22450
subst 22449 22447 51 7498 22451
addS 51 0
law 22453
subst 22446 22448 307 22452 22454
refl 22442
law 22456
subst 22445 22442 307 22455 22457
= 22383 193
refl 22383
law 22460
subst 22459 19899 51 19914 22461
subst 22444 307 22442 22458 22462
subst 22443 22383 22442 22463 22461
+ 22442 0
add0 22442
law 22466
= 22438 20367
refl 22438
law 22469
subst 22468 307 22442 22458 22470
subst 22441 22465 22442 22467 22471
subst 22441 22442 22383 22464 22472
mp 22439 22440 22473
intro 22474
mp 22387 2805 22475
* 0 22383
+ 22477 51
= 51 22478
spec 22391 0 2805
= 1 22478
= 22478 1
+ 0 51
spec 3 51 2805
= 22478 20362
= 22477 1
* 0 22442
spec 49 22442 2805
= 22477 48
refl 22477
law 22490
subst 22489 22383 22442 22463 22491
subst 22486 22487 0 22488 22492
refl 22478
law 22494
subst 22485 22477 0 22493 22495
subst 22482 22483 51 22484 22496
subst 22481 22478 51 22497 22495
mp 22479 22480 22498
intro 22499
mp 22393 22476 22500
intro 22501
mp 22396 2805 22502
mp 22430 2805 16004
mp 22396 22504 22502
intro 22505
mp 22433 22503 22506
intro 22507
mp 22436 22437 22508
intro 22509
mp 22381 22382 22510
intro 22511
mp 722 22347 22512
intro 22513
intro 5637
mp 598 2805 22515
spec 13643 1 13644
spec 19414 5 22517
mp 186 22518 2805
mp 204 22519 2805
mp 7641 15990 22520
intro 22521
dne 22522
intro 22523
mp 697 22516 22524
intro 22525
intro 22526
gen 22527
gen 22528
mp 703 22514 22529
intro 22530
imp 585 89
all 22532
= 16577 17
imp 22534 89
all 22535
imp 22536 89
imp 22537 89
imp 1042 22538
imp 22539 89
imp 22540 89
all 22541
imp 22542 89
* 193 5
spec 575 22544 2805
spec 22543 17 22545
imp 1050 89
all 22547
imp 22548 89
spec 22547 1 2805
imp 16584 1050
* 827 1
+ 22552 5
= 22553 440
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
imp 3897 22558
imp 22559 89
imp 22560 3906
all 22561
= 578 642
imp 22563 89
all 22564
imp 22565 89
imp 22566 89
imp 331 22567
imp 22568 89
imp 22569 5354
all 22570
all 22571
spec 589 112 2805
spec 22572 17 22573
spec 22562 5 22574
spec 22551 1 22575
mp 585 22576 2805
mp 340 22550 22577
intro 22578
mp 22549 2805 22579
intro 22580
gen 22581
mp 22533 22546 22582
intro 22583
dne 22584
gen 22585
gen 22586
gen 22587
mp 596 22531 22588
intro 22589
mp 584 2805 16707
intro 22591
dne 22592
mp 331 2805 22593
mp 582 2805 2805
intro 22595
intro 22596
mp 584 2805 22597
intro 22598
dne 22599
spec 267 1 2805
= 1 16720
subst 22602 578 127 2805 16728
subst 13038 578 333 16729 22603
mp 334 22601 22604
intro 22605
mp 269 2805 22606
intro 22607
gen 22608
mp 581 22600 22609
intro 22610
dne 22611
mp 337 22594 22612
intro 22613
intro 22614
gen 22615
gen 22616
gen 22617
gen 22618
mp 590 22590 22619
intro 22620
= 564 168
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
imp 562 22626
imp 22627 89
imp 22628 89
all 22629
imp 22630 89
imp 574 22631
all 22632
= 7 168
imp 22634 89
all 22635
imp 22636 89
+ 1602 5
= 22638 0
imp 22639 89
all 22640
imp 22641 89
imp 22642 89
imp 22637 22643
imp 22644 89
imp 22645 89
all 22646
imp 22647 89
ind 574
+ 58 0
= 22650 0
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
imp 235 22655
imp 22656 89
spec 22646 0 2805
* 193 0
+ 22659 0
= 22660 0
spec 22652 0 2805
* 6 0
+ 22663 0
= 22664 1
mul0 193
law 22666
add0 22659
law 22668
subst 22665 22659 0 22667 22669
mp 22661 22662 22670
intro 22671
mp 22654 21922 22672
intro 22673
mp 22657 22658 22674
intro 22675
mp 22648 22649 22676
+ 997 5
= 22678 256
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
imp 7490 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
mp 568 2805 2805
intro 22689
intro 22690
mp 570 2805 22691
intro 22692
dne 22693
+ 9146 5
= 22695 402
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
imp 2663 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
= 6 256
imp 22706 89
= 6469 402
imp 22708 89
all 22709
imp 22710 89
+ 997 168
= 22712 256
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
imp 22711 22717
imp 22718 89
spec 22703 6 2805
imp 20333 89
imp 22721 6532
imp 13638 22722
spec 210 6 2805
spec 22723 256 22724
mp 15960 22725 2805
mp 22707 22726 2805
mp 22711 2805 22727
+ 563 6
= 22729 168
spec 22714 1 2805
+ 994 168
= 22732 1
s 564
s 16750
= 22735 193
refl 22734
law 22737
subst 22736 564 17 2805 22738
addS 563 5
law 22740
subst 22733 22734 168 22739 22741
mp 22730 22731 22742
intro 22743
mp 22716 22728 22744
intro 22745
mp 22719 22720 22746
intro 22747
mp 22705 2805 22748
intro 22749
+ 997 0
= 22751 256
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
imp 9011 22756
imp 22757 89
spec 22703 0 2805
spec 235 112 2805
mp 9011 2805 22760
* 256 193
+ 22762 0
= 22763 168
spec 22753 193 2805
+ 17153 0
= 22766 1
+ 563 256
= 16998 1
+ 64 1
+ 64 168
= 22770 22771
= 1 402
subst 22000 6 256 2805 22228
refl 256
law 22775
subst 22773 256 6 22774 22776
+ 58 6
refl 22778
law 22779
subst 22772 6 256 22777 22780
subst 22769 22729 168 22742 22781
mulS 256 1
law 22783
add0 22762
law 22785
subst 22767 22762 22768 22784 22786
subst 22767 22768 168 22782 22787
mp 22764 22765 22788
intro 22789
mp 22755 22761 22790
intro 22791
mp 22758 22759 22792
intro 22793
mp 22705 2805 22794
intro 22795
mp 22707 22750 22796
intro 22797
dne 22798
mp 22705 2805 22799
intro 22800
gen 22801
mp 567 22694 22802
intro 22803
dne 22804
intro 22805
mp 570 2805 16889
intro 22807
dne 22808
mp 562 22806 22809
mp 22688 2805 22810
intro 22811
gen 22812
mp 573 2805 22813
intro 22814
dne 22815
intro 22816
gen 22817
mp 22633 22677 22818
gen 22819
mp 576 22621 22820
intro 22821
= 0 244
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
imp 242 22827
imp 22828 89
= 0 265
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
imp 262 22834
imp 22835 89
= 169 20419
imp 22837 89
all 22838
imp 22839 89
* 1 20419
+ 22841 17
= 274 22842
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
imp 22840 22847
imp 22848 89
imp 6144 191
imp 1351 477
imp 22851 89
imp 22852 89
imp 6150 22853
imp 22854 89
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 22861 89
all 22862
imp 22863 89
imp 22864 89
all 22865
imp 22866 89
imp 6149 22867
imp 22868 89
imp 22850 22869
imp 22870 89
imp 22871 500
imp 22872 89
imp 22873 89
imp 22849 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
imp 22879 89
all 22880
imp 22881 89
= 0 522
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
imp 520 22887
imp 22888 89
imp 22889 89
imp 22882 22890
imp 22891 89
imp 22892 89
imp 22836 22893
imp 22894 89
imp 22895 89
all 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 255 22901
all 22902
imp 22903 89
imp 22829 22904
imp 22905 89
imp 22906 89
imp 22829 22907
imp 22908 89
imp 22909 89
all 22910
imp 22911 89
spec 553 0 2805
* 51 0
s 22914
= 231 22915
imp 22916 89
all 22917
imp 22918 89
* 1 22915
+ 22920 0
= 0 22921
imp 22922 89
all 22923
imp 22924 89
imp 22925 89
imp 22919 22926
imp 22927 89
* 256 0
s 22929
= 169 22930
imp 22931 89
all 22932
imp 22933 89
* 1 22930
+ 22935 17
= 0 22936
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
imp 22934 22941
imp 22942 89
* 514 0
s 22944
= 513 22945
imp 22946 89
all 22947
imp 22948 89
* 1 22945
+ 22950 18
= 0 22951
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
imp 22949 22956
imp 22957 89
imp 22958 89
imp 2490 22959
imp 22960 89
imp 22961 89
imp 22943 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
imp 22967 89
all 22968
imp 22969 89
imp 255 22970
all 22971
imp 22972 89
imp 22928 22973
imp 22974 89
imp 22975 89
imp 22928 22976
imp 22977 89
spec 22910 0 2805
spec 235 22914 2805
mp 22919 2805 22980
* 0 22915
+ 22982 0
= 0 22983
spec 22923 0 2805
= 1 22983
= 22983 1
+ 0 0
= 22983 20367
= 22982 1
* 0 51
spec 49 51 2805
= 22982 48
= 22915 193
mul0 51
law 22995
refl 22915
law 22997
subst 22994 22914 0 22996 22998
refl 22982
law 23000
subst 22993 22915 51 22999 23001
subst 22990 22991 0 22992 23002
refl 22983
law 23004
subst 22989 22982 0 23003 23005
subst 22987 22988 0 7576 23006
subst 22986 22983 0 23007 23005
mp 22984 22985 23008
intro 23009
mp 22925 22981 23010
intro 23011
mp 22928 2805 23012
mp 22972 23013 19425
intro 23014
mp 22975 23013 23015
intro 23016
mp 22978 22979 23017
intro 23018
mp 22912 22913 23019
intro 23020
gen 23021
gen 23022
gen 23023
mp 558 22822 23024
intro 23025
imp 97 235
spec 175 0 2805
spec 23027 1 23028
mp 97 23029 5634
gen 23030
mp 236 23026 23031
intro 23032
imp 117 89
= 221 220
* 112 193
= 220 23036
imp 23037 6578
imp 1954 23038
= 23036 221
= 112 5
imp 23040 23041
imp 17391 23042
all 23043
spec 226 5 2805
spec 23044 17 23045
spec 23039 1 23046
imp 21957 810
spec 206 17 2805
spec 23048 5 23049
mp 23034 23050 2805
mp 821 23047 23051
* 112 6
= 1 23053
refl 220
law 23055
subst 23054 220 221 2805 23056
mp 23035 23052 23057
subst 7214 5 17 23058 7476
mp 37 2805 23059
intro 23060
= 23036 220
imp 23062 6576
imp 132 23063
* 127 193
= 23065 221
= 127 5
imp 23066 23067
imp 15747 23068
all 23069
spec 226 17 2805
spec 23070 5 23071
spec 23064 1 23072
mp 117 23073 2805
mp 222 23074 2805
mp 37 2805 23075
intro 23076
mp 23034 23061 23077
intro 23078
dne 23079
intro 23080
gen 23081
gen 23082
gen 23083
mp 230 23033 23084
intro 23085
= 21559 0
= 127 128
= 1 7753
refl 7684
law 23090
subst 23089 7684 112 18812 23091
subst 23088 0 1 5670 23092
subst 8084 113 17 2805 23093
intro 23094
= 22770 0
= 11718 0
imp 23097 191
spec 218 64 2805
spec 23098 1 23099
+ 8093 5
= 23101 1
= 1 21966
mulS 1 5
law 23104
refl 21559
law 23106
subst 23103 21559 22770 23105 23107
subst 23102 21559 0 2805 23108
mp 23096 23100 23109
mp 191 23095 23110
intro 23111
+ 23053 21559
+ 23053 0
= 23113 23114
+ 1 21966
= 23116 20367
= 21966 0
imp 23117 23118
+ 1 21971
= 23120 13
= 21971 5
imp 23121 23122
all 23123
spec 46 21559 2805
spec 23124 0 23125
spec 23119 23053 23126
* 127 168
+ 23128 21966
= 23129 1
* 113 6
* 10462 168
= 23132 1
* 17 6
* 112 168
= 23135 1
+ 23128 0
= 1 23137
add0 23053
law 23139
refl 23114
law 23141
subst 23138 23114 23053 23140 23142
= 1 23128
refl 23053
law 23145
subst 23144 23053 23134 2805 23146
subst 23136 23053 23114 23143 23147
* 1 168
= 23132 23149
refl 23131
law 23151
subst 23150 113 17 2805 23152
subst 23133 23134 23114 23148 23153
+ 10952 112
+ 64 23155
+ 1 23156
= 1 23132
* 15757 10029
+ 5 127
* 23160 20318
= 23161 1
+ 1 64
+ 23163 23155
+ 20593 1
+ 5 11718
= 23165 23166
spec 22 64 17837
spec 23167 23155 23168
* 1 10029
* 112 10029
+ 23170 23171
* 5 20318
* 127 20318
+ 23173 23174
= 23175 1
+ 23163 23171
+ 20593 23174
= 23178 23165
= 23174 1
+ 112 10952
spec 18263 10952 18264
+ 18661 148
* 127 51
+ 23184 146
= 23185 1
+ 112 148
+ 127 146
= 23188 128
refl 23187
law 23190
subst 23189 148 10952 19182 23191
= 23185 20903
spec 53 112 2805
refl 23183
law 23195
subst 23193 18661 112 23194 23196
subst 23186 23187 23181 23192 23197
* 127 231
+ 23184 11465
= 23199 23200
spec 20671 51 20672
spec 23201 5 23202
subst 23180 23183 23181 23198 23203
subst 23180 23181 23155 23182 23204
refl 23177
law 23206
subst 23179 23171 23155 23205 23207
+ 1 23174
= 23175 23209
= 23173 1
+ 52 64
+ 7926 8093
+ 1 8093
= 23213 23214
refl 23212
law 23216
subst 23215 52 1 7929 23217
spec 17950 5 17951
subst 23211 23212 23163 23218 23219
refl 23172
law 23221
subst 23210 23170 23163 23220 23222
subst 23176 23177 23164 23208 23223
* 23160 1
+ 59 11465
= 23225 23226
spec 79 112 17961
spec 23227 10029 23228
subst 23162 23172 23164 23224 23229
subst 23162 23164 23157 23169 23230
* 15757 6
* 23160 168
= 23233 23225
refl 23232
law 23235
subst 23234 6 10029 20351 23236
spec 18263 1 18264
subst 23150 113 15757 23238 23152
subst 23133 23232 23159 23237 23239
subst 23133 23159 23157 23231 23240
subst 23158 23131 23157 23241 23152
+ 23155 23163
+ 10998 127
+ 23244 20593
= 23245 1
+ 64 112
+ 1 23247
+ 10952 23248
+ 8093 127
+ 5 23250
+ 10998 23251
= 23252 1
+ 10952 23247
+ 1 23254
+ 10998 23250
+ 5 23256
= 23257 8
+ 10998 11718
+ 8093 19777
= 23259 23260
spec 20795 64 20796
spec 23261 112 23262
refl 23255
law 23264
subst 23258 23254 23156 23263 23265
spec 20795 1 20796
spec 19779 23247 23267
subst 23253 23255 23157 23266 23268
+ 112 23163
+ 10952 23270
+ 127 20593
+ 10998 23272
= 23273 19777
= 23272 1
+ 112 64
+ 1 23276
+ 127 8093
+ 5 23278
= 23279 8
spec 18263 64 18264
refl 23277
law 23282
subst 23280 23276 23247 23281 23283
spec 18284 64 18285
subst 23275 23277 23248 23284 23285
refl 23271
law 23287
subst 23274 23270 23248 23286 23288
+ 23244 1
+ 10998 128
= 23290 23291
+ 10954 5
+ 23293 1
= 23294 20791
all 23295
spec 23 10952 2805
spec 23296 112 23297
spec 23292 23163 23298
subst 23246 23271 23249 23289 23299
subst 23246 23249 23157 23269 23300
+ 23155 21559
+ 23244 21966
= 23303 23290
= 21966 1
= 21966 59
subst 23306 6 10029 20351 23107
subst 23305 23170 23163 23220 23307
refl 23302
law 23309
subst 23304 21559 23163 23308 23310
= 23129 23116
= 23128 1
= 23128 11465
subst 23314 6 10029 20351 23146
subst 23313 23171 23155 23205 23315
refl 23113
law 23317
subst 23312 23053 23155 23316 23318
subst 23130 23302 23243 23311 23319
subst 23130 23243 23157 23301 23320
subst 23130 23157 23131 23242 23321
subst 23130 23131 23114 23154 23322
mp 23115 23127 23323
mp 23087 23112 23324
mp 6576 2805 23325
intro 23326
gen 23327
mp 116 2805 23328
intro 23329
dne 23330
intro 23331
intro 23332
gen 23333
gen 23334
gen 23335
mp 227 23086 23336
intro 23337
+ 5 193
= 23339 0
= 193 0
imp 23340 23341
imp 217 23342
all 23343
= 20367 0
imp 23345 597
ind 217
mp 23346 23347 22515
= 9 0
nz 8
law 23350
= 512 1
+ 17 6
= 1 23353
addS 5 1
law 23355
refl 23339
law 23357
subst 23354 23339 9 23356 23358
subst 23352 23339 0 2805 23359
mp 23349 23351 23360
intro 23361
dne 23362
intro 23363
intro 23364
gen 23365
mp 23344 23348 23366
gen 23367
mp 219 23338 23368
intro 23369
spec 14983 1 14984
mp 108 23371 2805
mp 187 23372 2805
mp 186 22518 23373
mp 204 23374 2805
mp 7641 15990 23375
intro 23376
dne 23377
intro 23378
intro 23379
gen 23380
gen 23381
mp 215 23370 23382
intro 23383
spec 1947 1 2805
= 6679 1
= 1 133
refl 135
law 23388
subst 23387 135 17 2805 23389
subst 6600 17 135 23390 6602
= 6679 128
+ 51 15757
+ 112 193
+ 127 6
= 1 23395
= 23395 1
+ 112 231
+ 127 10029
= 23399 1
+ 51 113
+ 51 10462
= 23402 231
refl 23401
law 23404
subst 23403 113 15757 23238 23405
+ 127 231
+ 51 128
= 23407 23408
spec 18275 51 18276
spec 23409 1 23410
subst 23400 23401 23393 23406 23411
= 23395 128
refl 23394
law 23414
subst 23413 193 231 20381 23415
subst 23397 23398 23393 23412 23416
subst 23396 23394 23393 23417 23415
+ 18616 1
+ 18023 5
= 23420 1
+ 18023 1
= 23422 23408
spec 10033 112 10034
spec 23423 1 23424
subst 23421 23401 23393 23406 23425
= 6679 13
refl 439
law 23428
subst 23427 256 18616 18822 23429
subst 23386 23419 23393 23426 23430
subst 23386 23393 23394 23418 23431
subst 23392 193 5 21113 23432
subst 23386 135 17 23391 23433
mp 1912 23385 23434
intro 23435
mp 1949 2805 23436
intro 23437
gen 23438
mp 196 5683 23439
intro 23440
dne 23441
mp 1915 2805 23442
intro 23443
= 112 113
= 1 7684
refl 7676
law 23447
subst 23446 7676 17 20741 23448
subst 23445 0 1 5670 23449
subst 6580 25 5 2805 23450
mp 37 2805 23451
intro 23452
dne 23453
mp 1915 2805 23454
intro 23455
mp 192 23444 23456
intro 23457
dne 23458
mp 1915 2805 23459
intro 23460
gen 23461
mp 107 2805 23462
intro 23463
dne 23464
intro 23465
intro 23466
gen 23467
gen 23468
mp 211 23384 23469
intro 23470
imp 1513 6478
all 23472
imp 206 23473
all 23474
imp 97 89
imp 23476 5601
all 23477
ind 206
mp 97 2805 5634
intro 23480
dne 23481
intro 23482
gen 23483
mp 23478 23479 23484
spec 175 1 2805
spec 174 17 23486
spec 23048 1 2805
= 403 6
imp 23489 89
all 23490
imp 23491 89
imp 1061 23492
spec 175 17 2805
spec 23493 1 23494
mp 121 23495 2805
subst 4669 193 5 21113 23496
mp 1915 2805 23497
intro 23498
mp 773 23488 23499
mp 765 23487 23500
subst 21953 193 5 21113 23501
mp 5489 2805 23502
intro 23503
gen 23504
mp 196 5683 23505
intro 23506
dne 23507
mp 6478 2805 23508
intro 23509
spec 97 6 2805
subst 6537 0 1 5670 23511
mp 6478 2805 23512
intro 23513
mp 192 23510 23514
intro 23515
dne 23516
intro 23517
gen 23518
intro 23519
gen 23520
mp 23475 23485 23521
mp 207 23471 23522
intro 23523
imp 23341 89
= 6 193
imp 23526 89
all 23527
imp 23528 89
imp 23525 23529
imp 198 23530
all 23531
imp 597 89
= 0 193
imp 23534 89
all 23535
imp 23536 89
imp 23533 23537
ind 198
mp 597 2805 5637
intro 23540
dne 23541
intro 23542
mp 23538 23539 23543
= 193 193
spec 23527 1 2805
refl 193
law 23547
mp 23545 23546 23548
intro 23549
intro 23550
intro 23551
gen 23552
mp 23532 23544 23553
mp 199 23524 23554
intro 23555
spec 110 1 2805
spec 109 5 23557
subst 7214 5 1 2805 7476
mp 4788 23558 23559
mp 204 22519 23560
mp 7641 15990 23561
intro 23562
intro 23563
gen 23564
gen 23565
mp 190 23556 23566
intro 23567
nz 1
law 23569
= 23339 7674
+ 1 6
= 23572 20367
= 6 0
imp 23573 23574
+ 1 168
= 23576 13
= 168 5
imp 23577 23578
all 23579
spec 46 193 2805
spec 23580 0 23581
spec 23575 5 23582
= 23353 1
= 1 7676
refl 7674
law 23586
subst 23585 7674 5 7921 23587
subst 20317 5 7674 23588 2805
+ 17 10029
= 23590 1
+ 17 231
= 23592 20327
spec 18118 51 18119
spec 23593 1 23594
subst 23591 10031 20314 20325 23595
= 23353 25
subst 23597 193 231 20381 23358
subst 23584 19276 20314 23596 23598
subst 23584 20314 7 20356 23599
subst 23584 7 7674 23589 23600
mp 23571 23583 23601
mp 23341 23570 23602
mp 89 2805 23603
intro 23604
gen 23605
mp 179 2805 23606
intro 23607
dne 23608
intro 23609
gen 23610
mp 182 23568 23611
intro 23612
spec 22238 1 2805
+ 256 5
= 23615 193
= 1 135
refl 25
law 23618
subst 23617 25 5 2805 23619
subst 7214 5 25 23620 7476
= 23615 1
+ 51 42
s 25
= 1 4552
= 4552 1
+ 42 51
+ 5 112
+ 23628 51
= 23629 1
+ 1 20318
spec 19277 17 19279
+ 1 20336
+ 5 18805
= 23634 8
refl 23633
law 23636
subst 23635 20336 20318 20736 23637
+ 23628 1
= 23639 18116
spec 22 17 17837
spec 23640 51 23641
subst 23630 23633 23631 23638 23642
subst 23630 23631 23623 23632 23643
s 42
= 1 23629
+ 42 0
s 23647
+ 23628 0
s 23649
= 23650 193
add0 42
law 23652
refl 23648
law 23654
subst 23651 23647 42 23653 23655
addS 42 0
law 23657
subst 23630 23648 23645 23656 23658
refl 23627
law 23660
subst 23646 23627 23645 23659 23661
= 4552 193
spec 15758 1 15759
refl 23624
law 23665
subst 23663 25 42 23664 23666
subst 23626 23645 23627 23662 23667
subst 23626 23627 23623 23644 23668
subst 23625 23624 23623 23669 23666
+ 18616 5
= 23671 1
+ 51 135
= 23673 231
refl 20327
law 23675
subst 23674 25 42 23664 23676
= 23419 23401
spec 10033 17 10034
spec 23678 1 23679
subst 23672 20327 23623 23677 23680
= 23615 13
refl 169
law 23683
subst 23682 168 20318 20751 23684
subst 23622 20326 23623 23681 23685
subst 23622 23623 23624 23670 23686
subst 23616 25 5 23621 23687
mp 170 23614 23688
intro 23689
mp 22240 2805 23690
intro 23691
gen 23692
mp 107 2805 23693
intro 23694
dne 23695
intro 23696
gen 23697
gen 23698
mp 176 23613 23699
intro 23700
spec 130 1 2805
+ 113 5
= 23703 18
= 10463 113
= 10462 112
imp 23705 23706
= 15453 8
= 15452 5
imp 23708 23709
all 23710
spec 40 113 2805
spec 23711 17 23712
spec 23707 5 23713
+ 10462 17
= 23715 1
+ 1 23628
+ 133 5
= 1 23718
= 23718 1
+ 17 127
+ 23721 5
= 23722 1
+ 5 15757
spec 32 112 18134
+ 17 10462
= 23726 25
refl 18116
law 23728
subst 23727 113 15757 23238 23729
+ 23721 1
+ 17 128
= 23731 23732
spec 17796 112 17797
spec 23733 1 23734
subst 23723 18116 23724 23730 23735
subst 23723 23724 23717 23725 23736
= 23718 13
spec 18263 5 18264
refl 159
law 23740
subst 23738 135 23628 23739 23741
subst 23720 23639 23717 23737 23742
subst 23719 159 23717 23743 23741
+ 15757 5
+ 23160 17
= 23746 1
+ 1 135
+ 5 133
= 23749 8
refl 23748
law 23751
subst 23750 135 23628 23739 23752
+ 23160 1
= 23754 18283
spec 22 112 17837
spec 23755 5 23756
subst 23747 23748 23717 23753 23757
= 23715 42
refl 23703
law 23760
subst 23759 113 15757 23238 23761
subst 23716 23745 23717 23758 23762
subst 23716 23717 159 23744 23763
subst 23716 159 18 2805 23764
mp 23704 23714 23765
mp 114 23702 23766
intro 23767
mp 132 2805 23768
intro 23769
gen 23770
mp 162 2805 23771
intro 23772
dne 23773
intro 23774
gen 23775
gen 23776
gen 23777
mp 167 23701 23778
intro 23779
+ 11454 1
= 23781 146
imp 23782 89
all 23783
imp 23784 89
+ 11456 1
= 23786 11454
imp 23787 89
all 23788
imp 23789 89
+ 10952 11465
+ 11454 23791
= 23792 146
spec 23788 23791 2805
+ 10998 64
+ 11456 23795
= 23796 8127
= 1 17694
refl 906
law 23799
subst 23798 906 127 2805 23800
subst 12989 127 906 23801 13128
* 17694 5
+ 10998 23803
+ 11456 23804
* 17694 1
= 23805 23806
= 1 10462
refl 113
law 23809
subst 23808 113 17 2805 23810
subst 6600 17 113 23811 6602
= 23805 1
+ 10952 10954
+ 11494 23814
+ 64 23815
* 906 113
* 17694 10462
= 1 23818
= 23818 1
+ 5 263
* 23821 15757
+ 17 440
* 23823 23160
= 23824 1
+ 64 10952
+ 11494 10954
+ 23826 23827
+ 8093 10998
+ 8851 10971
+ 23829 23830
= 23831 1
+ 10952 23827
+ 64 23833
+ 10998 23830
+ 8093 23835
= 23836 11718
+ 10998 17768
+ 8851 19777
= 23838 23839
spec 20795 11494 20796
spec 23840 10954 23841
refl 23834
law 23843
subst 23837 23833 23815 23842 23844
+ 23829 1
= 23846 23260
spec 12631 10952 12632
spec 23847 23827 23848
subst 23832 23834 23816 23845 23849
* 5 15757
* 263 15757
+ 23851 23852
* 17 23160
* 440 23160
+ 23854 23855
= 23856 1
+ 23826 23852
+ 23829 23855
= 23859 23846
= 23855 1
+ 11502 11454
+ 8859 11456
= 23863 1
+ 11494 11454
+ 8851 11456
= 23866 17768
refl 23865
law 23868
subst 23867 11454 10954 11459 23869
+ 1 11456
= 23863 23871
refl 23862
law 23873
subst 23872 11502 11494 11507 23874
subst 23864 23865 23827 23870 23875
* 440 8
+ 8859 8076
= 23877 23878
spec 11582 1 11583
spec 23879 112 23880
subst 23861 23862 23827 23876 23881
refl 23858
law 23883
subst 23860 23852 23827 23882 23884
+ 1 23855
= 23856 23886
= 23854 1
+ 59 10952
+ 69 10998
= 23890 20615
refl 23889
law 23892
subst 23891 59 64 11732 23893
spec 72 112 12152
subst 23888 23889 23826 23894 23895
refl 23853
law 23897
subst 23887 23851 23826 23896 23898
subst 23857 23858 23828 23885 23899
* 23823 1
+ 70 8076
= 23901 23902
spec 11766 263 11767
spec 23903 15757 23904
subst 23825 23853 23828 23900 23905
subst 23825 23828 23816 23850 23906
* 23821 113
* 23823 10462
= 23909 23901
refl 23908
law 23911
subst 23910 113 15757 23238 23912
* 1 10462
= 23818 23914
spec 10134 5 10135
refl 23817
law 23917
subst 23915 906 23821 23916 23918
subst 23820 23908 23822 23913 23919
subst 23820 23822 23816 23907 23920
subst 23819 23817 23816 23921 23918
+ 11494 10952
+ 64 23923
+ 10954 23924
+ 8851 10998
+ 8093 23926
+ 10971 23927
= 23928 1
+ 10954 23923
+ 64 23930
+ 10971 23926
+ 8093 23932
= 23933 11718
= 23932 1
+ 10954 10952
+ 11494 23936
+ 10971 10998
+ 8851 23938
= 23939 17768
+ 10971 1
+ 1 10971
= 23941 23942
spec 15 10954 2805
spec 23943 10952 23944
refl 23937
law 23946
subst 23940 23936 23814 23945 23947
+ 10971 17768
+ 8851 23941
= 23949 23950
+ 10992 8
+ 10992 1
+ 5 23953
= 23952 23954
all 23955
spec 34 10954 2805
spec 23956 11494 23957
spec 23951 10952 23958
subst 23935 23937 23815 23948 23959
refl 23931
law 23961
subst 23934 23930 23815 23960 23962
+ 10971 11718
+ 8093 23941
= 23964 23965
spec 23956 64 23957
spec 23966 23923 23967
subst 23929 23931 23816 23963 23968
* 906 1
+ 10952 23970
+ 10954 23971
+ 10971 23804
= 23973 23941
= 23804 1
+ 64 11494
+ 10952 23976
+ 8093 8851
+ 10998 23978
= 23979 1
+ 10952 11494
+ 64 23981
+ 10998 8851
+ 8093 23983
= 23984 11718
spec 20616 11494 20617
refl 23982
law 23987
subst 23985 23981 23923 23986 23988
spec 23261 11494 23262
subst 23980 23982 23924 23989 23990
= 23804 19777
= 23803 1
* 23821 1
* 23823 5
= 23995 1
+ 59 11502
+ 69 8859
= 23998 1
+ 64 11502
+ 8093 8859
= 24001 11718
refl 24000
law 24003
subst 24002 11502 11494 11507 24004
= 23998 12166
refl 23997
law 24007
subst 24006 59 64 11732 24008
subst 23999 24000 23976 24005 24009
spec 23903 1 23904
subst 23996 23997 23976 24010 24011
= 23803 64
refl 23970
law 24014
subst 24013 906 23821 23916 24015
subst 23993 23994 23976 24012 24016
refl 23971
law 24018
subst 23992 23970 23976 24017 24019
subst 23975 23977 23924 23991 24020
refl 23972
law 24022
subst 23974 23971 23924 24021 24023
+ 1 23804
= 23805 24025
+ 11454 23971
refl 24027
law 24028
subst 24026 11454 10954 11459 24029
subst 23813 23972 23925 24024 24030
subst 23813 23925 23816 23969 24031
subst 23813 23816 23817 23922 24032
subst 23807 113 17 23812 24033
subst 23797 906 127 23802 24034
mp 23793 23794 24035
intro 24036
mp 23790 2805 24037
intro 24038
gen 24039
mp 116 2805 24040
intro 24041
dne 24042
mp 23785 2805 24043
intro 24044
gen 24045
mp 131 2805 24046
intro 24047
dne 24048
intro 24049
intro 24050
gen 24051
gen 24052
gen 24053
gen 24054
mp 158 23780 24055
intro 24056
+ 1241 1
= 24058 133
imp 24059 89
all 24060
imp 24061 89
+ 6108 1
= 24063 1241
imp 24064 89
all 24065
imp 24066 89
+ 1241 8
= 24068 133
spec 24065 8 2805
+ 6108 18
= 24071 15757
+ 17694 1
= 24071 24073
= 24071 1
+ 112 263
+ 5 24076
+ 1 24077
+ 906 113
+ 17694 10462
= 1 24080
= 24080 1
+ 23821 15757
+ 23823 23160
= 24084 1
+ 1 24076
+ 5 24086
spec 32 24076 18134
+ 263 15757
+ 5 24089
+ 440 23160
+ 17 24091
= 24092 25
= 24091 1
+ 1 1241
+ 5 6108
= 24096 8
spec 10134 112 10135
refl 24095
law 24099
subst 24097 1241 24076 24098 24100
+ 440 8
+ 5 1309
= 24102 24103
spec 9995 1 9996
spec 24104 112 24105
subst 24094 24095 24086 24101 24106
refl 24090
law 24108
subst 24093 24089 24086 24107 24109
+ 23823 1
+ 17 1309
= 24111 24112
spec 17796 263 17797
spec 24113 15757 24114
subst 24085 24090 24087 24110 24115
subst 24085 24087 24078 24088 24116
+ 23821 113
+ 23823 10462
= 24119 24111
refl 24118
law 24121
subst 24120 113 15757 23238 24122
+ 1 10462
= 24080 24124
refl 24079
law 24126
subst 24125 906 23821 23916 24127
subst 24082 24118 24083 24123 24128
subst 24082 24083 24078 24117 24129
subst 24081 24079 24078 24130 24127
+ 24076 13
+ 127 440
+ 24133 17846
= 24134 1
+ 1 23821
+ 112 24136
+ 5 23823
+ 127 24138
= 24139 1
+ 112 23821
+ 1 24141
+ 127 23823
+ 5 24143
= 24144 8
+ 127 25
= 24146 23732
spec 18275 5 18276
spec 24147 263 24148
refl 24142
law 24150
subst 24145 24141 24077 24149 24151
spec 18284 23821 18285
subst 24140 24142 24078 24152 24153
+ 263 13
+ 112 24155
+ 440 17846
+ 127 24157
= 24158 128
= 24157 1
+ 1 906
+ 5 17694
= 24162 8
refl 24161
law 24164
subst 24163 906 23821 23916 24165
spec 24104 5 24105
subst 24160 24161 24136 24166 24167
refl 24156
law 24169
subst 24159 24155 24136 24168 24170
+ 24133 1
+ 127 1309
= 24172 24173
+ 906 1
= 24175 18272
all 24176
spec 23 112 2805
spec 24177 263 24178
spec 24174 13 24179
subst 24135 24156 24137 24171 24180
subst 24135 24137 24078 24154 24181
+ 24076 8
+ 24133 18
= 24184 24172
refl 24183
law 24186
subst 24185 8 13 18076 24187
+ 1 18
= 24071 24189
refl 24068
law 24191
subst 24190 1241 24076 24098 24192
subst 24075 24183 24132 24188 24193
subst 24075 24132 24078 24182 24194
subst 24075 24078 24079 24131 24195
subst 24074 113 17 23812 24196
subst 24072 906 127 23802 24197
mp 24069 24070 24198
intro 24199
mp 24067 2805 24200
intro 24201
gen 24202
mp 116 2805 24203
intro 24204
dne 24205
mp 24062 2805 24206
intro 24207
gen 24208
mp 131 2805 24209
intro 24210
dne 24211
intro 24212
intro 24213
gen 24214
gen 24215
gen 24216
gen 24217
mp 145 24057 24218
intro 24219
= 10464 17
spec 22151 8 2805
+ 263 18
= 24223 1
= 24223 13
= 1 15452
subst 24226 10462 112 2805 15581
subst 5991 112 10462 24227 5993
+ 1 23160
+ 15452 5
= 1 24230
= 24230 1
+ 15754 5
= 24233 1
+ 5 13104
spec 32 127 18134
+ 17 906
= 24237 25
spec 12611 1 12612
refl 18283
law 24240
subst 24238 128 13104 24239 24241
+ 15754 1
+ 17 299
= 24243 24244
spec 17796 127 17797
spec 24245 1 24246
subst 24234 18283 24235 24242 24247
subst 24234 24235 24229 24236 24248
= 24230 13
spec 12611 5 12612
refl 10463
law 24252
subst 24250 10462 23160 24251 24253
subst 24232 23754 24229 24249 24254
subst 24231 10463 24229 24255 24253
+ 127 13
+ 263 17846
= 24258 1
+ 5 15452
= 24260 8
refl 24124
law 24262
subst 24261 10462 23160 24251 24263
all 24104
spec 34 127 2805
spec 24265 1 24266
spec 18274 5 24267
subst 24259 24124 24229 24264 24268
= 24223 299
refl 10464
law 24271
subst 24270 8 13 18076 24272
subst 24224 24257 24229 24269 24273
subst 24224 24229 10463 24256 24274
subst 24225 10462 112 24228 24275
subst 24224 113 17 23812 24276
mp 24221 24222 24277
intro 24278
mp 22153 2805 24279
intro 24280
gen 24281
mp 116 2805 24282
intro 24283
dne 24284
mp 17391 2805 24285
intro 24286
gen 24287
mp 116 2805 24288
intro 24289
dne 24290
intro 24291
intro 24292
gen 24293
gen 24294
gen 24295
mp 126 24220 24296
intro 24297
= 7674 1
spec 106 0 2805
= 7676 1
subst 24301 5 1 2805 7921
mp 24299 24300 24302
intro 24303
intro 24304
gen 24305
gen 24306
mp 111 24298 24307
intro 24308
= 20362 193
spec 100 51 2805
= 1 6
subst 24312 193 231 20381 23548
subst 20366 231 193 24313 20364
mp 24310 24311 24314
intro 24315
gen 24316
mp 103 24309 24317
intro 24318
spec 95 1 2805
spec 3 1 2805
mp 3 24320 24321
intro 24322
gen 24323
mp 98 24319 24324
intro 24325
= 20367 1
spec 90 0 2805
mp 24327 24328 20371
intro 24329
gen 24330
mp 93 24326 24331
intro 24332
* 69 193
* 17 221
= 24334 24335
imp 84 24336
all 24337
* 1 0
* 5 24339
= 671 24340
ind 84
* 69 0
= 24343 1
* 5 0
* 17 0
= 24346 70
= 1 24345
mul0 1
law 24349
refl 24339
law 24351
subst 24348 24339 0 24350 24352
refl 24345
law 24354
subst 24347 0 24339 24353 24355
= 1 24346
mul0 5
law 24358
subst 24357 24345 0 24359 24355
subst 5628 24345 24340 24356 24360
mul0 59
law 24362
subst 24344 0 24340 24361 24363
mp 24341 24342 24364
* 795 6
= 24366 1
+ 82 69
* 795 5
+ 24369 795
= 24370 1
+ 83 69
+ 21036 795
= 24373 1
+ 59 5
* 17 24375
+ 69 17
* 112 24377
= 24378 739
= 1 23134
mulS 5 1
law 24381
refl 221
law 24383
subst 24380 221 24375 24382 24384
refl 24376
law 24386
subst 24379 24375 221 24385 24387
= 1 24378
+ 69 1
* 112 24390
+ 21036 739
= 24391 24392
spec 18675 59 18676
spec 24393 5 24394
subst 24389 24376 24372 24395 24387
subst 24374 24376 24335 24388 24396
= 24370 20123
refl 24368
law 24399
subst 24398 82 83 2805 24400
subst 24371 24372 24335 24397 24401
mulS 69 1
law 24403
subst 24367 24368 24335 24402 24404
intro 24405
gen 24406
mp 24338 24365 24407
gen 24408
gen 24409
mp 87 24333 24410
intro 24411
* 3952 5
= 24413 1
* 1 18
* 5 3952
= 24416 1
+ 11729 64
+ 10952 8093
= 24419 1
+ 70 64
+ 148 8093
+ 148 1
= 24422 24423
spec 66 1 2805
spec 65 5 24425
refl 24421
law 24427
subst 24424 64 59 24426 24428
= 24419 23214
spec 65 17 24425
refl 24418
law 24432
subst 24430 11729 70 24431 24433
subst 24420 24421 77 24429 24434
* 5 113
+ 10952 59
= 24436 24437
spec 73 17 17936
spec 24438 5 24439
subst 24417 24418 77 24435 24440
* 3952 1
* 1 3952
= 24442 24443
spec 66 18 2805
spec 24444 1 24445
subst 24414 24415 77 24441 24446
gen 24447
gen 24448
gen 24449
mp 81 24412 24450
intro 24451
* 17 23339
+ 69 220
= 24453 24454
imp 72 24455
all 24456
* 5 20367
+ 59 24345
= 24458 24459
ind 72
* 17 7674
= 24462 1
= 69 1
+ 59 0
+ 69 0
= 24466 24390
refl 24465
law 24468
subst 24467 0 24345 24360 24469
= 1 24466
add0 59
law 24472
subst 24471 24465 59 24473 24469
subst 24464 24465 24459 24470 24474
= 24462 70
refl 24458
law 24477
subst 24476 20367 1 20371 24478
subst 24463 59 24459 24475 24479
mp 24460 24461 24480
* 112 23353
= 24482 1
* 17 9
* 112 512
= 24485 1
+ 68 17
* 112 18
+ 24488 112
= 24489 1
+ 71 17
+ 795 148
+ 24492 112
= 24493 1
+ 70 17
+ 69 24495
+ 148 112
+ 795 24497
+ 795 1
= 24498 24499
mulS 17 1
law 24501
subst 23054 220 24495 24502 23056
refl 24496
law 24504
subst 24500 24495 220 24503 24505
+ 24492 1
+ 795 24423
= 24507 24508
+ 12805 5
+ 24510 1
+ 12805 8
= 24511 24512
all 24513
spec 23 69 2805
spec 24514 70 24515
spec 24509 17 24516
subst 24494 24496 24454 24506 24517
= 24489 15757
refl 24487
law 24520
subst 24519 68 71 2805 24521
subst 24490 24491 24454 24518 24522
mulS 17 8
law 24524
subst 24486 24487 24454 24523 24525
= 24482 739
refl 24453
law 24528
subst 24527 23339 9 23356 24529
subst 24483 24484 24454 24526 24530
intro 24531
gen 24532
mp 24457 24481 24533
gen 24534
gen 24535
mp 75 24452 24536
intro 24537
= 221 22544
imp 65 24539
all 24540
= 24339 48
ind 65
= 24345 1
* 0 5
= 1 24545
spec 49 1 2805
refl 48
law 24548
subst 24546 48 0 24547 24549
subst 24544 0 48 24550 24350
mp 24542 24543 24551
= 23134 1
= 24377 1
+ 64 5
= 1 14999
spec 62 1 2805
spec 61 5 24557
refl 22544
law 24559
subst 24556 22544 24555 24558 24560
= 24377 42
refl 24375
law 24563
subst 24562 59 64 2805 24564
subst 24554 24555 22544 24561 24565
subst 24553 24375 22544 24566 24382
intro 24567
gen 24568
mp 24541 24552 24569
gen 24570
mp 67 24538 24571
intro 24572
* 6 193
+ 221 193
= 24574 24575
imp 61 24576
all 24577
+ 24339 0
= 22659 24579
ind 61
= 22663 1
+ 24345 0
= 1 24583
add0 24339
law 24585
refl 24579
law 24587
subst 24584 24579 24339 24586 24588
subst 5628 24339 24579 24589 24353
subst 24582 0 24579 24590 22667
mp 24580 24581 24591
* 168 6
= 24593 1
+ 341 168
= 24595 1
+ 60 6
+ 69 5
+ 24598 168
= 24599 1
+ 60 5
s 24601
+ 24598 17
s 24603
= 24604 1
+ 24375 1
s 24606
+ 24377 5
s 24608
= 24609 1
+ 24375 193
+ 24377 6
= 24612 23572
refl 24611
law 24614
subst 24613 24375 221 24385 24615
= 1 24612
addS 24375 1
law 24618
subst 24617 24611 24607 24619 24615
subst 24610 24611 24575 24616 24620
= 24604 193
+ 24598 1
+ 24390 5
= 24623 24624
+ 889 1
+ 24499 5
= 24626 24627
all 24628
spec 29 59 2805
spec 24629 1 24630
spec 24625 5 24631
refl 24602
law 24633
subst 24622 24601 24606 24632 24634
subst 24605 24607 24575 24621 24635
addS 60 5
law 24637
subst 24600 24602 24575 24636 24638
= 24595 23576
subst 24640 58 60 2805 22780
subst 24596 24597 24575 24639 24641
mulS 6 1
law 24643
subst 24594 22778 24575 24642 24644
intro 24645
gen 24646
mp 24578 24592 24647
gen 24648
mp 63 24573 24649
intro 24650
* 51 193
= 24652 193
imp 56 24653
all 24654
= 22914 0
ind 56
mp 24656 24657 22996
* 51 6
= 24659 1
+ 55 51
+ 237 51
= 24662 1
+ 55 0
s 24664
+ 237 0
s 24666
= 24667 1
s 55
= 238 193
refl 24669
law 24671
subst 24670 55 1 2805 24672
= 24667 193
add0 55
law 24675
refl 24665
law 24677
subst 24674 24664 55 24676 24678
subst 24668 24669 193 24673 24679
addS 55 0
law 24681
subst 24663 24665 193 24680 24682
mulS 51 1
law 24684
subst 24660 24661 193 24683 24685
intro 24686
gen 24687
mp 24655 24658 24688
mp 57 24651 24689
intro 24690
= 7926 1
+ 24339 1
+ 24345 5
= 24694 1
= 24694 13
refl 24693
law 24697
subst 24696 24339 0 24350 24698
subst 24695 2 1 24321 24699
mulS 1 0
law 24701
subst 24692 24693 1 24700 24702
gen 24703
mp 54 24691 24704
intro 24705
* 0 193
= 24707 0
imp 49 24708
all 24709
* 0 0
= 24711 0
ind 49
mul0 0
law 24714
mp 24712 24713 24715
* 0 6
= 24717 1
+ 48 0
+ 24545 0
= 24720 1
add0 48
law 24722
subst 24721 48 0 2805 24723
mulS 0 1
law 24725
subst 24718 24719 0 24724 24726
intro 24727
gen 24728
mp 24710 24716 24729
mp 50 24706 24730
intro 24731
= 113 25
imp 24733 6576
= 128 8
imp 24735 23067
all 24736
spec 40 17 2805
spec 24737 5 24738
spec 24734 1 24739
= 135 1
= 23628 1
spec 14 5 20363
subst 24742 13 8 24743 2805
subst 24741 42 8 24744 23664
mp 36 24740 24745
intro 24746
gen 24747
gen 24748
gen 24749
mp 47 24732 24750
intro 24751
+ 17 193
= 24753 23339
imp 24754 37
imp 38 24755
all 24756
= 7674 20367
imp 24758 104
ind 38
subst 24301 20367 1 20371 2805
subst 7324 7674 1 24761 23588
intro 24762
mp 24759 24760 24763
= 23624 9
inj 25 8
law 24766
+ 112 6
= 24768 1
subst 24769 23339 9 23356 2805
= 1 24768
addS 17 1
law 24772
refl 24753
law 24774
subst 24771 24753 23624 24773 24775
subst 23626 24753 9 24770 24776
mp 24765 24767 24777
mp 36 2805 24778
intro 24779
intro 24780
gen 24781
mp 24757 24764 24782
gen 24783
gen 24784
mp 41 24752 24785
intro 24786
+ 112 18
= 24788 1
+ 3952 5
= 24790 1
+ 17846 1
+ 17 112
+ 24793 1
= 24794 18535
spec 17796 17 17797
spec 24795 1 24796
= 24790 13
spec 15758 5 15759
refl 19
law 24800
subst 24798 18 17846 24799 24801
subst 24791 24792 31 24797 24802
= 1 24790
+ 3952 1
= 24805 18534
spec 10466 5 10467
spec 24806 1 24807
subst 24804 19 20 24808 24801
subst 24789 19 31 24803 24809
gen 24810
gen 24811
gen 24812
mp 35 24787 24813
intro 24814
+ 17 13
+ 135 17
= 1 24817
spec 10466 1 10467
spec 17795 5 24819
refl 26
law 24821
subst 24818 26 24816 24820 24822
= 24788 113
refl 20
law 24825
subst 24824 8 13 18076 24826
subst 24789 24816 26 24823 24827
subst 24791 20 26 24828 24808
gen 24829
gen 24830
gen 24831
mp 30 24815 24832
intro 24833
+ 18 193
+ 17 23339
= 24835 24836
imp 21 24837
all 24838
+ 8 0
+ 5 20367
= 24840 24841
ind 21
+ 18 0
= 24844 1
= 18 25
= 1 7674
refl 20367
law 24848
subst 24847 20367 1 20371 24849
subst 24846 1 20367 24850 7502
add0 8
law 24852
subst 24845 8 24841 24851 24853
mp 24842 24843 24854
+ 3952 6
= 24856 1
s 19
s 24790
= 24859 1
s 20
s 24788
= 24862 1
+ 17 9
+ 112 512
= 24865 113
refl 24864
law 24867
subst 24866 9 23339 23359 24868
= 1 24865
addS 17 8
law 24871
subst 24870 24864 24861 24872 24868
subst 24863 24864 24836 24869 24873
= 24859 193
refl 24858
law 24876
subst 24875 19 20 2805 24877
subst 24860 24861 24836 24874 24878
addS 18 1
law 24880
subst 24857 24858 24836 24879 24881
intro 24882
gen 24883
mp 24839 24855 24884
gen 24885
gen 24886
mp 24 24834 24887
intro 24888
= 23339 20309
imp 14 24890
all 24891
= 20367 2
ind 14
= 1 14038
refl 2
law 24896
subst 24895 2 1 24321 24897
subst 24299 1 2 24898 20371
mp 24893 24894 24899
s 13
= 1 20312
spec 11 1 2805
spec 10 5 24903
subst 24902 20309 24901 24904 20383
= 512 193
refl 9
law 24907
subst 24906 8 13 2805 24908
subst 23352 24901 20309 24905 24909
subst 23584 9 20309 24910 23356
intro 24911
gen 24912
mp 24892 24900 24913
gen 24914
mp 16 24889 24915
intro 24916
+ 6 193
s 23339
= 24918 24919
imp 10 24920
all 24921
+ 193 0
= 24923 20368
ind 10
+ 6 0
= 24926 1
subst 23526 1 20367 24850 23548
add0 193
law 24929
subst 24927 193 20368 24928 24930
mp 24924 24925 24931
+ 168 6
= 24933 1
s 7
s 20315
= 24936 1
s 9
s 512
= 24939 193
refl 24938
law 24941
subst 24940 9 23339 23359 24942
= 24936 193
refl 24935
law 24945
subst 24944 7 9 2805 24946
subst 24937 24938 24919 24943 24947
addS 6 1
law 24949
subst 24934 24935 24919 24948 24950
intro 24951
gen 24952
mp 24922 24932 24953
gen 24954
mp 12 24917 24955
intro 24956
+ 0 193
= 24958 193
imp 3 24959
all 24960
= 22988 0
ind 3
mp 24962 24963 7576
+ 0 6
= 24965 1
s 2
s 14038
= 24968 193
refl 24967
law 24970
subst 24969 2 1 2805 24971
addS 0 1
law 24973
subst 24966 24967 193 24972 24974
intro 24975
gen 24976
mp 24961 24964 24977
mp 4 24957 24978"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) :=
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
