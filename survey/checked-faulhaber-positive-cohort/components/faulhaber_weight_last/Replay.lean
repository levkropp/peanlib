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
= 202 0
imp 598 6
all 599
imp 600 6
= 82 479
imp 602 6
all 603
imp 604 6
+ 484 80
= 21 606
imp 607 6
all 608
imp 609 6
imp 610 6
imp 605 611
imp 612 6
imp 613 6
imp 477 614
imp 615 6
imp 616 6
imp 30 617
imp 618 6
imp 619 6
all 620
imp 621 6
imp 622 6
all 623
imp 624 6
s 190
= 32 626
imp 627 6
all 628
imp 629 6
imp 630 76
all 631
all 632
s 176
* 634 14
s 635
= 3 636
imp 637 6
all 638
imp 639 6
* 2 636
+ 641 0
= 21 642
imp 643 6
all 644
imp 645 6
imp 646 6
imp 640 647
imp 648 6
imp 649 6
imp 633 650
imp 651 6
imp 652 6
imp 30 653
imp 654 6
imp 655 6
all 656
imp 657 6
imp 658 6
all 659
imp 660 6
s 395
+ 662 2
= 663 394
imp 664 6
all 665
imp 666 6
imp 667 183
+ 394 2
= 669 395
imp 670 6
all 671
imp 672 6
+ 119 40
= 674 120
= 32 204
imp 676 6
all 677
imp 678 6
imp 679 76
all 680
all 681
v n16
s 683
s 684
* 685 14
s 686
= 202 687
imp 688 6
all 689
imp 690 6
* 2 687
+ 692 157
= 21 693
imp 694 6
all 695
imp 696 6
imp 697 6
imp 691 698
imp 699 6
imp 700 6
imp 682 701
imp 702 6
imp 703 6
imp 30 704
imp 705 6
imp 706 6
all 707
imp 708 6
imp 709 6
all 710
imp 711 6
= 32 203
imp 713 6
all 714
imp 715 6
imp 716 76
all 717
all 718
* 684 14
s 720
= 241 721
imp 722 6
all 723
imp 724 6
* 2 721
+ 726 47
= 21 727
imp 728 6
all 729
imp 730 6
imp 731 6
imp 725 732
imp 733 6
imp 734 6
imp 719 735
imp 736 6
imp 737 6
imp 30 738
imp 739 6
imp 740 6
all 741
imp 742 6
imp 743 6
all 744
imp 745 6
imp 746 312
imp 747 6
imp 748 6
imp 712 749
imp 750 6
imp 751 6
imp 675 752
imp 753 6
imp 754 6
all 755
imp 756 6
imp 757 6
all 758
imp 759 6
imp 760 6
all 761
imp 762 6
imp 763 6
all 764
imp 765 6
imp 673 766
imp 767 6
imp 668 768
imp 769 6
* 395 175
s 771
= 39 772
imp 773 6
all 774
imp 775 6
* 2 772
+ 777 14
= 119 778
imp 779 6
all 780
imp 781 6
imp 782 6
imp 776 783
imp 784 6
= 4 355
imp 786 6
imp 785 787
imp 788 6
imp 789 6
imp 770 790
imp 791 6
imp 792 6
imp 174 793
imp 794 6
imp 795 6
imp 661 796
imp 797 6
imp 798 6
imp 625 799
imp 800 6
imp 801 6
all 802
imp 803 6
imp 804 6
all 805
imp 806 6
imp 807 6
all 808
imp 809 6
imp 810 6
all 811
imp 812 6
imp 813 6
all 814
imp 815 6
* 201 80
s 817
= 39 818
imp 819 6
all 820
imp 821 6
* 2 818
+ 823 14
= 4 824
imp 825 6
all 826
imp 827 6
imp 828 6
imp 822 829
imp 830 6
= 32 394
imp 832 6
all 833
imp 834 6
imp 835 76
all 836
all 837
* 430 14
s 839
= 202 840
imp 841 6
all 842
imp 843 6
* 2 840
+ 845 157
= 21 846
imp 847 6
all 848
imp 849 6
imp 850 6
imp 844 851
imp 852 6
imp 853 6
imp 838 854
imp 855 6
imp 856 6
imp 30 857
imp 858 6
imp 859 6
all 860
imp 861 6
imp 862 6
all 863
imp 864 6
= 32 353
imp 866 6
all 867
imp 868 6
imp 869 76
all 870
all 871
* 81 14
s 873
= 241 874
imp 875 6
all 876
imp 877 6
* 2 874
+ 879 47
= 21 880
imp 881 6
all 882
imp 883 6
imp 884 6
imp 878 885
imp 886 6
imp 887 6
imp 872 888
imp 889 6
imp 890 6
imp 30 891
imp 892 6
imp 893 6
all 894
imp 895 6
imp 896 6
all 897
imp 898 6
* 21 2
= 579 900
imp 899 901
imp 865 902
imp 831 903
imp 816 904
imp 601 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
all 913
imp 597 914"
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
= 18 112
= 633 17
imp 2414 89
all 2415
imp 2416 89
imp 2417 191
= 25 127
imp 2419 89
all 2420
imp 2421 89
= 1033 590
imp 1796 1735
imp 2424 89
imp 2425 89
imp 2423 2426
imp 2427 89
imp 2428 89
all 2429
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
imp 2422 2440
imp 2441 89
imp 2418 2442
imp 2443 89
imp 1869 2444
imp 2413 2445
all 2446
all 2447
all 2448
all 2449
= 7 51
imp 2451 89
all 2452
imp 2453 89
imp 2454 191
+ 51 112
= 2456 127
= 169 51
imp 2458 89
all 2459
imp 2460 89
imp 2461 286
all 2462
all 2463
* 231 5
s 2465
= 633 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 127
= 17 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
imp 2479 89
imp 2464 2480
imp 2481 89
imp 2482 89
imp 247 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 1618
imp 2492 89
imp 2493 89
imp 1258 2494
imp 2495 89
imp 2496 89
imp 2457 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 315 2511
imp 2512 89
imp 2455 2513
imp 2514 89
all 2515
+ 17 51
s 2517
+ 2518 1
= 2519 17
imp 2520 89
all 2521
imp 2522 89
imp 2523 191
= 25 2517
imp 2525 89
all 2526
imp 2527 89
+ 435 51
= 1033 2529
+ 894 51
= 169 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 286
all 2536
all 2537
+ 761 51
s 2539
* 2540 5
s 2541
= 902 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 435
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2538 2556
imp 2557 89
imp 2558 89
imp 247 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 1735
imp 2568 89
imp 2569 89
imp 2530 2570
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
imp 2528 2584
imp 2585 89
imp 2524 2586
imp 2587 89
+ 5 51
= 1 2589
imp 2588 2590
all 2591
all 2592
= 736 2328
imp 2594 89
all 2595
imp 2596 89
+ 2333 112
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 2325 2606
imp 2607 89
imp 2608 89
imp 247 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
hyp
spec 888 632 2620
= 146 148
s 938
+ 2623 1
= 2624 590
imp 2625 89
all 2626
imp 2627 89
imp 2628 191
+ 590 1
= 2630 938
imp 2631 89
all 2632
imp 2633 89
+ 894 112
= 2635 1511
= 902 2093
imp 2637 89
all 2638
imp 2639 89
+ 2098 435
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
imp 2648 89
imp 2090 2649
imp 2650 89
imp 2651 89
imp 247 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
= 633 1122
imp 2661 89
all 2662
imp 2663 89
+ 1127 127
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2664 2670
imp 2671 89
imp 2672 89
imp 1118 2673
imp 2674 89
imp 2675 89
imp 247 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 1618
imp 2685 89
imp 2686 89
imp 2660 2687
imp 2688 89
imp 2689 89
imp 2636 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2634 2704
imp 2705 89
imp 2629 2706
imp 2707 89
imp 2708 89
all 2709
+ 2326 1
= 2711 17
imp 2712 89
all 2713
imp 2714 89
imp 2715 191
= 25 903
imp 2717 89
all 2718
imp 2719 89
= 1033 1476
v n16
s 2722
= 169 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 286
all 2728
all 2729
s 1148
s 2731
* 2732 5
s 2733
= 902 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 435
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 89
imp 2730 2748
imp 2749 89
imp 2750 89
imp 247 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 1735
imp 2760 89
imp 2761 89
imp 2721 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2720 2776
imp 2777 89
imp 2716 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
spec 2041 634 2620
spec 2783 435 2784
* 435 112
= 2786 146
= 938 193
imp 2788 89
all 2789
= 844 0
imp 2791 89
spec 198 844 2620
= 0 844
= 302 938
imp 2795 89
all 2796
imp 2797 89
= 0 1
imp 2799 89
imp 315 2800
spec 189 0 2620
spec 2801 844 2802
spec 306 583 2620
mp 2798 2803 2804
= 1 938
refl 844
law 2807
subst 2806 844 0 2620 2808
mp 2794 2805 2809
intro 2810
mp 2792 2793 2811
* 583 127
= 2813 2786
* 2813 193
* 2786 193
= 2815 2816
* 590 435
* 2818 193
= 2819 2815
= 2818 2813
imp 2820 2821
* 761 583
* 2823 193
= 2824 221
= 2823 5
imp 2825 2826
all 2827
spec 229 2813 2620
spec 2828 2786 2829
spec 2822 1 2830
* 2818 1
* 2813 1
= 2832 2833
* 2818 903
= 2835 1
* 583 17
* 2786 938
* 590 112
= 2839 1
* 435 5
* 2841 112
* 583 1
* 2843 127
* 2813 903
= 2844 2845
= 1 17
= 17 1
+ 590 51
= 2539 1
+ 51 590
= 1 903
= 903 1
+ 761 1
+ 1 761
= 2854 2855
spec 15 590 2620
spec 2856 51 2857
= 1 2539
+ 590 0
s 2860
+ 761 0
s 2862
= 2863 193
add0 590
law 2865
refl 2861
law 2867
subst 2864 2860 590 2866 2868
addS 590 0
law 2870
subst 2850 2861 938 2869 2871
refl 2849
law 2873
subst 2859 2849 938 2872 2874
subst 2853 2849 2851 2858 2875
refl 938
law 2877
subst 2852 938 2851 2876 2878
subst 2850 2851 938 2879 2858
+ 2540 1
= 2881 761
imp 2882 89
all 2883
imp 2884 89
imp 2885 1461
= 2854 2539
imp 2887 89
all 2888
imp 2889 89
+ 1035 112
+ 1035 51
= 2891 2892
+ 2722 51
= 169 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 286
all 2899
all 2900
+ 1148 51
s 2902
* 2903 5
s 2904
= 902 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 435
= 17 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
imp 2918 89
imp 2901 2919
imp 2920 89
imp 2921 89
imp 247 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
= 169 2722
imp 2931 89
all 2932
imp 2933 89
imp 2934 286
all 2935
all 2936
* 2731 5
s 2938
= 633 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 127
= 17 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 89
imp 2937 2953
imp 2954 89
imp 2955 89
imp 247 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 1544
imp 2965 89
imp 2966 89
imp 2930 2967
imp 2968 89
imp 2969 89
imp 2893 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2890 2984
imp 2985 89
imp 2886 2986
imp 2987 89
+ 794 51
s 2989
+ 2990 1
= 2991 794
imp 2992 89
all 2993
imp 2994 89
imp 2995 191
+ 794 1
= 2997 2989
imp 2998 89
all 2999
imp 3000 89
+ 1156 112
+ 1156 51
= 3002 3003
+ 2048 51
= 169 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 286
all 3010
all 3011
+ 1111 51
s 3013
* 3014 5
s 3015
= 902 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 435
= 17 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
imp 3029 89
imp 3012 3030
imp 3031 89
imp 3032 89
imp 247 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
= 633 2058
imp 3042 89
all 3043
imp 3044 89
+ 2063 127
= 17 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
imp 3053 89
imp 2055 3054
imp 3055 89
imp 3056 89
imp 247 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 1618
imp 3066 89
imp 3067 89
imp 3041 3068
imp 3069 89
imp 3070 89
imp 3004 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3001 3085
imp 3086 89
imp 2996 3087
imp 3088 89
imp 3089 2859
spec 2592 590 2620
spec 3090 5 3091
= 7 794
imp 3093 89
all 3094
imp 3095 89
imp 3096 2120
= 2997 5
imp 3098 89
all 3099
imp 3100 89
= 3002 127
* 59 583
= 3103 17
imp 3104 89
imp 999 3105
imp 3106 89
imp 3107 89
imp 3065 3108
imp 3109 89
imp 3110 89
imp 1258 3111
imp 3112 89
imp 3113 89
imp 3102 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3101 3128
imp 3129 89
imp 3097 3130
imp 3131 89
subst 2859 2849 2851 2858 2874
subst 2853 2851 2849 3133 2876
subst 3132 938 2849 3134 2620
mp 2988 3092 3135
subst 2848 2849 938 2880 3136
refl 5
law 3138
subst 2847 5 938 3137 3139
* 583 903
* 3141 127
= 3142 1
* 112 435
* 435 590
* 112 3145
+ 3144 3146
= 1 2845
= 2845 1
* 3144 2851
* 127 583
+ 51 761
* 3151 3152
= 3153 1
* 3144 51
* 3144 590
+ 3155 3156
* 3151 51
* 3151 761
+ 3158 3159
= 3160 1
+ 3144 3156
+ 3151 3159
+ 3151 1
= 3163 3164
* 3151 1
* 127 2843
= 3166 3167
* 2841 1
* 435 59
= 3169 3170
all 3171
spec 86 112 2620
spec 3172 435 3173
spec 3168 590 3174
refl 3162
law 3176
subst 3165 3156 3146 3175 3177
+ 1 3159
= 3160 3179
spec 53 3144 2620
refl 3157
law 3182
subst 3180 3155 3144 3181 3183
subst 3161 3162 3147 3178 3184
* 3151 302
+ 3158 3166
= 3186 3187
* 3145 8
* 3145 5
* 3145 1
+ 3190 3191
= 3189 3192
all 3193
spec 74 3144 2620
spec 3194 51 3195
spec 3188 590 3196
subst 3154 3157 3147 3185 3197
* 3144 938
* 3151 903
= 3200 3166
refl 3199
law 3202
subst 3201 938 2851 2876 3203
* 1 903
= 2845 3205
* 1 583
= 2843 3207
spec 66 435 2620
spec 3208 112 3209
refl 2838
law 3211
subst 3206 2786 3144 3210 3212
subst 3149 3199 3150 3204 3213
subst 3149 3150 3147 3198 3214
subst 3148 2838 3147 3215 3212
+ 435 3145
* 3217 112
* 583 761
+ 583 3219
* 3220 127
= 3221 1
* 3145 112
+ 2786 3223
* 3219 127
+ 2813 3225
= 3226 1
+ 3144 3223
+ 3151 3225
= 3229 3164
= 3225 1
* 112 590
* 435 3232
* 127 761
* 583 3234
= 3235 1
* 2786 590
* 2813 761
* 1 761
= 3238 3239
refl 3237
law 3241
subst 3240 2786 3144 3210 3242
= 1 3238
* 127 1
* 583 3245
= 2833 3246
* 590 5
* 3248 1
* 590 59
= 3249 3250
all 3251
spec 86 435 2620
spec 3252 112 3253
spec 3247 590 3254
subst 3244 3237 3233 3255 3242
subst 3236 3237 3156 3243 3256
subst 3236 3156 3146 3175 3257
* 435 2839
* 761 127
* 583 3260
= 3261 2843
* 761 1
= 3263 3239
spec 66 590 2620
spec 3264 112 3265
refl 3259
law 3267
subst 3262 2839 3232 3266 3268
* 3219 1
* 583 3263
= 3270 3271
spec 3252 590 3253
spec 3272 112 3273
subst 3231 3259 3233 3269 3274
subst 3231 3233 3146 3258 3275
refl 3228
law 3277
subst 3230 3223 3146 3276 3278
+ 1 3225
= 3226 3280
refl 3224
law 3282
subst 3281 2786 3144 3210 3283
subst 3227 3228 3147 3279 3284
* 3220 1
+ 2843 3270
= 3286 3287
+ 590 5
* 3289 1
* 590 1
+ 3291 59
= 3290 3292
all 3293
spec 80 435 2620
spec 3294 3145 3295
spec 3288 112 3296
subst 3222 3224 3147 3285 3297
* 1 127
= 3142 3299
* 435 938
= 3141 1
* 435 2851
* 583 3152
= 3304 1
* 435 51
+ 3306 3145
* 583 51
+ 3308 3219
+ 1 3219
= 3309 3310
spec 53 435 2620
refl 3307
law 3313
subst 3311 3306 435 3312 3314
* 583 302
+ 3308 2843
= 3316 3317
* 590 8
+ 3248 3291
= 3319 3320
all 3321
spec 74 435 2620
spec 3322 51 3323
spec 3318 590 3324
subst 3305 3307 3217 3315 3325
= 3141 2843
refl 3301
law 3328
subst 3327 938 2851 2876 3329
subst 3302 3303 3217 3326 3330
* 3301 112
refl 3332
law 3333
subst 3300 3301 3217 3331 3334
subst 3143 3218 3147 3298 3335
subst 3143 3147 2838 3216 3336
subst 2846 938 5 3140 3337
* 903 894
s 3339
= 633 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 127
= 1035 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
= 2711 761
imp 3354 89
all 3355
imp 3356 89
imp 3357 1461
= 2854 903
imp 3359 89
all 3360
imp 3361 89
= 2891 1476
imp 2759 2967
imp 3364 89
imp 3365 89
imp 3363 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3362 3380
imp 3381 89
imp 3358 3382
imp 3383 89
+ 903 1
= 3385 1478
imp 3386 89
all 3387
imp 3388 89
+ 1483 761
= 17 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3389 3395
imp 3396 89
imp 3397 89
imp 1475 3398
imp 3399 89
imp 3400 89
imp 247 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
= 169 2160
imp 3410 89
all 3411
imp 3412 89
imp 3413 286
all 3414
all 3415
* 2723 5
s 3417
= 1097 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 590
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 3416 3432
imp 3433 89
imp 3434 89
imp 247 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
= 169 2197
imp 3444 89
all 3445
imp 3446 89
imp 3447 286
all 3448
all 3449
s 2056
* 3451 5
s 3452
= 2043 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 583
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
imp 3466 89
imp 3450 3467
imp 3468 89
imp 3469 89
imp 247 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
+ 2091 1
= 3479 1119
imp 3480 89
all 3481
imp 3482 89
imp 3483 1461
+ 1119 1
= 3485 1120
imp 3486 89
all 3487
imp 3488 89
+ 2722 112
= 3490 2723
v n21
s 3492
= 169 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 286
all 3498
all 3499
s 2189
s 3501
* 3502 5
s 3503
= 902 3504
imp 3505 89
all 3506
imp 3507 89
* 1 3504
+ 3509 435
= 17 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3508 3515
imp 3516 89
imp 3517 89
imp 3500 3518
imp 3519 89
imp 3520 89
imp 247 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
= 169 3492
imp 3530 89
all 3531
imp 3532 89
imp 3533 286
all 3534
all 3535
* 3501 5
s 3537
= 633 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 127
= 17 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
imp 3551 89
imp 3536 3552
imp 3553 89
imp 3554 89
imp 247 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 1544
imp 3564 89
imp 3565 89
imp 3529 3566
imp 3567 89
imp 3568 89
imp 3491 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3489 3583
imp 3584 89
imp 3484 3585
imp 3586 89
* 1120 1111
s 3588
= 7 3589
imp 3590 89
all 3591
imp 3592 89
* 1 3589
+ 3594 5
= 2722 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3593 3600
imp 3601 89
= 1035 82
imp 3603 89
imp 3602 3604
imp 3605 89
imp 3606 89
imp 3587 3607
imp 3608 89
imp 3609 89
imp 2138 3610
imp 3611 89
imp 3612 89
imp 3478 3613
imp 3614 89
imp 3615 89
imp 3443 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
= 3385 794
imp 3634 89
all 3635
imp 3636 89
+ 1043 1
= 3638 894
imp 3639 89
all 3640
imp 3641 89
= 1097 2199
imp 3643 89
all 3644
imp 3645 89
+ 2204 590
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3646 3652
imp 3653 89
imp 3654 89
imp 2196 3655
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
= 169 2161
imp 3667 89
all 3668
imp 3669 89
imp 3670 286
all 3671
all 3672
s 2723
* 3674 5
s 3675
= 2043 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 583
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
imp 3689 89
imp 3673 3690
imp 3691 89
imp 3692 89
imp 247 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
+ 2732 1
= 3702 1148
imp 3703 89
all 3704
imp 3705 89
imp 3706 1461
+ 1148 1
= 3708 2731
imp 3709 89
all 3710
imp 3711 89
+ 2048 112
= 3713 2197
v n22
s 3715
= 169 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 286
all 3721
all 3722
s 2152
s 3724
* 3725 5
s 3726
= 902 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 435
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
imp 3740 89
imp 3723 3741
imp 3742 89
imp 3743 89
imp 247 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
= 169 3715
imp 3753 89
all 3754
imp 3755 89
imp 3756 286
all 3757
all 3758
* 3724 5
s 3760
= 633 3761
imp 3762 89
all 3763
imp 3764 89
* 1 3761
+ 3766 127
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3765 3772
imp 3773 89
imp 3774 89
imp 3759 3775
imp 3776 89
imp 3777 89
imp 247 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 1544
imp 3787 89
imp 3788 89
imp 3752 3789
imp 3790 89
imp 3791 89
imp 3714 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3712 3806
imp 3807 89
imp 3707 3808
imp 3809 89
* 2731 2722
s 3811
= 7 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 5
= 2048 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
= 1156 82
imp 3826 89
imp 3825 3827
imp 3828 89
imp 3829 89
imp 3810 3830
imp 3831 89
imp 3832 89
imp 2138 3833
imp 3834 89
imp 3835 89
imp 3701 3836
imp 3837 89
imp 3838 89
imp 3666 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
= 3638 1159
imp 3857 89
all 3858
imp 3859 89
+ 1164 794
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
imp 3868 89
imp 1155 3869
imp 3870 89
imp 3871 89
imp 247 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
= 2043 1660
imp 3881 89
all 3882
imp 3883 89
+ 1665 583
= 17 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3884 3890
imp 3891 89
imp 3892 89
imp 1657 3893
imp 3894 89
imp 3895 89
imp 247 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
+ 1921 1
= 3905 794
imp 3906 89
all 3907
imp 3908 89
imp 3909 2120
= 2997 1043
imp 3911 89
all 3912
imp 3913 89
= 3002 1157
= 902 3453
imp 3916 89
all 3917
imp 3918 89
+ 3458 435
= 17 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3919 3925
imp 3926 89
imp 3927 89
imp 3450 3928
imp 3929 89
imp 3930 89
imp 247 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 3111
imp 3940 89
imp 3941 89
imp 3915 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3914 3956
imp 3957 89
imp 3910 3958
imp 3959 89
* 1043 1035
s 3961
= 7 3962
imp 3963 89
all 3964
imp 3965 89
* 1 3962
+ 3967 5
= 1156 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3966 3973
imp 3974 89
* 2837 1
= 2839 3976
imp 3975 3977
imp 3960 3978
imp 3904 3979
imp 3880 3980
imp 3856 3981
imp 3642 3982
+ 1511 1
= 3984 1035
imp 3985 89
all 3986
imp 3987 89
= 1097 2163
imp 3989 89
all 3990
imp 3991 89
+ 2168 590
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3992 3998
imp 3999 89
imp 4000 89
imp 2159 4001
imp 4002 89
imp 4003 89
imp 247 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
= 169 3501
imp 4013 89
all 4014
imp 4015 89
imp 4016 286
all 4017
all 4018
s 2197
* 4020 5
s 4021
= 2043 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 583
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
imp 4035 89
imp 4019 4036
imp 4037 89
imp 4038 89
imp 247 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
+ 3451 1
= 4048 1111
imp 4049 89
all 4050
imp 4051 89
imp 4052 1461
+ 1111 1
= 4054 2056
imp 4055 89
all 4056
imp 4057 89
+ 2160 112
= 4059 2161
v n23
s 4061
= 169 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 286
all 4067
all 4068
s 3493
* 4070 5
s 4071
= 902 4072
imp 4073 89
all 4074
imp 4075 89
* 1 4072
+ 4077 435
= 17 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4076 4083
imp 4084 89
imp 4085 89
imp 4069 4086
imp 4087 89
imp 4088 89
imp 247 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
= 169 4061
imp 4098 89
all 4099
imp 4100 89
imp 4101 286
all 4102
all 4103
* 3493 5
s 4105
= 633 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 127
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4104 4120
imp 4121 89
imp 4122 89
imp 247 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 1544
imp 4132 89
imp 4133 89
imp 4097 4134
imp 4135 89
imp 4136 89
imp 4060 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4058 4151
imp 4152 89
imp 4053 4153
imp 4154 89
* 2056 2048
s 4156
= 7 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 5
= 2160 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
= 1119 82
imp 4171 89
imp 4170 4172
imp 4173 89
imp 4174 89
imp 4155 4175
imp 4176 89
imp 4177 89
imp 2138 4178
imp 4179 89
imp 4180 89
imp 4047 4181
imp 4182 89
imp 4183 89
imp 4012 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
= 3984 1122
imp 4202 89
all 4203
imp 4204 89
+ 1127 894
= 17 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
imp 4213 89
imp 1118 4214
imp 4215 89
imp 4216 89
imp 247 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
= 169 2731
imp 4226 89
all 4227
imp 4228 89
imp 4229 286
all 4230
all 4231
s 1157
* 4233 5
s 4234
= 1097 4235
imp 4236 89
all 4237
imp 4238 89
* 1 4235
+ 4240 590
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
imp 4248 89
imp 4232 4249
imp 4250 89
imp 4251 89
imp 247 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
+ 1587 1
= 4261 894
imp 4262 89
all 4263
imp 4264 89
imp 4265 1461
+ 894 1
= 4267 1511
imp 4268 89
all 4269
imp 4270 89
+ 1119 112
= 4272 1120
= 902 3676
imp 4274 89
all 4275
imp 4276 89
+ 3681 435
= 17 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4277 4283
imp 4284 89
imp 4285 89
imp 3673 4286
imp 4287 89
imp 4288 89
imp 247 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
= 633 3418
imp 4298 89
all 4299
imp 4300 89
+ 3423 127
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
imp 4309 89
imp 3416 4310
imp 4311 89
imp 4312 89
imp 247 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 1544
imp 4322 89
imp 4323 89
imp 4297 4324
imp 4325 89
imp 4326 89
imp 4273 4327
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
imp 4271 4341
imp 4342 89
imp 4266 4343
imp 4344 89
* 1511 1156
s 4346
= 7 4347
imp 4348 89
all 4349
imp 4350 89
* 1 4347
+ 4352 5
= 1119 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4351 4358
imp 4359 89
= 3260 3249
imp 4360 4361
imp 4345 4362
imp 4260 4363
imp 4225 4364
imp 4201 4365
imp 3988 4366
all 4367
+ 1476 1
= 4369 1156
imp 4370 89
all 4371
imp 4372 89
= 1097 3538
imp 4374 89
all 4375
imp 4376 89
+ 3543 590
= 17 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4377 4383
imp 4384 89
imp 4385 89
imp 3536 4386
imp 4387 89
imp 4388 89
imp 247 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
= 169 3724
imp 4398 89
all 4399
imp 4400 89
imp 4401 286
all 4402
all 4403
s 2161
* 4405 5
s 4406
= 2043 4407
imp 4408 89
all 4409
imp 4410 89
* 1 4407
+ 4412 583
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
imp 4420 89
imp 4404 4421
imp 4422 89
imp 4423 89
imp 247 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
+ 3674 1
= 4433 2722
imp 4434 89
all 4435
imp 4436 89
imp 4437 1461
+ 2722 1
= 4439 2723
imp 4440 89
all 4441
imp 4442 89
+ 2189 112
= 4444 3501
v n24
s 4446
= 169 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 286
all 4452
all 4453
s 3716
* 4455 5
s 4456
= 902 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 435
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
imp 4470 89
imp 4454 4471
imp 4472 89
imp 4473 89
imp 247 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
= 169 4446
imp 4483 89
all 4484
imp 4485 89
imp 4486 286
all 4487
all 4488
* 3716 5
s 4490
= 633 4491
imp 4492 89
all 4493
imp 4494 89
* 1 4491
+ 4496 127
= 17 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4495 4502
imp 4503 89
imp 4504 89
imp 4489 4505
imp 4506 89
imp 4507 89
imp 247 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 1544
imp 4517 89
imp 4518 89
imp 4482 4519
imp 4520 89
imp 4521 89
imp 4445 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4443 4536
imp 4537 89
imp 4438 4538
imp 4539 89
* 2723 2160
s 4541
= 7 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 5
= 2189 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
= 1148 82
imp 4556 89
imp 4555 4557
imp 4558 89
imp 4559 89
imp 4540 4560
imp 4561 89
imp 4562 89
imp 2138 4563
imp 4564 89
imp 4565 89
imp 4432 4566
imp 4567 89
imp 4568 89
imp 4397 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
= 4369 2939
imp 4587 89
all 4588
imp 4589 89
+ 2944 1035
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
imp 2937 4599
imp 4600 89
imp 4601 89
imp 247 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
+ 1658 1
= 4611 1035
imp 4612 89
all 4613
imp 4614 89
imp 4615 1461
= 2145 1476
imp 4617 89
all 4618
imp 4619 89
= 2150 2731
= 902 4022
imp 4622 89
all 4623
imp 4624 89
+ 4027 435
= 17 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4625 4631
imp 4632 89
imp 4633 89
imp 4019 4634
imp 4635 89
imp 4636 89
imp 247 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 2227
imp 4646 89
imp 4647 89
imp 4621 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4620 4662
imp 4663 89
imp 4616 4664
imp 4665 89
* 1476 1119
s 4667
= 7 4668
imp 4669 89
all 4670
imp 4671 89
* 1 4668
+ 4673 5
= 1148 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
* 794 17
* 761 5
* 4683 1
= 4682 4684
imp 4681 4685
imp 4666 4686
imp 2660 4687
imp 4610 4688
imp 4586 4689
imp 4373 4690
all 4691
all 4692
= 2139 1119
imp 4694 89
all 4695
imp 4696 89
= 1097 3761
imp 4698 89
all 4699
imp 4700 89
+ 3766 590
= 17 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4701 4707
imp 4708 89
imp 4709 89
imp 3759 4710
imp 4711 89
imp 4712 89
imp 247 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
= 2043 3504
imp 4722 89
all 4723
imp 4724 89
+ 3509 583
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4733 89
imp 3500 4734
imp 4735 89
imp 4736 89
imp 247 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
+ 4020 1
= 4746 2048
imp 4747 89
all 4748
imp 4749 89
imp 4750 1461
+ 2048 1
= 4752 2197
imp 4753 89
all 4754
imp 4755 89
+ 2152 112
= 4757 3724
v n25
s 4759
= 169 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 286
all 4765
all 4766
s 4062
* 4768 5
s 4769
= 902 4770
imp 4771 89
all 4772
imp 4773 89
* 1 4770
+ 4775 435
= 17 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4774 4781
imp 4782 89
imp 4783 89
imp 4767 4784
imp 4785 89
imp 4786 89
imp 247 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
= 169 4759
imp 4796 89
all 4797
imp 4798 89
imp 4799 286
all 4800
all 4801
* 4062 5
s 4803
= 633 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 127
= 17 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
imp 4817 89
imp 4802 4818
imp 4819 89
imp 4820 89
imp 247 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 1544
imp 4830 89
imp 4831 89
imp 4795 4832
imp 4833 89
imp 4834 89
imp 4758 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4756 4849
imp 4850 89
imp 4751 4851
imp 4852 89
* 2197 2189
s 4854
= 7 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 5
= 2152 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
= 1111 82
imp 4869 89
imp 4868 4870
imp 4871 89
imp 4872 89
imp 4853 4873
imp 4874 89
imp 4875 89
imp 2138 4876
imp 4877 89
imp 4878 89
imp 4745 4879
imp 4880 89
imp 4881 89
imp 4721 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
= 2043 2058
imp 4900 89
all 4901
imp 4902 89
+ 2063 583
= 17 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4903 4909
imp 4910 89
imp 4911 89
imp 2055 4912
imp 4913 89
imp 4914 89
imp 247 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
+ 4233 1
= 4924 1156
imp 4925 89
all 4926
imp 4927 89
imp 4928 1461
+ 1156 1
= 4930 1157
imp 4931 89
all 4932
imp 4933 89
+ 1111 112
= 4935 2056
= 902 4407
imp 4937 89
all 4938
imp 4939 89
+ 4412 435
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4940 4946
imp 4947 89
imp 4948 89
imp 4404 4949
imp 4950 89
imp 4951 89
imp 247 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
= 633 2163
imp 4961 89
all 4962
imp 4963 89
+ 2168 127
= 17 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4964 4970
imp 4971 89
imp 4972 89
imp 2159 4973
imp 4974 89
imp 4975 89
imp 247 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 1544
imp 4985 89
imp 4986 89
imp 4960 4987
imp 4988 89
imp 4989 89
imp 4936 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 4934 5004
imp 5005 89
imp 4929 5006
imp 5007 89
* 1157 1148
s 5009
= 7 5010
imp 5011 89
all 5012
imp 5013 89
* 1 5010
+ 5015 5
= 1111 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5014 5021
imp 5022 89
* 894 17
= 5024 2394
imp 5023 5025
imp 5008 5026
imp 2759 5027
imp 4923 5028
imp 4899 5029
imp 4697 5030
all 5031
all 5032
all 5033
+ 1120 1
= 5035 1148
imp 5036 89
all 5037
imp 5038 89
= 1097 4106
imp 5040 89
all 5041
imp 5042 89
+ 4111 590
= 17 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5043 5049
imp 5050 89
imp 5051 89
imp 4104 5052
imp 5053 89
imp 5054 89
imp 247 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
= 2043 3727
imp 5064 89
all 5065
imp 5066 89
+ 3732 583
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5067 5073
imp 5074 89
imp 5075 89
imp 3723 5076
imp 5077 89
imp 5078 89
imp 247 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
+ 4405 1
= 5088 2160
imp 5089 89
all 5090
imp 5091 89
imp 5092 1461
+ 2160 1
= 5094 2161
imp 5095 89
all 5096
imp 5097 89
+ 3492 112
= 5099 3493
v n26
s 5101
= 169 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 286
all 5107
all 5108
s 4447
* 5110 5
s 5111
= 902 5112
imp 5113 89
all 5114
imp 5115 89
* 1 5112
+ 5117 435
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5116 5123
imp 5124 89
imp 5125 89
imp 5109 5126
imp 5127 89
imp 5128 89
imp 247 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
= 169 5101
imp 5138 89
all 5139
imp 5140 89
imp 5141 286
all 5142
all 5143
* 4447 5
s 5145
= 633 5146
imp 5147 89
all 5148
imp 5149 89
* 1 5146
+ 5151 127
= 17 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5150 5157
imp 5158 89
imp 5159 89
imp 5144 5160
imp 5161 89
imp 5162 89
imp 247 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 1544
imp 5172 89
imp 5173 89
imp 5137 5174
imp 5175 89
imp 5176 89
imp 5100 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5098 5191
imp 5192 89
imp 5093 5193
imp 5194 89
* 2161 2152
s 5196
= 7 5197
imp 5198 89
all 5199
imp 5200 89
* 1 5197
+ 5202 5
= 3492 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5201 5208
imp 5209 89
imp 5210 2265
imp 5211 89
imp 5212 89
imp 5195 5213
imp 5214 89
imp 5215 89
imp 2138 5216
imp 5217 89
imp 5218 89
imp 5087 5219
imp 5220 89
imp 5221 89
imp 5063 5222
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
imp 5236 89
all 5237
imp 5238 89
= 2043 3418
imp 5240 89
all 5241
imp 5242 89
+ 3423 583
= 17 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5243 5249
imp 5250 89
imp 5251 89
imp 3416 5252
imp 5253 89
imp 5254 89
imp 247 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 3602 2395
imp 3587 5264
imp 3939 5265
imp 5263 5266
imp 5239 5267
imp 5039 5268
all 5269
all 5270
all 5271
all 5272
= 2043 1111
imp 5274 89
all 5275
imp 5276 89
= 1097 4491
imp 5278 89
all 5279
imp 5280 89
+ 4496 590
= 17 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
imp 5289 89
imp 4489 5290
imp 5291 89
imp 5292 89
imp 247 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
+ 3502 1
= 5302 1035
imp 5303 89
all 5304
imp 5305 89
imp 5306 1461
= 2145 3501
imp 5308 89
all 5309
imp 5310 89
= 2150 3716
v n27
s 5313
= 169 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 286
all 5319
all 5320
s 4760
* 5322 5
s 5323
= 902 5324
imp 5325 89
all 5326
imp 5327 89
* 1 5324
+ 5329 435
= 17 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5328 5335
imp 5336 89
imp 5337 89
imp 5321 5338
imp 5339 89
imp 5340 89
imp 247 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 2227
imp 5350 89
imp 5351 89
imp 5312 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5311 5366
imp 5367 89
imp 5307 5368
imp 5369 89
* 1476 3492
s 5371
= 7 5372
imp 5373 89
all 5374
imp 5375 89
* 1 5372
+ 5377 5
= 3715 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5376 5383
imp 5384 89
imp 5385 2265
imp 5386 89
imp 5387 89
imp 5370 5388
imp 5389 89
imp 5390 89
imp 2138 5391
imp 5392 89
imp 5393 89
imp 2118 5394
imp 5395 89
imp 5396 89
imp 5301 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
= 2043 2199
imp 5415 89
all 5416
imp 5417 89
+ 2204 583
= 17 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
imp 5426 89
imp 2196 5427
imp 5428 89
imp 5429 89
imp 247 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 3702 583
imp 5439 89
all 5440
imp 5441 89
imp 5442 1461
= 1104 2731
imp 5444 89
all 5445
imp 5446 89
= 1109 2197
imp 3752 2357
imp 5449 89
imp 5450 89
imp 5448 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5447 5465
imp 5466 89
imp 5443 5467
imp 5468 89
* 844 2722
s 5470
= 7 5471
imp 5472 89
all 5473
imp 5474 89
* 1 5471
+ 5476 5
= 2048 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5475 5482
imp 5483 89
imp 5484 2395
imp 5469 5485
imp 2353 5486
imp 5438 5487
imp 5414 5488
imp 5277 5489
all 5490
all 5491
all 5492
all 5493
all 5494
= 2043 2722
imp 5496 89
all 5497
imp 5498 89
= 1097 4804
imp 5500 89
all 5501
imp 5502 89
+ 4809 590
= 17 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5503 5509
imp 5510 89
imp 5511 89
imp 4802 5512
imp 5513 89
imp 5514 89
imp 247 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
* 1476 3715
s 5524
= 7 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 5
= 4061 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
imp 5538 2265
imp 5539 89
imp 5540 89
imp 2248 5541
imp 5542 89
imp 5543 89
imp 2138 5544
imp 5545 89
imp 5546 89
imp 2118 5547
imp 5548 89
imp 5549 89
imp 5523 5550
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
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
= 2043 2163
imp 5568 89
all 5569
imp 5570 89
+ 2168 583
= 17 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5571 5577
imp 5578 89
imp 5579 89
imp 2159 5580
imp 5581 89
imp 5582 89
imp 247 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
* 844 2048
s 5592
= 7 5593
imp 5594 89
all 5595
imp 5596 89
* 1 5593
+ 5598 5
= 2160 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5597 5604
imp 5605 89
imp 5606 2395
imp 2378 5607
imp 2353 5608
imp 5591 5609
imp 5567 5610
imp 5499 5611
all 5612
all 5613
all 5614
all 5615
all 5616
all 5617
* 1476 4061
s 5619
= 7 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 5
= 4446 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
imp 5633 2265
imp 5634 89
imp 5635 89
imp 2248 5636
imp 5637 89
imp 5638 89
imp 2138 5639
imp 5640 89
imp 5641 89
imp 2118 5642
imp 5643 89
imp 5644 89
imp 2083 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
* 844 2160
s 5663
= 7 5664
imp 5665 89
all 5666
imp 5667 89
* 1 5664
+ 5669 5
= 2189 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5668 5675
imp 5676 89
imp 5677 2395
imp 2378 5678
imp 2353 5679
imp 2318 5680
imp 5662 5681
imp 2047 5682
all 5683
all 5684
all 5685
all 5686
all 5687
all 5688
all 5689
= 4759 2256
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 2254 5695
imp 5696 89
imp 5697 2265
imp 5698 89
imp 5699 89
imp 2248 5700
imp 5701 89
imp 5702 89
imp 2138 5703
imp 5704 89
imp 5705 89
imp 2118 5706
imp 5707 89
imp 5708 89
imp 2083 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
= 2152 2386
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 2384 5731
imp 5732 89
imp 5733 2395
imp 2378 5734
imp 2353 5735
imp 2318 5736
imp 5726 5737
imp 2047 5738
all 5739
all 5740
all 5741
all 5742
all 5743
all 5744
all 5745
all 5746
mp 2411 2620 2620
spec 2410 894 5748
spec 5747 794 5749
spec 5690 761 5750
spec 5618 938 5751
spec 5495 590 5752
spec 5273 583 5753
spec 5034 435 5754
spec 4693 17 5755
spec 4368 5 5756
spec 3983 112 5757
mp 3637 5758 2620
mp 3633 5759 2620
mp 3409 5760 2620
mp 2007 5761 2620
mp 3384 5762 2620
mp 3353 5763 2620
subst 2840 2842 2838 3338 5764
= 2835 3291
* 938 127
= 1 112
* 1511 590
s 5769
+ 5770 1
= 5771 1589
imp 5772 89
all 5773
imp 5774 89
+ 1594 5769
= 17 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
imp 5783 89
imp 1586 5784
imp 5785 89
imp 5786 89
imp 247 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
= 736 1660
imp 5796 89
all 5797
imp 5798 89
+ 1665 112
= 17 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5799 5805
imp 5806 89
imp 5807 89
imp 1657 5808
imp 5809 89
imp 5810 89
imp 247 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
= 112 1
imp 5819 5820
imp 3904 5821
= 633 4235
imp 5823 89
all 5824
imp 5825 89
+ 4240 127
= 17 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5826 5832
imp 5833 89
imp 5834 89
imp 4232 5835
imp 5836 89
imp 5837 89
imp 247 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
= 736 4235
imp 5847 89
all 5848
imp 5849 89
+ 4240 112
= 17 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5858 89
imp 4232 5859
imp 5860 89
imp 5861 89
imp 247 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 104
imp 5846 5871
all 5872
spec 1441 938 2620
spec 5873 17 5874
spec 5822 5767 5875
mp 2007 5876 2620
= 1097 1513
imp 5878 89
all 5879
imp 5880 89
+ 1518 590
= 17 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5881 5887
imp 5888 89
imp 5889 89
imp 1510 5890
imp 5891 89
imp 5892 89
imp 247 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
= 736 1478
imp 5902 89
all 5903
imp 5904 89
+ 1483 112
= 17 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 5913 89
imp 1475 5914
imp 5915 89
imp 5916 89
imp 247 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
* 1476 112
s 5926
+ 5927 1
= 5928 1660
imp 5929 89
all 5930
imp 5931 89
+ 1665 5926
= 17 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5932 5938
imp 5939 89
imp 5940 89
imp 1657 5941
imp 5942 89
imp 5943 89
imp 247 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5925 5952
spec 884 590 2620
spec 5953 127 5954
mp 5901 5955 2620
mp 5795 5877 5956
refl 17
law 5958
subst 5768 17 5767 5957 5959
* 583 590
* 127 5961
+ 3151 5962
* 583 5767
* 903 435
* 590 5965
= 1 5966
= 5966 1
* 127 590
+ 127 5969
* 583 5970
* 435 761
+ 435 5972
* 590 5973
= 5974 1
* 583 5969
+ 2813 5976
* 590 5972
+ 2818 5978
= 5979 1
+ 3151 5976
+ 3145 5978
+ 3145 1
= 5982 5983
= 5978 1
* 3151 590
* 435 3291
= 3191 5987
* 583 5
* 5989 1
* 583 59
= 5990 5991
all 5992
spec 86 127 2620
spec 5993 583 5994
spec 5988 590 5995
* 2813 590
* 2818 761
= 5998 3239
* 1 590
= 3291 6000
spec 66 583 2620
spec 6001 127 6002
refl 5997
law 6004
subst 5999 2813 3151 6003 6005
= 1 5998
* 435 1
* 590 6008
= 2832 6009
* 761 59
= 4684 6011
all 6012
spec 86 583 2620
spec 6013 127 6014
spec 6010 590 6015
subst 6007 5997 5976 6016 6005
subst 5985 5997 5986 6006 6017
subst 5985 5986 5962 5996 6018
refl 5981
law 6020
subst 5984 5976 5962 6019 6021
+ 1 5978
= 5979 6023
refl 5977
law 6025
subst 6024 2813 3151 6003 6026
subst 5980 5981 5963 6022 6027
+ 435 1
* 590 6029
+ 2818 3291
= 6030 6031
* 761 8
+ 4683 3263
= 6033 6034
all 6035
spec 74 583 2620
spec 6036 127 6037
spec 6032 5969 6038
subst 5975 5977 5963 6028 6039
= 5966 3291
= 5965 1
* 2851 127
* 3152 435
= 6044 1
* 51 127
* 590 127
+ 6046 6047
* 51 435
* 761 435
+ 6049 6050
= 6051 1
+ 127 6047
+ 435 6050
= 6054 6029
spec 3264 127 3265
refl 6053
law 6057
subst 6055 6047 5969 6056 6058
+ 1 6050
= 6051 6060
spec 56 127 2620
refl 6048
law 6063
subst 6061 6046 127 6062 6064
subst 6052 6053 5970 6059 6065
* 3152 1
+ 55 3263
= 6067 6068
+ 51 5
* 6070 1
+ 55 59
= 6071 6072
all 6073
spec 80 51 2620
spec 6074 590 6075
spec 6069 127 6076
subst 6045 6048 5970 6066 6077
* 1 435
= 5965 6079
refl 5767
law 6081
subst 6080 938 2851 2876 6082
subst 6042 6043 5970 6078 6083
refl 5964
law 6085
subst 6041 5767 5970 6084 6086
subst 5968 5971 5963 6040 6087
subst 5967 5964 5963 6088 6086
* 3151 2851
* 3145 3152
= 6091 1
+ 3158 5986
* 3145 51
* 3145 761
+ 6094 6095
= 6096 1
+ 3151 5986
+ 3145 6095
= 6099 5983
refl 6098
law 6101
subst 6100 5986 5962 5996 6102
+ 1 6095
= 6096 6104
spec 53 3151 2620
refl 6093
law 6107
subst 6105 3158 3151 6106 6108
subst 6097 6098 5963 6103 6109
* 3145 302
+ 6094 3191
= 6111 6112
* 3219 8
* 3219 5
+ 6115 3270
= 6114 6116
all 6117
spec 74 3151 2620
spec 6118 51 6119
spec 6113 590 6120
subst 6092 6093 5963 6110 6121
* 3151 938
* 3145 903
= 6124 3191
refl 6123
law 6126
subst 6125 938 2851 2876 6127
= 2835 3205
* 2813 938
refl 6130
law 6131
subst 6129 2813 3151 6003 6132
subst 2836 6123 6090 6128 6133
subst 2836 6090 5963 6122 6134
subst 2836 5963 5964 6089 6135
subst 5766 5767 17 5960 6136
subst 2836 2837 2838 5765 6137
subst 2834 938 193 2620 6138
mp 2817 2831 6139
mp 2814 2620 6140
intro 6141
gen 6142
mp 2790 2812 6143
intro 6144
dne 6145
mp 2787 2620 6146
intro 6147
gen 6148
mp 2710 2785 6149
intro 6150
dne 6151
mp 2622 2620 6152
intro 6153
gen 6154
mp 2619 2621 6155
intro 6156
dne 6157
intro 6158
intro 6159
intro 6160
intro 6161
intro 6162
gen 6163
gen 6164
gen 6165
gen 6166
gen 6167
gen 6168
gen 6169
gen 6170
intro 6171
intro 6172
= 2519 51
imp 6174 89
all 6175
imp 6176 89
= 2589 0
imp 6177 6178
= 302 2517
imp 6180 89
all 6181
imp 6182 89
= 2456 2529
* 59 2529
= 6185 17
imp 6186 89
imp 999 6187
imp 6188 89
imp 6189 89
imp 2491 6190
imp 6191 89
imp 6192 89
imp 2567 6193
imp 6194 89
imp 6195 89
imp 6184 6196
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
imp 6183 6210
imp 6211 89
imp 6179 6212
imp 6213 89
imp 6177 191
imp 2567 2494
imp 6216 89
imp 6217 89
imp 6184 6218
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
imp 6229 89
all 6230
imp 6231 89
imp 6183 6232
imp 6233 89
imp 6215 6234
imp 6235 89
+ 112 51
s 6237
+ 6238 1
= 6239 51
imp 6240 89
all 6241
imp 6242 89
imp 6243 1461
= 302 6237
imp 6245 89
all 6246
imp 6247 89
+ 583 51
= 2456 6249
= 169 2892
imp 6251 89
all 6252
imp 6253 89
imp 6254 286
all 6255
all 6256
* 2990 5
s 6258
= 902 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 435
= 17 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
imp 6272 89
imp 6257 6273
imp 6274 89
imp 6275 89
imp 247 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 2491 1544
imp 6285 89
imp 6286 89
imp 6284 6287
imp 6288 89
imp 6289 89
imp 6250 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6248 6304
imp 6305 89
imp 6244 6306
imp 6307 89
imp 6243 191
imp 6284 2494
imp 6310 89
imp 6311 89
imp 6250 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6248 6326
imp 6327 89
imp 6309 6328
imp 6329 89
imp 6330 104
imp 6308 6331
+ 127 51
s 6333
+ 6334 1
= 6335 51
imp 6336 89
all 6337
imp 6338 89
imp 6339 1461
= 302 6333
imp 6341 89
all 6342
imp 6343 89
= 2456 2849
= 169 3003
imp 6346 89
all 6347
imp 6348 89
imp 6349 286
all 6350
all 6351
s 2531
* 6353 5
s 6354
= 902 6355
imp 6356 89
all 6357
imp 6358 89
* 1 6355
+ 6360 435
= 17 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
imp 6368 89
imp 6352 6369
imp 6370 89
imp 6371 89
imp 247 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 6287
imp 6381 89
imp 6382 89
imp 6345 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6344 6397
imp 6398 89
imp 6340 6399
imp 6400 89
imp 6339 191
imp 6380 2494
imp 6403 89
imp 6404 89
imp 6345 6405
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
imp 6416 89
all 6417
imp 6418 89
imp 6344 6419
imp 6420 89
imp 6402 6421
imp 6422 89
imp 6423 104
imp 6401 6424
all 6425
s 2529
+ 6427 1
= 6428 112
imp 6429 89
all 6430
imp 6431 89
imp 6432 1461
= 113 2529
imp 6434 89
all 6435
imp 6436 89
= 1771 2539
+ 1119 51
= 169 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 286
all 6444
all 6445
s 2892
* 6447 5
s 6448
= 902 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 435
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
imp 6462 89
imp 6446 6463
imp 6464 89
imp 6465 89
imp 247 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 1823
imp 6475 89
imp 6476 89
imp 6438 6477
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
imp 6437 6491
imp 6492 89
imp 6433 6493
imp 6494 89
imp 6432 191
imp 6474 1848
imp 6497 89
imp 6498 89
imp 6438 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6437 6513
imp 6514 89
imp 6496 6515
imp 6516 89
imp 6517 104
imp 6495 6518
all 6519
all 6520
spec 1874 2589 2620
spec 6521 51 6522
spec 6426 1 6523
spec 6332 2589 6524
= 2589 2589
= 2517 2517
= 6239 112
imp 6528 89
all 6529
imp 6530 89
imp 6531 191
= 113 6237
imp 6533 89
all 6534
imp 6535 89
= 1771 6249
imp 6284 1848
imp 6538 89
imp 6539 89
imp 6537 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6536 6554
imp 6555 89
imp 6532 6556
imp 6557 89
imp 6558 6330
imp 6527 6559
= 135 6237
= 6335 127
imp 6562 89
all 6563
imp 6564 89
imp 6565 191
= 128 6333
imp 6567 89
all 6568
imp 6569 89
= 1467 2849
imp 1538 1618
imp 6572 89
imp 6573 89
imp 6380 6574
imp 6575 89
imp 6576 89
imp 6571 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6570 6591
imp 6592 89
imp 6566 6593
imp 6594 89
= 6335 17
imp 6596 89
all 6597
imp 6598 89
imp 6599 191
= 25 6333
imp 6601 89
all 6602
imp 6603 89
= 1033 2849
imp 6380 1735
imp 6606 89
imp 6607 89
imp 6605 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6604 6622
imp 6623 89
imp 6600 6624
imp 6625 89
imp 6595 6626
imp 6561 6627
all 6628
= 18 6333
= 6428 17
imp 6631 89
all 6632
imp 6633 89
imp 6634 191
= 25 2529
imp 6636 89
all 6637
imp 6638 89
= 1033 2539
imp 6474 1735
imp 6641 89
imp 6642 89
imp 6640 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6639 6657
imp 6658 89
imp 6635 6659
imp 6660 89
imp 6517 6661
imp 6630 6662
all 6663
all 6664
spec 2449 2589 2620
spec 6665 5 6666
spec 6629 51 6667
spec 6560 1 6668
refl 2589
law 6670
mp 6526 6669 6671
mp 2588 6672 2620
mp 6236 6525 6673
spec 2515 2589 2620
mp 6214 6674 6675
intro 6676
gen 6677
gen 6678
mp 2593 6173 6679
intro 6680
s 6
+ 6682 1
= 6683 51
imp 6684 89
all 6685
imp 6686 89
= 193 0
imp 6687 6688
= 2456 632
= 169 1043
imp 6691 89
all 6692
imp 6693 89
imp 6694 286
all 6695
all 6696
* 2623 5
s 6698
= 902 6699
imp 6700 89
all 6701
imp 6702 89
* 1 6699
+ 6704 435
= 17 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6703 6710
imp 6711 89
imp 6712 89
imp 6697 6713
imp 6714 89
imp 6715 89
imp 247 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
* 59 632
= 6725 17
imp 6726 89
imp 999 6727
imp 6728 89
imp 6729 89
imp 2491 6730
imp 6731 89
imp 6732 89
imp 6724 6733
imp 6734 89
imp 6735 89
imp 6690 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 306 6750
imp 6751 89
imp 6689 6752
imp 6753 89
imp 2515 6754
all 6755
= 302 51
imp 6757 89
all 6758
imp 6759 89
imp 6760 890
= 302 0
imp 6762 89
all 6763
imp 6764 89
= 2456 0
= 902 234
imp 6767 89
all 6768
imp 6769 89
+ 239 435
= 17 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6770 6776
imp 6777 89
imp 6778 89
imp 289 6779
imp 6780 89
imp 6781 89
imp 247 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 2491 1005
imp 6791 89
imp 6792 89
imp 6790 6793
imp 6794 89
imp 6795 89
imp 6766 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6765 6810
imp 6811 89
imp 6761 6812
imp 6813 89
ind 2515
imp 315 890
imp 216 89
all 6817
imp 6818 89
= 892 0
imp 6790 1008
imp 6821 89
imp 6822 89
imp 6820 6823
imp 6824 89
imp 6825 89
all 6826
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
imp 6819 6837
imp 6838 89
imp 6816 6839
imp 6840 89
imp 315 6841
spec 1031 0 2620
spec 6842 51 6843
spec 92 51 2620
mp 6760 6844 6845
mp 6814 6815 6846
+ 270 1
= 6848 51
imp 6849 89
all 6850
imp 6851 89
imp 6852 191
= 302 168
imp 6854 89
all 6855
imp 6856 89
= 2456 634
imp 2353 2494
imp 6859 89
imp 6860 89
imp 6858 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6857 6875
imp 6876 89
imp 6853 6877
imp 6878 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2620
spec 14 51 6883
= 2589 1
+ 1 0
s 6886
+ 5 0
s 6888
= 6889 193
add0 1
law 6891
refl 6887
law 6893
subst 6890 6886 1 6892 6894
addS 1 0
law 6896
subst 6885 6887 193 6895 6897
refl 6882
law 6899
subst 2590 6882 193 6898 6900
subst 6881 6882 302 6884 6901
refl 193
law 6903
subst 6880 193 302 6902 6904
imp 251 1231
= 2 17
imp 6907 89
all 6908
imp 6909 89
= 1233 435
imp 930 1291
imp 6912 89
imp 6913 89
imp 6911 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6910 6928
imp 6929 89
imp 6906 6930
imp 6931 89
imp 2461 191
= 2456 435
imp 930 2494
imp 6935 89
imp 6936 89
imp 6934 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 311 6951
imp 6952 89
imp 6933 6953
imp 6954 89
imp 6852 6762
+ 51 127
* 59 6957
= 6958 17
imp 6959 89
imp 999 6960
imp 6961 89
imp 6962 89
imp 2491 6963
imp 6964 89
imp 6965 89
imp 2353 6966
imp 6967 89
imp 6968 89
imp 6858 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6857 6983
imp 6984 89
imp 6956 6985
imp 6986 89
imp 6955 6987
imp 6932 6988
= 736 0
imp 6990 89
all 6991
imp 6992 89
imp 6993 1461
= 2 112
imp 6995 89
all 6996
imp 6997 89
= 1233 583
imp 1282 1544
imp 7000 89
imp 7001 89
imp 1070 7002
imp 7003 89
imp 7004 89
imp 6999 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 6998 7019
imp 7020 89
imp 6994 7021
imp 7022 89
= 736 51
imp 7024 89
all 7025
imp 7026 89
imp 7027 191
= 2456 583
imp 1070 2494
imp 7030 89
imp 7031 89
imp 7029 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 564 7046
imp 7047 89
imp 7028 7048
imp 7049 89
s 369
+ 7051 1
= 7052 51
imp 7053 89
all 7054
imp 7055 89
imp 7056 216
= 302 369
imp 7058 89
all 7059
imp 7060 89
= 2456 844
= 902 1923
imp 7063 89
all 7064
imp 7065 89
+ 1928 435
= 17 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7066 7072
imp 7073 89
imp 7074 89
imp 1920 7075
imp 7076 89
imp 7077 89
imp 247 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 2491 1692
imp 7087 89
imp 7088 89
imp 7086 7089
imp 7090 89
imp 7091 89
imp 7062 7092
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
imp 7103 89
all 7104
imp 7105 89
imp 7061 7106
imp 7107 89
imp 7057 7108
imp 7109 89
imp 7050 7110
imp 7023 7111
all 7112
spec 2036 1 2620
spec 2035 0 7114
spec 7113 51 7115
spec 6989 1 7116
spec 1312 1 2620
mp 1312 7117 7118
mp 2515 7119 2620
subst 6879 302 193 6905 7120
intro 7121
gen 7122
mp 6756 6847 7123
mp 2516 6681 7124
intro 7125
= 736 940
imp 7127 89
all 7128
imp 7129 89
+ 945 112
= 17 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7130 7136
imp 7137 89
imp 7138 89
imp 937 7139
imp 7140 89
imp 7141 89
imp 247 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
spec 888 112 2620
= 902 112
imp 7154 89
all 7155
imp 7156 89
imp 7157 1461
= 113 435
imp 7159 89
all 7160
imp 7161 89
= 1771 761
imp 1503 1823
imp 7164 89
imp 7165 89
imp 7163 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7162 7180
imp 7181 89
imp 7158 7182
imp 7183 89
= 2043 127
imp 7185 89
all 7186
imp 7187 89
imp 7188 2120
= 128 583
imp 7190 89
all 7191
imp 7192 89
= 1467 794
= 902 1159
imp 7195 89
all 7196
imp 7197 89
+ 1164 435
= 17 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7198 7204
imp 7205 89
imp 7206 89
imp 1155 7207
imp 7208 89
imp 7209 89
imp 247 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 1538 3108
imp 7219 89
imp 7220 89
imp 7218 7221
imp 7222 89
imp 7223 89
imp 7194 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7193 7238
imp 7239 89
imp 7189 7240
imp 7241 89
= 1097 435
imp 7243 89
all 7244
imp 7245 89
imp 7246 2119
= 6029 590
imp 7248 89
all 7249
imp 7250 89
+ 761 112
= 7252 894
= 633 1478
imp 7254 89
all 7255
imp 7256 89
+ 1483 127
= 17 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7257 7263
imp 7264 89
imp 7265 89
imp 1475 7266
imp 7267 89
imp 7268 89
imp 247 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
* 59 590
= 7278 17
imp 7279 89
imp 999 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 89
imp 1147 7286
imp 7287 89
imp 7288 89
imp 7253 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7251 7303
imp 7304 89
imp 7247 7305
imp 7306 89
* 64 112
= 7308 17
+ 127 435
= 7310 583
+ 435 583
= 7312 590
= 736 1045
imp 7314 89
all 7315
imp 7316 89
+ 1050 112
= 17 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7317 7323
imp 7324 89
imp 7325 89
imp 1042 7326
imp 7327 89
imp 7328 89
imp 247 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
= 1095 112
= 3385 583
imp 7339 89
all 7340
imp 7341 89
imp 7342 1102
= 1104 761
imp 7344 89
all 7345
imp 7346 89
= 1109 1035
= 902 2939
imp 7349 89
all 7350
imp 7351 89
+ 2944 435
= 17 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7352 7358
imp 7359 89
imp 7360 89
imp 2937 7361
imp 7362 89
imp 7363 89
imp 247 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 1193
imp 7373 89
imp 7374 89
imp 7348 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7347 7389
imp 7390 89
imp 7343 7391
imp 7392 89
imp 7338 7393
imp 7337 7394
imp 1094 7395
imp 2318 7396
imp 7313 7397
+ 583 590
= 7399 761
= 1097 1478
imp 7401 89
all 7402
imp 7403 89
+ 1483 590
= 17 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7404 7410
imp 7411 89
imp 7412 89
imp 1475 7413
imp 7414 89
imp 7415 89
imp 247 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
= 736 1513
imp 7425 89
all 7426
imp 7427 89
+ 1518 112
= 17 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7428 7434
imp 7435 89
imp 7436 89
imp 1510 7437
imp 7438 89
imp 7439 89
imp 247 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
= 1539 127
= 3638 590
imp 7450 89
all 7451
imp 7452 89
= 435 0
imp 7453 7454
= 2630 794
imp 7456 89
all 7457
imp 7458 89
= 2635 1156
= 902 2058
imp 7461 89
all 7462
imp 7463 89
+ 2063 435
= 17 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7464 7470
imp 7471 89
imp 7472 89
imp 2055 7473
imp 7474 89
imp 7475 89
imp 247 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
* 59 794
= 7485 17
imp 7486 89
imp 999 7487
imp 7488 89
imp 7489 89
imp 2684 7490
imp 7491 89
imp 7492 89
imp 7484 7493
imp 7494 89
imp 7495 89
imp 7460 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7459 7510
imp 7511 89
imp 7455 7512
imp 7513 89
imp 7449 7514
imp 7448 7515
imp 1820 7516
imp 7424 7517
imp 7400 7518
all 7519
+ 590 761
= 7521 794
= 3984 761
imp 7523 89
all 7524
imp 7525 89
= 583 0
imp 7526 7527
= 2854 894
imp 7529 89
all 7530
imp 7531 89
= 2891 1119
= 902 3418
imp 7534 89
all 7535
imp 7536 89
+ 3423 435
= 17 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
imp 7545 89
imp 3416 7546
imp 7547 89
imp 7548 89
imp 247 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
* 59 894
= 7558 17
imp 7559 89
imp 999 7560
imp 7561 89
imp 7562 89
imp 2964 7563
imp 7564 89
imp 7565 89
imp 7557 7566
imp 7567 89
imp 7568 89
imp 7533 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7532 7583
imp 7584 89
imp 7528 7585
imp 7586 89
imp 3104 7587
imp 5925 7588
imp 1538 7589
imp 7218 7590
imp 7522 7591
all 7592
all 7593
= 4369 794
imp 7595 89
all 7596
imp 7597 89
= 590 0
imp 7598 7599
= 2997 1035
imp 7601 89
all 7602
imp 7603 89
= 3002 1148
= 902 2199
imp 7606 89
all 7607
imp 7608 89
+ 2204 435
= 17 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7609 7615
imp 7616 89
imp 7617 89
imp 2196 7618
imp 7619 89
imp 7620 89
imp 247 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
* 59 1035
= 7630 17
imp 7631 89
imp 999 7632
imp 7633 89
imp 7634 89
imp 3065 7635
imp 7636 89
imp 7637 89
imp 7629 7638
imp 7639 89
imp 7640 89
imp 7605 7641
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
imp 7652 89
all 7653
imp 7654 89
imp 7604 7655
imp 7656 89
imp 7600 7657
imp 7658 89
imp 7279 7659
imp 999 7660
imp 7277 7661
imp 1147 7662
imp 7253 7663
all 7664
all 7665
all 7666
= 2139 894
imp 7668 89
all 7669
imp 7670 89
imp 7671 1102
= 4267 1156
imp 7673 89
all 7674
imp 7675 89
= 4272 1111
imp 4321 1190
imp 7678 89
imp 7679 89
imp 2188 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7676 7697
imp 7698 89
imp 7672 7699
imp 7700 89
imp 1096 7701
imp 999 7702
imp 1184 7703
imp 7372 7704
imp 7348 7705
all 7706
all 7707
all 7708
all 7709
= 1033 1156
= 5035 583
imp 7712 89
all 7713
imp 7714 89
imp 7715 1102
= 1104 1119
imp 7717 89
all 7718
imp 7719 89
= 1109 2722
= 902 3538
imp 7722 89
all 7723
imp 7724 89
+ 3543 435
= 17 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7725 7731
imp 7732 89
imp 7733 89
imp 3536 7734
imp 7735 89
imp 7736 89
imp 247 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 1193
imp 7746 89
imp 7747 89
imp 7721 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7720 7762
imp 7763 89
imp 7716 7764
imp 7765 89
imp 1096 7766
imp 999 7767
imp 1094 7768
imp 7484 7769
imp 7711 7770
all 7771
all 7772
all 7773
all 7774
all 7775
spec 1225 583 2620
spec 7776 127 7777
spec 7710 112 7778
spec 7667 435 7779
spec 7594 17 7780
spec 7520 1 7781
spec 7398 5 7782
= 7312 1
+ 583 435
= 1 7785
+ 1 583
= 1104 7787
spec 15 435 2620
spec 7788 127 7789
refl 1686
law 7791
subst 7786 1686 7310 7790 7792
subst 7784 1686 583 2620 7793
mp 7311 7783 7794
mp 1070 7795 2620
mp 7150 7796 2620
mp 1094 7797 2620
* 5 17
* 7799 127
= 7800 1
* 59 112
= 1686 583
imp 1101 2119
imp 1184 7283
imp 7805 89
imp 7806 89
imp 1147 7807
imp 7808 89
imp 7809 89
imp 1110 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 1108 7824
imp 7825 89
imp 7804 7826
imp 7827 89
= 3385 590
imp 7829 89
all 7830
imp 7831 89
imp 7832 1102
= 2630 761
imp 7834 89
all 7835
imp 7836 89
= 2635 1035
imp 2684 1190
imp 7839 89
imp 7840 89
imp 7372 7841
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
= 7785 590
= 736 905
imp 7864 89
all 7865
imp 7866 89
+ 910 112
= 17 7868
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 7867 7873
imp 7874 89
imp 7875 89
imp 901 7876
imp 7877 89
imp 7878 89
imp 247 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
* 70 127
= 7888 112
imp 7887 7889
imp 1070 7890
imp 2318 7891
imp 7863 7892
imp 7862 7893
= 3638 761
imp 7895 89
all 7896
imp 7897 89
imp 7898 7454
= 2854 794
imp 7900 89
all 7901
imp 7902 89
= 2891 1156
imp 2964 7490
imp 7905 89
imp 7906 89
imp 7484 7907
imp 7908 89
imp 7909 89
imp 7904 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7903 7924
imp 7925 89
imp 7899 7926
imp 7927 89
+ 590 583
= 7929 761
imp 7337 7449
imp 1538 7931
imp 7424 7932
imp 7930 7933
imp 7928 7934
all 7935
= 3984 794
imp 7937 89
all 7938
imp 7939 89
imp 7940 7527
= 2997 894
imp 7942 89
all 7943
imp 7944 89
= 3002 1119
imp 3065 7563
imp 7947 89
imp 7948 89
imp 7557 7949
imp 7950 89
imp 7951 89
imp 7946 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7945 7966
imp 7967 89
imp 7941 7968
imp 7969 89
+ 761 590
= 7971 794
imp 7448 3104
imp 7277 7973
imp 7218 7974
imp 7972 7975
imp 7970 7976
all 7977
all 7978
= 4369 894
imp 7980 89
all 7981
imp 7982 89
imp 7983 7599
= 4267 1035
imp 7985 89
all 7986
imp 7987 89
= 4272 1148
imp 4321 7635
imp 7990 89
imp 7991 89
imp 7629 7992
imp 7993 89
imp 7994 89
imp 7989 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 7988 8009
imp 8010 89
imp 7984 8011
imp 8012 89
imp 999 7279
imp 1184 8014
imp 1147 8015
imp 1110 8016
imp 8013 8017
all 8018
all 8019
all 8020
imp 2143 1102
imp 2224 1190
imp 8023 89
imp 8024 89
imp 2188 8025
imp 8026 89
imp 8027 89
imp 2151 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 2149 8042
imp 8043 89
imp 8022 8044
imp 8045 89
imp 2684 1443
imp 7372 8047
imp 7838 8048
imp 8046 8049
all 8050
all 8051
all 8052
all 8053
imp 7484 1444
imp 7711 8055
imp 7766 8056
all 8057
all 8058
all 8059
all 8060
all 8061
spec 1453 583 2620
spec 8062 435 8063
spec 8054 112 8064
spec 8021 127 8065
spec 7979 17 8066
spec 7936 5 8067
spec 7894 1 8068
mp 7828 8069 2620
mp 7803 8070 2620
mp 1070 8071 2620
mp 1094 8072 2620
mp 7150 8073 2620
* 5 112
* 1 8075
* 69 127
= 1 8077
= 8077 1
* 7799 1
* 5 70
= 8080 8081
spec 86 1 2620
spec 85 5 8083
spec 8082 112 8084
= 8077 3299
* 1 17
= 70 8087
spec 66 5 2620
spec 8088 1 8089
refl 7802
law 8091
subst 8086 59 64 8090 8092
subst 8079 7308 8076 8085 8093
subst 8078 7802 8076 8094 8092
subst 7801 8076 7802 8095 8085
subst 7801 7802 17 8074 8096
mp 7309 7798 8097
mp 7307 2620 8098
intro 8099
gen 8100
mp 7152 7153 8101
intro 8102
dne 8103
mp 7242 2620 8104
intro 8105
gen 8106
mp 7152 7153 8107
intro 8108
dne 8109
mp 7184 2620 8110
intro 8111
gen 8112
mp 7152 7153 8113
intro 8114
dne 8115
intro 8116
intro 8117
gen 8118
gen 8119
gen 8120
gen 8121
mp 2450 7126 8122
intro 8123
intro 2620
mp 2412 8124 8125
intro 8126
= 7052 17
imp 8128 89
all 8129
imp 8130 89
imp 8131 191
= 25 369
imp 8133 89
all 8134
imp 8135 89
= 1033 844
imp 7086 1735
imp 8138 89
imp 8139 89
imp 8137 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8136 8154
imp 8155 89
imp 8132 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
all 8161
imp 2041 8162
all 8163
imp 311 191
= 25 0
imp 8166 89
all 8167
imp 8168 89
= 1033 0
imp 6790 1735
imp 8171 89
imp 8172 89
imp 8170 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8169 8187
imp 8188 89
imp 8165 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
all 8194
ind 2041
spec 8192 0 2620
spec 6842 1 6843
imp 2800 315
imp 97 8199
spec 210 0 2620
spec 8200 1 8201
spec 97 1 2620
mp 97 8202 8203
refl 0
law 8205
subst 191 0 1 2620 8206
mp 191 2620 8207
intro 8208
mp 2800 8204 8209
mp 315 8198 8210
mp 6841 8197 8211
intro 8212
mp 8194 2620 8213
intro 8214
imp 315 1231
imp 6790 1880
imp 8217 89
imp 8218 89
imp 6820 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 6819 8233
imp 8234 89
imp 8216 8235
imp 8236 89
spec 8192 51 2620
= 1 5
refl 1
law 8240
subst 8239 1 0 2620 8241
spec 1312 0 2620
subst 8237 0 1 8242 8243
mp 8237 8238 8244
intro 8245
mp 8194 2620 8246
intro 8247
mp 192 8215 8248
intro 8249
dne 8250
gen 8251
mp 8195 8196 8252
spec 198 1 2620
mp 192 8254 2620
= 1973 112
imp 8256 89
all 8257
imp 8258 89
imp 8259 191
= 113 632
imp 8261 89
all 8262
imp 8263 89
= 1771 938
imp 2007 1848
imp 8266 89
imp 8267 89
imp 8265 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8264 8282
imp 8283 89
imp 8260 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 2444 89
all 8290
= 902 17
imp 8292 89
all 8293
imp 8294 89
imp 8295 191
= 25 435
imp 8297 89
all 8298
imp 8299 89
= 1033 761
imp 1503 1735
imp 8302 89
imp 8303 89
imp 8301 8304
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
imp 8315 89
all 8316
imp 8317 89
imp 8300 8318
imp 8319 89
imp 8296 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
spec 8325 1 2620
= 1644 127
imp 8327 89
all 8328
imp 8329 89
imp 8330 191
= 128 634
imp 8332 89
all 8333
imp 8334 89
= 1467 903
imp 1685 6574
imp 8337 89
imp 8338 89
imp 8336 8339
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
imp 8335 8353
imp 8354 89
imp 8331 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
= 902 369
imp 8361 89
all 8362
imp 8363 89
imp 8364 191
= 736 435
imp 8366 89
all 8367
imp 8368 89
= 1912 761
imp 1503 1951
imp 8371 89
imp 8372 89
imp 8370 8373
imp 8374 89
imp 8375 89
all 8376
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
imp 8369 8387
imp 8388 89
imp 8365 8389
imp 8390 89
imp 8391 89
all 8392
= 2043 17
imp 8394 89
all 8395
imp 8396 89
imp 8397 191
= 25 583
imp 8399 89
all 8400
imp 8401 89
= 1033 794
imp 7218 1735
imp 8404 89
imp 8405 89
imp 8403 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8402 8420
imp 8421 89
imp 8398 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
spec 8427 6 2620
s 844
+ 8429 1
= 8430 435
imp 8431 89
all 8432
imp 8433 89
imp 8434 191
= 6029 844
imp 8436 89
all 8437
imp 8438 89
= 7252 1043
= 902 4235
imp 8441 89
all 8442
imp 8443 89
+ 4240 435
= 17 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8444 8450
imp 8451 89
imp 8452 89
imp 4232 8453
imp 8454 89
imp 8455 89
imp 247 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 7277 1618
imp 8465 89
imp 8466 89
imp 8464 8467
imp 8468 89
imp 8469 89
imp 8440 8470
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
imp 8481 89
all 8482
imp 8483 89
imp 8439 8484
imp 8485 89
imp 8435 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8330 216
imp 1538 1692
imp 8493 89
imp 8494 89
imp 1685 8495
imp 8496 89
imp 8497 89
imp 8336 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8335 8512
imp 8513 89
imp 8492 8514
imp 8515 89
spec 8489 8 2620
= 8430 5
imp 8518 89
all 8519
imp 8520 89
= 18 0
imp 8521 8522
= 8 844
imp 8524 89
all 8525
imp 8526 89
= 892 1043
* 59 7785
= 8529 17
imp 8530 89
imp 999 8531
imp 8532 89
imp 8533 89
imp 965 8534
imp 8535 89
imp 8536 89
imp 8464 8537
imp 8538 89
imp 8539 89
imp 8528 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8527 8554
imp 8555 89
imp 8523 8556
imp 8557 89
= 1 127
refl 112
law 8560
subst 8559 112 168 2620 8561
= 2043 632
imp 8563 89
all 8564
imp 8565 89
imp 8566 191
= 633 583
imp 8568 89
all 8569
imp 8570 89
= 1578 794
imp 7218 1621
imp 8573 89
imp 8574 89
imp 8572 8575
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
imp 8571 8589
imp 8590 89
imp 8567 8591
imp 8592 89
= 8430 632
imp 8594 89
all 8595
imp 8596 89
imp 8597 8166
= 633 844
imp 8599 89
all 8600
imp 8601 89
= 1578 1043
+ 583 127
* 59 8604
= 8605 17
imp 8606 89
imp 999 8607
imp 8608 89
imp 8609 89
imp 1614 8610
imp 8611 89
imp 8612 89
imp 8464 8613
imp 8614 89
imp 8615 89
imp 8603 8616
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
imp 8627 89
all 8628
imp 8629 89
imp 8602 8630
imp 8631 89
imp 8598 8632
imp 8633 89
imp 8593 8634
imp 7242 8635
imp 7246 1461
imp 7277 1544
imp 8638 89
imp 8639 89
imp 1147 8640
imp 8641 89
imp 8642 89
imp 7253 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 7251 8657
imp 8658 89
imp 8637 8659
imp 8660 89
= 1097 634
imp 8662 89
all 8663
imp 8664 89
imp 8665 191
= 902 590
imp 8667 89
all 8668
imp 8669 89
+ 903 112
= 8671 894
= 633 1660
imp 8673 89
all 8674
imp 8675 89
+ 1665 127
= 17 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8676 8682
imp 8683 89
imp 8684 89
imp 1657 8685
imp 8686 89
imp 8687 89
imp 247 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 1618
imp 8697 89
imp 8698 89
imp 1147 8699
imp 8700 89
imp 8701 89
imp 8672 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8670 8716
imp 8717 89
imp 8666 8718
imp 8719 89
= 2624 634
imp 8721 89
all 8722
imp 8723 89
imp 8724 216
= 902 938
imp 8726 89
all 8727
imp 8728 89
= 8671 1511
imp 8696 1692
imp 8731 89
imp 8732 89
imp 2660 8733
imp 8734 89
imp 8735 89
imp 8730 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8729 8750
imp 8751 89
imp 8725 8752
imp 8753 89
imp 8720 8754
imp 8661 8755
all 8756
= 3385 112
imp 8758 89
all 8759
imp 8760 89
imp 8761 1461
= 113 761
imp 8763 89
all 8764
imp 8765 89
= 1771 1035
imp 7372 1823
imp 8768 89
imp 8769 89
imp 8767 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8766 8784
imp 8785 89
imp 8762 8786
imp 8787 89
= 3385 369
imp 8789 89
all 8790
imp 8791 89
imp 8792 191
= 736 761
imp 8794 89
all 8795
imp 8796 89
= 1912 1035
imp 7372 1951
imp 8799 89
imp 8800 89
imp 8798 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8797 8815
imp 8816 89
imp 8793 8817
imp 8818 89
= 2711 369
imp 8820 89
all 8821
imp 8822 89
imp 8823 216
= 736 903
imp 8825 89
all 8826
imp 8827 89
= 1912 1476
imp 2759 2010
imp 8830 89
imp 8831 89
imp 8829 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8828 8846
imp 8847 89
imp 8824 8848
imp 8849 89
imp 8819 8850
imp 8788 8851
all 8852
all 8853
spec 2036 127 2620
spec 8854 17 8855
spec 8757 5 8856
spec 8636 1 8857
mp 7184 8858 2620
mp 8391 8859 2620
subst 8558 168 112 8562 8860
mp 8516 8517 8861
intro 8862
mp 8491 2620 8863
intro 8864
gen 8865
mp 8393 8428 8866
intro 8867
dne 8868
mp 8360 2620 8869
intro 8870
gen 8871
mp 8291 8326 8872
intro 8873
dne 8874
mp 8289 2620 8875
intro 8876
gen 8877
mp 196 8255 8878
intro 8879
dne 8880
mp 8161 2620 8881
intro 8882
= 6848 5
imp 8884 89
all 8885
imp 8886 89
imp 8887 1231
= 8 168
imp 8889 89
all 8890
imp 8891 89
= 892 634
imp 2353 1880
imp 8894 89
imp 8895 89
imp 8893 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8892 8910
imp 8911 89
imp 8888 8912
imp 8913 89
spec 8159 51 2620
= 7052 5
imp 8916 89
all 8917
imp 8918 89
imp 8919 1231
= 8 369
imp 8921 89
all 8922
imp 8923 89
= 892 844
imp 7086 1880
imp 8926 89
imp 8927 89
imp 8925 8928
imp 8929 89
imp 8930 89
all 8931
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
imp 8924 8942
imp 8943 89
imp 8920 8944
imp 8945 89
spec 1312 6 2620
subst 8946 0 1 8242 8947
mp 8914 8915 8948
intro 8949
mp 8161 2620 8950
intro 8951
mp 192 8883 8952
intro 8953
dne 8954
gen 8955
intro 8956
gen 8957
mp 8164 8253 8958
mp 2042 8127 8959
intro 8960
imp 1765 89
= 112 17
imp 8963 89
= 17 112
imp 8965 89
imp 5820 89
= 633 5
imp 8968 89
all 8969
imp 8970 89
imp 8967 8971
imp 706 8972
spec 210 17 2620
spec 8973 112 8974
= 902 5
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
= 8 435
imp 8981 89
all 8982
imp 8983 89
imp 8980 8984
spec 1316 112 2620
spec 8985 17 8986
mp 8962 8987 2620
mp 1770 8975 8988
subst 5768 17 112 2620 5959
mp 8963 2620 8990
intro 8991
mp 8966 8989 8992
imp 1648 8522
imp 1614 8534
imp 8995 89
imp 8996 89
imp 1685 8997
imp 8998 89
imp 8999 89
imp 1650 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 638 9014
imp 9015 89
imp 8994 9016
imp 9017 89
imp 1572 1461
imp 1614 1544
imp 9020 89
imp 9021 89
imp 1503 9022
imp 9023 89
imp 9024 89
imp 1579 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 1577 9039
imp 9040 89
imp 9019 9041
imp 9042 89
imp 1460 2120
imp 1503 7221
imp 9045 89
imp 9046 89
imp 1468 9047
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
imp 1466 9061
imp 9062 89
imp 9044 9063
imp 9064 89
+ 632 5
= 9066 435
= 2043 435
imp 9068 89
all 9069
imp 9070 89
imp 9071 2119
= 6029 583
imp 9073 89
all 9074
imp 9075 89
= 7252 794
imp 7218 7286
imp 9078 89
imp 9079 89
imp 9077 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9076 9094
imp 9095 89
imp 9072 9096
imp 9097 89
= 2043 634
imp 9099 89
all 9100
imp 9101 89
imp 9102 191
= 902 583
imp 9104 89
all 9105
imp 9106 89
= 8671 794
imp 7218 8699
imp 9109 89
imp 9110 89
imp 9108 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9107 9125
imp 9126 89
imp 9103 9127
imp 9128 89
= 8430 634
imp 9130 89
all 9131
imp 9132 89
= 113 0
imp 9133 9134
= 902 844
imp 9136 89
all 9137
imp 9138 89
= 8671 1043
+ 590 127
* 59 9141
= 9142 17
imp 9143 89
imp 999 9144
imp 9145 89
imp 9146 89
imp 8696 9147
imp 9148 89
imp 9149 89
imp 8464 9150
imp 9151 89
imp 9152 89
imp 9140 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9139 9167
imp 9168 89
imp 9135 9169
imp 9170 89
imp 9129 9171
imp 9098 9172
imp 9067 9173
+ 634 17
= 9175 583
= 1097 844
imp 9177 89
all 9178
imp 9179 89
imp 9180 191
= 2043 590
imp 9182 89
all 9183
imp 9184 89
+ 1043 112
= 9186 894
imp 5846 1618
imp 9188 89
imp 9189 89
imp 1147 9190
imp 9191 89
imp 9192 89
imp 9187 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9185 9207
imp 9208 89
imp 9181 9209
imp 9210 89
= 2624 844
imp 9212 89
all 9213
imp 9214 89
imp 9215 216
= 2043 938
imp 9217 89
all 9218
imp 9219 89
= 9186 1511
imp 5846 1692
imp 9222 89
imp 9223 89
imp 2660 9224
imp 9225 89
imp 9226 89
imp 9221 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9220 9241
imp 9242 89
imp 9216 9243
imp 9244 89
imp 9211 9245
imp 2378 9246
imp 9176 9247
all 9248
+ 844 17
= 9250 590
imp 7832 1461
imp 2684 1544
imp 9253 89
imp 9254 89
imp 7372 9255
imp 9256 89
imp 9257 89
imp 7838 9258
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
imp 7837 9272
imp 9273 89
imp 9252 9274
imp 9275 89
= 3385 938
imp 9277 89
all 9278
imp 9279 89
imp 9280 191
= 1097 761
imp 9282 89
all 9283
imp 9284 89
+ 1511 112
= 9286 1035
= 633 2093
imp 9288 89
all 9289
imp 9290 89
+ 2098 127
= 17 9292
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 9291 9297
imp 9298 89
imp 9299 89
imp 2090 9300
imp 9301 89
imp 9302 89
imp 247 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 1618
imp 9312 89
imp 9313 89
imp 7372 9314
imp 9315 89
imp 9316 89
imp 9287 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9285 9331
imp 9332 89
imp 9281 9333
imp 9334 89
= 2711 938
imp 9336 89
all 9337
imp 9338 89
imp 9339 216
= 1097 903
imp 9341 89
all 9342
imp 9343 89
= 9286 1476
imp 9311 1692
imp 9346 89
imp 9347 89
imp 2759 9348
imp 9349 89
imp 9350 89
imp 9345 9351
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
imp 9362 89
all 9363
imp 9364 89
imp 9344 9365
imp 9366 89
imp 9340 9367
imp 9368 89
imp 9335 9369
imp 9276 9370
imp 9251 9371
all 9372
all 9373
= 1455 761
= 3638 127
imp 9376 89
all 9377
imp 9378 89
imp 9379 1461
= 128 794
imp 9381 89
all 9382
imp 9383 89
= 1467 1156
imp 7484 1547
imp 9386 89
imp 9387 89
imp 9385 9388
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
imp 9399 89
all 9400
imp 9401 89
imp 9384 9402
imp 9403 89
imp 9380 9404
imp 9405 89
= 3638 632
imp 9407 89
all 9408
imp 9409 89
imp 9410 191
= 633 794
imp 9412 89
all 9413
imp 9414 89
= 1578 1156
imp 7484 1621
imp 9417 89
imp 9418 89
imp 9416 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9415 9433
imp 9434 89
imp 9411 9435
imp 9436 89
= 3905 632
imp 9438 89
all 9439
imp 9440 89
imp 9441 216
= 633 1043
imp 9443 89
all 9444
imp 9445 89
= 1578 1157
imp 3939 1695
imp 9448 89
imp 9449 89
imp 9447 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9446 9464
imp 9465 89
imp 9442 9466
imp 9467 89
imp 9437 9468
imp 9406 9469
imp 9375 9470
all 9471
all 9472
all 9473
spec 1723 127 2620
spec 9474 112 9475
spec 9374 1 9476
spec 9249 17 9477
spec 9174 5 9478
mp 1908 9479 2620
mp 9065 9480 2620
mp 9043 9481 2620
mp 9018 2620 9482
intro 9483
gen 9484
mp 1910 8993 9485
intro 9486
dne 9487
mp 2031 2620 9488
intro 9489
imp 1648 191
imp 1685 1621
imp 9492 89
imp 9493 89
imp 1650 9494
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
all 9506
imp 9507 89
imp 638 9508
imp 9509 89
imp 9491 9510
imp 9511 89
= 1 18
= 13 51
= 736 112
imp 9515 89
all 9516
imp 9517 89
imp 9518 1231
= 113 112
imp 9520 89
all 9521
imp 9522 89
= 1771 583
imp 1820 1288
imp 9525 89
imp 9526 89
imp 1070 9527
imp 9528 89
imp 9529 89
imp 9524 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9523 9544
imp 9545 89
imp 9519 9546
imp 9547 89
imp 9518 1461
imp 1070 1823
imp 9550 89
imp 9551 89
imp 9524 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9523 9566
imp 9567 89
imp 9549 9568
imp 9569 89
= 633 127
imp 9571 89
all 9572
imp 9573 89
imp 9574 2120
= 128 127
imp 9576 89
all 9577
imp 9578 89
= 1467 590
imp 1796 7221
imp 9581 89
imp 9582 89
imp 9580 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9579 9597
imp 9598 89
imp 9575 9599
imp 9600 89
imp 9574 191
imp 1796 6574
imp 9603 89
imp 9604 89
imp 9580 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9579 9619
imp 9620 89
imp 9602 9621
imp 9622 89
imp 9623 2848
imp 9601 9624
= 902 435
imp 9626 89
all 9627
imp 9628 89
imp 9629 1461
= 6029 435
imp 9631 89
all 9632
imp 9633 89
= 7252 761
imp 1503 8640
imp 9636 89
imp 9637 89
imp 9635 9638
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
imp 9649 89
all 9650
imp 9651 89
imp 9634 9652
imp 9653 89
imp 9630 9654
imp 9655 89
imp 9629 191
imp 1503 8467
imp 9658 89
imp 9659 89
imp 9635 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9634 9674
imp 9675 89
imp 9657 9676
imp 9677 89
imp 9678 104
imp 9656 9679
all 9680
= 2043 112
imp 9682 89
all 9683
imp 9684 89
imp 9685 1461
= 113 583
imp 9687 89
all 9688
imp 9689 89
= 1771 794
imp 7218 1823
imp 9692 89
imp 9693 89
imp 9691 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9690 9708
imp 9709 89
imp 9686 9710
imp 9711 89
imp 9685 191
imp 7218 1848
imp 9714 89
imp 9715 89
imp 9691 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9690 9730
imp 9731 89
imp 9713 9732
imp 9733 89
imp 9734 104
imp 9712 9735
all 9736
all 9737
spec 1874 17 2620
spec 9738 17 9739
spec 9681 5 9740
spec 9625 51 9741
= 7 127
imp 9743 89
all 9744
imp 9745 89
imp 9746 2120
= 1467 127
imp 1258 7221
imp 9749 89
imp 9750 89
imp 9748 9751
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
all 9763
imp 9764 89
imp 706 9765
imp 9766 89
imp 9747 9767
imp 9768 89
subst 9769 112 17 2620 2620
mp 9570 9742 9770
spec 1901 17 2620
mp 9548 9771 9772
subst 2847 5 51 9773 3139
imp 1642 191
imp 1572 9775
imp 8424 191
imp 8397 9777
all 9778
spec 1760 112 2620
spec 9779 168 9780
spec 9776 1 9781
= 7 632
imp 9783 89
all 9784
imp 9785 89
subst 8559 112 17 2620 8561
spec 92 168 2620
subst 9786 17 112 9787 9788
mp 1906 9782 9789
mp 1972 9790 2620
subst 8239 1 0 9791 8241
add0 51
law 9793
subst 6757 0 1 9792 9794
subst 9514 51 5 9774 9795
refl 8
law 9797
subst 9513 8 51 9796 9798
imp 9786 1231
= 1578 127
imp 1614 1288
imp 9802 89
imp 9803 89
imp 1258 9804
imp 9805 89
imp 9806 89
imp 9801 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 8971 9821
imp 9822 89
imp 9800 9823
imp 9824 89
= 369 193
refl 168
law 9827
subst 9826 17 112 9787 9828
spec 1901 168 2620
subst 9825 168 369 9829 9830
subst 9512 51 8 9799 9831
mp 2031 2620 9832
intro 9833
mp 8964 9490 9834
intro 9835
dne 9836
mp 2031 2620 9837
intro 9838
= 13 0
imp 1460 191
imp 1503 6574
imp 9842 89
imp 9843 89
imp 1468 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 1466 9858
imp 9859 89
imp 9841 9860
imp 9861 89
imp 9862 191
imp 1460 9863
spec 9779 17 9780
spec 9864 5 9865
mp 1765 9866 2620
mp 1844 9867 2620
subst 2847 5 0 9868 3139
= 2 0
= 113 369
imp 9871 89
all 9872
imp 9873 89
imp 706 8979
imp 1460 9875
= 2043 5
imp 9877 89
all 9878
imp 9879 89
imp 108 9880
imp 8397 9881
all 9882
spec 125 369 2620
spec 9883 17 9884
spec 9876 168 9885
mp 1765 9886 2620
spec 102 17 2620
mp 9874 9887 9888
mp 1906 9782 9889
mp 1972 9890 2620
subst 8239 1 0 9891 8241
add0 0
law 9893
subst 9870 0 1 9892 9894
subst 9840 0 5 9869 9895
subst 9513 8 0 9896 9798
= 1644 5
imp 9898 89
all 9899
imp 9900 89
imp 9901 890
= 8 634
imp 9903 89
all 9904
imp 9905 89
= 892 903
imp 1685 1008
imp 9908 89
imp 9909 89
imp 9907 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9906 9924
imp 9925 89
imp 9902 9926
imp 9927 89
imp 9901 9928
spec 1031 369 2620
spec 9929 168 9930
= 1644 6
imp 9932 89
all 9933
imp 9934 89
imp 8979 9935
spec 175 369 2620
spec 9936 17 9937
mp 1765 9938 2620
mp 1977 9931 9939
subst 9512 0 8 9897 9940
mp 2031 2620 9941
intro 9942
mp 8962 9839 9943
intro 9944
dne 9945
intro 9946
intro 9947
gen 9948
gen 9949
gen 9950
gen 9951
mp 2037 8961 9952
intro 9953
spec 888 1 2620
= 169 17
imp 9956 89
all 9957
imp 9958 89
imp 9959 1231
= 25 17
imp 9961 89
all 9962
imp 9963 89
= 1033 435
imp 1094 1288
imp 9966 89
imp 9967 89
imp 930 9968
imp 9969 89
imp 9970 89
imp 9965 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9964 9985
imp 9986 89
imp 9960 9987
imp 9988 89
* 52 51
= 9990 1
= 6888 5
+ 17 0
= 9993 17
= 1283 5
imp 9995 9548
imp 1341 9996
imp 1437 9997
imp 1437 9998
imp 9994 9999
+ 112 0
= 10001 112
= 902 974
imp 10003 89
all 10004
imp 10005 89
+ 979 435
= 17 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 10006 10012
imp 10013 89
imp 10014 89
imp 972 10015
imp 10016 89
imp 10017 89
imp 247 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
= 633 974
imp 10027 89
all 10028
imp 10029 89
+ 979 127
= 17 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 10030 10036
imp 10037 89
imp 10038 89
imp 972 10039
imp 10040 89
imp 10041 89
imp 247 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 9574 1231
imp 1538 1288
imp 10052 89
imp 10053 89
imp 1796 10054
imp 10055 89
imp 10056 89
imp 9580 10057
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
imp 10068 89
all 10069
imp 10070 89
imp 9579 10071
imp 10072 89
imp 10051 10073
imp 10074 89
imp 1284 10075
imp 1341 10076
imp 10050 10077
imp 10026 10078
imp 10002 10079
all 10080
+ 127 0
= 10082 127
imp 9629 1231
imp 7277 1288
imp 10085 89
imp 10086 89
imp 1503 10087
imp 10088 89
imp 10089 89
imp 9635 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 9634 10104
imp 10105 89
imp 10084 10106
imp 10107 89
imp 1284 10108
imp 1341 10109
imp 965 10110
imp 1258 10111
imp 10083 10112
all 10113
all 10114
= 2043 583
imp 10116 89
all 10117
imp 10118 89
imp 10119 1231
= 1104 583
imp 10121 89
all 10122
imp 10123 89
= 1109 794
imp 1184 1288
imp 10126 89
imp 10127 89
imp 7218 10128
imp 10129 89
imp 10130 89
imp 10125 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10124 10145
imp 10146 89
imp 10120 10147
imp 10148 89
imp 1284 10149
imp 999 10150
imp 1094 10151
imp 930 10152
imp 9965 10153
all 10154
all 10155
all 10156
= 1097 590
imp 10158 89
all 10159
imp 10160 89
imp 10161 1102
= 2630 590
imp 10163 89
all 10164
imp 10165 89
= 2635 894
imp 1147 7841
imp 10168 89
imp 10169 89
imp 10167 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10166 10184
imp 10185 89
imp 10162 10186
imp 10187 89
imp 1096 10188
imp 999 10189
imp 1820 10190
imp 1070 10191
imp 9524 10192
all 10193
all 10194
all 10195
all 10196
imp 1096 7393
imp 999 10198
imp 1094 10199
imp 1796 10200
imp 2423 10201
all 10202
all 10203
all 10204
all 10205
all 10206
spec 1225 5 2620
spec 10207 5 10208
spec 10197 51 10209
spec 10157 0 10210
spec 10115 1 10211
spec 10081 1 10212
spec 10000 51 10213
add0 5
law 10215
mp 9992 10214 10216
mp 843 10217 2620
mp 843 10218 2620
mp 301 10219 2620
* 5 51
* 10221 51
= 10222 1
spec 53 1 2620
= 10222 52
refl 9990
law 10226
subst 10225 52 1 10224 10227
subst 10223 52 1 10224 10228
mp 9991 10220 10229
mp 9989 2620 10230
intro 10231
gen 10232
mp 887 9955 10233
intro 10234
dne 10235
gen 10236
mp 1902 9954 10237
intro 10238
imp 7887 89
all 10240
spec 888 127 2620
= 127 112
imp 999 89
all 10244
spec 888 17 2620
= 435 127
= 69 193
imp 10248 89
all 10249
= 59 0
imp 10251 89
spec 198 59 2620
= 0 59
spec 2801 59 2802
= 302 148
imp 10256 89
all 10257
imp 10258 89
imp 315 10259
imp 564 10260
spec 322 5 2620
spec 10261 1 10262
imp 7448 315
spec 1726 583 2620
spec 10264 5 10265
mp 1820 10266 2620
mp 311 10263 10267
imp 7150 315
spec 1726 112 2620
spec 10269 1 10270
mp 999 10271 2620
mp 315 10268 10272
mp 319 10255 10273
= 1 69
refl 59
law 10276
subst 10275 59 0 2620 10277
mp 10254 10274 10278
intro 10279
mp 10252 10253 10280
= 583 435
* 583 193
* 435 193
= 10283 10284
* 590 193
= 10286 10283
= 590 583
imp 10287 10288
* 761 193
= 10290 221
= 761 5
imp 10291 10292
all 10293
spec 229 583 2620
spec 10294 435 10295
spec 10289 1 10296
= 3291 2843
* 590 419
= 10299 1
* 69 583
* 435 69
* 419 590
= 10303 1
= 127 1
* 69 435
* 419 583
= 10307 1
* 17 435
* 5 10309
* 583 419
= 1 10311
= 10311 1
* 435 7799
* 17 112
* 583 10315
= 10316 1
* 435 17
* 5 10318
* 583 112
* 17 10320
= 10321 70
spec 3208 17 3209
refl 10319
law 10324
subst 10322 10318 10309 10323 10325
* 5 435
* 10327 17
* 17 583
* 10329 1
* 17 2843
= 10330 10331
* 112 59
= 2394 10333
all 10334
spec 86 5 2620
spec 10335 435 10336
spec 10332 17 10337
* 2841 17
* 2837 112
* 1 112
= 10340 10341
spec 3208 5 3209
refl 10339
law 10344
subst 10342 2841 10327 10343 10345
= 1 10340
* 583 70
= 3976 10348
spec 3252 5 3253
spec 10349 17 10350
subst 10347 10339 10314 10351 10345
subst 10317 10339 10328 10346 10352
subst 10317 10328 10319 10338 10353
subst 10317 10319 10310 10326 10354
= 10311 2843
= 324 10341
spec 66 17 2620
spec 10357 5 10358
refl 10302
law 10360
subst 10356 69 7799 10359 10361
subst 10313 10314 10310 10355 10362
subst 10312 10302 10310 10363 10361
* 7799 435
* 10315 1
* 17 324
= 10366 10367
spec 10335 17 10336
spec 10368 435 10369
= 10307 3207
refl 10306
law 10372
subst 10371 69 7799 10359 10373
subst 10308 10365 10310 10370 10374
subst 10308 10310 10302 10364 10375
= 1 10307
= 2043 1478
imp 10378 89
all 10379
imp 10380 89
+ 1483 583
= 17 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10381 10387
imp 10388 89
imp 10389 89
imp 1475 10390
imp 10391 89
imp 10392 89
imp 247 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
= 9141 761
+ 761 435
= 10403 794
= 1097 1159
imp 10405 89
all 10406
imp 10407 89
+ 1164 590
= 17 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 10408 10414
imp 10415 89
imp 10416 89
imp 1155 10417
imp 10418 89
imp 10419 89
imp 247 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
* 324 583
= 10429 127
imp 7887 10430
imp 10401 10431
imp 10428 10432
imp 10404 10433
imp 7970 10434
+ 794 583
= 10436 894
= 3385 1122
imp 10438 89
all 10439
imp 10440 89
+ 1127 761
= 17 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10441 10447
imp 10448 89
imp 10449 89
imp 1118 10450
imp 10451 89
imp 10452 89
imp 247 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
= 7278 435
imp 7337 10462
imp 1184 10463
imp 10461 10464
imp 10437 10465
imp 8013 10466
all 10467
= 761 0
imp 2143 10469
* 59 1156
= 10471 17
imp 10472 89
imp 999 10473
imp 10474 89
imp 10475 89
imp 2224 10476
imp 10477 89
imp 10478 89
imp 2188 10479
imp 10480 89
imp 10481 89
imp 2151 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 2149 10496
imp 10497 89
imp 10470 10498
imp 10499 89
+ 894 590
= 10501 1035
imp 7448 1186
imp 2684 10503
imp 7372 10504
imp 10502 10505
imp 10500 10506
all 10507
all 10508
= 5035 1156
imp 10510 89
all 10511
imp 10512 89
= 794 0
imp 10513 10514
= 4930 1119
imp 10516 89
all 10517
imp 10518 89
= 4935 2722
* 59 1119
= 10521 17
imp 10522 89
imp 999 10523
imp 10524 89
imp 10525 89
imp 4984 10526
imp 10527 89
imp 10528 89
imp 7745 10529
imp 10530 89
imp 10531 89
imp 10520 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10519 10546
imp 10547 89
imp 10515 10548
imp 10549 89
imp 999 7486
imp 2964 10551
imp 7484 10552
imp 7904 10553
imp 10550 10554
all 10555
all 10556
all 10557
+ 2731 1
= 10559 1119
imp 10560 89
all 10561
imp 10562 89
imp 10563 1102
= 3485 1148
imp 10565 89
all 10566
imp 10567 89
= 3490 2048
= 902 3761
imp 10570 89
all 10571
imp 10572 89
+ 3766 435
= 17 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10573 10579
imp 10580 89
imp 10581 89
imp 3759 10582
imp 10583 89
imp 10584 89
imp 247 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 3563 1190
imp 10594 89
imp 10595 89
imp 10593 10596
imp 10597 89
imp 10598 89
imp 10569 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10568 10613
imp 10614 89
imp 10564 10615
imp 10616 89
imp 3065 1443
imp 7557 10618
imp 7946 10619
imp 10617 10620
all 10621
all 10622
all 10623
all 10624
+ 2056 1
= 10626 583
imp 10627 89
all 10628
imp 10629 89
imp 10630 1102
= 1104 1111
imp 10632 89
all 10633
imp 10634 89
= 1109 2160
= 902 4106
imp 10637 89
all 10638
imp 10639 89
+ 4111 435
= 17 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 10640 10646
imp 10647 89
imp 10648 89
imp 4104 10649
imp 10650 89
imp 10651 89
imp 247 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 1193
imp 10661 89
imp 10662 89
imp 10636 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10635 10677
imp 10678 89
imp 10631 10679
imp 10680 89
= 1033 1148
imp 7629 1444
imp 10682 10683
imp 10681 10684
all 10685
all 10686
all 10687
all 10688
all 10689
spec 1453 761 2620
spec 10690 590 10691
spec 10625 435 10692
spec 10558 127 10693
spec 10509 112 10694
spec 10468 17 10695
spec 10435 5 10696
mp 7928 10697 2620
mp 10402 10698 2620
mp 10401 10699 2620
mp 1796 10700 2620
mp 965 10701 2620
subst 10377 10306 112 10702 10373
subst 10305 10306 10302 10376 10703
imp 7898 7527
imp 7484 7566
imp 10706 89
imp 10707 89
imp 7904 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 7903 10722
imp 10723 89
imp 10705 10724
imp 10725 89
imp 7940 7599
imp 7557 7638
imp 10728 89
imp 10729 89
imp 7946 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 7945 10744
imp 10745 89
imp 10727 10746
imp 10747 89
* 324 590
= 10749 127
imp 7887 10750
imp 10401 10751
imp 10428 10752
imp 10404 10753
imp 10748 10754
imp 7983 10469
imp 4321 10476
imp 10757 89
imp 10758 89
imp 7629 10759
imp 10760 89
imp 10761 89
imp 7989 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 7988 10776
imp 10777 89
imp 10756 10778
imp 10779 89
= 1185 435
imp 7337 10781
imp 1184 10782
imp 10461 10783
imp 10437 10784
imp 10780 10785
all 10786
imp 2143 10514
imp 2224 10526
imp 10789 89
imp 10790 89
imp 2188 10791
imp 10792 89
imp 10793 89
imp 2151 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 2149 10808
imp 10809 89
imp 10788 10810
imp 10811 89
imp 7448 7486
imp 2684 10813
imp 7372 10814
imp 10502 10815
imp 10812 10816
all 10817
all 10818
= 894 0
imp 10513 10820
* 59 1148
= 10822 17
imp 10823 89
imp 999 10824
imp 10825 89
imp 10826 89
imp 4984 10827
imp 10828 89
imp 10829 89
imp 7745 10830
imp 10831 89
imp 10832 89
imp 10520 10833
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
imp 10519 10847
imp 10848 89
imp 10821 10849
imp 10850 89
imp 999 7559
imp 2964 10852
imp 7484 10853
imp 7904 10854
imp 10851 10855
all 10856
all 10857
all 10858
spec 10625 583 10692
spec 10859 127 10860
spec 10819 112 10861
spec 10787 17 10862
spec 10755 5 10863
mp 10726 10864 2620
mp 10402 10865 2620
mp 10401 10866 2620
mp 1796 10867 2620
mp 965 10868 2620
subst 10304 112 10302 10704 10869
* 5 10329
= 1 10303
* 7799 583
spec 10368 583 10369
= 10303 6000
refl 10301
law 10876
subst 10875 69 7799 10359 10877
subst 10304 10873 10871 10874 10878
subst 10872 10301 10871 10879 10877
* 583 7799
* 590 10315
= 10882 1
* 5 2837
* 17 2839
= 10885 70
spec 6001 17 6002
refl 10884
law 10888
subst 10886 2837 10329 10887 10889
* 5 583
* 10891 17
* 17 590
* 10893 1
* 17 3291
= 10894 10895
spec 10335 583 10336
spec 10896 17 10897
* 5989 17
* 590 17
* 10900 112
= 10901 10341
spec 6001 5 6002
refl 10899
law 10904
subst 10902 5989 10891 10903 10905
= 1 10901
* 10900 1
* 590 70
= 10908 10909
spec 6013 5 6014
spec 10910 17 10911
subst 10907 10899 10881 10912 10905
subst 10883 10899 10892 10906 10913
subst 10883 10892 10884 10898 10914
subst 10883 10884 10871 10890 10915
= 10299 3291
* 583 69
refl 10918
law 10919
subst 10917 69 7799 10359 10920
subst 10300 10881 10871 10916 10921
subst 10300 10871 10301 10880 10922
subst 10300 10301 10302 10870 10923
subst 10298 69 193 2620 10924
mp 10285 10297 10925
mp 10282 2620 10926
intro 10927
gen 10928
mp 10250 10281 10929
intro 10930
dne 10931
mp 10247 2620 10932
intro 10933
gen 10934
mp 10245 10246 10935
intro 10936
dne 10937
mp 10243 2620 10938
intro 10939
gen 10940
mp 10241 10242 10941
intro 10942
dne 10943
mp 8963 2620 10944
intro 10945
gen 10946
mp 10241 10242 10947
intro 10948
dne 10949
mp 37 2620 10950
intro 10951
gen 10952
mp 1769 8988 10953
intro 10954
dne 10955
mp 104 2620 10956
intro 10957
spec 9864 1 9865
mp 1765 10959 2620
mp 1869 10960 2620
subst 8239 1 0 10961 8241
subst 2848 0 1 10962 9868
mp 104 2620 10963
intro 10964
mp 8962 10958 10965
intro 10966
dne 10967
intro 10968
intro 10969
gen 10970
gen 10971
gen 10972
gen 10973
mp 1875 10239 10974
intro 10975
mp 1732 2620 2620
intro 10977
intro 10978
mp 1755 2620 10979
intro 10980
dne 10981
mp 1731 10982 2620
intro 10983
intro 10984
gen 10985
gen 10986
gen 10987
mp 1761 10976 10988
intro 10989
imp 1368 315
all 10991
imp 1726 10992
all 10993
imp 1341 315
all 10995
ind 1726
spec 1343 1 2620
mp 1341 10998 2620
subst 8239 1 51 10999 8241
spec 306 0 2620
subst 315 51 1 11000 11001
intro 11002
gen 11003
mp 10996 10997 11004
= 169 938
imp 11006 89
all 11007
imp 11008 89
imp 11009 286
all 11010
all 11011
* 1643 5
s 11013
= 736 11014
imp 11015 89
all 11016
imp 11017 89
* 1 11014
+ 11019 112
= 17 11020
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
imp 11018 11025
imp 11026 89
imp 11027 89
imp 11012 11028
imp 11029 89
imp 11030 89
imp 247 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
= 5 374
imp 11040 89
imp 999 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11039 11046
spec 1412 5 2620
spec 11047 1 11048
mp 1368 11049 2620
subst 2847 5 1403 2620 3139
= 302 632
imp 11052 89
all 11053
imp 11054 89
= 302 639
imp 11056 89
all 11057
imp 11058 89
imp 315 11059
imp 11055 11060
spec 322 168 2620
spec 11061 1 11062
spec 306 17 2620
mp 7061 11063 11064
imp 999 315
spec 11066 1 2620
mp 1402 11067 2620
mp 315 11065 11068
subst 315 1403 5 11051 11069
intro 11070
mp 1404 2620 2620
intro 11072
intro 11073
mp 1406 2620 11074
intro 11075
dne 11076
mp 1404 11071 11077
intro 11078
mp 1402 2620 2620
intro 11080
intro 11081
mp 1406 2620 11082
intro 11083
dne 11084
mp 1402 11079 11085
intro 11086
mp 1407 11087 2620
mp 311 2620 11088
intro 11089
gen 11090
mp 1409 11050 11091
intro 11092
dne 11093
intro 11094
gen 11095
intro 11096
gen 11097
mp 10994 11005 11098
mp 1727 10990 11099
intro 11100
imp 9133 8522
imp 8696 8534
imp 11103 89
imp 11104 89
imp 8464 11105
imp 11106 89
imp 11107 89
imp 9140 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 9139 11122
imp 11123 89
imp 11102 11124
imp 11125 89
+ 112 17
= 11127 0
imp 9215 11128
* 59 7929
= 11130 17
imp 11131 89
imp 999 11132
imp 11133 89
imp 11134 89
imp 5846 11135
imp 11136 89
imp 11137 89
imp 2660 11138
imp 11139 89
imp 11140 89
imp 9221 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 9220 11155
imp 11156 89
imp 11129 11157
imp 11158 89
imp 9339 6820
* 59 7971
= 11161 17
imp 11162 89
imp 999 11163
imp 11164 89
imp 11165 89
imp 9311 11166
imp 11167 89
imp 11168 89
imp 2759 11169
imp 11170 89
imp 11171 89
imp 9345 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 9344 11186
imp 11187 89
imp 11160 11188
imp 11189 89
* 634 1
* 973 11191
* 11192 892
* 938 17
= 11193 11194
* 903 112
s 11196
+ 11197 1
= 11198 2328
imp 11199 89
all 11200
imp 11201 89
+ 2333 11196
= 17 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11202 11208
imp 11209 89
imp 11210 89
imp 2325 11211
imp 11212 89
imp 11213 89
imp 247 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
* 1043 127
s 11223
+ 11224 1
= 11225 1923
imp 11226 89
all 11227
imp 11228 89
+ 1928 11223
= 17 11230
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 11229 11235
imp 11236 89
imp 11237 89
imp 1920 11238
imp 11239 89
imp 11240 89
imp 247 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
* 1511 435
s 11250
+ 11251 1
= 11252 1589
imp 11253 89
all 11254
imp 11255 89
+ 1594 11250
= 17 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 11256 11262
imp 11263 89
imp 11264 89
imp 1586 11265
imp 11266 89
imp 11267 89
imp 247 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
+ 844 634
= 11277 938
+ 938 844
= 11279 903
* 1476 583
s 11281
+ 11282 1
= 11283 1660
imp 11284 89
all 11285
imp 11286 89
+ 1665 11281
= 17 11288
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 11287 11293
imp 11294 89
imp 11295 89
imp 1657 11296
imp 11297 89
imp 11298 89
imp 247 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
= 736 1923
imp 11308 89
all 11309
imp 11310 89
+ 1928 112
= 17 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 11311 11317
imp 11318 89
imp 11319 89
imp 1920 11320
imp 11321 89
imp 11322 89
imp 247 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
* 11194 1
* 11332 1686
= 11333 11196
= 3905 903
imp 11335 89
all 11336
imp 11337 89
= 1686 0
imp 11338 11339
= 3385 1043
imp 11341 89
all 11342
imp 11343 89
+ 1476 112
= 11345 1157
= 633 2734
imp 11347 89
all 11348
imp 11349 89
+ 2739 127
= 17 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11350 11356
imp 11357 89
imp 11358 89
imp 2730 11359
imp 11360 89
imp 11361 89
imp 247 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
+ 794 761
* 59 11371
= 11372 17
imp 11373 89
imp 999 11374
imp 11375 89
imp 11376 89
imp 11370 11377
imp 11378 89
imp 11379 89
imp 3939 11380
imp 11381 89
imp 11382 89
imp 11346 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11344 11397
imp 11398 89
imp 11340 11399
imp 11400 89
imp 11334 11401
imp 11331 11402
imp 11276 11403
imp 11307 11404
imp 11280 11405
+ 903 938
= 11407 1043
* 1157 590
s 11409
+ 11410 1
= 11411 4235
imp 11412 89
all 11413
imp 11414 89
+ 4240 11409
= 17 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11415 11421
imp 11422 89
imp 11423 89
imp 4232 11424
imp 11425 89
imp 11426 89
imp 247 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
= 736 1589
imp 11436 89
all 11437
imp 11438 89
+ 1594 112
= 17 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11439 11445
imp 11446 89
imp 11447 89
imp 1586 11448
imp 11449 89
imp 11450 89
imp 247 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
= 8529 11223
= 4261 1043
imp 11461 89
all 11462
imp 11463 89
= 7785 0
imp 11464 11465
= 3638 1511
imp 11467 89
all 11468
imp 11469 89
+ 1157 112
= 11471 1120
= 633 3453
imp 11473 89
all 11474
imp 11475 89
+ 3458 127
= 17 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 11476 11482
imp 11483 89
imp 11484 89
imp 3450 11485
imp 11486 89
imp 11487 89
imp 247 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
+ 894 794
* 59 11497
= 11498 17
imp 11499 89
imp 999 11500
imp 11501 89
imp 11502 89
imp 11496 11503
imp 11504 89
imp 11505 89
imp 4297 11506
imp 11507 89
imp 11508 89
imp 11472 11509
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
imp 11520 89
all 11521
imp 11522 89
imp 11470 11523
imp 11524 89
imp 11466 11525
imp 11526 89
imp 11460 11527
imp 11459 11528
imp 8696 11529
imp 11435 11530
imp 11408 11531
all 11532
+ 1043 903
= 11534 1511
= 4611 1511
imp 11536 89
all 11537
imp 11538 89
= 7929 0
imp 11539 11540
= 3984 1476
imp 11542 89
all 11543
imp 11544 89
+ 1120 112
= 11546 2731
= 633 3676
imp 11548 89
all 11549
imp 11550 89
+ 3681 127
= 17 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11551 11557
imp 11558 89
imp 11559 89
imp 3673 11560
imp 11561 89
imp 11562 89
imp 247 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
+ 1035 894
* 59 11572
= 11573 17
imp 11574 89
imp 999 11575
imp 11576 89
imp 11577 89
imp 11571 11578
imp 11579 89
imp 11580 89
imp 4645 11581
imp 11582 89
imp 11583 89
imp 11547 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11545 11598
imp 11599 89
imp 11541 11600
imp 11601 89
imp 11131 11602
imp 5819 11603
imp 5846 11604
imp 2660 11605
imp 11535 11606
all 11607
all 11608
= 4924 1476
imp 11610 89
all 11611
imp 11612 89
= 7971 0
imp 11613 11614
= 4369 1157
imp 11616 89
all 11617
imp 11618 89
+ 2731 112
= 11620 2056
= 633 4022
imp 11622 89
all 11623
imp 11624 89
+ 4027 127
= 17 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11625 11631
imp 11632 89
imp 11633 89
imp 4019 11634
imp 11635 89
imp 11636 89
imp 247 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
+ 1156 1035
* 59 11646
= 11647 17
imp 11648 89
imp 999 11649
imp 11650 89
imp 11651 89
imp 11645 11652
imp 11653 89
imp 11654 89
imp 4960 11655
imp 11656 89
imp 11657 89
imp 11621 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11619 11672
imp 11673 89
imp 11615 11674
imp 11675 89
imp 11162 11676
imp 999 11677
imp 9311 11678
imp 2759 11679
imp 9345 11680
all 11681
all 11682
all 11683
= 3479 1157
imp 11685 89
all 11686
imp 11687 89
imp 11688 1102
= 2139 1120
imp 11690 89
all 11691
imp 11692 89
+ 2056 112
= 11694 2723
= 633 4407
imp 11696 89
all 11697
imp 11698 89
+ 4412 127
= 17 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11699 11705
imp 11706 89
imp 11707 89
imp 4404 11708
imp 11709 89
imp 11710 89
imp 247 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 1190
imp 11720 89
imp 11721 89
imp 3529 11722
imp 11723 89
imp 11724 89
imp 11695 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 11693 11739
imp 11740 89
imp 11689 11741
imp 11742 89
imp 1096 11743
imp 999 11744
imp 11370 11745
imp 3939 11746
imp 11346 11747
all 11748
all 11749
all 11750
all 11751
= 1033 1120
imp 5442 1102
imp 3752 1193
imp 11755 89
imp 11756 89
imp 5448 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 5447 11771
imp 11772 89
imp 11754 11773
imp 11774 89
imp 1096 11775
imp 999 11776
imp 1094 11777
imp 4297 11778
imp 11753 11779
all 11780
all 11781
all 11782
all 11783
all 11784
spec 1225 938 2620
spec 11785 844 11786
spec 11752 892 11787
spec 11684 634 11788
spec 11609 11194 11789
spec 11533 973 11790
spec 11406 11191 11791
= 11279 1
+ 844 435
s 11794
+ 938 583
s 11796
= 11797 193
refl 11795
law 11799
subst 11798 11794 590 2620 11800
+ 51 7312
+ 51 11802
= 1 11797
= 11797 1
+ 11802 51
+ 51 7399
+ 11807 51
= 11808 1
+ 7312 51
+ 51 11810
+ 7399 51
+ 51 11812
= 11813 302
= 11812 1
+ 51 583
+ 435 11816
+ 583 302
+ 51 1104
= 11818 11819
+ 590 8
+ 5 2630
= 11821 11822
all 11823
spec 34 435 2620
spec 11824 51 11825
spec 11820 583 11826
+ 435 6249
+ 583 2849
= 11829 1104
+ 1 590
= 2630 11831
spec 15 583 2620
spec 11832 51 11833
refl 11828
law 11835
subst 11830 6249 11816 11834 11836
+ 7399 1
+ 583 2630
= 11838 11839
+ 3289 1
= 11841 11821
all 11842
spec 23 435 2620
spec 11843 583 11844
spec 11840 51 11845
subst 11815 11828 11817 11837 11846
subst 11815 11817 11802 11827 11847
refl 11811
law 11849
subst 11814 11810 11802 11848 11850
+ 11807 1
+ 51 11838
= 11852 11853
+ 6070 1
+ 51 8
= 11855 11856
all 11857
spec 23 51 2620
spec 11858 7312 11859
spec 11854 51 11860
subst 11809 11811 11803 11851 11861
s 11802
= 1 11808
+ 11802 0
s 11865
+ 11807 0
s 11867
= 11868 193
add0 11802
law 11870
refl 11866
law 11872
subst 11869 11865 11802 11871 11873
addS 11802 0
law 11875
subst 11809 11866 11863 11874 11876
refl 11806
law 11878
subst 11864 11806 11863 11877 11879
= 11796 1
+ 11816 435
+ 2851 583
= 11883 1
+ 51 7785
+ 51 7929
= 11886 302
spec 11832 435 11833
refl 11885
law 11889
subst 11887 7785 7312 11888 11890
+ 2851 1
+ 51 2630
= 11892 11893
spec 11858 583 11859
spec 11894 435 11895
subst 11884 11885 11802 11891 11896
= 11796 7787
= 938 1
= 1 2849
= 2849 1
+ 583 0
s 11902
= 2861 193
add0 583
law 11905
refl 11903
law 11907
subst 11904 11902 583 11906 11908
addS 583 0
law 11910
subst 11901 11903 844 11909 11911
refl 6249
law 11913
subst 11900 6249 844 11912 11914
subst 11899 6249 11816 11834 11915
refl 11794
law 11917
subst 11898 844 11816 11916 11918
subst 11881 11882 11802 11897 11919
subst 11798 11794 11802 11920 11800
subst 11805 11863 11806 11880 11921
subst 11805 11806 11803 11862 11922
subst 11804 11795 11803 11923 11800
+ 51 435
+ 11816 11925
+ 2851 11816
= 11927 1
+ 583 11925
+ 51 11929
+ 590 11816
+ 51 11931
= 11932 302
= 11931 1
+ 590 302
= 11935 11893
+ 761 8
+ 5 2854
= 11937 11938
all 11939
spec 34 583 2620
spec 11940 51 11941
spec 11936 435 11942
subst 11934 11885 11802 11891 11943
refl 11930
law 11945
subst 11933 11929 11802 11944 11946
spec 11894 11925 11895
subst 11928 11930 11803 11947 11948
+ 11816 634
+ 2851 844
= 11951 11892
= 844 1
spec 7788 51 7789
= 1 6249
= 6249 1
+ 435 0
s 11957
= 11903 193
add0 435
law 11960
refl 11958
law 11962
subst 11959 11957 435 11961 11963
addS 435 0
law 11965
subst 11956 11958 634 11964 11966
refl 2529
law 11968
subst 11955 2529 634 11967 11969
subst 11953 2529 11925 11954 11970
refl 11950
law 11972
subst 11952 634 11925 11971 11973
+ 1 844
= 11279 11975
refl 11277
law 11977
subst 11976 844 11816 11916 11978
subst 11793 11950 11926 11974 11979
subst 11793 11926 11803 11949 11980
subst 11793 11803 11795 11924 11981
subst 11793 11795 938 11801 11982
mp 11278 11792 11983
spec 5953 17 5954
mp 1796 11985 2620
mp 11276 11984 11986
* 1511 112
s 11988
+ 11989 1
= 11990 1589
imp 11991 89
all 11992
imp 11993 89
+ 1594 11988
= 17 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11994 12000
imp 12001 89
imp 12002 89
imp 1586 12003
imp 12004 89
imp 12005 89
imp 247 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 7448 12014
spec 884 583 2620
spec 12015 5 12016
mp 1820 12017 2620
mp 11249 11987 12018
* 1043 112
s 12020
+ 12021 1
= 12022 1923
imp 12023 89
all 12024
imp 12025 89
+ 1928 12020
= 17 12027
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
imp 12026 12032
imp 12033 89
imp 12034 89
imp 1920 12035
imp 12036 89
imp 12037 89
imp 247 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 7337 12046
spec 884 435 2620
spec 12047 1 12048
mp 7887 12049 2620
mp 11222 12019 12050
* 11194 973
* 12052 1686
= 12053 1
* 5 11191
* 12055 127
* 844 12056
* 973 1
* 12058 112
* 634 12059
+ 12057 12060
* 17 973
* 12062 435
* 938 12063
* 11194 5
* 12065 127
* 844 12066
+ 12064 12067
= 12068 1
* 844 17
* 634 17
+ 12070 12071
* 938 112
* 844 112
+ 12073 12074
* 193 112
= 12075 12076
= 1 761
= 1 11796
subst 12079 11794 590 2620 11918
refl 590
law 12081
subst 12078 590 11794 12080 12082
= 12075 1
+ 10309 10329
+ 17 12085
+ 17 12086
* 11795 17
* 11797 112
= 1 12089
= 12089 1
* 11803 17
+ 51 11807
* 12093 112
= 12094 1
* 51 17
* 11802 17
+ 12096 12097
* 51 112
* 11807 112
+ 12099 12100
= 12101 1
+ 17 12097
+ 112 12100
= 12104 113
= 12100 1
* 7312 17
+ 12096 12107
* 7399 112
+ 12099 12109
= 12110 1
+ 17 12107
+ 112 12109
= 12113 113
= 12109 1
+ 10318 2837
+ 10320 2839
= 12117 1
+ 10309 2837
* 112 583
+ 12120 2839
+ 12120 1
= 12121 12122
refl 12119
law 12124
subst 12123 2837 10329 10887 12125
+ 1 2839
= 12117 12127
refl 12116
law 12129
subst 12128 10318 10309 10323 12130
subst 12118 12119 12085 12126 12131
* 7399 1
+ 2843 3291
= 12133 12134
spec 3294 583 3295
spec 12135 17 12136
subst 12115 12116 12085 12132 12137
refl 12112
law 12139
subst 12114 12107 12085 12138 12140
+ 1 12109
= 12110 12142
spec 56 17 2620
refl 12108
law 12145
subst 12143 12096 17 12144 12146
subst 12111 12112 12086 12141 12147
* 11807 1
+ 55 12133
= 12149 12150
spec 6074 7312 6075
spec 12151 17 12152
subst 12106 12108 12086 12148 12153
refl 12103
law 12155
subst 12105 12097 12086 12154 12156
+ 1 12100
= 12101 12158
refl 12098
law 12160
subst 12159 12096 17 12144 12161
subst 12102 12103 12087 12157 12162
* 12093 1
+ 55 12149
= 12164 12165
spec 6074 11802 6075
spec 12166 17 12167
subst 12095 12098 12087 12163 12168
= 12089 10341
refl 12088
law 12171
subst 12170 11795 11803 11923 12172
subst 12091 12092 12087 12169 12173
subst 12090 12088 12087 12174 12172
+ 17 10329
+ 17 10309
+ 12176 12177
+ 112 3232
+ 112 12120
+ 12179 12180
= 12181 1
+ 10329 12177
+ 17 12183
+ 3232 12180
+ 112 12185
= 12186 113
= 12185 1
+ 10329 10309
+ 17 12189
+ 3232 12120
+ 112 12191
= 12192 113
+ 3232 1
+ 1 3232
= 12194 12195
spec 15 10329 2620
spec 12196 10309 12197
refl 12190
law 12199
subst 12193 12189 12085 12198 12200
+ 3232 113
+ 112 12194
= 12202 12203
+ 3234 8
+ 3234 1
+ 5 12206
= 12205 12207
all 12208
spec 34 10329 2620
spec 12209 17 12210
spec 12204 10309 12211
subst 12188 12190 12086 12201 12212
refl 12184
law 12214
subst 12187 12183 12086 12213 12215
+ 12179 1
= 12217 12203
+ 127 5
+ 12219 1
+ 127 8
= 12220 12221
all 12222
spec 23 17 2620
spec 12223 10329 12224
spec 12218 12177 12225
subst 12182 12184 12087 12216 12226
+ 12176 12071
+ 12179 12074
= 12229 12217
= 12074 1
* 11925 17
* 11816 112
= 12233 1
+ 12096 10318
+ 12099 10320
= 12236 1
+ 17 10318
+ 112 10320
= 12239 113
refl 12238
law 12241
subst 12240 10318 10309 10323 12242
+ 1 10320
= 12236 12244
refl 12235
law 12246
subst 12245 12096 17 12144 12247
subst 12237 12238 12177 12243 12248
* 11816 1
+ 55 2843
= 12250 12251
spec 6074 435 6075
spec 12252 17 12253
subst 12234 12235 12177 12249 12254
= 12074 10341
refl 12071
law 12257
subst 12256 634 11925 11971 12258
subst 12231 12232 12177 12255 12259
refl 12228
law 12261
subst 12230 12071 12177 12260 12262
+ 1 12074
= 12075 12264
= 12073 1
* 11816 17
* 2851 112
= 12268 1
+ 12096 2837
+ 12099 2839
= 12271 1
+ 17 2837
+ 112 2839
= 12274 113
refl 12273
law 12276
subst 12275 2837 10329 10887 12277
= 12271 12127
refl 12270
law 12280
subst 12279 12096 17 12144 12281
subst 12272 12273 12176 12278 12282
* 2851 1
+ 55 3291
= 12284 12285
spec 6074 583 6075
spec 12286 17 12287
subst 12269 12270 12176 12283 12288
= 12073 10341
refl 12070
law 12291
subst 12290 844 11816 11916 12292
subst 12266 12267 12176 12289 12293
refl 12072
law 12295
subst 12265 12070 12176 12294 12296
subst 12084 12228 12178 12263 12297
subst 12084 12178 12087 12227 12298
subst 12084 12087 12088 12175 12299
subst 12077 11794 590 12083 12300
* 938 1
+ 12302 12067
= 12303 12075
= 1 12063
+ 583 634
= 12306 590
+ 590 844
= 12308 761
* 70 435
= 12310 112
imp 11331 12311
imp 1796 12312
imp 10401 12313
imp 12309 12314
imp 7928 12315
+ 761 938
= 12317 794
= 3103 127
imp 11459 12319
imp 7277 12320
imp 10428 12321
imp 12318 12322
imp 7970 12323
all 12324
+ 794 903
= 12326 894
imp 5819 7279
imp 1184 12328
imp 1147 12329
imp 12327 12330
imp 8013 12331
all 12332
all 12333
imp 999 1186
imp 2684 12335
imp 7372 12336
imp 7838 12337
imp 10500 12338
all 12339
all 12340
all 12341
imp 10513 1102
imp 4984 1190
imp 12344 89
imp 12345 89
imp 7745 12346
imp 12347 89
imp 12348 89
imp 10520 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
imp 10519 12363
imp 12364 89
imp 12343 12365
imp 12366 89
imp 2964 1443
imp 7484 12368
imp 7904 12369
imp 12367 12370
all 12371
all 12372
all 12373
all 12374
= 10559 583
imp 12376 89
all 12377
imp 12378 89
imp 12379 1102
= 1104 1148
imp 12381 89
all 12382
imp 12383 89
= 1109 2048
imp 10593 1193
imp 12386 89
imp 12387 89
imp 12385 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12384 12402
imp 12403 89
imp 12380 12404
imp 12405 89
= 1033 1119
imp 7557 1444
imp 12407 12408
imp 12406 12409
all 12410
all 12411
all 12412
all 12413
all 12414
spec 1453 590 2620
spec 12415 583 12416
spec 12375 127 12417
spec 12342 634 12418
spec 12334 17 12419
spec 12325 5 12420
spec 12316 11191 12421
mp 7862 12422 2620
= 12308 1
subst 12079 11794 11802 11920 11918
= 12308 2630
refl 12306
law 12427
subst 12426 634 11925 11971 12428
subst 12424 11929 11802 11944 12429
subst 12424 11802 11794 12425 12430
subst 12424 11794 590 2620 12431
mp 12307 12423 12432
mp 1796 12433 2620
mp 1820 12434 2620
mp 11222 12435 12050
refl 12056
law 12437
subst 12305 12056 17 12436 12438
* 844 1
+ 12073 12440
= 12441 12075
= 1 12066
= 11794 590
imp 9280 2119
imp 9311 7283
imp 12446 89
imp 12447 89
imp 7372 12448
imp 12449 89
imp 12450 89
imp 9287 12451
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
imp 9285 12465
imp 12466 89
imp 12445 12467
imp 12468 89
= 3638 903
imp 12470 89
all 12471
imp 12472 89
imp 12473 1102
= 11345 1156
imp 11370 1190
imp 12476 89
imp 12477 89
imp 7484 12478
imp 12479 89
imp 12480 89
imp 12475 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 3637 12495
imp 12496 89
imp 12474 12497
imp 12498 89
= 11796 761
* 11332 127
= 12501 112
imp 7337 12502
imp 11276 12503
imp 10401 12504
imp 12500 12505
imp 12499 12506
= 3984 1043
imp 12508 89
all 12509
imp 12510 89
imp 12511 7454
= 11471 1119
imp 11496 7490
imp 12514 89
imp 12515 89
imp 7557 12516
imp 12517 89
imp 12518 89
imp 12513 12519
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
imp 3642 12533
imp 12534 89
imp 12512 12535
imp 12536 89
+ 903 590
= 12538 794
imp 7448 7449
imp 8696 12540
imp 10428 12541
imp 12539 12542
imp 12537 12543
all 12544
= 4369 1511
imp 12546 89
all 12547
imp 12548 89
imp 12549 7527
= 11546 1148
imp 11571 7563
imp 12552 89
imp 12553 89
imp 7629 12554
imp 12555 89
imp 12556 89
imp 12551 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 3988 12571
imp 12572 89
imp 12550 12573
imp 12574 89
+ 1043 761
= 12576 894
imp 5925 3104
imp 5846 12578
imp 1147 12579
imp 12577 12580
imp 12575 12581
all 12582
all 12583
= 2139 1476
imp 12585 89
all 12586
imp 12587 89
imp 12588 7599
= 11620 1111
imp 11645 7635
imp 12591 89
imp 12592 89
imp 2188 12593
imp 12594 89
imp 12595 89
imp 12590 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 4373 12610
imp 12611 89
imp 12589 12612
imp 12613 89
imp 9311 8014
imp 7372 12615
imp 9287 12616
imp 12614 12617
all 12618
all 12619
all 12620
= 5035 1157
imp 12622 89
all 12623
imp 12624 89
imp 12625 1102
= 11694 2722
imp 7745 11722
imp 12628 89
imp 12629 89
imp 12627 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 4697 12644
imp 12645 89
imp 12626 12646
imp 12647 89
imp 11370 1443
imp 7484 12649
imp 12475 12650
imp 12648 12651
all 12652
all 12653
all 12654
all 12655
spec 12415 844 12416
spec 12656 112 12657
spec 12621 435 12658
spec 12584 17 12659
spec 12545 973 12660
spec 12507 1 12661
mp 12469 12662 2620
mp 12444 12663 2620
mp 1796 12664 2620
mp 11249 12665 12018
mp 7887 12666 2620
refl 12059
law 12668
subst 12443 12059 17 12667 12669
subst 12442 17 12059 12670 12296
subst 12304 17 12056 12439 12671
subst 12069 12072 11194 12301 12672
* 5 3144
* 1 12674
* 435 583
* 112 12676
* 5 12677
* 1 12678
* 5 12120
* 1 12680
* 5 127
* 1 12682
* 127 435
* 5 12684
* 1 12685
* 127 12676
* 5 12687
* 1 12688
* 5 3151
* 1 12690
+ 12689 12691
+ 12686 12692
+ 12683 12693
+ 12681 12694
+ 12679 12695
+ 12675 12696
+ 8076 12697
= 1 12068
+ 12679 12681
+ 12675 12700
+ 8076 12701
+ 12694 12702
* 17 12676
* 5 12704
* 435 5961
* 17 12706
* 5 12707
* 17 3145
* 5 12709
+ 12708 12710
+ 12705 12711
+ 10310 12712
* 17 127
* 5 12714
* 17 3151
* 5 12716
* 17 5962
* 5 12718
* 17 5969
* 5 12720
+ 12719 12721
+ 12717 12722
+ 12715 12723
+ 12713 12724
= 12725 1
+ 12681 12693
+ 12679 12727
+ 12675 12728
+ 8076 12729
+ 12683 12730
+ 12721 12712
+ 12719 12732
+ 12717 12733
+ 12715 12734
+ 10310 12735
= 12736 1
+ 12683 12729
+ 8076 12738
+ 10310 12734
+ 12715 12740
+ 12715 1
= 12741 12742
= 12740 1
+ 12683 12728
+ 12675 12745
+ 10310 12733
+ 12717 12747
+ 12717 1
= 12748 12749
= 12747 1
+ 12683 12727
+ 12679 12752
+ 10310 12732
+ 12719 12754
+ 12719 1
= 12755 12756
+ 12721 1
+ 10310 12758
+ 10310 1
+ 12721 12760
= 12759 12761
* 17 12120
+ 12763 8
+ 12763 1
+ 5 12765
= 12764 12766
all 12767
spec 34 12683 2620
spec 12768 12681 12769
spec 12762 12693 12770
refl 12753
law 12772
subst 12757 12752 12695 12771 12773
+ 10310 12756
+ 12719 12760
= 12775 12776
spec 12768 12679 12769
spec 12777 12727 12778
subst 12751 12753 12696 12774 12779
refl 12746
law 12781
subst 12750 12745 12696 12780 12782
+ 10310 12749
+ 12717 12760
= 12784 12785
spec 12768 12675 12769
spec 12786 12728 12787
subst 12744 12746 12697 12783 12788
refl 12739
law 12790
subst 12743 12738 12697 12789 12791
+ 10310 12742
+ 12715 12760
= 12793 12794
spec 12768 8076 12769
spec 12795 12729 12796
subst 12737 12739 12698 12792 12797
+ 12693 12702
+ 12683 12799
+ 12712 12724
+ 10310 12801
= 12802 12760
= 12801 1
+ 12681 12692
+ 12679 12805
+ 12675 12806
+ 8076 12807
+ 12686 12808
+ 12721 12711
+ 12719 12810
+ 12717 12811
+ 12715 12812
+ 12705 12813
= 12814 1
+ 12686 12807
+ 8076 12816
+ 12705 12812
+ 12715 12818
= 12819 12742
= 12818 1
+ 12686 12806
+ 12675 12822
+ 12705 12811
+ 12717 12824
= 12825 12749
= 12824 1
+ 12686 12805
+ 12679 12828
+ 12705 12810
+ 12719 12830
= 12831 12756
+ 12705 12758
+ 12705 1
+ 12721 12834
= 12833 12835
* 112 5961
* 17 12837
+ 12838 8
+ 12838 1
+ 5 12840
= 12839 12841
all 12842
spec 34 12686 2620
spec 12843 12681 12844
spec 12836 12692 12845
refl 12829
law 12847
subst 12832 12828 12727 12846 12848
+ 12705 12756
+ 12719 12834
= 12850 12851
spec 12843 12679 12844
spec 12852 12805 12853
subst 12827 12829 12728 12849 12854
refl 12823
law 12856
subst 12826 12822 12728 12855 12857
+ 12705 12749
+ 12717 12834
= 12859 12860
spec 12843 12675 12844
spec 12861 12806 12862
subst 12821 12823 12729 12858 12863
refl 12817
law 12865
subst 12820 12816 12729 12864 12866
+ 12705 12742
+ 12715 12834
= 12868 12869
spec 12843 8076 12844
spec 12870 12807 12871
subst 12815 12817 12730 12867 12872
+ 12692 12702
+ 12686 12874
+ 12711 12724
+ 12705 12876
= 12877 12834
= 12876 1
+ 12681 12691
+ 12679 12880
+ 12675 12881
+ 8076 12882
+ 12689 12883
+ 12721 12710
+ 12719 12885
+ 12717 12886
+ 12715 12887
+ 12708 12888
= 12889 1
+ 12689 12882
+ 8076 12891
+ 12708 12887
+ 12715 12893
= 12894 12742
= 12893 1
+ 12689 12881
+ 12675 12897
+ 12708 12886
+ 12717 12899
= 12900 12749
= 12899 1
+ 12689 12880
+ 12679 12903
+ 12708 12885
+ 12719 12905
= 12906 12756
+ 12708 12758
+ 12708 1
+ 12721 12909
= 12908 12910
* 590 761
* 583 12912
* 112 12913
* 17 12914
+ 12915 8
+ 12915 1
+ 5 12917
= 12916 12918
all 12919
spec 34 12689 2620
spec 12920 12681 12921
spec 12911 12691 12922
refl 12904
law 12924
subst 12907 12903 12805 12923 12925
+ 12708 12756
+ 12719 12909
= 12927 12928
spec 12920 12679 12921
spec 12929 12880 12930
subst 12902 12904 12806 12926 12931
refl 12898
law 12933
subst 12901 12897 12806 12932 12934
+ 12708 12749
+ 12717 12909
= 12936 12937
spec 12920 12675 12921
spec 12938 12881 12939
subst 12896 12898 12807 12935 12940
refl 12892
law 12942
subst 12895 12891 12807 12941 12943
+ 12708 12742
+ 12715 12909
= 12945 12946
spec 12920 8076 12921
spec 12947 12882 12948
subst 12890 12892 12808 12944 12949
+ 12691 12702
+ 12689 12951
+ 12710 12724
+ 12708 12953
= 12954 12909
= 12953 1
+ 12691 12701
+ 8076 12957
+ 12710 12723
+ 12715 12959
= 12960 12742
= 12959 1
+ 12691 12700
+ 12675 12963
+ 12710 12722
+ 12717 12965
= 12966 12749
= 12965 1
+ 12691 12681
+ 12679 12969
+ 12710 12721
+ 12719 12971
= 12972 12756
+ 12710 1
+ 1 12710
= 12974 12975
spec 15 12691 2620
spec 12976 12681 12977
refl 12970
law 12979
subst 12973 12969 12880 12978 12980
+ 12710 12756
+ 12719 12974
= 12982 12983
* 112 3219
* 17 12985
+ 12986 8
+ 12986 1
+ 5 12988
= 12987 12989
all 12990
spec 34 12691 2620
spec 12991 12679 12992
spec 12984 12681 12993
subst 12968 12970 12881 12981 12994
refl 12964
law 12996
subst 12967 12963 12881 12995 12997
+ 12710 12749
+ 12717 12974
= 12999 13000
spec 12991 12675 12992
spec 13001 12700 13002
subst 12962 12964 12882 12998 13003
refl 12958
law 13005
subst 12961 12957 12882 13004 13006
+ 12710 12742
+ 12715 12974
= 13008 13009
spec 12991 8076 12992
spec 13010 12701 13011
subst 12956 12958 12883 13007 13012
refl 12952
law 13014
subst 12955 12951 12883 13013 13015
+ 12711 1
+ 12708 12974
= 13017 13018
+ 12915 5
+ 13020 1
= 13021 12916
all 13022
spec 23 12689 2620
spec 13023 12691 13024
spec 13019 12702 13025
subst 12879 12952 12884 13016 13026
subst 12879 12884 12808 12950 13027
refl 12875
law 13029
subst 12878 12874 12808 13028 13030
+ 12712 1
+ 12705 13017
= 13032 13033
+ 12838 5
+ 13035 1
= 13036 12839
all 13037
spec 23 12686 2620
spec 13038 12692 13039
spec 13034 12702 13040
subst 12804 12875 12809 13031 13041
subst 12804 12809 12730 12873 13042
refl 12800
law 13044
subst 12803 12799 12730 13043 13045
+ 12713 1
+ 10310 13032
= 13047 13048
+ 12763 5
+ 13050 1
= 13051 12764
all 13052
spec 23 12683 2620
spec 13053 12693 13054
spec 13049 12702 13055
subst 12726 12800 12731 13046 13056
subst 12726 12731 12698 12798 13057
+ 12694 12060
+ 12713 12067
= 13060 13047
= 12067 1
+ 8076 12681
* 11925 13063
+ 12715 12721
* 11816 13065
= 13066 1
+ 12675 12679
+ 13063 13068
+ 12717 12719
+ 13065 13070
= 13071 1
+ 12681 13068
+ 8076 13073
+ 12721 13070
+ 12715 13075
= 13076 12742
= 13075 1
+ 12681 12679
+ 12675 13079
+ 12721 12719
+ 12717 13081
= 13082 12749
+ 1 12721
= 12758 13084
spec 15 12681 2620
spec 13085 12679 13086
refl 13080
law 13088
subst 13083 13079 12700 13087 13089
+ 12721 12749
+ 12717 12758
= 13091 13092
* 112 5972
* 17 13094
+ 13095 8
+ 13095 1
+ 5 13097
= 13096 13098
all 13099
spec 34 12681 2620
spec 13100 12675 13101
spec 13093 12679 13102
subst 13078 13080 12701 13090 13103
refl 13074
law 13105
subst 13077 13073 12701 13104 13106
+ 13065 1
+ 12715 12758
= 13108 13109
* 17 3144
+ 13111 5
+ 13112 1
+ 13111 8
= 13113 13114
all 13115
spec 23 8076 2620
spec 13116 12681 13117
spec 13110 13068 13118
subst 13072 13074 12702 13107 13119
* 51 13063
* 435 13063
+ 13121 13122
* 51 13065
* 583 13065
+ 13124 13125
= 13126 1
+ 13063 13122
+ 13065 13125
= 13129 13108
= 13125 1
* 435 8076
* 435 12681
+ 13132 13133
* 583 12715
* 583 12721
+ 13135 13136
= 13137 1
+ 12675 13133
+ 12717 13136
= 13140 12749
= 13136 1
* 435 12680
* 1 13143
* 583 12720
* 5 13145
= 13146 59
= 13145 1
* 435 12120
* 5 13149
* 17 5976
= 13151 70
= 5976 1
* 3144 583
spec 3168 583 3174
* 2786 583
= 5997 6000
refl 13156
law 13158
subst 13157 2786 3144 3210 13159
= 1 5997
spec 3247 583 3254
subst 13161 13156 13149 13162 13159
subst 13153 13156 13154 13160 13163
subst 13153 13154 12677 13155 13164
refl 13150
law 13166
subst 13152 13149 12677 13165 13167
* 10327 12120
spec 10332 12120 10337
* 2841 12120
* 2837 5969
* 1 5969
= 13172 13173
refl 13171
law 13175
subst 13174 2841 10327 10343 13176
= 1 13172
spec 10349 12120 10350
subst 13178 13171 13143 13179 13176
subst 13148 13171 13169 13177 13180
subst 13148 13169 13150 13170 13181
subst 13148 13150 12678 13168 13182
refl 13144
law 13184
subst 13147 13143 12678 13183 13185
* 6079 12680
* 10891 1
* 5 2843
= 13188 13189
spec 85 435 8083
spec 13190 12680 13191
* 6008 12680
* 5989 12720
* 1 12720
= 13194 13195
spec 3208 1 3209
refl 13193
law 13198
subst 13196 6008 6079 13197 13199
= 1 13194
spec 3252 1 3253
spec 5992 12680 13202
subst 13201 13193 13133 13203 13199
subst 13142 13193 13187 13200 13204
subst 13142 13187 13144 13192 13205
subst 13142 13144 12679 13186 13206
refl 13139
law 13208
subst 13141 13133 12679 13207 13209
+ 1 13136
= 13137 13211
= 13135 1
* 435 8075
* 1 13214
* 583 12714
* 5 13216
= 13217 59
= 13216 1
* 5 2786
* 17 2813
= 13221 70
refl 13220
law 13223
subst 13222 2786 3144 3210 13224
* 10327 112
spec 10332 112 10337
* 2837 127
= 13228 3299
refl 2842
law 13230
subst 13229 2841 10327 10343 13231
= 1 13228
spec 10349 112 10350
subst 13233 2842 13214 13234 13231
subst 13219 2842 13226 13232 13235
subst 13219 13226 13220 13227 13236
subst 13219 13220 12674 13225 13237
refl 13215
law 13239
subst 13218 13214 12674 13238 13240
* 6079 8075
spec 13190 8075 13191
* 6008 8075
* 5989 12714
* 1 12714
= 13245 13246
refl 13244
law 13248
subst 13247 6008 6079 13197 13249
= 1 13245
spec 5992 8075 13202
subst 13251 13244 13132 13252 13249
subst 13213 13244 13242 13250 13253
subst 13213 13242 13215 13243 13254
subst 13213 13215 12675 13241 13255
refl 13134
law 13257
subst 13212 13132 12675 13256 13258
subst 13138 13139 13068 13210 13259
* 583 12742
+ 13135 2843
= 13261 13262
spec 3322 8076 3323
spec 13263 12681 13264
subst 13131 13134 13068 13260 13265
refl 13128
law 13267
subst 13130 13122 13068 13266 13268
+ 1 13125
= 13126 13270
= 13124 1
* 51 8076
* 51 12681
+ 13273 13274
* 51 12715
* 51 12721
+ 13276 13277
= 13278 1
+ 8076 13274
+ 12715 13277
= 13281 12742
spec 56 12681 2620
refl 13280
law 13284
subst 13282 13274 12681 13283 13285
+ 1 13277
= 13278 13287
spec 56 8076 2620
refl 13275
law 13290
subst 13288 13273 8076 13289 13291
subst 13279 13280 13063 13286 13292
* 51 12742
+ 13276 55
= 13294 13295
* 51 8
+ 233 55
= 13297 13298
all 13299
spec 74 51 2620
spec 13300 8076 13301
spec 13296 12681 13302
subst 13272 13275 13063 13293 13303
refl 13123
law 13305
subst 13271 13121 13063 13304 13306
subst 13127 13128 13069 13269 13307
spec 12252 13063 12253
subst 13067 13123 13069 13308 13309
subst 13067 13069 12702 13120 13310
* 11925 12059
* 11816 12066
= 13313 12250
= 12066 1
* 1 10891
+ 64 13316
* 13317 112
* 5 10893
+ 7799 13319
* 13320 127
= 13321 1
* 13316 112
+ 7308 13323
* 13319 127
+ 7800 13325
= 13326 1
+ 8076 13323
+ 12715 13325
= 13329 12742
= 13325 1
* 10891 112
* 1 13332
* 10893 127
* 5 13334
= 13335 59
= 13334 1
* 5 10320
* 17 6047
= 13339 70
spec 6001 112 6002
refl 13338
law 13342
subst 13340 10320 12120 13341 13343
spec 10896 112 10897
subst 13337 13338 12680 13344 13345
refl 13333
law 13347
subst 13336 13332 12680 13346 13348
* 13319 1
* 5 10894
= 13350 13351
spec 85 10891 8083
spec 13352 112 13353
subst 13331 13333 12681 13349 13354
refl 13328
law 13356
subst 13330 13323 12681 13355 13357
+ 1 13325
= 13326 13359
refl 13324
law 13361
subst 13360 7308 8076 8085 13362
subst 13327 13328 13063 13358 13363
* 13320 1
+ 8080 13350
= 13365 13366
+ 10315 5
* 13368 1
+ 10366 59
= 13369 13370
all 13371
spec 80 64 2620
spec 13372 13316 13373
spec 13367 112 13374
subst 13322 13324 13063 13364 13375
= 12066 3299
= 12065 1
+ 5 10891
* 13379 1
+ 17 10893
* 13381 5
= 13382 1
+ 59 13188
* 10893 5
+ 69 13385
= 13386 1
+ 64 13188
+ 7799 13385
+ 7799 1
= 13389 13390
= 13385 1
* 5 3207
* 5 590
* 17 13394
= 13395 1
* 64 583
spec 8082 583 8084
* 69 590
= 13399 6000
refl 3103
law 13401
subst 13400 59 64 8090 13402
= 1 13399
spec 10335 1 10336
spec 84 583 13405
subst 13404 3103 13393 13406 13402
subst 13396 3103 13397 13403 13407
subst 13396 13397 13316 13398 13408
* 17 3248
= 13410 70
spec 6001 1 6002
refl 13189
law 13413
subst 13411 2843 3207 13412 13414
spec 10896 1 10897
subst 13392 13189 13393 13415 13416
subst 13392 13393 13316 13409 13417
refl 13388
law 13419
subst 13391 13188 13316 13418 13420
+ 1 13385
= 13386 13422
refl 13384
law 13424
subst 13423 59 64 8090 13425
subst 13387 13388 13317 13421 13426
* 13381 1
+ 70 10894
= 13428 13429
* 135 1
+ 324 59
= 13431 13432
all 13433
spec 80 5 2620
spec 13434 10891 13435
spec 13430 1 13436
subst 13383 13384 13317 13427 13437
= 12065 64
= 11194 1
* 11816 5
* 2851 17
= 13442 1
+ 233 5989
+ 12096 10900
= 13445 1
+ 5 5989
+ 17 10900
= 13448 25
refl 13447
law 13450
subst 13449 5989 10891 10903 13451
+ 1 10900
= 13445 13453
spec 56 5 2620
refl 13444
law 13456
subst 13454 233 5 13455 13457
subst 13446 13447 13379 13452 13458
spec 12286 5 12287
subst 13443 13444 13379 13459 13460
= 11194 8087
refl 973
law 13463
subst 13462 844 11816 11916 13464
subst 13440 13441 13379 13461 13465
refl 12058
law 13467
subst 13439 973 13379 13466 13468
subst 13378 13380 13317 13438 13469
subst 13377 12058 13317 13470 12669
subst 13315 13318 13063 13376 13471
refl 13312
law 13473
subst 13314 12059 13063 13472 13474
* 1 12066
= 12067 13476
refl 12060
law 13478
subst 13477 634 11925 11971 13479
subst 13062 13312 13064 13475 13480
subst 13062 13064 12702 13311 13481
refl 13059
law 13483
subst 13061 12060 12702 13482 13484
+ 1 12067
= 12068 13486
= 12064 1
+ 12683 12686
* 11816 13489
+ 10310 12705
* 2851 13491
= 13492 1
+ 13489 12692
+ 13491 1
+ 10310 12834
= 13495 13496
spec 13053 12686 13054
spec 13497 12692 13498
* 51 13489
* 583 13489
+ 13500 13501
* 51 13491
* 590 13491
+ 13503 13504
= 13505 1
+ 13489 13501
+ 13491 13504
= 13508 13495
= 13504 1
+ 12691 12689
spec 12976 12689 12977
* 583 12683
* 583 12686
+ 13513 13514
* 590 10310
* 590 12705
+ 13516 13517
= 13518 1
+ 12691 13514
+ 12710 13517
= 13521 12974
= 13517 1
* 583 12685
* 1 13524
* 590 12704
* 5 13526
= 13527 59
= 13526 1
* 583 12684
* 5 13530
* 590 12676
* 17 13532
= 13533 70
= 13532 1
* 583 435
* 127 13536
* 590 583
* 435 13538
= 13539 6008
spec 6001 435 6002
refl 13537
law 13542
subst 13540 13536 12676 13541 13543
* 3151 435
spec 5988 435 5995
* 2813 435
* 2818 583
= 13548 3207
refl 13547
law 13550
subst 13549 2813 3151 6003 13551
= 1 13548
spec 6010 435 6015
subst 13553 13547 13530 13554 13551
subst 13535 13547 13545 13552 13555
subst 13535 13545 13537 13546 13556
subst 13535 13537 12687 13544 13557
refl 13531
law 13559
subst 13534 13530 12687 13558 13560
* 10891 12684
spec 10896 12684 10897
* 5989 12684
* 10900 12676
* 1 12676
= 13565 13566
refl 13564
law 13568
subst 13567 5989 10891 10903 13569
= 1 13565
spec 10910 12684 10911
subst 13571 13564 13524 13572 13569
subst 13529 13564 13562 13570 13573
subst 13529 13562 13531 13563 13574
subst 13529 13531 12688 13561 13575
refl 13525
law 13577
subst 13528 13524 12688 13576 13578
* 3207 12685
* 13394 1
* 5 3291
= 13581 13582
spec 85 583 8083
spec 13583 12685 13584
* 2843 12685
* 3248 12704
* 1 12704
= 13587 13588
refl 13586
law 13590
subst 13589 2843 3207 13412 13591
= 1 13587
spec 6013 1 6014
spec 3251 12685 13594
subst 13593 13586 13514 13595 13591
subst 13523 13586 13580 13592 13596
subst 13523 13580 13525 13585 13597
subst 13523 13525 12689 13579 13598
refl 13520
law 13600
subst 13522 13514 12689 13599 13601
+ 1 13517
= 13518 13603
= 13516 1
* 583 12682
* 1 13606
* 590 10309
* 5 13608
= 13609 59
= 13608 1
* 5 2813
* 17 2818
= 13613 70
refl 13612
law 13615
subst 13614 2813 3151 6003 13616
* 10891 127
spec 10896 127 10897
* 5989 127
* 10900 435
= 13621 6079
refl 13620
law 13623
subst 13622 5989 10891 10903 13624
= 1 13621
spec 10910 127 10911
subst 13626 13620 13606 13627 13624
subst 13611 13620 13618 13625 13628
subst 13611 13618 13612 13619 13629
subst 13611 13612 12690 13617 13630
refl 13607
law 13632
subst 13610 13606 12690 13631 13633
* 3207 12682
spec 13583 12682 13584
* 2843 12682
* 3248 10309
* 1 10309
= 13638 13639
refl 13637
law 13641
subst 13640 2843 3207 13412 13642
= 1 13638
spec 3251 12682 13594
subst 13644 13637 13513 13645 13642
subst 13605 13637 13635 13643 13646
subst 13605 13635 13607 13636 13647
subst 13605 13607 12691 13634 13648
refl 13515
law 13650
subst 13604 13513 12691 13649 13651
subst 13519 13520 13511 13602 13652
* 590 12760
+ 13516 3291
= 13654 13655
spec 6036 12683 6037
spec 13656 12686 13657
subst 13510 13515 13511 13653 13658
subst 13510 13511 12692 13512 13659
refl 13507
law 13661
subst 13509 13501 12692 13660 13662
+ 1 13504
= 13505 13664
= 13503 1
* 51 12683
* 51 12686
+ 13667 13668
* 51 10310
* 51 12705
+ 13670 13671
= 13672 1
+ 12683 13668
+ 10310 13671
= 13675 12760
spec 56 12686 2620
refl 13674
law 13678
subst 13676 13668 12686 13677 13679
+ 1 13671
= 13672 13681
spec 56 12683 2620
refl 13669
law 13684
subst 13682 13667 12683 13683 13685
subst 13673 13674 13489 13680 13686
* 51 12760
+ 13670 55
= 13688 13689
spec 13300 12683 13301
spec 13690 12686 13691
subst 13666 13669 13489 13687 13692
refl 13502
law 13694
subst 13665 13500 13489 13693 13695
subst 13506 13507 13494 13663 13696
spec 12286 13489 12287
subst 13493 13502 13494 13697 13698
subst 13493 13494 12694 13499 13699
* 11816 12056
* 2851 12063
= 13702 12284
= 12063 1
* 1 10327
+ 64 13705
* 13706 127
+ 7799 10871
* 13708 435
= 13709 1
* 64 127
* 13705 127
+ 13711 13712
* 10871 435
+ 10365 13714
= 13715 1
+ 12683 13712
+ 10310 13714
= 13718 12760
= 13714 1
* 10327 127
* 1 13721
* 10329 435
* 5 13723
= 13724 59
= 13723 1
* 435 127
* 5 13727
* 17 13536
= 13729 70
spec 3208 127 3209
refl 13728
law 13732
subst 13730 13727 12684 13731 13733
spec 10332 127 10337
subst 13726 13728 12685 13734 13735
refl 13722
law 13737
subst 13725 13721 12685 13736 13738
* 10871 1
* 5 10330
= 13740 13741
spec 85 10327 8083
spec 13742 127 13743
subst 13720 13722 12686 13739 13744
refl 13717
law 13746
subst 13719 13712 12686 13745 13747
+ 1 13714
= 13715 13749
spec 8082 127 8084
refl 13713
law 13752
subst 13750 13711 12683 13751 13753
subst 13716 13717 13489 13748 13754
* 13708 1
+ 8080 13740
= 13756 13757
spec 13372 13705 13373
spec 13758 127 13759
subst 13710 13713 13489 13755 13760
= 12063 6079
= 12062 1
+ 1 6079
* 5 13764
* 17 13379
= 13766 1
* 5 6079
+ 59 13768
* 17 10891
+ 69 13770
= 13771 1
+ 64 13768
+ 7799 13770
= 13774 13390
= 13770 1
* 64 435
spec 8082 435 8084
= 10301 3207
refl 1539
law 13780
subst 13779 59 64 8090 13781
= 1 10301
spec 84 435 13405
subst 13783 1539 13768 13784 13781
subst 13776 1539 13777 13782 13785
subst 13776 13777 13705 13778 13786
refl 13773
law 13788
subst 13775 13768 13705 13787 13789
+ 1 13770
= 13771 13791
refl 13769
law 13793
subst 13792 59 64 8090 13794
subst 13772 13773 13706 13790 13795
* 112 8
+ 148 324
= 13797 13798
all 13799
spec 74 5 2620
spec 13800 1 13801
spec 72 6079 13802
subst 13767 13769 13706 13796 13803
= 12062 70
= 973 1
* 11925 1
= 13441 1
+ 55 6008
= 13444 1
+ 1 6008
= 13447 8
refl 13811
law 13813
subst 13812 6008 6079 13197 13814
+ 1 5989
= 13444 13816
spec 56 1 2620
refl 13809
law 13819
subst 13817 55 1 13818 13820
subst 13810 13811 13764 13815 13821
spec 12252 1 12253
subst 13808 13809 13764 13822 13823
= 973 64
refl 11191
law 13826
subst 13825 634 11925 11971 13827
subst 13806 13807 13764 13824 13828
refl 12055
law 13830
subst 13805 11191 13764 13829 13831
subst 13763 13765 13706 13804 13832
subst 13762 12055 13706 13833 12438
subst 13704 13707 13489 13761 13834
refl 13701
law 13836
subst 13703 12056 13489 13835 13837
* 1 12063
= 12064 13839
refl 12057
law 13841
subst 13840 844 11816 11916 13842
subst 13488 13701 13490 13838 13843
subst 13488 13490 12694 13700 13844
refl 12061
law 13846
subst 13487 12057 12694 13845 13847
subst 12069 13059 12703 13485 13848
subst 12069 12703 12698 13058 13849
subst 12699 12061 12698 13850 13847
* 5 12676
* 1 13852
+ 13853 13316
+ 13705 13854
+ 64 13855
+ 112 127
* 13856 13857
* 17 5961
* 5 13859
+ 13860 13319
+ 10871 13861
+ 7799 13862
* 13863 7310
= 13864 1
+ 8076 12683
+ 13866 12729
+ 12715 10310
+ 13868 12734
= 13869 1
+ 13868 1
= 13871 12794
spec 13116 12683 13117
spec 13872 12729 13873
subst 13870 12739 12698 12792 13874
* 64 13857
* 13855 13857
+ 13876 13877
* 7799 7310
* 13862 7310
+ 13879 13880
= 13881 1
+ 13866 13877
+ 13868 13880
= 13884 13871
= 13880 1
+ 12675 12686
+ 13887 12806
+ 12717 12705
+ 13889 12811
= 13890 1
+ 13889 1
= 13892 12860
* 17 3146
+ 13894 5
+ 13895 1
+ 13894 8
= 13896 13897
all 13898
spec 23 12675 2620
spec 13899 12686 13900
spec 13893 12806 13901
subst 13891 12823 12729 12858 13902
* 13705 13857
* 13854 13857
+ 13904 13905
* 10871 7310
* 13861 7310
+ 13907 13908
= 13909 1
+ 13887 13905
+ 13889 13908
= 13912 13892
= 13908 1
+ 12679 12689
+ 13915 12880
+ 12719 12708
+ 13917 12885
= 13918 1
+ 13917 1
= 13920 12928
* 435 12912
* 112 13922
* 17 13923
+ 13924 5
+ 13925 1
+ 13924 8
= 13926 13927
all 13928
spec 23 12679 2620
spec 13929 12689 13930
spec 13921 12880 13931
subst 13919 12904 12806 12926 13932
* 13853 13857
* 13316 13857
+ 13934 13935
* 13860 7310
* 13319 7310
+ 13937 13938
= 13939 1
+ 13915 13935
+ 13917 13938
= 13942 13920
= 13938 1
* 13316 127
+ 13323 13945
* 13319 435
+ 13325 13947
= 13948 1
+ 12681 13945
+ 12721 13947
= 13951 12758
= 13947 1
* 1 13618
* 10893 435
* 5 13955
= 13956 59
= 13955 1
subst 13958 13612 12690 13617 13619
refl 13954
law 13960
subst 13957 13618 12690 13959 13961
spec 13352 127 13353
subst 13953 13954 12691 13962 13963
refl 13950
law 13965
subst 13952 13945 12691 13964 13966
+ 1 13947
= 13948 13968
refl 13946
law 13970
subst 13969 13323 12681 13355 13971
subst 13949 13950 12880 13967 13972
* 13319 128
+ 13325 13350
= 13974 13975
* 112 761
* 17 13977
* 13978 8
* 13978 5
* 13978 1
+ 13980 13981
= 13979 13982
all 13983
spec 74 13316 2620
spec 13984 112 13985
spec 13976 127 13986
subst 13944 13946 12880 13973 13987
refl 13941
law 13989
subst 13943 13935 12880 13988 13990
+ 1 13938
= 13939 13992
= 13937 1
* 13853 112
* 13853 127
+ 13995 13996
* 13860 127
* 13860 435
+ 13998 13999
= 14000 1
+ 12679 13996
+ 12719 13999
= 14003 12756
= 13999 1
* 13852 127
* 1 14006
* 13859 435
* 5 14008
= 14009 59
= 14008 1
* 12676 127
* 5 14012
* 5961 435
* 17 14014
= 14015 70
= 14014 1
* 435 3151
* 583 3145
= 14019 1
* 12684 583
* 12676 1
* 435 2843
= 14022 14023
spec 5993 435 5994
spec 14024 583 14025
* 13727 583
* 13536 590
= 14028 6000
refl 14027
law 14030
subst 14029 13727 12684 13731 14031
= 1 14028
* 13536 1
* 583 6008
= 14034 14035
spec 3252 127 3253
spec 14036 583 14037
subst 14033 14027 14018 14038 14031
subst 14020 14027 14021 14032 14039
subst 14020 14021 12687 14026 14040
* 435 2813
* 583 2818
= 14043 2843
refl 14042
law 14045
subst 14044 2813 3151 6003 14046
* 5961 1
* 583 3291
= 14048 14049
spec 3252 583 3253
spec 14050 127 14051
subst 14017 14042 14018 14047 14052
subst 14017 14018 12687 14041 14053
refl 14013
law 14055
subst 14016 14012 12687 14054 14056
* 13859 1
* 17 14048
= 14058 14059
spec 10335 12676 10336
spec 14060 127 14061
subst 14011 14013 12688 14057 14062
refl 14007
law 14064
subst 14010 14006 12688 14063 14065
* 13860 1
* 5 14058
= 14067 14068
spec 85 13852 8083
spec 14069 127 14070
subst 14005 14007 12689 14066 14071
refl 14002
law 14073
subst 14004 13996 12689 14072 14074
+ 1 13999
= 14000 14076
= 13998 1
* 13852 112
* 1 14079
* 13859 127
* 5 14081
= 14082 59
= 14081 1
* 12676 112
* 5 14085
* 5961 127
* 17 14087
= 14088 70
= 14087 1
* 435 10320
* 583 6047
= 14092 2843
refl 14091
law 14094
subst 14093 10320 12120 13341 14095
spec 14050 112 14051
subst 14090 14091 13149 14096 14097
subst 14090 13149 12677 13165 14098
refl 14086
law 14100
subst 14089 14085 12677 14099 14101
spec 14060 112 14061
subst 14084 14086 12678 14102 14103
refl 14080
law 14105
subst 14083 14079 12678 14104 14106
spec 14069 112 14070
subst 14078 14080 12679 14107 14108
refl 13997
law 14110
subst 14077 13995 12679 14109 14111
subst 14001 14002 13915 14075 14112
* 13860 128
+ 13998 14067
= 14114 14115
* 112 12912
* 17 14117
* 14118 8
* 14118 5
* 14118 1
+ 14120 14121
= 14119 14122
all 14123
spec 74 13853 2620
spec 14124 112 14125
spec 14116 127 14126
subst 13994 13997 13915 14113 14127
refl 13936
law 14129
subst 13993 13934 13915 14128 14130
subst 13940 13941 13916 13991 14131
* 13861 1
+ 14067 13350
= 14133 14134
+ 14118 5
* 14136 1
+ 14121 59
= 14137 14138
all 14139
spec 80 13853 2620
spec 14140 13316 14141
spec 14135 13857 14142
subst 13914 13936 13916 14132 14143
subst 13914 13916 12806 13933 14144
refl 13911
law 14146
subst 13913 13905 12806 14145 14147
+ 1 13908
= 13909 14149
= 13907 1
* 13705 112
+ 14152 13712
* 10871 127
+ 14154 13714
= 14155 1
+ 12675 13712
+ 12717 13714
= 14158 12749
refl 14157
law 14160
subst 14159 13712 12686 13745 14161
= 14155 13749
= 14154 1
* 1 13226
* 10329 127
* 5 14166
= 14167 59
= 14166 1
subst 14169 13220 12674 13225 13227
refl 14165
law 14171
subst 14168 13226 12674 14170 14172
spec 13742 112 13743
subst 14164 14165 12675 14173 14174
refl 14153
law 14176
subst 14163 14152 12675 14175 14177
subst 14156 14157 13887 14162 14178
* 10871 128
+ 14154 13740
= 14180 14181
* 17 3232
* 14183 8
* 14183 5
* 14183 1
+ 14185 14186
= 14184 14187
all 14188
spec 74 13705 2620
spec 14189 112 14190
spec 14182 127 14191
subst 14151 14153 13887 14179 14192
refl 13906
law 14194
subst 14150 13904 13887 14193 14195
subst 13910 13911 13888 14148 14196
* 13862 1
+ 13740 14133
= 14198 14199
+ 14183 5
* 14201 1
+ 14186 59
= 14202 14203
all 14204
spec 80 13705 2620
spec 14205 13854 14206
spec 14200 13857 14207
subst 13886 13906 13888 14197 14208
subst 13886 13888 12729 13903 14209
refl 13883
law 14211
subst 13885 13877 12729 14210 14212
+ 1 13880
= 13881 14214
= 13879 1
+ 7308 13711
+ 7800 10365
= 14218 1
+ 8076 13711
+ 12715 10365
= 14221 12742
refl 14220
law 14223
subst 14222 13711 12683 13751 14224
+ 1 10365
= 14218 14226
refl 14217
law 14228
subst 14227 7308 8076 8085 14229
subst 14219 14220 13866 14225 14230
* 7799 128
+ 7800 8080
= 14232 14233
* 10315 8
* 10315 5
+ 14236 10366
= 14235 14237
all 14238
spec 74 64 2620
spec 14239 112 14240
spec 14234 127 14241
subst 14216 14217 13866 14231 14242
refl 13878
law 14244
subst 14215 13876 13866 14243 14245
subst 13882 13883 13867 14213 14246
* 13863 1
+ 8080 14198
= 14248 14249
spec 13372 13855 13373
spec 14250 13857 14251
subst 13865 13878 13867 14247 14252
subst 13865 13867 12698 13875 14253
* 13856 892
* 13863 1686
= 14256 14248
+ 1 435
= 6029 14258
spec 15 127 2620
spec 14259 112 14260
refl 14255
law 14262
subst 14257 892 13857 14261 14263
* 1 1686
= 12053 14265
= 12052 1
* 13379 13764
* 13381 13379
= 14269 1
+ 13706 13854
+ 13708 1
+ 10871 1
+ 7799 14273
= 14272 14274
+ 13368 1
+ 10315 8
= 14276 14277
all 14278
spec 23 64 2620
spec 14279 13705 14280
spec 14275 13854 14281
* 10891 13764
+ 13765 14283
* 10893 13379
+ 13766 14285
= 14286 1
+ 13706 14283
+ 13708 14285
= 14289 14272
= 14285 1
+ 13316 13853
+ 13319 1
+ 1 13319
= 14293 14294
spec 15 13316 2620
spec 14295 13853 14296
* 10891 6079
+ 13188 14298
* 10893 10891
+ 13385 14300
= 14301 1
+ 13316 14298
+ 13319 14300
= 14304 14293
= 14300 1
* 5 13566
* 5 5961
* 17 14308
= 14309 1
* 64 12676
spec 8082 12676 8084
* 59 12676
* 69 5961
* 1 5961
= 14314 14315
refl 14313
law 14317
subst 14316 59 64 8090 14318
= 1 14314
spec 84 12676 13405
subst 14320 14313 14307 14321 14318
subst 14310 14313 14311 14319 14322
subst 14310 14311 13853 14312 14323
* 583 6079
* 5 14325
* 590 10891
* 17 14327
= 14328 70
= 14327 1
* 1 13536
* 5 13538
= 14332 59
refl 14331
law 14334
subst 14333 13536 12676 13541 14335
* 3207 435
spec 13583 435 13584
* 2843 435
* 3248 583
= 14340 3207
refl 14339
law 14342
subst 14341 2843 3207 13412 14343
= 1 14340
spec 3251 435 13594
subst 14345 14339 14325 14346 14343
subst 14330 14339 14337 14344 14347
subst 14330 14337 14331 14338 14348
subst 14330 14331 13566 14336 14349
refl 14326
law 14351
subst 14329 14325 13566 14350 14352
spec 10896 6079 10897
subst 14306 14326 14307 14353 14354
subst 14306 14307 13853 14324 14355
refl 14303
law 14357
subst 14305 14298 13853 14356 14358
+ 1 14300
= 14301 14360
refl 14299
law 14362
subst 14361 13188 13316 13418 14363
subst 14302 14303 14292 14359 14364
* 10893 8
+ 13385 10894
= 14366 14367
* 13977 8
* 13977 5
* 13977 1
+ 14370 14371
= 14369 14372
all 14373
spec 74 10891 2620
spec 14374 1 14375
spec 14368 6079 14376
subst 14291 14299 14292 14365 14377
subst 14291 14292 13854 14297 14378
refl 14288
law 14380
subst 14290 14283 13854 14379 14381
+ 1 14285
= 14286 14383
refl 14284
law 14385
subst 14384 13765 13706 13804 14386
subst 14287 14288 14271 14382 14387
spec 13430 13764 13436
subst 14270 14284 14271 14388 14389
subst 14270 14271 13856 14282 14390
* 13379 11191
* 13381 973
= 14393 13428
refl 14392
law 14395
subst 14394 11191 13764 13829 14396
* 1 973
= 12052 14398
refl 11192
law 14400
subst 14399 973 13379 13466 14401
subst 14267 14392 14268 14397 14402
subst 14267 14268 13856 14391 14403
refl 11193
law 14405
subst 14266 11192 13856 14404 14406
subst 12054 14255 13858 14264 14407
subst 12054 13858 12698 14254 14408
subst 12054 12698 12061 13851 14409
subst 12054 12061 11194 12673 14410
mp 11195 12051 14411
mp 11190 2620 14412
intro 14413
gen 14414
mp 10241 10242 14415
intro 14416
dne 14417
mp 11159 2620 14418
intro 14419
gen 14420
mp 10241 10242 14421
intro 14422
dne 14423
mp 11126 2620 14424
intro 14425
gen 14426
mp 10241 10242 14427
intro 14428
dne 14429
intro 14430
intro 14431
intro 14432
gen 14433
gen 14434
gen 14435
gen 14436
gen 14437
mp 1724 11101 14438
intro 14439
mp 1211 2620 2620
intro 14441
intro 14442
mp 1213 2620 14443
intro 14444
dne 14445
spec 1106 112 2620
mp 1034 14447 2620
intro 14448
mp 1108 14446 14449
= 10306 112
= 10307 127
* 2126 590
= 14453 435
* 13727 761
= 14455 583
* 13536 794
= 14457 1
= 1 590
= 3638 1122
imp 14460 89
all 14461
imp 14462 89
+ 1127 794
= 17 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14463 14469
imp 14470 89
imp 14471 89
imp 1118 14472
imp 14473 89
imp 14474 89
imp 247 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
= 3984 2939
imp 14484 89
all 14485
imp 14486 89
+ 2944 894
= 17 14488
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 14487 14493
imp 14494 89
imp 14495 89
imp 2937 14496
imp 14497 89
imp 14498 89
imp 247 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
= 736 2939
imp 14508 89
all 14509
imp 14510 89
+ 2944 112
= 17 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14511 14517
imp 14518 89
imp 14519 89
imp 2937 14520
imp 14521 89
imp 14522 89
imp 247 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
= 590 1
imp 14531 14532
imp 14507 14533
= 736 2058
imp 14535 89
all 14536
imp 14537 89
+ 2063 112
= 17 14539
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14538 14544
imp 14545 89
imp 14546 89
imp 2055 14547
imp 14548 89
imp 14549 89
imp 247 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 104
imp 3065 14559
all 14560
spec 1441 894 2620
spec 14561 583 14562
spec 14534 17 14563
mp 14483 14564 2620
mp 1147 14565 2620
refl 583
law 14567
subst 14459 583 17 14566 14568
* 6079 794
= 14570 112
= 1 583
= 3385 1159
imp 14573 89
all 14574
imp 14575 89
+ 1164 761
= 17 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 14576 14582
imp 14583 89
imp 14584 89
imp 1155 14585
imp 14586 89
imp 14587 89
imp 247 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
= 736 1122
imp 14597 89
all 14598
imp 14599 89
+ 1127 112
= 17 14601
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14600 14606
imp 14607 89
imp 14608 89
imp 1118 14609
imp 14610 89
imp 14611 89
imp 247 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
= 583 1
imp 14620 14621
imp 14483 14622
imp 14531 104
imp 2964 14624
all 14625
spec 1441 794 2620
spec 14626 435 14627
spec 14623 5 14628
mp 14596 14629 2620
mp 1184 14630 2620
refl 435
law 14632
subst 14572 435 5 14631 14633
* 70 794
= 14635 112
= 1 435
= 435 1
imp 5925 14638
imp 3409 14639
= 736 1159
imp 14641 89
all 14642
imp 14643 89
+ 1164 112
= 17 14645
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 14644 14650
imp 14651 89
imp 14652 89
imp 1155 14653
imp 14654 89
imp 14655 89
imp 247 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 14664 104
imp 1184 14665
all 14666
spec 1441 590 2620
spec 14667 127 14668
spec 14640 1 14669
mp 5901 14670 2620
imp 582 286
all 14672
all 14673
* 369 5
s 14675
= 633 14676
imp 14677 89
all 14678
imp 14679 89
* 1 14676
+ 14681 127
= 17 14682
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
imp 14680 14687
imp 14688 89
imp 14689 89
imp 14674 14690
imp 14691 89
imp 14692 89
imp 247 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
+ 794 590
= 1109 14702
+ 1 127
= 14704 2855
= 127 761
imp 14705 14706
= 14258 13
= 435 5
imp 14708 14709
all 14710
spec 46 112 2620
spec 14711 590 14712
spec 14707 794 14713
+ 894 127
= 14715 1
+ 894 761
= 1 14717
refl 14702
law 14719
subst 14718 14702 894 2620 14720
subst 14716 894 14702 14721 2620
mp 14703 14714 14722
subst 14701 112 590 14723 2620
mp 7448 14671 14724
refl 127
law 14726
subst 14637 127 1 14725 14727
subst 14636 1 127 14728 2620
subst 14571 5 435 14634 14729
subst 14458 17 583 14569 14730
intro 14731
mp 1186 2620 2620
intro 14733
intro 14734
mp 1188 2620 14735
intro 14736
dne 14737
mp 1186 14732 14738
intro 14739
mp 999 2620 2620
intro 14741
intro 14742
mp 1188 2620 14743
intro 14744
dne 14745
mp 999 14740 14746
intro 14747
mp 1189 2620 2620
intro 14749
intro 14750
mp 1191 2620 14751
intro 14752
dne 14753
mp 1189 14748 14754
intro 14755
mp 1184 2620 2620
intro 14757
intro 14758
mp 1191 2620 14759
intro 14760
dne 14761
mp 1184 14756 14762
intro 14763
mp 1192 2620 2620
intro 14765
intro 14766
mp 1194 2620 14767
intro 14768
dne 14769
mp 1192 14764 14770
intro 14771
mp 1147 2620 2620
intro 14773
intro 14774
mp 1194 2620 14775
intro 14776
dne 14777
mp 1147 14772 14778
intro 14779
mp 1195 2620 2620
intro 14781
intro 14782
mp 1197 2620 14783
intro 14784
dne 14785
mp 1195 14780 14786
intro 14787
mp 1110 2620 2620
intro 14789
intro 14790
mp 1197 2620 14791
intro 14792
dne 14793
mp 1110 14788 14794
intro 14795
mp 1198 14796 2620
mp 14456 2620 14797
intro 14798
gen 14799
mp 1200 2620 14800
intro 14801
dne 14802
mp 14454 2620 14803
intro 14804
gen 14805
mp 1203 2620 14806
intro 14807
dne 14808
mp 14452 2620 14809
intro 14810
gen 14811
mp 1206 2620 14812
intro 14813
dne 14814
mp 14451 2620 14815
intro 14816
gen 14817
mp 1209 14450 14818
intro 14819
dne 14820
intro 14821
intro 14822
intro 14823
intro 14824
intro 14825
gen 14826
gen 14827
gen 14828
gen 14829
gen 14830
gen 14831
gen 14832
mp 1454 14440 14833
intro 14834
= 633 11014
imp 14836 89
all 14837
imp 14838 89
+ 11019 127
= 17 14840
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 14839 14845
imp 14846 89
imp 14847 89
imp 11012 14848
imp 14849 89
imp 14850 89
imp 247 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 11039 104
imp 14859 14860
all 14861
all 14862
imp 1441 14863
all 14864
imp 1341 104
imp 1282 14866
all 14867
all 14868
ind 1441
spec 1343 5 2620
mp 1282 14871 2620
subst 2848 51 1 11000 14872
intro 14873
intro 14874
gen 14875
gen 14876
mp 14869 14870 14877
= 17 374
imp 14879 89
imp 999 14880
imp 14881 89
imp 14882 89
all 14883
= 169 903
imp 14885 89
all 14886
imp 14887 89
imp 14888 286
all 14889
all 14890
* 8429 5
s 14892
= 736 14893
imp 14894 89
all 14895
imp 14896 89
* 1 14893
+ 14898 112
= 17 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14897 14904
imp 14905 89
imp 14906 89
imp 14891 14907
imp 14908 89
imp 14909 89
imp 247 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
= 5 642
imp 14919 89
imp 7150 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14918 14925
spec 1412 17 2620
spec 14926 5 14927
mp 14859 14928 2620
= 17 642
imp 14930 89
imp 7150 14931
imp 14932 89
imp 14933 89
all 14934
= 633 14893
imp 14936 89
all 14937
imp 14938 89
+ 14898 127
= 17 14940
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14939 14945
imp 14946 89
imp 14947 89
imp 14891 14948
imp 14949 89
imp 14950 89
imp 247 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
= 736 6699
imp 14960 89
all 14961
imp 14962 89
+ 6704 112
= 17 14964
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 14963 14969
imp 14970 89
imp 14971 89
imp 6697 14972
imp 14973 89
imp 14974 89
imp 247 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
= 5 11191
imp 14984 89
imp 7887 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 14983 14990
spec 1412 112 2620
spec 14991 5 14992
mp 14959 14993 2620
= 12071 1
mp 14930 2620 2620
intro 14996
intro 14997
mp 14932 2620 14998
intro 14999
dne 15000
subst 5768 17 642 15001 5959
= 12071 11191
imp 7887 2848
imp 930 15004
imp 7337 104
imp 1820 15006
all 15007
spec 15008 5 2620
spec 15005 1 15009
= 112 639
imp 15011 89
imp 965 15012
mp 965 2620 2620
intro 15014
intro 15015
mp 15013 2620 15016
intro 15017
dne 15018
mp 965 15010 15019
mp 7150 2620 2620
intro 15021
intro 15022
mp 14932 2620 15023
intro 15024
dne 15025
mp 7150 15020 15026
refl 639
law 15028
subst 15003 5 1 15027 15029
subst 14995 642 17 15002 15030
mp 15011 2620 2620
intro 15032
intro 15033
mp 15013 2620 15034
intro 15035
dne 15036
subst 10305 639 17 15031 15037
mp 8963 2620 15038
intro 15039
gen 15040
mp 14935 14994 15041
intro 15042
dne 15043
mp 37 2620 15044
intro 15045
gen 15046
mp 14884 14929 15047
intro 15048
dne 15049
intro 15050
intro 15051
gen 15052
gen 15053
intro 15054
gen 15055
mp 14865 14878 15056
mp 1442 14835 15057
intro 15058
imp 14884 89
= 112 642
imp 15061 89
imp 7150 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
s 12071
= 7 15068
imp 15069 89
all 15070
imp 15071 89
* 1 15068
+ 15073 5
= 112 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15072 15079
imp 15080 89
imp 15081 89
all 15082
= 435 259
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 257 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
all 15093
spec 406 5 2620
spec 15094 1 15095
spec 404 112 15096
= 127 11191
imp 15098 89
imp 7887 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
spec 15102 1 2620
= 127 240
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
imp 238 15110
imp 15111 89
= 583 259
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 257 15117
imp 15118 89
= 583 278
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 276 15124
imp 15125 89
imp 15119 15126
imp 969 15127
all 15128
all 15129
= 169 974
imp 15131 89
all 15132
imp 15133 89
+ 979 17
= 127 15135
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15134 15140
imp 15141 89
imp 15142 89
imp 15130 15143
imp 15144 89
imp 15145 89
imp 15112 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
spec 7148 17 2620
s 12096
= 232 15153
imp 15154 89
all 15155
imp 15156 89
* 1 15153
+ 15158 51
= 112 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15157 15164
imp 15165 89
* 270 127
s 15167
= 269 15168
imp 15169 89
all 15170
imp 15171 89
* 1 15168
+ 15173 267
= 435 15174
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 15172 15179
imp 15180 89
imp 818 15181
imp 1372 15182
all 15183
all 15184
imp 15185 15082
imp 15186 89
imp 15187 89
imp 15166 15188
imp 15189 89
spec 15149 5 2620
mp 15166 2620 2620
= 7 455
imp 15193 89
all 15194
imp 15195 89
* 1 455
+ 15197 5
= 583 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 15196 15203
imp 15204 89
+ 14676 1
* 7051 435
s 15207
= 15206 15208
imp 15209 89
all 15210
imp 15211 89
* 1 15208
+ 15213 14675
= 583 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 15212 15219
imp 15220 89
imp 15205 15221
imp 8828 15222
* 270 583
s 15224
= 269 15225
imp 15226 89
all 15227
imp 15228 89
* 1 15225
+ 15230 267
= 590 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15229 15236
imp 15237 89
imp 599 15238
imp 6694 15239
all 15240
spec 15241 5 2620
spec 15223 1 15242
= 2854 5
imp 15244 89
all 15245
imp 15246 89
= 736 5
imp 15248 89
all 15249
imp 15250 89
imp 15247 15251
imp 8797 15252
imp 108 8971
imp 2417 15254
all 15255
spec 125 6 2620
spec 15256 583 15257
spec 15253 844 15258
mp 1372 15259 2620
spec 102 583 2620
mp 2634 15260 15261
mp 11009 15243 15262
mp 818 15263 2620
intro 15264
intro 15265
gen 15266
gen 15267
mp 15185 2620 15268
mp 15081 15269 2620
intro 15270
mp 15187 15192 15271
intro 15272
mp 15190 15191 15273
intro 15274
mp 15151 15152 15275
intro 15276
mp 7150 2620 15277
+ 1377 1
* 1643 17
s 15280
= 15279 15281
imp 15282 89
all 15283
imp 15284 89
* 1 15281
+ 15286 1376
= 112 15287
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
imp 15285 15292
imp 15293 89
= 633 15281
imp 15295 89
all 15296
imp 15297 89
+ 15286 127
= 112 15299
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 15298 15304
imp 15305 89
* 8429 112
s 15307
= 902 15308
imp 15309 89
all 15310
imp 15311 89
* 1 15308
+ 15313 435
= 127 15314
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
imp 15312 15319
imp 15320 89
= 7 15308
imp 15322 89
all 15323
imp 15324 89
+ 15313 5
= 127 15326
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 15325 15331
imp 15332 89
imp 15333 10305
imp 15321 15334
* 2623 127
s 15336
= 169 15337
imp 15338 89
all 15339
imp 15340 89
* 1 15337
+ 15342 17
= 435 15343
imp 15344 89
all 15345
imp 15346 89
imp 15347 89
imp 15341 15348
imp 15349 89
= 7 15337
imp 15351 89
all 15352
imp 15353 89
+ 15342 5
= 435 15355
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 15354 15360
imp 15361 89
imp 15362 104
imp 15350 15363
all 15364
= 169 455
imp 15366 89
all 15367
imp 15368 89
+ 15197 17
= 583 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15369 15375
imp 15376 89
imp 15205 104
imp 15377 15378
all 15379
all 15380
= 590 533
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
imp 531 15386
imp 15387 89
= 590 688
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 687 15393
imp 15394 89
imp 15395 104
imp 15388 15396
all 15397
all 15398
all 15399
spec 701 17 2620
spec 15400 5 15401
spec 15381 632 15402
spec 15365 112 15403
spec 15335 642 15404
mp 15306 15405 2620
= 902 634
imp 15407 89
all 15408
imp 15409 89
= 2043 844
imp 15411 89
all 15412
imp 15413 89
s 12074
= 7 15415
imp 15416 89
all 15417
imp 15418 89
* 1 15415
+ 15420 5
= 127 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15419 15426
imp 15427 89
+ 974 1
= 15429 15308
imp 15430 89
all 15431
imp 15432 89
+ 15313 973
= 127 15434
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
imp 15433 15439
imp 15440 89
imp 15428 15441
imp 15414 15442
imp 11009 15182
all 15444
spec 15445 127 2620
spec 15443 1 15446
spec 92 632 2620
mp 15410 15447 15448
mp 15081 15449 2620
mp 15294 15406 15450
mp 15061 15278 15451
intro 15452
mp 15064 15105 15453
intro 15454
mp 15104 2620 15455
intro 15456
gen 15457
mp 15083 15097 15458
intro 15459
dne 15460
intro 15461
mp 1356 2620 2620
intro 15463
intro 15464
mp 1358 2620 15465
intro 15466
dne 15467
mp 1356 15462 15468
intro 15469
mp 851 2620 2620
intro 15471
intro 15472
mp 1358 2620 15473
intro 15474
dne 15475
mp 851 15470 15476
intro 15477
mp 1359 2620 2620
intro 15479
intro 15480
mp 1361 2620 15481
intro 15482
dne 15483
mp 1359 15478 15484
intro 15485
mp 247 2620 2620
intro 15487
intro 15488
mp 1361 2620 15489
intro 15490
dne 15491
mp 247 15486 15492
intro 15493
mp 1362 15494 2620
mp 15067 2620 15495
intro 15496
gen 15497
mp 1364 2620 15498
intro 15499
dne 15500
mp 15060 2620 15501
intro 15502
gen 15503
mp 1367 2620 15504
intro 15505
dne 15506
intro 15507
gen 15508
gen 15509
mp 1413 15059 15510
intro 15511
= 5 51
= 17 51
= 633 15153
imp 15515 89
all 15516
imp 15517 89
+ 15158 127
= 112 15519
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
imp 15518 15524
imp 15525 89
= 7 15153
imp 15527 89
all 15528
imp 15529 89
+ 15158 5
= 112 15531
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 15530 15536
imp 15537 89
imp 15538 5820
imp 15526 15539
s 12099
= 169 15541
imp 15542 89
all 15543
imp 15544 89
* 1 15541
+ 15546 17
= 127 15547
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 15545 15552
imp 15553 89
= 7 15541
imp 15555 89
all 15556
imp 15557 89
+ 15546 5
= 127 15559
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 15558 15564
imp 15565 89
imp 15566 104
imp 15554 15567
all 15568
= 583 533
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 531 15574
imp 15575 89
= 583 688
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 687 15581
imp 15582 89
imp 15583 104
imp 15576 15584
all 15585
all 15586
all 15587
spec 701 5 2620
spec 15588 1 15589
spec 699 0 15590
spec 15569 17 15591
spec 15540 51 15592
mp 1329 15593 2620
mp 247 15594 2620
intro 15595
mp 1329 2620 2620
intro 15597
intro 15598
mp 1331 2620 15599
intro 15600
dne 15601
mp 1329 15596 15602
intro 15603
mp 289 2620 2620
intro 15605
intro 15606
mp 1331 2620 15607
intro 15608
dne 15609
mp 289 15604 15610
intro 15611
mp 1332 2620 2620
intro 15613
intro 15614
mp 1334 2620 15615
intro 15616
dne 15617
mp 1332 15612 15618
intro 15619
mp 1334 2620 15489
intro 15621
dne 15622
mp 247 15620 15623
intro 15624
mp 1335 15625 2620
mp 15514 2620 15626
intro 15627
gen 15628
mp 1337 2620 15629
intro 15630
dne 15631
mp 15513 2620 15632
intro 15633
gen 15634
mp 1340 2620 15635
intro 15636
dne 15637
intro 15638
gen 15639
mp 1344 15512 15640
intro 15641
imp 204 89
spec 630 1 2620
spec 629 5 15644
mp 15643 15645 2620
mp 186 2620 15646
intro 15647
dne 15648
intro 15649
gen 15650
gen 15651
mp 1317 15642 15652
intro 15653
* 55 51
= 15655 1
+ 0 5
= 15657 5
+ 0 17
= 15659 17
= 15655 5
imp 6993 1231
imp 1070 1291
imp 15663 89
imp 15664 89
imp 6999 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 6998 15679
imp 15680 89
imp 15662 15681
imp 15682 89
imp 15661 15683
imp 1402 15684
imp 301 15685
imp 1437 15686
imp 15660 15687
= 1233 112
= 633 0
imp 15690 89
all 15691
imp 15692 89
imp 15693 1231
= 2 127
imp 15695 89
all 15696
imp 15697 89
= 1233 590
imp 1796 1291
imp 15700 89
imp 15701 89
imp 15699 15702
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
imp 15713 89
all 15714
imp 15715 89
imp 15698 15716
imp 15717 89
imp 15694 15718
imp 15719 89
imp 1284 15720
imp 999 15721
imp 1282 15722
imp 10026 15723
imp 15689 15724
all 15725
+ 0 127
= 15727 127
= 902 0
imp 15729 89
all 15730
imp 15731 89
imp 15732 1231
= 2 435
imp 15734 89
all 15735
imp 15736 89
= 1233 761
imp 1503 1291
imp 15739 89
imp 15740 89
imp 15738 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 15737 15755
imp 15756 89
imp 15733 15757
imp 15758 89
imp 1284 15759
imp 7150 15760
imp 1282 15761
imp 1258 15762
imp 15728 15763
all 15764
all 15765
= 2043 0
imp 15767 89
all 15768
imp 15769 89
imp 15770 1231
= 2 583
imp 15772 89
all 15773
imp 15774 89
= 1233 794
imp 7218 1291
imp 15777 89
imp 15778 89
imp 15776 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 15775 15793
imp 15794 89
imp 15771 15795
imp 15796 89
imp 1284 15797
imp 999 15798
imp 1282 15799
imp 930 15800
imp 6911 15801
all 15802
all 15803
all 15804
= 1097 0
imp 15806 89
all 15807
imp 15808 89
imp 15809 1102
= 2 590
imp 15811 89
all 15812
imp 15813 89
= 1233 894
imp 1282 1190
imp 15816 89
imp 15817 89
imp 1147 15818
imp 15819 89
imp 15820 89
imp 15815 15821
imp 15822 89
imp 15823 89
all 15824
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
imp 15814 15835
imp 15836 89
imp 15810 15837
imp 15838 89
imp 1096 15839
imp 999 15840
imp 1282 15841
imp 1070 15842
imp 6999 15843
all 15844
all 15845
all 15846
all 15847
spec 10207 0 10208
spec 15848 51 15849
spec 15805 5 15850
spec 15766 1 15851
spec 15726 51 15852
spec 15688 1 15853
spec 3 5 2620
mp 15658 15854 15855
mp 843 15856 2620
mp 301 15857 2620
mp 843 15858 2620
* 233 51
= 15860 1
= 15860 52
refl 15655
law 15863
subst 15862 55 1 13818 15864
subst 15861 52 1 10224 15865
mp 15656 15859 15866
mp 6932 2620 15867
intro 15868
gen 15869
mp 887 9955 15870
intro 15871
dne 15872
gen 15873
mp 1313 15654 15874
intro 15875
spec 181 583 2620
= 2630 5
imp 15878 89
all 15879
imp 15880 89
= 3385 5
imp 15882 89
all 15883
imp 15884 89
imp 15881 15885
imp 7832 15886
= 3638 17
imp 15888 89
all 15889
imp 15890 89
= 3638 5
imp 15892 89
all 15893
imp 15894 89
imp 108 15895
imp 15891 15896
all 15897
spec 125 844 2620
spec 15898 435 15899
spec 15887 583 15900
mp 1101 15901 2620
mp 1108 15902 14449
mp 10161 15877 15903
intro 15904
dne 15905
intro 15906
mp 1103 2620 15907
+ 761 583
= 15909 794
imp 7337 7280
imp 15911 89
imp 15912 89
imp 7277 15913
imp 15914 89
imp 15915 89
imp 7218 15916
imp 15917 89
imp 15918 89
imp 15910 15919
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
spec 1208 112 2620
+ 590 435
= 15932 761
imp 12319 89
imp 7887 15934
imp 15935 89
imp 15936 89
imp 1538 15937
imp 15938 89
imp 15939 89
imp 7424 15940
imp 15941 89
imp 15942 89
imp 15933 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
spec 15928 17 2620
= 8604 590
imp 12311 89
imp 7150 15954
imp 15955 89
imp 15956 89
imp 1070 15957
imp 15958 89
imp 15959 89
imp 2318 15960
imp 15961 89
imp 15962 89
imp 15953 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
spec 15949 5 2620
spec 15966 1 2620
mp 1034 2620 2620
mp 1070 2620 2620
mp 1094 2620 2620
mp 1096 14741 2620
intro 15974
mp 1617 15973 15975
intro 15976
mp 1734 15972 15977
intro 15978
mp 1737 15971 15979
intro 15980
mp 1740 15970 15981
intro 15982
mp 15968 15969 15983
intro 15984
mp 15951 15952 15985
intro 15986
mp 15930 15931 15987
intro 15988
intro 15989
mp 1211 15908 15990
intro 15991
intro 15992
intro 15993
intro 15994
intro 15995
intro 15996
gen 15997
gen 15998
gen 15999
gen 16000
gen 16001
gen 16002
gen 16003
mp 1226 15876 16004
intro 16005
intro 8206
mp 891 2620 16007
spec 181 5 2620
imp 108 15251
imp 1731 16010
spec 15256 1 15257
spec 16011 5 16012
mp 186 16013 2620
mp 204 16014 2620
mp 9959 16009 16015
intro 16016
dne 16017
intro 16018
mp 1026 16008 16019
intro 16020
intro 16021
gen 16022
gen 16023
mp 1032 16006 16024
intro 16025
imp 1368 89
all 16027
imp 16028 89
imp 888 16029
all 16030
imp 1341 89
all 16032
imp 16033 89
ind 888
spec 16032 51 2620
mp 301 16036 2620
intro 16037
mp 16034 16035 16038
imp 11039 89
all 16040
imp 16041 89
spec 16040 58 2620
* 634 112
s 16044
+ 16045 1
= 16046 11014
imp 16047 89
all 16048
imp 16049 89
+ 11019 16044
= 17 16051
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 16050 16056
imp 16057 89
imp 16058 89
imp 11012 16059
imp 16060 89
imp 16061 89
imp 247 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
imp 1402 16070
spec 884 5 2620
spec 16071 1 16072
mp 843 16073 2620
mp 882 16043 16074
intro 16075
mp 16042 2620 16076
intro 16077
gen 16078
mp 887 2620 16079
intro 16080
dne 16081
intro 16082
gen 16083
mp 16031 16039 16084
mp 889 16026 16085
intro 16086
* 634 127
s 16088
+ 16089 1
= 16090 11014
imp 16091 89
all 16092
imp 16093 89
+ 11019 16088
= 17 16095
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 16094 16100
imp 16101 89
imp 16102 89
imp 11012 16103
imp 16104 89
imp 16105 89
imp 247 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
* 844 435
s 16115
+ 16116 1
= 16117 14893
imp 16118 89
all 16119
imp 16120 89
+ 14898 16115
= 17 16122
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16121 16127
imp 16128 89
imp 16129 89
imp 14891 16130
imp 16131 89
imp 16132 89
imp 247 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
= 7 452
imp 16142 89
all 16143
imp 16144 89
* 1 452
+ 16146 5
= 583 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16145 16152
imp 16153 89
imp 16154 266
imp 14888 16155
all 16156
all 16157
imp 16158 89
imp 16129 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 599 266
imp 6694 16167
all 16168
all 16169
imp 16170 89
imp 14971 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
* 369 17
= 794 763
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
imp 760 16185
imp 16186 89
imp 16187 266
imp 754 16188
all 16189
all 16190
imp 16191 89
imp 750 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
all 16200
all 16201
spec 786 5 2620
spec 16202 1 16203
spec 784 369 16204
spec 16179 16180 16205
* 938 583
s 16207
+ 16208 1
= 16209 6699
imp 16210 89
all 16211
imp 16212 89
+ 6704 16207
= 17 16214
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
imp 16213 16219
imp 16220 89
imp 16221 89
imp 6697 16222
imp 16223 89
imp 16224 89
imp 247 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
* 903 590
s 16234
+ 16235 1
= 16236 2328
imp 16237 89
all 16238
imp 16239 89
+ 2333 16234
= 17 16241
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 16240 16246
imp 16247 89
imp 16248 89
imp 2325 16249
imp 16250 89
imp 16251 89
imp 247 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
= 112 240
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 238 16265
imp 16266 89
= 435 278
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
imp 276 16272
imp 16273 89
imp 15090 16274
imp 6694 16275
all 16276
all 16277
= 112 16214
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 16213 16283
imp 16284 89
imp 16285 89
imp 16278 16286
imp 16287 89
imp 16288 89
imp 16267 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
spec 16258 5 2620
spec 16292 1 2620
= 232 15541
imp 16297 89
all 16298
imp 16299 89
+ 15546 51
= 127 16301
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 16300 16306
imp 16307 89
= 302 844
imp 16309 89
all 16310
imp 16311 89
s 6046
= 7 16313
imp 16314 89
all 16315
imp 16316 89
* 1 16313
+ 16318 5
= 435 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 16317 16324
imp 16325 89
imp 16326 15538
imp 2798 16327
spec 16157 0 2620
spec 16328 51 16329
spec 306 435 2620
mp 16312 16330 16331
mp 16308 16332 2620
mp 247 2620 16333
= 5 590
imp 16335 89
* 270 435
s 16337
= 269 16338
imp 16339 89
all 16340
imp 16341 89
* 1 16338
+ 16343 267
= 583 16344
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
imp 16342 16349
imp 16350 89
= 6848 903
imp 16352 89
all 16353
imp 16354 89
= 7052 1043
imp 16356 89
all 16357
imp 16358 89
* 7051 583
s 16360
= 7 16361
imp 16362 89
all 16363
imp 16364 89
* 1 16361
+ 16366 5
= 590 16367
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16365 16372
imp 16373 89
* 7051 127
s 16375
= 7 16376
imp 16377 89
all 16378
imp 16379 89
* 1 16376
+ 16381 5
= 435 16382
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
imp 16380 16387
imp 16388 89
imp 16374 16389
imp 16359 16390
imp 770 16154
imp 2322 16392
all 16393
spec 16394 6 2620
spec 16391 58 16395
= 7052 6
imp 16397 89
all 16398
imp 16399 89
imp 15251 16400
spec 175 6 2620
spec 16401 590 16402
mp 969 16403 2620
mp 16355 16396 16404
= 736 794
imp 16406 89
all 16407
imp 16408 89
* 369 583
s 16410
= 7 16411
imp 16412 89
all 16413
imp 16414 89
* 1 16411
+ 16416 5
= 590 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 16415 16422
imp 16423 89
= 15206 16361
imp 16425 89
all 16426
imp 16427 89
+ 16366 14675
= 590 16429
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 16428 16434
imp 16435 89
imp 16424 16436
imp 16409 16437
* 270 590
s 16439
= 269 16440
imp 16441 89
all 16442
imp 16443 89
* 1 16440
+ 16445 267
= 761 16446
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
imp 16444 16451
imp 16452 89
imp 770 16453
imp 898 16454
all 16455
spec 16456 5 2620
spec 16438 1 16457
mp 969 16458 2620
all 16394
imp 1917 804
all 16461
all 16462
= 736 1043
imp 16464 89
all 16465
imp 16466 89
imp 695 16424
imp 16467 16468
imp 16463 16469
* 168 794
s 16471
= 7 16472
imp 16473 89
all 16474
imp 16475 89
* 1 16472
+ 16477 5
= 894 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 16476 16483
imp 16484 89
imp 16485 770
imp 1583 16486
all 16487
all 16488
imp 16154 770
imp 2322 16490
imp 16489 16491
all 16492
* 168 894
s 16494
= 7 16495
imp 16496 89
all 16497
imp 16498 89
* 1 16495
+ 16500 5
= 1035 16501
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
imp 16499 16506
imp 16507 89
imp 16508 803
imp 582 16509
all 16510
all 16511
imp 599 803
imp 811 16513
imp 16512 16514
all 16515
all 16516
* 168 1035
s 16518
= 7 16519
imp 16520 89
all 16521
imp 16522 89
* 1 16519
+ 16524 5
= 1156 16525
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 16523 16530
imp 16531 89
= 894 592
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 589 16537
imp 16538 89
imp 16532 16539
imp 582 16540
all 16541
all 16542
= 761 714
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
imp 712 16548
imp 16549 89
imp 16550 16485
imp 811 16551
imp 16543 16552
all 16553
all 16554
all 16555
* 168 1156
s 16557
= 7 16558
imp 16559 89
all 16560
imp 16561 89
* 1 16558
+ 16563 5
= 1119 16564
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
imp 16562 16569
imp 16570 89
imp 16571 599
imp 582 16572
all 16573
all 16574
imp 818 16508
imp 811 16576
imp 16575 16577
all 16578
all 16579
all 16580
all 16581
= 1148 796
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 793 16587
imp 16588 89
imp 16589 599
imp 582 16590
all 16591
all 16592
= 1156 592
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
imp 589 16598
imp 16599 89
imp 818 16600
imp 811 16601
imp 16593 16602
all 16603
all 16604
all 16605
all 16606
all 16607
spec 827 435 2620
spec 16608 127 16609
spec 16582 112 16610
spec 16556 17 16611
spec 16517 938 16612
spec 16493 5 16613
spec 16470 1 16614
mp 16460 16615 2620
mp 14888 16616 2620
mp 266 16617 2620
mp 16154 16459 16618
mp 16351 16405 16619
intro 16620
= 25 761
imp 16622 89
all 16623
imp 16624 89
imp 2848 89
imp 16626 15251
imp 121 16627
spec 210 5 2620
spec 16628 590 16629
= 736 6
imp 16631 89
all 16632
imp 16633 89
imp 16634 121
spec 338 5 2620
spec 16635 590 16636
mp 14888 16637 2620
mp 16625 16630 16638
mp 16336 16639 2620
mp 969 16621 16640
mp 285 2620 16641
intro 16642
* 6 17
s 16644
+ 16645 1
* 6682 127
s 16647
= 16646 16648
imp 16649 89
all 16650
imp 16651 89
* 1 16648
+ 16653 16644
= 435 16654
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
imp 16652 16659
imp 16660 89
subst 2847 5 590 2620 3139
+ 1045 1
* 1921 127
s 16664
= 16663 16665
imp 16666 89
all 16667
imp 16668 89
* 1 16665
+ 16670 1044
= 435 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16669 16676
imp 16677 89
= 7 11197
imp 16679 89
all 16680
imp 16681 89
* 1 11197
+ 16683 5
= 127 16684
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 16682 16689
imp 16690 89
= 1097 11197
imp 16692 89
all 16693
imp 16694 89
+ 16683 590
= 127 16696
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
imp 16695 16701
imp 16702 89
= 3385 11224
imp 16704 89
all 16705
imp 16706 89
* 1 11224
+ 16708 761
= 435 16709
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 16707 16714
imp 16715 89
= 7 11224
imp 16717 89
all 16718
imp 16719 89
+ 16708 5
= 435 16721
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 16720 16726
imp 16727 89
imp 16728 14532
imp 16716 16729
= 169 11251
imp 16731 89
all 16732
imp 16733 89
* 1 11251
+ 16735 17
= 583 16736
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 16734 16741
imp 16742 89
= 7 11251
imp 16744 89
all 16745
imp 16746 89
+ 16735 5
= 583 16748
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
imp 16747 16753
imp 16754 89
imp 16755 104
imp 16743 16756
all 16757
= 169 16411
imp 16759 89
all 16760
imp 16761 89
+ 16416 17
= 590 16763
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
imp 16762 16768
imp 16769 89
imp 16424 104
imp 16770 16771
all 16772
all 16773
= 761 533
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 531 16779
imp 16780 89
= 761 688
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 687 16786
imp 16787 89
imp 16788 104
imp 16781 16789
all 16790
all 16791
all 16792
spec 701 112 2620
spec 16793 17 16794
spec 16774 590 16795
spec 16758 583 16796
spec 16730 1 16797
s 5965
= 1097 16799
imp 16800 89
all 16801
imp 16802 89
* 1 16799
+ 16804 590
= 583 16805
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 16803 16810
imp 16811 89
= 3385 903
imp 16813 89
all 16814
imp 16815 89
= 3638 1043
imp 16817 89
all 16818
imp 16819 89
* 1043 583
s 16821
= 7 16822
imp 16823 89
all 16824
imp 16825 89
* 1 16822
+ 16827 5
= 590 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 16826 16833
imp 16834 89
imp 16835 16728
imp 16820 16836
spec 16394 590 2620
spec 16837 583 16838
spec 92 938 2620
mp 16816 16839 16840
mp 16812 16841 2620
mp 16703 16798 16842
= 169 496
imp 16844 89
all 16845
imp 16846 89
* 1 496
+ 16848 17
= 435 16849
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
imp 16847 16854
imp 16855 89
subst 16856 5 590 2620 2620
mp 16691 16843 16857
subst 16678 583 1 16858 2620
subst 16661 590 5 16662 16859
mp 285 2620 16860
intro 16861
mp 16336 16643 16862
intro 16863
dne 16864
intro 16865
intro 16866
gen 16867
gen 16868
mp 14891 2620 16869
mp 16129 16870 2620
intro 16871
mp 16132 16334 16872
intro 16873
mp 16135 16296 16874
intro 16875
mp 16294 16295 16876
intro 16877
intro 16878
mp 16158 2620 2620
intro 16880
intro 16881
mp 16160 2620 16882
intro 16883
dne 16884
mp 16158 16879 16885
intro 16886
mp 16129 2620 2620
intro 16888
intro 16889
mp 16160 2620 16890
intro 16891
dne 16892
mp 16129 16887 16893
intro 16894
mp 16161 16895 2620
mp 16260 2620 16896
intro 16897
gen 16898
mp 16163 2620 16899
intro 16900
dne 16901
mp 16233 2620 16902
intro 16903
gen 16904
mp 16166 16206 16905
intro 16906
dne 16907
intro 16908
mp 750 2620 2620
intro 16910
intro 16911
mp 833 2620 16912
intro 16913
dne 16914
mp 750 16909 16915
intro 16916
mp 831 2620 2620
intro 16918
intro 16919
mp 833 2620 16920
intro 16921
dne 16922
mp 831 16917 16923
intro 16924
mp 834 2620 2620
intro 16926
intro 16927
mp 836 2620 16928
intro 16929
dne 16930
mp 834 16925 16931
intro 16932
mp 836 2620 15489
intro 16934
dne 16935
mp 247 16933 16936
intro 16937
mp 837 16938 2620
mp 16141 2620 16939
intro 16940
gen 16941
mp 839 2620 16942
intro 16943
dne 16944
mp 16114 2620 16945
intro 16946
gen 16947
mp 842 2620 16948
intro 16949
dne 16950
intro 16951
gen 16952
gen 16953
mp 885 16087 16954
intro 16955
* 369 590
s 16957
= 7 16958
imp 16959 89
all 16960
imp 16961 89
* 1 16958
+ 16963 5
= 761 16964
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 16962 16969
imp 16970 89
imp 16971 89
all 16972
imp 803 89
all 16974
imp 16975 89
= 894 259
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
imp 257 16981
imp 16982 89
imp 16983 89
all 16984
imp 16985 89
all 16986
spec 406 583 2620
spec 16987 435 16988
spec 16976 5 16989
= 169 16958
imp 16991 89
all 16992
imp 16993 89
+ 16963 17
= 761 16995
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
imp 16994 17000
imp 17001 89
* 632 761
s 17003
= 7 17004
imp 17005 89
all 17006
imp 17007 89
* 1 17004
+ 17009 5
= 794 17010
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
imp 17008 17015
imp 17016 89
* 632 583
s 17018
= 169 17019
imp 17020 89
all 17021
imp 17022 89
* 1 17019
+ 17024 17
= 590 17025
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 17023 17030
imp 17031 89
= 7 17019
imp 17033 89
all 17034
imp 17035 89
+ 17024 5
= 590 17037
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 17036 17042
imp 17043 89
imp 17044 104
imp 17032 17045
* 634 590
s 17047
= 169 17048
imp 17049 89
all 17050
imp 17051 89
* 1 17048
+ 17053 17
= 761 17054
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 17052 17059
imp 17060 89
= 7 17048
imp 17062 89
all 17063
imp 17064 89
+ 17053 5
= 761 17066
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 17065 17071
imp 17072 89
imp 17073 104
imp 17061 17074
all 17075
* 369 761
s 17077
= 169 17078
imp 17079 89
all 17080
imp 17081 89
* 1 17078
+ 17083 17
= 794 17084
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
imp 17082 17089
imp 17090 89
= 7 17078
imp 17092 89
all 17093
imp 17094 89
+ 17083 5
= 794 17096
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
imp 17095 17101
imp 17102 89
imp 17103 104
imp 17091 17104
all 17105
all 17106
= 894 533
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 531 17112
imp 17113 89
= 894 688
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
imp 687 17119
imp 17120 89
imp 17121 104
imp 17114 17122
all 17123
all 17124
all 17125
spec 701 435 2620
spec 17126 127 17127
spec 17107 17 17128
spec 17076 1 17129
spec 17046 5 17130
imp 17017 17044
imp 1577 17132
imp 754 16486
all 17134
spec 17135 17 2620
spec 17133 1 17136
mp 1911 17137 2620
mp 16971 17138 2620
mp 15205 17131 17139
mp 15377 17140 2620
subst 17017 1 5 17141 2620
mp 17002 2620 17142
intro 17143
gen 17144
mp 16973 16990 17145
intro 17146
dne 17147
intro 17148
intro 17149
intro 17150
gen 17151
gen 17152
gen 17153
gen 17154
gen 17155
gen 17156
gen 17157
mp 828 16956 17158
intro 17159
imp 434 354
imp 315 17161
all 17162
+ 435 17
+ 17164 1
= 17165 5
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 17163 17170
imp 17171 89
imp 17172 89
imp 315 17173
imp 17174 89
imp 17175 89
all 17176
+ 1771 1
= 17178 5
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
imp 357 17183
imp 17184 89
imp 17185 89
imp 315 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
spec 367 113 2620
spec 17191 5 17192
imp 803 266
imp 1372 17194
all 17195
all 17196
imp 17197 89
imp 1425 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 770 721
imp 754 17207
all 17208
all 17209
imp 17210 89
all 17211
= 6029 5
imp 17213 89
all 17214
imp 17215 89
imp 8984 354
imp 315 17217
all 17218
= 1104 5
imp 17220 89
all 17221
imp 17222 89
imp 803 721
imp 1372 17224
all 17225
all 17226
imp 17227 89
all 17228
imp 17229 89
imp 17223 17230
imp 17219 17231
imp 315 17232
imp 16485 721
imp 582 17234
all 17235
all 17236
imp 17237 89
all 17238
imp 17239 89
imp 15881 17240
imp 357 17241
imp 315 17242
all 17243
= 1035 592
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 589 17249
imp 17250 89
imp 17251 721
imp 582 17252
all 17253
all 17254
imp 17255 89
all 17256
imp 17257 89
imp 15247 17258
imp 357 17259
imp 315 17260
all 17261
all 17262
spec 734 127 2620
spec 17263 112 17264
spec 17244 17 17265
spec 17233 1 17266
mp 315 17267 2620
mp 17163 17268 2620
= 6029 17164
imp 17270 89
all 17271
imp 17272 89
= 1104 1771
imp 17274 89
all 17275
imp 17276 89
imp 17182 17223
imp 17277 17278
= 2630 17
imp 17280 89
all 17281
imp 17282 89
imp 108 15881
imp 17283 17284
all 17285
spec 125 127 2620
spec 17286 12219 17287
spec 17279 1 17288
= 12219 12219
spec 17271 5 2620
refl 12219
law 17292
mp 17290 17291 17293
intro 17294
mp 17273 17289 17295
mp 17169 17296 2620
mp 17216 17269 17297
imp 16485 266
imp 969 17299
all 17300
all 17301
imp 17302 89
imp 10014 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
= 633 16045
imp 17312 89
all 17313
imp 17314 89
* 1 16045
+ 17316 127
= 5 17317
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 17315 17322
imp 17323 89
= 127 16147
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
imp 16145 17329
imp 17330 89
= 112 16147
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
imp 16145 17336
imp 17337 89
imp 17331 17338
imp 1372 17339
all 17340
all 17341
imp 17342 89
imp 17324 17343
imp 17344 89
imp 17345 89
all 17346
imp 8984 487
imp 315 17348
all 17349
= 8 583
imp 17351 89
all 17352
imp 17353 89
imp 17354 568
imp 315 17355
all 17356
* 844 127
s 17358
= 169 17359
imp 17360 89
all 17361
imp 17362 89
* 1 17359
+ 17364 17
= 5 17365
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
imp 17363 17370
imp 17371 89
= 435 592
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
imp 589 17377
imp 17378 89
imp 17379 606
imp 969 17380
all 17381
all 17382
imp 17383 89
imp 17372 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 350 17389
imp 17357 17390
imp 564 17391
imp 350 439
imp 315 17393
all 17394
= 5 15370
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
imp 15369 17400
imp 17401 89
= 583 763
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
imp 760 17407
imp 17408 89
= 112 763
imp 17410 89
all 17411
imp 17412 89
imp 17413 89
imp 760 17414
imp 17415 89
imp 17409 17416
imp 582 17417
all 17418
all 17419
imp 17420 89
imp 17402 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 434 17426
imp 17395 17427
imp 430 17428
all 17429
spec 622 1 2620
spec 621 5 17431
spec 17430 112 17432
spec 17392 17 17433
mp 311 17434 2620
mp 17350 17435 2620
= 17178 17
imp 17437 89
all 17438
imp 17439 89
= 113 1771
imp 17441 89
all 17442
imp 17443 89
= 128 9141
imp 17445 89
all 17446
imp 17447 89
+ 9141 1
= 17449 5
imp 17450 89
all 17451
imp 17452 89
imp 17453 706
imp 17448 17454
= 6029 17
imp 17456 89
all 17457
imp 17458 89
imp 108 17216
imp 17459 17460
all 17461
spec 125 17 2620
spec 17462 17164 17463
spec 17455 5 17464
+ 17 435
= 17466 17164
spec 17442 435 2620
+ 1 112
= 113 17469
spec 15 17 2620
spec 17470 435 17471
mp 17467 17468 17472
intro 17473
mp 17444 17465 17474
mp 17440 17475 2620
mp 117 17436 17476
= 2043 940
imp 17478 89
all 17479
imp 17480 89
+ 945 583
= 17 17482
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 17481 17487
imp 17488 89
imp 16508 266
imp 934 17490
all 17491
all 17492
imp 17493 89
imp 17489 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
spec 17500 1 2620
imp 803 17338
imp 1372 17504
all 17505
all 17506
imp 17507 89
imp 17324 17508
imp 17509 89
spec 17306 17 2620
mp 17324 2620 2620
= 435 16417
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
imp 16415 17517
imp 17518 89
= 127 16417
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
imp 16415 17524
imp 17525 89
imp 17519 17526
imp 8797 17527
= 435 763
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 760 17533
imp 17534 89
imp 17409 17535
imp 934 17536
all 17537
spec 17538 5 2620
spec 17528 1 17539
mp 1372 17540 2620
* 369 794
s 17542
= 7 17543
imp 17544 89
all 17545
imp 17546 89
* 1 17543
+ 17548 5
= 894 17549
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
imp 17547 17554
imp 17555 89
imp 17556 17519
imp 8797 17557
imp 16508 17409
imp 934 17559
all 17560
spec 17561 5 2620
spec 17558 1 17562
mp 1372 17563 2620
mp 803 17564 2620
mp 17331 17541 17565
intro 17566
intro 17567
gen 17568
gen 17569
mp 17507 17512 17570
intro 17571
mp 17510 17511 17572
intro 17573
mp 17308 17503 17574
intro 17575
intro 17576
mp 17342 2620 2620
intro 17578
intro 17579
mp 17344 2620 17580
intro 17581
dne 17582
mp 17342 17577 17583
intro 17584
intro 17512
intro 17586
mp 17344 2620 17587
intro 17588
dne 17589
mp 17324 17585 17590
intro 17591
mp 17345 17592 2620
mp 17502 2620 17593
intro 17594
gen 17595
mp 17347 17477 17596
intro 17597
dne 17598
mp 17311 2620 17599
intro 17600
gen 17601
mp 17212 17298 17602
intro 17603
dne 17604
intro 17605
mp 17169 2620 2620
intro 17607
intro 17608
mp 17171 2620 17609
intro 17610
dne 17611
mp 17169 17606 17612
intro 17613
mp 17163 2620 2620
intro 17615
intro 17616
mp 17171 2620 17617
intro 17618
dne 17619
mp 17163 17614 17620
intro 17621
mp 17172 2620 2620
intro 17623
intro 17624
mp 17174 2620 17625
intro 17626
dne 17627
mp 17172 17622 17628
intro 17629
mp 315 2620 2620
intro 17631
intro 17632
mp 17174 2620 17633
intro 17634
dne 17635
mp 315 17630 17636
intro 17637
mp 17175 17638 2620
mp 17206 2620 17639
intro 17640
gen 17641
mp 17177 17193 17642
intro 17643
dne 17644
gen 17645
gen 17646
gen 17647
gen 17648
mp 787 17160 17649
intro 17650
= 169 127
imp 17652 89
all 17653
imp 17654 89
imp 770 17338
imp 17655 17656
all 17657
all 17658
imp 17659 89
all 17660
imp 17661 89
imp 350 17662
all 17663
spec 17663 5 2620
spec 92 5 2620
mp 9964 17665 17666
intro 17667
= 169 632
imp 17669 89
all 17670
imp 17671 89
imp 17672 17656
all 17673
all 17674
imp 17675 89
all 17676
imp 17677 89
imp 494 17678
imp 17663 17679
all 17680
imp 251 722
all 17682
all 17683
imp 17684 89
all 17685
imp 17686 89
imp 6910 17687
ind 17663
= 0 259
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 257 17694
imp 17695 89
imp 16154 17696
imp 251 17697
all 17698
all 17699
spec 17685 0 2620
imp 97 15251
imp 6993 17702
spec 15256 0 15257
spec 17703 5 17704
mp 251 17705 2620
spec 97 5 2620
mp 6910 17706 17707
mp 9959 16009 17708
intro 17709
dne 17710
intro 17711
intro 17712
gen 17713
gen 17714
mp 17700 17701 17715
intro 17716
intro 17717
mp 17688 17689 17718
mp 350 2620 2620
= 169 634
imp 17721 89
all 17722
imp 17723 89
imp 803 606
imp 17724 17725
all 17726
all 17727
imp 17728 89
all 17729
imp 17730 89
imp 16424 89
all 17732
imp 770 89
all 17734
imp 17735 89
= 794 259
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
imp 257 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
all 17746
spec 406 435 2620
spec 17747 127 17748
spec 17736 5 17749
imp 16485 17416
imp 848 17751
all 17752
all 17753
imp 17754 89
all 17755
imp 17756 89
* 632 435
s 17758
= 169 17759
imp 17760 89
all 17761
imp 17762 89
* 1 17759
+ 17764 17
= 5 17765
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
imp 17763 17770
imp 17771 89
imp 17535 17416
imp 754 17773
all 17774
all 17775
imp 17776 89
imp 17772 17777
imp 17778 89
imp 17779 89
all 17780
= 302 435
imp 17782 89
all 17783
imp 17784 89
= 59 583
imp 17786 89
all 17787
imp 17788 89
imp 8984 17789
imp 315 17790
all 17791
* 634 583
s 17793
= 169 17794
imp 17795 89
all 17796
imp 17797 89
* 1 17794
+ 17799 17
= 5 17800
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
imp 17798 17805
imp 17806 89
= 583 796
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 793 17812
imp 17813 89
= 112 796
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
imp 793 17819
imp 17820 89
imp 17814 17821
imp 1372 17822
all 17823
all 17824
imp 17825 89
imp 17807 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 8984 17831
imp 17792 17832
imp 17785 17833
= 302 583
imp 17835 89
all 17836
imp 17837 89
= 59 590
imp 17839 89
all 17840
imp 17841 89
imp 350 17842
imp 315 17843
all 17844
= 5 16995
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
imp 16994 17850
imp 17851 89
= 590 16478
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 16476 17857
imp 17858 89
= 112 16478
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 16476 17864
imp 17865 89
imp 17859 17866
imp 582 17867
all 17868
all 17869
imp 17870 89
imp 17852 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 17354 17876
imp 17845 17877
imp 17838 17878
all 17879
= 761 592
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
imp 589 17885
imp 17886 89
imp 17887 606
imp 582 17888
all 17889
all 17890
imp 17891 89
imp 578 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 350 17897
imp 571 17898
imp 564 17899
all 17900
all 17901
spec 622 5 2620
spec 17902 112 17903
spec 17880 17 17904
spec 17834 1 17905
mp 430 17906 2620
= 8 590
imp 17908 89
all 17909
imp 17910 89
imp 17911 17789
imp 315 17912
spec 17913 1 2620
mp 315 17914 2620
imp 17216 108
imp 8300 17916
spec 125 1 2620
spec 124 112 17918
spec 17917 435 17919
mp 434 17920 2620
mp 7193 17921 2620
mp 17354 17915 17922
intro 17923
intro 17924
gen 17925
mp 442 17907 17926
= 2630 127
imp 17928 89
all 17929
imp 17930 89
imp 15247 108
imp 16625 17932
spec 124 583 17918
spec 17933 112 17934
* 632 590
s 17936
= 7 17937
imp 17938 89
all 17939
imp 17940 89
* 1 17937
+ 17942 5
= 761 17943
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
imp 17941 17948
imp 17949 89
= 8 761
imp 17951 89
all 17952
imp 17953 89
imp 17950 17954
= 8 794
imp 17956 89
all 17957
imp 17958 89
imp 803 17959
all 17960
= 8 894
imp 17962 89
all 17963
imp 17964 89
imp 16983 17965
all 17966
all 17967
spec 627 583 2620
spec 17968 435 17969
spec 17961 17 17970
spec 17955 1 17971
mp 16424 17972 2620
mp 17911 17935 17973
mp 17931 17974 2620
mp 434 17927 17975
imp 16508 17821
imp 11009 17977
all 17978
all 17979
imp 17980 89
all 17981
imp 17982 89
spec 17981 1 2620
= 5 435
imp 17985 89
= 736 590
imp 17987 89
all 17988
imp 17989 89
= 583 17096
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
imp 17095 17995
imp 17996 89
= 127 17096
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17095 18002
imp 18003 89
imp 17997 18004
imp 17990 18005
= 435 16478
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
imp 16476 18011
imp 18012 89
imp 17859 18013
imp 969 18014
all 18015
spec 18016 5 2620
spec 18006 1 18017
mp 754 18018 2620
* 369 894
s 18020
= 7 18021
imp 18022 89
all 18023
imp 18024 89
* 1 18021
+ 18026 5
= 1035 18027
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
imp 18025 18032
imp 18033 89
imp 18034 17997
imp 17990 18035
imp 16532 17859
imp 969 18037
all 18038
spec 18039 5 2620
spec 18036 1 18040
mp 754 18041 2620
mp 16485 18042 2620
mp 17535 18019 18043
intro 18044
spec 16628 435 16629
spec 16635 435 16636
mp 848 18047 2620
mp 8402 18046 18048
mp 17986 18049 2620
mp 754 18045 18050
mp 17416 2620 18051
intro 18052
* 6 761
s 18054
= 169 18055
imp 18056 89
all 18057
imp 18058 89
* 1 18055
+ 18060 17
= 127 18061
imp 18062 89
all 18063
imp 18064 89
imp 18065 89
imp 18059 18066
imp 18067 89
subst 2847 5 435 2620 3139
* 938 761
s 18070
= 7 18071
imp 18072 89
all 18073
imp 18074 89
* 1 18071
+ 18076 5
= 127 18077
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
imp 18075 18082
imp 18083 89
= 633 2380
imp 18085 89
all 18086
imp 18087 89
+ 2385 127
= 894 18089
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 18088 18094
imp 18095 89
* 938 894
s 18097
= 902 18098
imp 18099 89
all 18100
imp 18101 89
* 1 18098
+ 18103 435
= 1035 18104
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
imp 18102 18109
imp 18110 89
= 7 18098
imp 18112 89
all 18113
imp 18114 89
+ 18103 5
= 1035 18116
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18115 18121
imp 18122 89
imp 18123 10305
imp 18111 18124
* 903 1035
s 18126
= 169 18127
imp 18128 89
all 18129
imp 18130 89
* 1 18127
+ 18132 17
= 1156 18133
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 18131 18138
imp 18139 89
= 7 18127
imp 18141 89
all 18142
imp 18143 89
+ 18132 5
= 1156 18145
imp 18146 89
all 18147
imp 18148 89
imp 18149 89
imp 18144 18150
imp 18151 89
imp 18152 104
imp 18140 18153
all 18154
* 369 1156
s 18156
= 169 18157
imp 18158 89
all 18159
imp 18160 89
* 1 18157
+ 18162 17
= 1119 18163
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
imp 18161 18168
imp 18169 89
= 7 18157
imp 18171 89
all 18172
imp 18173 89
+ 18162 5
= 1119 18175
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
imp 18174 18180
imp 18181 89
imp 18182 104
imp 18170 18183
all 18184
all 18185
= 1148 533
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
imp 531 18191
imp 18192 89
= 1148 688
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
imp 687 18198
imp 18199 89
imp 18200 104
imp 18193 18201
all 18202
all 18203
all 18204
spec 701 794 2620
spec 18205 761 18206
spec 18186 435 18207
spec 18155 112 18208
spec 18125 1 18209
mp 18096 18210 2620
mp 2393 18211 2620
subst 18084 112 1 18212 2620
intro 18213
* 6 894
s 18215
= 169 18216
imp 18217 89
all 18218
imp 18219 89
* 1 18216
+ 18221 17
= 1035 18222
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
imp 18220 18227
imp 18228 89
subst 14572 435 5 18069 14633
subst 18229 5 435 18230 2620
mp 2393 18214 18231
subst 18068 435 5 18069 18232
mp 17416 2620 18233
intro 18234
mp 17986 18053 18235
intro 18236
dne 18237
intro 18238
intro 18239
gen 18240
gen 18241
mp 17754 17984 18242
intro 18243
intro 18244
mp 17776 2620 2620
intro 18246
intro 18247
mp 17778 2620 18248
intro 18249
dne 18250
mp 17776 18245 18251
intro 18252
mp 17772 2620 2620
intro 18254
intro 18255
mp 17778 2620 18256
intro 18257
dne 18258
mp 17772 18253 18259
intro 18260
mp 17779 18261 2620
mp 17983 2620 18262
intro 18263
gen 18264
mp 17781 17976 18265
intro 18266
dne 18267
mp 17757 2620 18268
intro 18269
gen 18270
mp 17733 17750 18271
intro 18272
dne 18273
mp 17731 2620 18274
intro 18275
gen 18276
mp 17661 17720 18277
intro 18278
dne 18279
intro 18280
= 25 168
imp 18282 89
all 18283
imp 18284 89
imp 186 108
imp 18285 18286
spec 124 193 17918
spec 18287 17 18288
spec 102 1 2620
mp 102 18289 18290
mp 494 18291 2620
mp 350 18281 18292
intro 18293
intro 18294
gen 18295
mp 17681 17719 18296
mp 17664 17668 18297
intro 18298
intro 18299
intro 18300
gen 18301
gen 18302
gen 18303
gen 18304
mp 735 17651 18305
intro 18306
+ 541 5
= 18308 435
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 687 18313
imp 18314 89
+ 541 17
= 18316 435
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
imp 531 18321
imp 18322 89
= 736 17759
imp 18324 89
all 18325
imp 18326 89
* 17759 1
+ 18328 112
= 18329 583
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
imp 18327 18334
imp 18335 89
= 7 17759
imp 18337 89
all 18338
imp 18339 89
+ 18328 5
= 18341 583
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
imp 18340 18346
imp 18347 89
imp 18348 2848
imp 18336 18349
* 17794 1
+ 18351 17
= 18352 590
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
imp 17798 18357
imp 18358 89
= 7 17794
imp 18360 89
all 18361
imp 18362 89
+ 18351 5
= 18364 590
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
imp 18363 18369
imp 18370 89
imp 18371 104
imp 18359 18372
all 18373
= 658 761
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
imp 657 18379
imp 18380 89
= 375 761
imp 18382 89
all 18383
imp 18384 89
imp 18385 89
imp 373 18386
imp 18387 89
imp 18388 104
imp 18381 18389
all 18390
all 18391
spec 677 127 2620
spec 18392 252 18393
spec 18374 5 18394
spec 18350 1 18395
+ 17764 5
= 583 18397
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
imp 18340 18402
imp 18403 89
imp 18404 18348
* 585 1
+ 18406 5
= 18407 590
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
imp 589 18412
imp 18413 89
imp 599 18414
all 18415
= 761 259
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
imp 257 18421
imp 18422 89
= 389 761
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 257 18428
imp 18429 89
imp 18423 18430
all 18431
all 18432
spec 682 127 2620
spec 18433 112 18434
spec 18416 17 18435
spec 18405 5 18436
mp 540 18437 2620
mp 18323 18396 18438
spec 18405 1 18436
mp 695 18440 2620
mp 18315 18439 18441
intro 18442
intro 18443
gen 18444
gen 18445
gen 18446
gen 18447
gen 18448
mp 702 18307 18449
intro 18450
mp 257 2620 2620
intro 18452
intro 18453
mp 265 2620 18454
intro 18455
dne 18456
mp 257 2620 18457
mp 263 2620 2620
intro 18459
intro 18460
mp 265 2620 18461
intro 18462
dne 18463
spec 18318 1 2620
* 499 5
+ 18466 17
= 18467 1
subst 14637 127 259 2620 14727
= 18467 42
= 541 532
spec 66 253 2620
spec 18471 1 18472
refl 389
law 18474
subst 18470 388 258 18473 18475
subst 18468 259 127 18469 18476
mp 390 18465 18477
intro 18478
mp 18320 2620 18479
intro 18480
gen 18481
mp 262 18464 18482
intro 18483
dne 18484
mp 393 18458 18485
intro 18486
intro 18487
gen 18488
gen 18489
gen 18490
gen 18491
mp 683 18451 18492
intro 18493
imp 644 89
all 18495
+ 639 17
= 640 18497
= 14704 17469
imp 18499 10243
spec 14711 17 14712
spec 18500 639 18501
+ 12071 127
= 18503 1
+ 11191 112
+ 12071 112
= 18505 18506
imp 350 2848
imp 121 18508
spec 214 5 2620
spec 18509 1 18510
= 736 634
imp 18512 89
all 18513
imp 18514 89
+ 1376 112
= 18516 583
+ 11191 127
= 18518 583
imp 18519 204
imp 18517 18520
imp 8602 18521
+ 973 127
= 18523 590
+ 12440 435
= 18525 590
imp 18526 204
imp 18524 18527
imp 8729 18528
all 18529
= 2043 903
imp 18531 89
all 18532
imp 18533 89
+ 939 435
= 18535 761
+ 12302 17
= 18537 761
imp 18538 204
imp 18536 18539
imp 18534 18540
all 18541
all 18542
+ 904 112
= 18544 794
* 903 1
+ 18546 17
= 18547 794
imp 18548 204
imp 18545 18549
imp 9446 18550
all 18551
all 18552
all 18553
= 640 894
= 643 894
imp 18556 204
imp 18555 18557
imp 638 18558
all 18559
all 18560
all 18561
all 18562
spec 652 435 2620
spec 18563 127 18564
spec 18554 17 18565
spec 18543 112 18566
spec 18530 1 18567
spec 18522 5 18568
mp 18515 18569 2620
mp 644 18570 2620
mp 641 18571 2620
mp 108 18511 18572
= 18503 583
= 18505 583
imp 18575 350
imp 18574 18576
imp 9139 18577
+ 973 435
= 18579 590
+ 12440 127
= 18581 590
imp 18582 204
imp 18580 18583
imp 9220 18584
all 18585
+ 939 583
= 18587 761
imp 18588 18539
imp 9344 18589
all 18590
all 18591
spec 18554 112 18565
spec 18592 17 18593
spec 18586 5 18594
spec 18578 1 18595
mp 638 18596 2620
mp 641 18597 2620
mp 644 18598 2620
mp 204 18573 18599
subst 2847 5 1 18600 3139
subst 8239 1 5 18601 8241
refl 18497
law 18603
subst 18507 5 1 18602 18604
= 1 18516
refl 643
law 18607
subst 18606 643 435 2620 18608
subst 14621 643 18497 18605 18609
subst 18504 435 18497 18610 2620
mp 18498 18502 18611
mp 8963 2620 18612
intro 18613
gen 18614
mp 18496 2620 18615
intro 18616
dne 18617
mp 37 2620 18618
intro 18619
gen 18620
mp 661 2620 18621
intro 18622
dne 18623
intro 18624
mp 669 2620 2620
intro 18626
intro 18627
mp 671 2620 18628
intro 18629
dne 18630
mp 669 18625 18631
intro 18632
mp 373 2620 2620
intro 18634
intro 18635
mp 671 2620 18636
intro 18637
dne 18638
mp 373 18633 18639
intro 18640
mp 672 18641 2620
intro 18642
mp 662 2620 2620
intro 18644
intro 18645
mp 664 2620 18646
intro 18647
dne 18648
mp 662 18643 18649
intro 18650
mp 657 2620 2620
intro 18652
intro 18653
mp 664 2620 18654
intro 18655
dne 18656
mp 657 18651 18657
intro 18658
mp 665 18659 2620
intro 18660
intro 18661
gen 18662
gen 18663
gen 18664
gen 18665
mp 678 18494 18666
intro 18667
s 18503
+ 18669 1
= 18670 18503
imp 18671 89
all 18672
imp 18673 89
spec 181 640 2620
+ 18516 1
= 18676 18503
imp 18677 89
all 18678
imp 18679 89
= 18670 18516
imp 18681 89
all 18682
imp 18683 89
+ 12074 435
s 18685
+ 18686 1
+ 12070 127
= 18687 18688
imp 18689 89
all 18690
imp 18691 89
+ 18688 1
= 18693 5
imp 18694 89
all 18695
imp 18696 89
= 18687 5
imp 18698 89
all 18699
imp 18700 89
imp 18697 18701
imp 18692 18702
+ 5767 583
s 18704
+ 18705 1
= 18706 17
imp 18707 89
all 18708
imp 18709 89
= 18706 5
imp 18711 89
all 18712
imp 18713 89
imp 108 18714
imp 18710 18715
all 18716
s 640
spec 125 18718 2620
spec 18717 643 18719
spec 18703 640 18720
+ 12071 634
+ 18722 1
= 18723 18516
imp 18724 89
all 18725
imp 18726 89
= 18670 18722
imp 18728 89
all 18729
imp 18730 89
+ 12074 844
= 18687 18732
imp 18733 89
all 18734
imp 18735 89
+ 18732 1
= 18737 5
imp 18738 89
all 18739
imp 18740 89
imp 18741 18701
imp 18736 18742
+ 639 632
spec 18717 18744 18719
spec 18743 643 18745
+ 12071 632
+ 18747 1
= 18748 18722
imp 18749 89
all 18750
imp 18751 89
= 18670 18747
imp 18753 89
all 18754
imp 18755 89
+ 12074 634
= 18687 18757
imp 18758 89
all 18759
imp 18760 89
+ 18757 1
= 18762 5
imp 18763 89
all 18764
imp 18765 89
imp 18766 18701
imp 18761 18767
+ 639 369
spec 18717 18769 18719
spec 18768 18744 18770
= 18718 18769
= 18669 1
imp 18773 18701
spec 110 18718 2620
spec 18774 18769 18775
= 1 18747
addS 639 112
law 18778
refl 18769
law 18780
subst 18777 18769 18718 18779 18781
mp 18772 18776 18782
mp 18756 18771 18783
+ 12071 1
= 18785 12071
imp 18786 89
all 18787
imp 18788 89
+ 12074 1
= 18790 12074
imp 18791 89
all 18792
imp 18793 89
+ 12074 5
= 18762 18795
imp 18796 89
all 18797
imp 18798 89
imp 8979 18799
imp 18794 18800
+ 5767 1
= 18802 5767
imp 18803 89
all 18804
imp 18805 89
+ 5767 17
+ 18807 1
+ 5767 5
= 18808 18809
imp 18810 89
all 18811
imp 18812 89
imp 108 18813
imp 18806 18814
all 18815
+ 5965 1
= 18817 112
imp 18818 89
all 18819
imp 18820 89
+ 5965 17
+ 18822 1
= 18823 135
imp 18824 89
all 18825
imp 18826 89
imp 108 18827
imp 18821 18828
all 18829
all 18830
spec 144 639 2620
spec 18831 639 18832
spec 18816 369 18833
spec 18801 632 18834
spec 92 639 2620
mp 18789 18835 18836
mp 638 18837 2620
mp 18752 18784 18838
mp 18731 18746 18839
+ 1376 1
= 18841 18516
imp 18842 89
all 18843
imp 18844 89
= 18723 1376
imp 18846 89
all 18847
imp 18848 89
= 18737 12070
imp 18850 89
all 18851
imp 18852 89
+ 12070 1
= 18854 5
imp 18855 89
all 18856
imp 18857 89
imp 18858 18741
imp 18853 18859
+ 5767 938
+ 18861 1
= 18862 17
imp 18863 89
all 18864
imp 18865 89
= 18862 5
imp 18867 89
all 18868
imp 18869 89
imp 108 18870
imp 18866 18871
all 18872
spec 125 18744 2620
spec 18873 642 18874
spec 18860 643 18875
* 634 168
+ 18877 1
= 18878 1376
imp 18879 89
all 18880
imp 18881 89
= 18723 18877
imp 18883 89
all 18884
imp 18885 89
* 844 369
= 18737 18887
imp 18888 89
all 18889
imp 18890 89
+ 18887 1
= 18892 5
imp 18893 89
all 18894
imp 18895 89
imp 18896 18741
imp 18891 18897
* 632 6
spec 18873 18899 18874
spec 18898 642 18900
= 18744 18899
= 18722 1
imp 18903 18741
spec 110 18744 2620
spec 18904 18899 18905
= 1 18877
mulS 632 5
law 18908
refl 18899
law 18910
subst 18907 18899 18744 18909 18911
mp 18902 18906 18912
mp 18886 18901 18913
= 18892 973
imp 18915 89
all 18916
imp 18917 89
imp 15251 18918
imp 15414 18919
= 1097 938
imp 18921 89
all 18922
imp 18923 89
+ 11194 1
= 18925 939
imp 18926 89
all 18927
imp 18928 89
imp 108 18929
imp 18924 18930
all 18931
* 903 17
+ 18933 1
= 18934 148
imp 18935 89
all 18936
imp 18937 89
imp 108 18938
imp 8761 18939
all 18940
all 18941
spec 157 632 2620
spec 18942 632 18943
spec 18932 6 18944
spec 18920 1 18945
mp 15410 18946 15448
mp 186 18947 2620
mp 18882 18914 18948
mp 18849 18876 18949
= 643 643
spec 18843 17 2620
mp 18951 18952 18608
intro 18953
mp 18845 18950 18954
mp 18727 18840 18955
mp 18684 18721 18956
= 643 640
= 18516 1
imp 18959 18697
spec 110 643 2620
spec 18960 640 18961
= 1 18503
refl 640
law 18964
subst 18963 640 435 2620 18965
subst 18959 435 640 18966 2620
mp 18958 18962 18967
mp 18680 18957 18968
mp 18674 18675 18969
intro 18970
mp 186 18971 15646
intro 18972
dne 18973
intro 18974
intro 18975
intro 18976
gen 18977
gen 18978
gen 18979
gen 18980
gen 18981
gen 18982
mp 653 18668 18983
intro 18984
imp 8239 89
spec 210 1 2620
spec 209 5 18987
imp 358 350
spec 206 5 2620
spec 18989 1 18990
mp 200 18991 2620
mp 204 18988 18992
imp 2848 121
spec 110 5 2620
spec 18994 1 18995
subst 8239 1 5 2620 8241
mp 104 18996 18997
mp 108 2620 18998
intro 18999
mp 18986 18993 19000
intro 19001
gen 19002
gen 19003
mp 631 18985 19004
intro 19005
+ 5 258
= 19007 127
spec 8298 258 2620
* 5 499
+ 17 19010
= 19011 1
= 25 42
spec 15 5 2620
spec 19013 258 19014
subst 19012 259 127 18469 19015
mp 19008 19009 19016
intro 19017
mp 8300 2620 19018
intro 19019
gen 19020
mp 262 18464 19021
intro 19022
dne 19023
intro 19024
gen 19025
gen 19026
gen 19027
gen 19028
mp 628 19006 19029
intro 19030
* 6 435
s 19032
* 19033 1
* 17759 17
s 19035
= 19034 19036
imp 19037 89
all 19038
imp 19039 89
imp 9746 19040
all 19041
imp 19042 89
all 19043
imp 204 439
imp 315 19045
all 19046
* 6 583
s 19048
* 19049 1
* 16411 17
s 19051
= 19050 19052
imp 19053 89
all 19054
imp 19055 89
imp 494 19056
all 19057
imp 19058 89
all 19059
imp 19060 89
imp 19047 19061
imp 430 19062
spec 513 17 2620
spec 19063 5 19064
mp 564 19065 2620
mp 571 19066 2620
+ 17764 112
= 5 19068
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
imp 18327 19073
imp 19074 89
imp 770 17416
imp 754 19076
all 19077
all 19078
imp 19079 89
imp 19075 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
s 18466
* 498 435
+ 19087 17
* 19086 19088
+ 435 19089
= 19090 533
imp 19091 89
all 19092
imp 19093 89
imp 19094 89
imp 531 19095
imp 19096 89
* 17794 112
s 19098
* 17793 590
+ 19100 127
* 19099 19101
+ 590 19102
= 19103 592
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
imp 589 19108
imp 19109 89
imp 599 19110
imp 582 19111
all 19112
all 19113
imp 19114 89
imp 19097 19115
imp 19116 89
s 388
* 252 127
+ 19119 5
* 19118 19120
+ 127 19121
spec 19083 19122 2620
= 25 498
imp 19124 89
all 19125
imp 19126 89
imp 121 16634
spec 175 5 2620
spec 19128 252 19129
= 128 498
imp 19131 89
all 19132
imp 19133 89
imp 17216 121
imp 7162 19135
= 128 17
imp 19137 89
all 19138
imp 19139 89
imp 108 706
imp 19140 19141
all 19142
spec 125 5 2620
spec 19143 112 19144
spec 19136 252 19145
mp 2422 19146 2620
+ 6046 1
= 19148 498
imp 19149 89
all 19150
imp 19151 89
= 128 6046
imp 19153 89
all 19154
imp 19155 89
= 6029 6049
imp 19157 89
all 19158
imp 19159 89
+ 6049 1
= 19161 5
imp 19162 89
all 19163
imp 19164 89
imp 19165 17216
imp 19160 19166
= 1104 17
imp 19168 89
all 19169
imp 19170 89
imp 108 17223
imp 19171 19172
all 19173
spec 125 112 2620
spec 19174 12099 19175
spec 19167 252 19176
= 112 12099
imp 10305 17216
spec 110 112 2620
spec 19179 12099 19180
= 1 6046
spec 56 112 2620
refl 12099
law 19184
subst 19182 12099 112 19183 19185
mp 19178 19181 19186
mp 19156 19177 19187
= 19161 639
imp 19189 89
all 19190
imp 19191 89
imp 17216 19192
imp 11055 19193
= 302 634
imp 19195 89
all 19196
imp 19197 89
+ 12096 1
= 19199 1376
imp 19200 89
all 19201
imp 19202 89
imp 108 19203
imp 19198 19204
all 19205
= 19199 148
imp 19207 89
all 19208
imp 19209 89
imp 108 19210
imp 564 19211
all 19212
all 19213
spec 157 51 2620
spec 19214 168 19215
spec 19206 112 19216
spec 19194 112 19217
mp 7061 19218 11064
spec 92 112 2620
mp 9579 19219 19220
mp 19152 19188 19221
mp 19134 19147 19222
mp 19127 19130 19223
mp 531 2620 19224
* 1 19120
+ 19226 127
* 19227 253
+ 19228 5
= 19122 19229
spec 19092 19227 2620
s 541
* 19232 19088
+ 435 19233
* 1 19088
+ 19235 435
* 19236 499
+ 19237 17
= 19234 19238
s 18328
* 17758 583
+ 19241 5
* 19240 19242
+ 583 19243
* 1 19242
+ 19245 583
* 19246 17759
+ 19247 5
= 19244 19248
all 19249
s 18351
* 17793 17
+ 19252 5
* 19251 19253
+ 17 19254
* 1 19253
+ 19256 17
* 19257 17794
+ 19258 5
= 19255 19259
all 19260
all 19261
spec 526 252 2620
spec 19262 127 19263
spec 19250 5 19264
spec 19239 1 19265
mp 19230 19231 19266
intro 19267
mp 19094 19225 19268
intro 19269
mp 19097 2620 19270
= 18406 19102
imp 19272 89
all 19273
imp 19274 89
* 16958 1
= 19276 5
imp 19277 89
all 19278
imp 19279 89
+ 761 5
= 19281 16995
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
imp 16994 19286
imp 19287 89
imp 19280 19288
imp 17002 19289
+ 19241 112
* 19036 19291
= 169 17004
imp 19293 89
all 19294
imp 19295 89
+ 17009 17
= 794 19297
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
imp 19296 19302
imp 19303 89
* 17004 1
= 19305 5
imp 19306 89
all 19307
imp 19308 89
+ 794 5
= 19310 19297
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
imp 19296 19315
imp 19316 89
imp 19309 19317
imp 19304 19318
all 19319
= 169 17543
imp 19321 89
all 19322
imp 19323 89
+ 17548 17
= 894 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19324 19330
imp 19331 89
* 17543 1
= 19333 5
imp 19334 89
all 19335
imp 19336 89
+ 894 5
= 19338 19325
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
imp 19324 19343
imp 19344 89
imp 19337 19345
imp 19332 19346
all 19347
all 19348
= 1035 533
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 531 19354
imp 19355 89
+ 1035 5
= 19357 533
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
imp 531 19362
imp 19363 89
imp 545 19364
imp 19356 19365
all 19366
all 19367
all 19368
spec 559 583 2620
spec 19369 435 19370
spec 19349 5 19371
spec 19320 1 19372
spec 19290 19292 19373
mp 599 19374 2620
= 18406 19099
imp 19376 89
all 19377
imp 19378 89
* 844 590
s 19380
* 19381 127
s 19382
= 19276 19383
imp 19384 89
all 19385
imp 19386 89
* 19383 5
= 19276 19388
imp 19389 89
all 19390
imp 19391 89
imp 19387 19392
= 19305 17
imp 19394 89
all 19395
imp 19396 89
= 19305 69
imp 19398 89
all 19399
imp 19400 89
imp 19397 19401
all 19402
spec 335 19033 2620
spec 19403 19036 19404
spec 19393 19291 19405
= 7 583
imp 19407 89
all 19408
imp 19409 89
* 6 590
s 19411
* 19412 1
= 19413 19383
imp 19414 89
all 19415
imp 19416 89
imp 19410 19417
spec 19418 5 2620
mp 582 19419 2620
mp 19379 19406 19420
mp 19275 19375 19421
intro 19422
intro 19423
gen 19424
gen 19425
mp 19114 19271 19426
intro 19427
mp 19117 19123 19428
intro 19429
mp 19085 2620 19430
intro 19431
gen 19432
mp 19044 19067 19433
intro 19434
dne 19435
intro 19436
intro 19437
intro 19438
gen 19439
gen 19440
gen 19441
gen 19442
mp 623 19031 19443
intro 19444
mp 531 2620 2620
intro 19446
intro 19447
mp 539 2620 19448
intro 19449
dne 19450
mp 531 2620 19451
mp 537 2620 2620
intro 19453
intro 19454
mp 539 2620 19455
intro 19456
dne 19457
+ 583 17
= 19459 19068
imp 19460 89
all 19461
imp 19462 89
= 18328 17
imp 19464 89
all 19465
+ 17799 127
= 1467 19467
imp 19468 89
all 19469
imp 19470 89
* 8 17759
+ 19472 112
= 19459 19473
spec 19469 8 2620
* 18 17794
+ 19476 127
= 17469 19477
* 5 17759
+ 19479 112
subst 14459 583 19480 2620 14568
* 17 17794
+ 19482 127
+ 19483 1
= 19484 19477
* 17794 5
= 1 19486
refl 18328
law 19488
subst 19487 18328 17 2620 19489
subst 5768 17 18328 19490 5959
+ 19483 19486
= 19492 1
* 1 12684
+ 10327 112
+ 12685 19495
+ 5 19496
+ 6079 19497
+ 19494 19498
+ 1 19499
= 1 19477
= 19477 1
+ 12685 10327
+ 5 19503
+ 6079 19504
+ 19494 19505
+ 1 19506
+ 19507 112
+ 12704 10329
+ 17 19509
+ 10891 19510
+ 13852 19511
+ 5 19512
+ 19513 127
= 19514 1
+ 19506 112
+ 1 19516
+ 19512 127
+ 5 19518
= 19519 8
= 19518 1
+ 19505 112
+ 19494 19522
+ 19511 127
+ 13852 19524
+ 13852 1
= 19525 19526
= 19524 1
+ 19504 112
+ 6079 19529
+ 19510 127
+ 10891 19531
+ 10891 1
= 19532 19533
= 19531 1
+ 19503 112
+ 5 19536
+ 19509 127
+ 17 19538
= 19539 25
+ 19509 1
+ 10329 1
+ 12704 19542
= 19541 19543
+ 12837 5
+ 19545 1
+ 12837 8
= 19546 19547
all 19548
spec 23 12685 2620
spec 19549 10327 19550
spec 19544 112 19551
refl 19537
law 19553
subst 19540 19536 19496 19552 19554
+ 19510 1
+ 17 19541
= 19556 19557
+ 112 8
= 159 19559
all 19560
spec 23 5 2620
spec 19561 19503 19562
spec 19558 112 19563
subst 19535 19537 19497 19555 19564
refl 19530
law 19566
subst 19534 19529 19497 19565 19567
+ 19511 1
+ 10891 19556
= 19569 19570
+ 10893 5
+ 19572 1
+ 10893 8
= 19573 19574
all 19575
spec 23 6079 2620
spec 19576 19504 19577
spec 19571 112 19578
subst 19528 19530 19498 19568 19579
refl 19523
law 19581
subst 19527 19522 19498 19580 19582
+ 19512 1
+ 13852 19569
= 19584 19585
+ 13859 5
+ 19587 1
+ 13859 8
= 19588 19589
all 19590
spec 23 19494 2620
spec 19591 19505 19592
spec 19586 112 19593
subst 19521 19523 19499 19583 19594
refl 19517
law 19596
subst 19520 19516 19499 19595 19597
+ 19513 1
+ 5 19584
= 19599 19600
spec 23 1 2620
spec 22 19506 19602
spec 19601 112 19603
subst 19515 19517 19500 19598 19604
= 19477 14704
= 19476 1
+ 12684 435
+ 51 19608
* 13 19609
+ 5 17
+ 12676 583
+ 51 19612
* 19611 19613
= 19614 1
+ 19494 6079
+ 1 19616
+ 19617 19504
+ 13852 10891
+ 5 19619
+ 19620 19510
= 19621 1
+ 19616 19504
+ 1 19623
+ 19619 19510
+ 5 19625
= 19626 8
+ 19619 1
+ 13852 19533
= 19628 19629
spec 19591 6079 19592
spec 19630 19504 19631
refl 19624
law 19633
subst 19627 19623 19506 19632 19634
+ 19620 1
+ 5 19628
= 19636 19637
spec 22 19616 19602
spec 19638 19504 19639
subst 19622 19624 19507 19635 19640
* 1 19609
* 5 19609
+ 19642 19643
* 5 19613
* 17 19613
+ 19645 19646
= 19647 1
+ 19617 19643
+ 19620 19646
= 19650 19636
= 19646 1
* 5 19608
+ 10221 19653
* 17 51
* 17 19612
+ 19655 19656
= 19657 1
+ 5 19653
+ 17 19656
= 19660 25
+ 12676 1
* 17 19662
+ 12704 70
= 19663 19664
spec 13800 12684 13801
spec 19665 435 19666
refl 19659
law 19668
subst 19661 19653 19503 19667 19669
+ 1 19656
= 19657 19671
spec 53 5 2620
refl 19654
law 19674
subst 19672 10221 5 19673 19675
subst 19658 19659 19504 19670 19676
* 17 302
+ 19655 70
= 19678 19679
spec 13800 51 13801
spec 19680 19608 19681
subst 19652 19654 19504 19677 19682
refl 19649
law 19684
subst 19651 19643 19504 19683 19685
+ 1 19646
= 19647 19687
= 19645 1
* 1 19608
+ 52 19690
* 5 19612
+ 10221 19692
= 19693 1
+ 1 19690
+ 5 19692
= 19696 8
* 5 19662
+ 13852 59
= 19698 19699
spec 74 1 2620
spec 73 12684 19701
spec 19700 435 19702
refl 19695
law 19704
subst 19697 19690 19616 19703 19705
+ 1 19692
= 19693 19707
refl 19691
law 19709
subst 19708 52 1 10224 19710
subst 19694 19695 19617 19706 19711
* 5 302
+ 10221 59
= 19713 19714
spec 73 51 19701
spec 19715 19608 19716
subst 19689 19691 19617 19712 19717
refl 19644
law 19719
subst 19688 19642 19617 19718 19720
subst 19648 19649 19618 19686 19721
* 19611 1
+ 59 70
= 19723 19724
spec 80 1 2620
spec 79 5 19726
spec 19725 19609 19727
subst 19615 19644 19618 19722 19728
subst 19615 19618 19507 19641 19729
* 13 17759
* 19611 17794
= 19732 19723
= 17794 1
+ 19608 51
+ 19612 51
= 19736 1
+ 12684 11925
+ 12676 302
+ 51 19662
= 19739 19740
+ 5961 8
+ 5961 1
+ 5 19743
= 19742 19744
all 19745
spec 34 12684 2620
spec 19746 51 19747
spec 19741 435 19748
+ 12684 2529
+ 12676 6249
= 19751 19662
refl 19750
law 19753
subst 19752 2529 11925 11954 19754
+ 19612 1
+ 12676 1104
= 19756 19757
+ 5961 5
+ 19759 1
= 19760 19742
all 19761
spec 23 12684 2620
spec 19762 435 19763
spec 19758 51 19764
subst 19737 19750 19738 19755 19765
subst 19737 19738 19609 19749 19766
s 19608
= 1 19736
+ 19608 0
s 19770
+ 19612 0
s 19772
= 19773 193
add0 19608
law 19775
refl 19771
law 19777
subst 19774 19770 19608 19776 19778
addS 19608 0
law 19780
subst 19737 19771 19768 19779 19781
refl 19735
law 19783
subst 19769 19735 19768 19782 19784
= 17794 193
= 17793 1
* 6957 435
* 11925 583
= 19789 1
+ 435 12684
spec 7788 12684 7789
+ 6049 12684
* 51 583
+ 19794 12676
+ 1 12676
= 19795 19796
spec 56 435 2620
refl 19793
law 19799
subst 19797 6049 435 19798 19800
= 13807 13809
spec 6074 127 6075
spec 19802 435 19803
subst 19790 19793 19791 19801 19804
subst 19790 19791 19608 19792 19805
= 17793 3207
= 634 1
spec 14259 51 14260
= 1 2529
= 2529 1
s 10082
= 11958 193
add0 127
law 19814
refl 19812
law 19816
subst 19813 10082 127 19815 19817
addS 127 0
law 19819
subst 19811 19812 632 19818 19820
refl 6333
law 19822
subst 19810 6333 632 19821 19823
subst 19808 6333 6957 19809 19824
refl 17758
law 19826
subst 19807 632 6957 19825 19827
subst 19787 19788 19608 19806 19828
refl 17759
law 19830
subst 19786 17758 19608 19829 19831
subst 19734 19768 19735 19785 19832
subst 19734 19735 19609 19767 19833
refl 19731
law 19835
subst 19733 17759 19609 19834 19836
= 19476 17799
spec 19013 1 19014
refl 19472
law 19840
subst 19838 8 13 19839 19841
subst 19607 19731 19610 19837 19842
subst 19607 19610 19507 19730 19843
refl 19473
law 19845
subst 19606 19472 19507 19844 19846
subst 19502 19508 19500 19605 19847
subst 19501 19473 19500 19848 19846
+ 19497 19617
+ 10329 127
+ 12704 19851
+ 17 19852
+ 19853 19620
= 19854 1
+ 6079 19496
+ 19494 19856
+ 1 19857
+ 5 19858
+ 10891 19852
+ 13852 19860
+ 5 19861
+ 17 19862
= 19863 1
+ 5 19857
+ 1 19865
+ 17 19861
+ 5 19867
= 19868 8
= 19867 1
+ 5 19856
+ 19494 19871
+ 17 19860
+ 13852 19873
= 19874 19526
+ 17 19533
+ 10891 25
= 19876 19877
+ 5 113
= 19559 19879
all 19880
spec 34 5 2620
spec 19881 6079 19882
spec 19878 19496 19883
refl 19872
law 19885
subst 19875 19871 19498 19884 19886
+ 17 19526
+ 13852 25
= 19888 19889
spec 19881 19494 19882
spec 19890 19856 19891
subst 19870 19872 19499 19887 19892
refl 19866
law 19894
subst 19869 19865 19499 19893 19895
spec 19881 1 19882
spec 32 19857 19897
subst 19864 19866 19500 19896 19898
+ 19496 19617
+ 5 19900
+ 19852 19620
+ 17 19902
= 19903 25
= 19902 1
+ 6079 19495
+ 19494 19906
+ 1 19907
+ 12685 19908
+ 10891 19851
+ 13852 19910
+ 5 19911
+ 12704 19912
= 19913 1
+ 12685 19907
+ 1 19915
+ 12704 19911
+ 5 19917
= 19918 8
= 19917 1
+ 12685 19906
+ 19494 19921
+ 12704 19910
+ 13852 19923
= 19924 19526
+ 12704 19533
+ 12704 1
+ 10891 19927
= 19926 19928
+ 12837 1
+ 5 19930
= 19547 19931
all 19932
spec 34 12685 2620
spec 19933 6079 19934
spec 19929 19495 19935
refl 19922
law 19937
subst 19925 19921 19856 19936 19938
+ 12704 19526
+ 13852 19927
= 19940 19941
spec 19933 19494 19934
spec 19942 19906 19943
subst 19920 19922 19857 19939 19944
refl 19916
law 19946
subst 19919 19915 19857 19945 19947
+ 12704 8
+ 5 19927
= 19949 19950
spec 19933 1 19934
spec 19951 19907 19952
subst 19914 19916 19858 19948 19953
+ 19495 19617
+ 12685 19955
+ 19851 19620
+ 12704 19957
= 19958 19927
= 19957 1
+ 6079 112
+ 19494 19961
+ 1 19962
+ 10327 19963
+ 10891 127
+ 13852 19965
+ 5 19966
+ 10329 19967
= 19968 1
+ 10327 19962
+ 1 19970
+ 10329 19966
+ 5 19972
= 19973 8
= 19972 1
+ 10327 19961
+ 19494 19976
+ 10329 19965
+ 13852 19978
= 19979 19526
+ 10329 19533
+ 10891 19542
= 19981 19982
+ 3232 8
+ 5 12194
= 19984 19985
all 19986
spec 34 10327 2620
spec 19987 6079 19988
spec 19983 112 19989
refl 19977
law 19991
subst 19980 19976 19906 19990 19992
+ 10329 19526
+ 13852 19542
= 19994 19995
spec 19987 19494 19988
spec 19996 19961 19997
subst 19975 19977 19907 19993 19998
refl 19971
law 20000
subst 19974 19970 19907 19999 20001
+ 10329 8
+ 5 19542
= 20003 20004
spec 19987 1 19988
spec 20005 19962 20006
subst 19969 19971 19908 20002 20007
+ 112 19617
+ 10327 20009
+ 127 19620
+ 10329 20011
= 20012 19542
= 20011 1
+ 112 19616
+ 1 20015
+ 127 19619
+ 5 20017
= 20018 8
= 20017 1
+ 112 6079
+ 19494 20021
+ 127 10891
+ 13852 20023
= 20024 19526
= 128 14704
spec 15 112 2620
spec 20026 6079 20027
refl 20022
law 20029
subst 20025 20021 19961 20028 20030
+ 127 19526
+ 13852 128
= 20032 20033
+ 435 8
+ 5 6029
= 20035 20036
all 20037
spec 34 112 2620
spec 20038 19494 20039
spec 20034 6079 20040
subst 20020 20022 19962 20031 20041
refl 20016
law 20043
subst 20019 20015 19962 20042 20044
+ 5 128
= 12221 20046
spec 20038 1 20039
spec 20047 19616 20048
subst 20014 20016 19963 20045 20049
refl 20010
law 20051
subst 20013 20009 19963 20050 20052
+ 19851 1
+ 10329 128
= 20054 20055
+ 3232 5
+ 20057 1
= 20058 19984
all 20059
spec 23 10327 2620
spec 20060 112 20061
spec 20056 19617 20062
subst 19960 20010 19964 20053 20063
subst 19960 19964 19908 20008 20064
refl 19956
law 20066
subst 19959 19955 19908 20065 20067
+ 19852 1
+ 12704 20054
= 20069 20070
spec 19549 19495 19550
spec 20071 19617 20072
subst 19905 19956 19909 20068 20073
subst 19905 19909 19858 19954 20074
refl 19901
law 20076
subst 19904 19900 19858 20075 20077
+ 19853 1
+ 17 20069
= 20079 20080
spec 19561 19496 19562
spec 20081 19617 20082
subst 19855 19901 19859 20078 20083
subst 19855 19859 19500 19899 20084
+ 19497 18328
+ 19853 19486
= 20087 20079
= 19486 1
* 19609 1
* 19613 5
= 20091 1
* 19608 1
+ 55 20093
* 19612 5
+ 233 20095
= 20096 1
+ 1 20093
+ 5 20095
= 20099 8
= 20095 1
* 12684 1
+ 20102 6008
* 12676 5
+ 20104 5989
= 20105 1
+ 19494 6008
+ 13852 5989
= 20108 19526
refl 20107
law 20110
subst 20109 6008 6079 13197 20111
= 20105 13816
= 20104 1
* 127 6079
* 435 10891
= 20116 1
* 3299 435
* 10327 1
* 5 6008
= 20119 20120
spec 85 127 8083
spec 20121 435 20122
* 3245 435
* 2841 583
= 20125 3207
= 6008 6079
spec 66 127 2620
spec 20127 1 20128
refl 20124
law 20130
subst 20126 3245 3299 20129 20131
= 1 20125
spec 5993 1 5994
spec 3171 435 20134
subst 20133 20124 20115 20135 20131
subst 20117 20124 20118 20132 20136
subst 20117 20118 19494 20123 20137
* 127 6008
* 435 5989
= 20140 6008
refl 20139
law 20142
subst 20141 6008 6079 13197 20143
spec 14024 1 14025
subst 20114 20139 20115 20144 20145
subst 20114 20115 19494 20138 20146
refl 20103
law 20148
subst 20113 20102 19494 20147 20149
subst 20106 20107 19616 20112 20150
* 19612 1
+ 14022 2843
= 20152 20153
* 19759 1
+ 14048 59
= 20155 20156
all 20157
spec 80 12684 2620
spec 20158 435 20159
spec 20154 1 20160
subst 20101 20103 19616 20151 20161
refl 20098
law 20163
subst 20100 20093 19616 20162 20164
+ 1 20095
= 20096 20166
refl 20094
law 20168
subst 20167 55 1 13818 20169
subst 20097 20098 19617 20165 20170
* 19613 1
+ 55 20152
= 20172 20173
spec 6074 19608 6075
spec 20174 1 20175
subst 20092 20094 19617 20171 20176
= 19486 64
subst 20178 17759 19609 19834 19489
subst 20089 20090 19617 20177 20179
refl 20086
law 20181
subst 20088 18328 19617 20180 20182
+ 1 19486
= 19492 20184
= 19483 1
= 19483 14704
= 19482 1
= 19482 70
refl 19479
law 20190
subst 20189 17759 19609 19834 20191
subst 20188 19643 19504 19683 20192
refl 19480
law 20194
subst 20187 19479 19504 20193 20195
subst 20186 19529 19497 19565 20196
+ 19480 18328
refl 20198
law 20199
subst 20185 19480 19497 20197 20200
subst 19493 20086 19850 20183 20201
subst 19493 19850 19500 20085 20202
subst 19493 19500 19473 19849 20203
subst 19485 18328 17 19491 20204
subst 19478 19480 583 19481 20205
mp 19474 19475 20206
intro 20207
mp 19471 2620 20208
intro 20209
gen 20210
mp 19466 2620 20211
intro 20212
dne 20213
mp 19463 2620 20214
intro 20215
gen 20216
mp 536 19458 20217
intro 20218
dne 20219
mp 550 19452 20220
intro 20221
intro 20222
intro 20223
gen 20224
gen 20225
gen 20226
gen 20227
gen 20228
mp 560 19445 20229
intro 20230
+ 2126 17
* 737 20232
+ 112 20233
= 20234 1
* 1 10315
* 112 112
* 17 20237
* 1 20238
+ 17 10315
+ 5 20240
+ 20239 20241
+ 20236 20242
+ 8076 20243
+ 64 20244
* 5 20232
+ 20246 112
* 20247 632
+ 20248 17
= 1 20249
= 20249 1
+ 20239 20240
+ 20236 20252
+ 8076 20253
+ 64 20254
+ 20255 5
* 112 127
* 5 20257
* 127 127
* 112 20259
* 5 20260
+ 112 20257
+ 20261 20262
+ 20258 20263
+ 12715 20264
+ 7799 20265
+ 20266 17
= 20267 1
+ 20254 5
+ 64 20269
+ 20265 17
+ 7799 20271
= 20272 13390
= 20271 1
+ 20253 5
+ 8076 20275
+ 20264 17
+ 12715 20277
= 20278 12742
= 20277 1
+ 20252 5
+ 20236 20281
+ 20263 17
+ 20258 20283
+ 20258 1
= 20284 20285
= 20283 1
+ 20240 5
+ 20239 20288
+ 20262 17
+ 20261 20290
+ 20261 1
= 20291 20292
= 20290 1
+ 5 10315
+ 17 20295
+ 112 25
+ 17 113
= 20297 20298
all 20047
spec 34 17 2620
spec 20300 5 20301
spec 20299 10315 20302
+ 17 13368
+ 20257 17
+ 112 20305
= 20306 113
+ 20257 1
+ 1 20257
= 20308 20309
spec 15 10315 2620
spec 20310 5 20311
refl 20304
law 20313
subst 20307 13368 20295 20312 20314
+ 20262 1
+ 112 20308
= 20316 20317
spec 12223 10315 12224
spec 20318 5 20319
subst 20294 20304 20296 20315 20320
subst 20294 20296 20241 20303 20321
refl 20289
law 20323
subst 20293 20288 20241 20322 20324
+ 20263 1
+ 20261 20316
= 20326 20327
* 435 435
* 127 20329
* 17 20330
+ 20331 5
+ 20332 1
+ 20331 8
= 20333 20334
all 20335
spec 23 20239 2620
spec 20336 20240 20337
spec 20328 5 20338
subst 20287 20289 20242 20325 20339
refl 20282
law 20341
subst 20286 20281 20242 20340 20342
+ 20264 1
+ 20258 20326
= 20344 20345
* 17 12684
+ 20347 5
+ 20348 1
+ 20347 8
= 20349 20350
all 20351
spec 23 20236 2620
spec 20352 20252 20353
spec 20346 5 20354
subst 20280 20282 20243 20343 20355
refl 20276
law 20357
subst 20279 20275 20243 20356 20358
+ 20265 1
+ 12715 20344
= 20360 20361
spec 13116 20253 13117
spec 20362 5 20363
subst 20274 20276 20244 20359 20364
refl 20270
law 20366
subst 20273 20269 20244 20365 20367
+ 20266 1
+ 7799 20360
= 20369 20370
spec 14279 20254 14280
spec 20371 5 20372
subst 20268 20270 20245 20368 20373
= 20249 42
= 20248 1
+ 20236 17
+ 64 20377
* 20378 2456
+ 20258 112
+ 7799 20380
* 20381 6957
= 20382 1
+ 64 8076
+ 20384 20253
+ 7799 12715
+ 20386 1
+ 7799 12742
= 20387 20388
spec 14279 8076 14280
spec 20389 20253 20390
* 64 2456
* 20377 2456
+ 20392 20393
* 7799 6957
* 20380 6957
+ 20395 20396
= 20397 1
+ 20384 20393
+ 20386 20396
= 20400 20387
= 20396 1
+ 20236 20239
+ 20403 20240
+ 20258 20261
+ 20405 1
+ 20258 20292
= 20406 20407
spec 20352 20239 20353
spec 20408 20240 20409
* 20236 2456
* 17 2456
+ 20411 20412
* 20258 6957
* 112 6957
+ 20414 20415
= 20416 1
+ 20403 20412
+ 20405 20415
= 20419 20406
= 20415 1
+ 19655 10315
* 112 51
+ 20423 20257
= 20424 20309
spec 53 17 2620
refl 20422
law 20427
subst 20425 19655 17 20426 20428
* 112 302
+ 20423 324
= 20430 20431
* 127 8
* 127 5
+ 20434 3245
= 20433 20435
all 20436
spec 74 17 2620
spec 20437 51 20438
spec 20432 112 20439
subst 20421 20422 20240 20429 20440
refl 20418
law 20442
subst 20420 20412 20240 20441 20443
+ 1 20415
= 20416 20445
= 20414 1
* 20236 51
* 20236 112
+ 20448 20449
* 20258 51
* 20258 127
+ 20451 20452
= 20453 1
+ 20236 20449
+ 20258 20452
= 20456 20285
= 20452 1
* 10315 112
* 1 20459
* 20257 127
* 5 20461
= 20462 59
* 20257 1
* 112 3245
= 20464 20465
* 20434 1
* 127 59
= 20467 20468
all 20469
spec 86 17 2620
spec 20470 112 20471
spec 20466 112 20472
refl 20460
law 20474
subst 20463 20459 20238 20473 20475
* 20258 1
* 5 20464
= 20477 20478
spec 85 10315 8083
spec 20479 112 20480
subst 20458 20460 20239 20476 20481
refl 20455
law 20483
subst 20457 20449 20239 20482 20484
+ 1 20452
= 20453 20486
spec 53 20236 2620
refl 20450
law 20489
subst 20487 20448 20236 20488 20490
subst 20454 20455 20403 20485 20491
* 20258 302
+ 20451 20477
= 20493 20494
* 20347 8
* 20347 5
* 20347 1
+ 20497 20498
= 20496 20499
all 20500
spec 74 20236 2620
spec 20501 51 20502
spec 20495 112 20503
subst 20447 20450 20403 20492 20504
refl 20413
law 20506
subst 20446 20411 20403 20505 20507
subst 20417 20418 20404 20444 20508
* 20380 1
+ 20477 324
= 20510 20511
* 20348 1
+ 20498 59
= 20513 20514
all 20515
spec 80 20236 2620
spec 20516 17 20517
spec 20512 2456 20518
subst 20402 20413 20404 20509 20519
subst 20402 20404 20253 20410 20520
refl 20399
law 20522
subst 20401 20393 20253 20521 20523
+ 1 20396
= 20397 20525
= 20395 1
* 64 51
+ 20528 7308
* 7799 51
+ 20530 7800
= 20531 1
+ 64 7308
+ 7799 7800
= 20534 13390
refl 20533
law 20536
subst 20535 7308 8076 8085 20537
+ 1 7800
= 20531 20539
spec 53 64 2620
refl 20529
law 20542
subst 20540 20528 64 20541 20543
subst 20532 20533 20384 20538 20544
* 7799 302
+ 20530 8080
= 20546 20547
spec 14239 51 14240
spec 20548 112 20549
subst 20527 20529 20384 20545 20550
refl 20394
law 20552
subst 20526 20392 20384 20551 20553
subst 20398 20399 20385 20524 20554
* 20381 1
+ 8080 20510
= 20556 20557
spec 13372 20377 13373
spec 20558 2456 20559
subst 20383 20394 20385 20555 20560
subst 20383 20385 20255 20391 20561
* 20378 369
* 20381 632
= 20564 20556
= 632 1
spec 20026 51 20027
= 1 6333
= 6333 1
s 10001
= 19812 193
add0 112
law 20572
refl 20570
law 20574
subst 20571 10001 112 20573 20575
addS 112 0
law 20577
subst 20569 20570 369 20576 20578
refl 6237
law 20580
subst 20568 6237 369 20579 20581
subst 20566 6237 2456 20567 20582
refl 20563
law 20584
subst 20565 369 2456 20583 20585
* 1 632
= 20248 20587
= 20247 1
+ 64 20236
+ 20590 17
+ 7799 20258
+ 20592 1
+ 7799 20285
= 20593 20594
spec 14279 20236 14280
spec 20595 17 20596
= 20247 17469
= 20246 1
* 1 20295
* 5 25
+ 7799 59
= 20601 20602
spec 73 5 19701
spec 20603 10315 20604
= 20246 59
= 20232 1
= 20232 42
= 3245 3299
spec 66 112 2620
spec 20609 17 20610
refl 516
law 20612
subst 20608 419 10315 20611 20613
subst 20607 13368 20295 20312 20614
refl 519
law 20616
subst 20606 516 20295 20615 20617
subst 20599 20600 20590 20605 20618
refl 520
law 20620
subst 20598 519 20590 20619 20621
subst 20589 20591 20378 20597 20622
refl 521
law 20624
subst 20588 520 20378 20623 20625
subst 20376 20563 20379 20586 20626
subst 20376 20379 20255 20562 20627
refl 522
law 20629
subst 20375 521 20255 20628 20630
subst 20251 20256 20245 20374 20631
subst 20250 522 20245 20632 20630
+ 20239 20295
+ 20236 20634
+ 8076 20635
+ 64 20636
+ 17 20637
+ 17 20257
+ 20261 20639
+ 20258 20640
+ 12715 20641
+ 7799 20642
+ 112 20643
= 20644 1
+ 17 20636
+ 64 20646
+ 112 20642
+ 7799 20648
= 20649 13390
= 20648 1
+ 17 20635
+ 8076 20652
+ 112 20641
+ 12715 20654
= 20655 12742
= 20654 1
+ 17 20634
+ 20236 20658
+ 112 20640
+ 20258 20660
= 20661 20285
= 20660 1
+ 20239 20296
+ 112 20639
+ 20261 20665
= 20666 20292
refl 20664
law 20668
subst 20667 20296 20241 20303 20669
+ 112 20292
+ 20261 113
= 20671 20672
spec 20300 20239 20301
spec 20673 20295 20674
subst 20663 20664 20242 20670 20675
refl 20659
law 20677
subst 20662 20658 20242 20676 20678
+ 112 20285
+ 20258 113
= 20680 20681
spec 20300 20236 20301
spec 20682 20634 20683
subst 20657 20659 20243 20679 20684
refl 20653
law 20686
subst 20656 20652 20243 20685 20687
+ 112 12742
+ 12715 113
= 20689 20690
spec 20300 8076 20301
spec 20691 20635 20692
subst 20651 20653 20244 20688 20693
refl 20647
law 20695
subst 20650 20646 20244 20694 20696
+ 112 13390
+ 7799 113
= 20698 20699
spec 20300 64 20301
spec 20700 20636 20701
subst 20645 20647 20245 20697 20702
= 20234 113
= 20233 1
+ 1 10341
+ 51 20706
* 20707 20295
+ 5 12682
+ 51 20709
* 20710 20639
= 20711 1
+ 8076 20403
+ 64 20713
+ 20295 20714
+ 12715 20405
+ 7799 20716
+ 20639 20717
= 20718 1
+ 20239 10315
+ 20236 20720
+ 8076 20721
+ 64 20722
+ 5 20723
+ 20261 20257
+ 20258 20725
+ 12715 20726
+ 7799 20727
+ 17 20728
= 20729 1
+ 5 20722
+ 64 20731
+ 17 20727
+ 7799 20733
= 20734 13390
= 20733 1
+ 5 20721
+ 8076 20737
+ 17 20726
+ 12715 20739
= 20740 12742
= 20739 1
+ 5 20720
+ 20236 20743
+ 17 20725
+ 20258 20745
= 20746 20285
+ 17 20292
+ 20261 25
= 20748 20749
spec 19881 20239 19882
spec 20750 10315 20751
refl 20744
law 20753
subst 20747 20743 20634 20752 20754
+ 17 20285
+ 20258 25
= 20756 20757
spec 19881 20236 19882
spec 20758 20720 20759
subst 20742 20744 20635 20755 20760
refl 20738
law 20762
subst 20741 20737 20635 20761 20763
+ 17 12742
+ 12715 25
= 20765 20766
spec 19881 8076 19882
spec 20767 20721 20768
subst 20736 20738 20636 20764 20769
refl 20732
law 20771
subst 20735 20731 20636 20770 20772
+ 17 13390
+ 7799 25
= 20774 20775
spec 19881 64 19882
spec 20776 20722 20777
subst 20730 20732 20637 20773 20778
+ 10315 20714
+ 5 20780
+ 20257 20717
+ 17 20782
= 20783 25
= 20782 1
+ 10315 20713
+ 64 20786
+ 20257 20716
+ 7799 20788
= 20789 13390
= 20788 1
+ 10315 20403
+ 8076 20792
+ 20257 20405
+ 12715 20794
= 20795 12742
= 20794 1
+ 10315 20239
+ 20236 20798
+ 20257 20261
+ 20258 20800
= 20801 20285
spec 20310 20239 20311
refl 20799
law 20804
subst 20802 20798 20720 20803 20805
+ 20257 20285
+ 20258 20308
= 20807 20808
+ 12684 8
+ 12684 1
+ 5 20811
= 20810 20812
all 20813
spec 34 10315 2620
spec 20814 20236 20815
spec 20809 20239 20816
subst 20797 20799 20721 20806 20817
refl 20793
law 20819
subst 20796 20792 20721 20818 20820
+ 20257 12742
+ 12715 20308
= 20822 20823
spec 20814 8076 20815
spec 20824 20403 20825
subst 20791 20793 20722 20821 20826
refl 20787
law 20828
subst 20790 20786 20722 20827 20829
+ 20257 13390
+ 7799 20308
= 20831 20832
spec 20814 64 20815
spec 20833 20713 20834
subst 20785 20787 20723 20830 20835
refl 20781
law 20837
subst 20784 20780 20723 20836 20838
+ 20639 1
+ 17 20308
= 20840 20841
spec 19561 10315 19562
spec 20842 20714 20843
subst 20719 20781 20724 20839 20844
subst 20719 20724 20637 20779 20845
* 51 20295
* 20706 20295
+ 20847 20848
* 51 20639
* 20709 20639
+ 20850 20851
= 20852 1
+ 20295 20848
+ 20639 20851
= 20855 20840
= 20851 1
+ 8076 20239
+ 20590 20858
+ 12715 20261
+ 20592 20860
= 20861 1
+ 20236 20858
+ 64 20863
+ 20258 20860
+ 7799 20865
= 20866 13390
+ 20258 12742
+ 12715 20285
= 20868 20869
+ 20347 1
+ 5 20871
= 20350 20872
all 20873
spec 34 20236 2620
spec 20874 8076 20875
spec 20870 20239 20876
refl 20864
law 20878
subst 20867 20863 20713 20877 20879
spec 20595 20858 20596
subst 20862 20864 20714 20880 20881
* 10341 20295
+ 20600 20883
* 5 20639
* 12682 20639
+ 20885 20886
= 20887 1
+ 20590 20883
+ 20592 20886
= 20890 20593
= 20886 1
* 10341 5
* 10341 10315
+ 20893 20894
* 12682 17
* 12682 20257
+ 20896 20897
= 20898 1
+ 8076 20894
+ 12715 20897
= 20901 12742
= 20897 1
* 112 10315
* 1 20904
* 127 20257
* 5 20906
= 20907 59
= 20906 1
* 419 112
* 2126 127
= 20911 3299
refl 20910
law 20913
subst 20912 419 10315 20611 20914
= 1 20911
* 2126 1
* 127 324
= 20917 20918
spec 3172 17 3173
spec 20919 112 20920
subst 20916 20910 20904 20921 20914
subst 20909 20910 20459 20915 20922
subst 20909 20459 20238 20473 20923
refl 20905
law 20925
subst 20908 20904 20238 20924 20926
* 12682 1
* 5 3245
= 20928 20929
spec 85 112 8083
spec 20930 10315 20931
subst 20903 20905 20239 20927 20932
refl 20900
law 20934
subst 20902 20894 20239 20933 20935
+ 1 20897
= 20898 20937
= 20896 1
* 1 148
* 5 146
= 20941 59
spec 20609 5 20610
refl 20940
law 20944
subst 20942 148 8075 20943 20945
spec 20930 5 20931
subst 20939 20940 8076 20946 20947
refl 20895
law 20949
subst 20938 20893 8076 20948 20950
subst 20899 20900 20858 20936 20951
* 12682 25
+ 20896 20928
= 20953 20954
* 10309 8
* 10309 5
* 10309 1
+ 20957 20958
= 20956 20959
all 20960
spec 74 10341 2620
spec 20961 5 20962
spec 20955 10315 20963
subst 20892 20895 20858 20952 20964
refl 20889
law 20966
subst 20891 20883 20858 20965 20967
+ 1 20886
= 20887 20969
refl 20884
law 20971
subst 20970 20600 20590 20605 20972
subst 20888 20889 20859 20968 20973
* 20709 1
+ 59 20928
= 20975 20976
spec 79 10341 19726
spec 20977 20295 20978
subst 20857 20884 20859 20974 20979
subst 20857 20859 20714 20882 20980
refl 20854
law 20982
subst 20856 20848 20714 20981 20983
+ 1 20851
= 20852 20985
= 20850 1
* 51 10315
+ 233 20988
* 51 20257
+ 12096 20990
= 20991 1
+ 5 20988
+ 17 20990
= 20994 25
spec 56 10315 2620
refl 20993
law 20997
subst 20995 20988 10315 20996 20998
+ 1 20990
= 20991 21000
refl 20989
law 21002
subst 21001 233 5 13455 21003
subst 20992 20993 20295 20999 21004
* 51 25
+ 12096 55
= 21006 21007
spec 13300 5 13301
spec 21008 10315 21009
subst 20987 20989 20295 21005 21010
refl 20849
law 21012
subst 20986 20847 20295 21011 21013
subst 20853 20854 20715 20984 21014
* 20710 1
+ 55 20975
= 21016 21017
spec 6074 20706 6075
spec 21018 20295 21019
subst 20712 20849 20715 21015 21020
subst 20712 20715 20637 20846 21021
* 20707 516
* 20710 20232
= 21024 21016
refl 21023
law 21026
subst 21025 516 20295 20615 21027
* 1 20232
= 20233 21029
= 737 1
+ 20706 51
+ 20709 51
= 21033 1
+ 51 10341
+ 1 21035
+ 5 302
= 21037 11856
spec 34 1 2620
spec 33 51 21039
spec 21038 10341 21040
+ 10341 51
+ 1 21042
+ 12682 51
+ 5 21044
= 21045 8
+ 12682 1
+ 1 12682
= 21047 21048
spec 15 10341 2620
spec 21049 51 21050
refl 21043
law 21052
subst 21046 21042 21035 21051 21053
+ 20709 1
+ 5 21047
= 21055 21056
spec 22 10341 19602
spec 21057 51 21058
subst 21034 21043 21036 21054 21059
subst 21034 21036 20707 21041 21060
s 20706
= 1 21033
+ 20706 0
s 21064
+ 20709 0
s 21066
= 21067 193
add0 20706
law 21069
refl 21065
law 21071
subst 21068 21064 20706 21070 21072
addS 20706 0
law 21074
subst 21034 21065 21062 21073 21075
refl 21032
law 21077
subst 21063 21032 21062 21076 21078
= 737 193
= 639 1
* 2456 1
* 6957 5
= 21083 1
+ 55 324
+ 233 20434
= 21086 1
+ 1 324
+ 5 20434
= 21089 8
spec 20609 1 20610
refl 21088
law 21092
subst 21090 324 10341 21091 21093
+ 1 20434
= 21086 21095
refl 21085
law 21097
subst 21096 55 1 13818 21098
subst 21087 21088 20706 21094 21099
* 6957 1
+ 55 3245
= 21101 21102
spec 6074 112 6075
spec 21103 1 21104
subst 21084 21085 20706 21100 21105
= 639 64
refl 374
law 21108
subst 21107 369 2456 20583 21109
subst 21081 21082 20706 21106 21110
refl 515
law 21112
subst 21080 374 20706 21111 21113
subst 21031 21062 21032 21079 21114
subst 21031 21032 20707 21061 21115
refl 517
law 21117
subst 21030 515 20707 21116 21118
subst 20705 21023 20708 21028 21119
subst 20705 20708 20637 21022 21120
refl 518
law 21122
subst 20704 517 20637 21121 21123
subst 20235 20638 20245 20703 21124
subst 20235 20245 522 20633 21125
gen 21126
gen 21127
gen 21128
gen 21129
mp 527 20231 21130
intro 21131
imp 494 19040
all 21133
imp 21134 89
all 21135
imp 21136 89
imp 204 21137
all 21138
spec 21138 1 2620
spec 92 1 2620
mp 92 21140 21141
intro 21142
imp 373 19040
all 21144
imp 21145 89
all 21146
imp 21147 89
imp 450 21148
imp 21138 21149
all 21150
imp 1230 505
all 21152
imp 21153 89
all 21154
imp 21155 89
imp 97 21156
ind 21138
* 6 112
s 21159
* 21160 1
* 253 0
s 21162
= 21161 21163
imp 21164 89
all 21165
imp 21166 89
imp 1230 21167
all 21168
spec 21154 0 2620
spec 181 1 2620
imp 97 186
imp 251 21172
all 16011
spec 125 193 2620
spec 21174 0 21175
spec 21173 1 21176
mp 1230 21177 2620
mp 97 21178 8203
mp 180 21171 21179
intro 21180
dne 21181
intro 21182
gen 21183
mp 21169 21170 21184
intro 21185
intro 21186
mp 21157 21158 21187
spec 18287 5 18288
mp 102 21189 18290
mp 450 21190 2620
mp 204 2620 21191
* 17794 17
s 21193
= 19050 21194
imp 21195 89
all 21196
imp 21197 89
imp 9786 21198
all 21199
imp 21200 89
all 21201
imp 21202 89
* 455 5
= 21204 19240
imp 21205 89
all 21206
imp 21207 89
imp 21208 89
all 21209
* 585 5
= 21211 19251
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 9746 21218
imp 9579 21219
imp 17792 21220
imp 17785 21221
imp 17354 17842
imp 315 21223
all 21224
* 756 5
s 19276
= 21226 21227
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
all 21232
imp 21233 89
imp 450 21234
imp 8300 21235
imp 21225 21236
imp 17838 21237
all 21238
= 302 590
imp 21240 89
all 21241
imp 21242 89
= 59 761
imp 21244 89
all 21245
imp 21246 89
imp 434 21247
imp 315 21248
all 21249
* 789 5
* 17078 1
s 21252
= 21251 21253
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 450 21260
imp 446 21261
imp 21250 21262
imp 21243 21263
all 21264
all 21265
spec 471 112 2620
spec 21266 17 21267
spec 21239 17 21268
spec 21222 5 21269
mp 430 21270 2620
mp 442 21271 2620
spec 92 17 2620
mp 9523 21272 21273
mp 811 21274 2620
= 7 634
imp 21276 89
all 21277
imp 21278 89
* 19381 17
s 21280
= 19413 21281
imp 21282 89
all 21283
imp 21284 89
imp 21279 21285
all 21286
imp 21287 89
all 21288
imp 21289 89
= 7 844
imp 21291 89
all 21292
imp 21293 89
* 18055 1
* 18071 17
s 21296
= 21295 21297
imp 21298 89
all 21299
imp 21300 89
imp 21294 21301
all 21302
imp 21303 89
all 21304
imp 21305 89
* 127 21281
+ 21307 17
* 19381 21308
s 21309
= 19413 21310
imp 21311 89
all 21312
imp 21313 89
imp 21279 21314
all 21315
* 17 19240
+ 21317 1
spec 21304 21318 2620
* 789 1
= 21320 5
imp 21321 89
all 21322
imp 21323 89
s 19486
* 19099 21325
* 112 21325
+ 21327 5
* 17794 21328
s 21329
= 1 21310
* 19381 1
s 21332
* 127 21333
+ 21334 1
* 19381 21335
s 21336
* 19383 21333
= 21337 21338
* 18071 1
s 21340
* 5 21341
+ 21342 1
* 18071 21343
s 21344
* 18071 5
s 21346
* 21347 21341
= 21345 21348
all 21349
spec 482 17794 2620
spec 21350 112 21351
spec 21339 5 21352
refl 21330
law 21354
subst 21331 21330 21326 21353 21355
imp 8559 89
* 19383 21281
= 19413 21358
imp 21359 89
all 21360
imp 21361 89
* 18071 435
s 21363
= 21320 21364
imp 21365 89
all 21366
imp 21367 89
* 21364 5
= 21320 21369
imp 21370 89
all 21371
imp 21372 89
imp 21368 21373
= 19333 17
imp 21375 89
all 21376
imp 21377 89
= 19333 69
imp 21379 89
all 21380
imp 21381 89
imp 21378 21382
all 21383
* 193 583
s 21385
spec 335 21386 2620
spec 21384 19099 21387
spec 21374 21325 21388
= 21295 21364
imp 21390 89
all 21391
imp 21392 89
imp 19410 21393
spec 21394 1 2620
spec 209 127 18987
spec 338 1 2620
spec 337 127 21397
mp 21279 21398 2620
mp 8984 21396 21399
mp 21357 21400 2620
mp 2125 21395 21401
mp 19417 21389 21402
mp 21362 2620 21403
intro 21404
* 18071 112
s 21406
* 21364 21407
= 21295 21408
imp 21409 89
all 21410
imp 21411 89
subst 8239 1 127 2620 8241
* 844 761
s 21414
* 21415 1
= 21416 5
imp 21417 89
all 21418
imp 21419 89
* 21325 19099
= 1 21358
* 19383 1
* 1 19383
= 21423 21424
spec 66 19099 2620
spec 21425 21325 21426
refl 21326
law 21428
subst 21422 21326 21421 21427 21429
* 17048 1
= 21431 21281
imp 21432 89
all 21433
imp 21434 89
= 21416 21407
imp 21436 89
all 21437
imp 21438 89
* 21407 5
= 21416 21440
imp 21441 89
all 21442
imp 21443 89
imp 21439 21444
* 938 794
s 21446
* 21447 1
= 21448 17
imp 21449 89
all 21450
imp 21451 89
= 21448 69
imp 21453 89
all 21454
imp 21455 89
imp 21452 21456
all 21457
spec 335 17019 2620
spec 21458 21325 21459
spec 21445 19099 21460
* 17019 17
= 21462 21325
spec 21433 17 2620
mp 21463 21464 2620
intro 21465
mp 21435 21461 21466
subst 21420 21421 21326 21430 21467
subst 21412 127 1 21413 21468
mp 21362 2620 21469
intro 21470
mp 21357 21405 21471
intro 21472
dne 21473
subst 21324 21326 21330 21356 21474
intro 21475
gen 21476
mp 21316 21319 21477
intro 21478
mp 21306 2620 21479
intro 21480
gen 21481
mp 21207 2620 21482
intro 21483
dne 21484
mp 21290 2620 21485
intro 21486
gen 21487
mp 21210 21275 21488
intro 21489
dne 21490
mp 21203 2620 21491
intro 21492
gen 21493
mp 21136 21192 21494
intro 21495
dne 21496
intro 21497
intro 21498
gen 21499
mp 21151 21188 21500
mp 21139 21143 21501
intro 21502
intro 21503
gen 21504
gen 21505
mp 514 21132 21506
intro 21507
s 148
* 17 21509
+ 21510 5
* 112 21511
s 21512
= 21513 1
* 17 17
* 5 21515
* 1 21516
+ 8087 7799
+ 21517 21518
+ 51 21519
s 419
* 21521 21509
= 1 21522
= 21522 1
+ 51 7799
+ 51 8087
* 21525 21526
+ 51 10315
+ 51 8075
* 21528 21529
= 21530 1
+ 21517 7799
+ 21526 21532
* 5 20238
+ 21534 10315
+ 21529 21535
= 21536 1
+ 8087 21532
+ 51 21538
+ 8075 21535
+ 51 21540
= 21541 302
+ 21534 1
+ 8075 21543
+ 8075 1
+ 21534 21545
= 21544 21546
+ 12714 8
+ 12714 1
+ 5 21549
= 21548 21550
all 21551
spec 34 8087 2620
spec 21552 21517 21553
spec 21547 7799 21554
refl 21539
law 21556
subst 21542 21538 21519 21555 21557
+ 21529 1
+ 51 21545
= 21559 21560
spec 11858 8087 11859
spec 21561 21532 21562
subst 21537 21539 21520 21558 21563
* 51 21526
* 7799 21526
+ 21565 21566
* 51 21529
* 10315 21529
+ 21568 21569
= 21570 1
+ 21526 21566
+ 21529 21569
= 21573 21559
= 21569 1
+ 7799 21517
+ 10315 1
+ 1 10315
= 21577 21578
spec 15 7799 2620
spec 21579 21517 21580
* 7799 8087
+ 20530 21582
* 10315 51
* 10315 8075
+ 21584 21585
= 21586 1
+ 7799 21582
+ 10315 21585
= 21589 21577
= 21585 1
* 1 21515
* 5 21592
* 5 20237
* 17 21594
= 21595 1
* 64 21515
spec 8082 21515 8084
* 59 21515
* 69 20237
* 1 20237
= 21600 21601
refl 21599
law 21603
subst 21602 59 64 8090 21604
= 1 21600
spec 84 21515 13405
subst 21606 21599 21593 21607 21604
subst 21596 21599 21597 21605 21608
subst 21596 21597 21517 21598 21609
* 17 8087
* 5 21611
* 112 8075
* 17 21613
= 21614 70
= 21613 1
* 8087 17
* 8075 1
* 5 324
= 21618 21619
spec 85 17 8083
spec 21620 17 21621
* 70 17
* 148 112
= 21624 10341
spec 10357 1 10358
refl 21623
law 21627
subst 21625 70 8087 21626 21628
= 1 21624
spec 20470 1 20471
spec 10334 17 21631
subst 21630 21623 21611 21632 21628
subst 21616 21623 21617 21629 21633
subst 21616 21617 21592 21622 21634
refl 21612
law 21636
subst 21615 21611 21592 21635 21637
spec 10368 8087 10369
subst 21591 21612 21593 21638 21639
subst 21591 21593 21517 21610 21640
refl 21588
law 21642
subst 21590 21582 21517 21641 21643
+ 1 21585
= 21586 21645
spec 53 7799 2620
refl 21583
law 21648
subst 21646 20530 7799 21647 21649
subst 21587 21588 21576 21644 21650
* 10315 302
+ 21584 10366
= 21652 21653
* 20257 8
* 20257 5
+ 21656 20464
= 21655 21657
all 21658
spec 74 7799 2620
spec 21659 51 21660
spec 21654 8087 21661
subst 21575 21583 21576 21651 21662
subst 21575 21576 21532 21581 21663
refl 21572
law 21665
subst 21574 21566 21532 21664 21666
+ 1 21569
= 21570 21668
= 21568 1
* 51 51
* 51 8087
+ 21671 21672
* 51 8075
+ 21671 21674
= 21675 1
+ 51 21672
+ 51 21674
= 21678 302
spec 56 8087 2620
refl 21677
law 21681
subst 21679 21672 8087 21680 21682
+ 1 21674
= 21675 21684
spec 56 51 2620
refl 21673
law 21687
subst 21685 21671 51 21686 21688
subst 21676 21677 21526 21683 21689
* 51 302
+ 21671 55
= 21691 21692
spec 13300 51 13301
spec 21693 8087 21694
subst 21670 21673 21526 21690 21695
refl 21567
law 21697
subst 21669 21565 21526 21696 21698
subst 21571 21572 21533 21667 21699
* 21528 1
+ 55 10366
= 21701 21702
spec 6074 7799 6075
spec 21703 21526 21704
subst 21531 21567 21533 21700 21705
subst 21531 21533 21520 21564 21706
* 21525 473
* 21528 21509
= 21709 21701
= 21509 1
+ 8087 51
+ 1 8075
= 21545 21713
spec 15 8087 2620
spec 21714 51 21715
s 8087
+ 8075 51
= 1 21718
= 21718 1
+ 8087 0
s 21721
+ 8075 0
s 21723
= 21724 193
add0 8087
law 21726
refl 21722
law 21728
subst 21725 21721 8087 21727 21729
addS 8087 0
law 21731
subst 21720 21722 21717 21730 21732
refl 21712
law 21734
subst 21719 21712 21717 21733 21735
= 21509 193
refl 473
law 21738
subst 21737 70 8087 21626 21739
subst 21711 21717 21712 21736 21740
subst 21711 21712 21526 21716 21741
refl 21708
law 21743
subst 21710 473 21526 21742 21744
* 1 21509
= 21522 21746
= 21521 1
+ 7799 51
spec 21579 51 21580
s 7799
+ 10315 51
= 1 21752
= 21752 1
+ 7799 0
s 21755
+ 10315 0
s 21757
= 21758 193
add0 7799
law 21760
refl 21756
law 21762
subst 21759 21755 7799 21761 21763
addS 7799 0
law 21765
subst 21754 21756 21751 21764 21766
refl 21749
law 21768
subst 21753 21749 21751 21767 21769
= 21521 193
refl 478
law 21772
subst 21771 69 7799 10359 21773
subst 21748 21751 21749 21770 21774
subst 21748 21749 21525 21750 21775
refl 479
law 21777
subst 21747 478 21525 21776 21778
subst 21524 21708 21527 21745 21779
subst 21524 21527 21520 21707 21780
subst 21523 479 21520 21781 21778
+ 21519 51
+ 8075 10315
+ 21534 21784
+ 21785 51
= 21786 1
+ 51 21518
+ 21517 21788
+ 21534 302
+ 51 21543
= 21790 21791
* 17 20260
+ 21793 8
+ 21793 1
+ 5 21795
= 21794 21796
all 21797
spec 34 21517 2620
spec 21798 51 21799
spec 21792 21518 21800
+ 21518 51
+ 21517 21802
+ 21784 51
+ 21534 21804
= 21805 21543
= 21804 1
+ 8087 21525
+ 8075 302
= 21809 21560
spec 21552 51 21553
spec 21810 7799 21811
+ 8087 21749
+ 8075 21752
= 21814 21545
refl 21813
law 21816
subst 21815 21749 21525 21750 21817
+ 21784 1
+ 8075 21577
= 21819 21820
+ 12714 5
+ 21822 1
= 21823 21548
all 21824
spec 23 8087 2620
spec 21825 7799 21826
spec 21821 51 21827
subst 21807 21813 21808 21818 21828
subst 21807 21808 21788 21812 21829
refl 21803
law 21831
subst 21806 21802 21788 21830 21832
+ 21785 1
+ 21534 21819
= 21834 21835
+ 21793 5
+ 21837 1
= 21838 21794
all 21839
spec 23 21517 2620
spec 21840 21518 21841
spec 21836 51 21842
subst 21787 21803 21789 21833 21843
subst 21787 21789 21520 21801 21844
s 21519
= 1 21786
+ 21519 0
s 21848
+ 21785 0
s 21850
= 21851 193
add0 21519
law 21853
refl 21849
law 21855
subst 21852 21848 21519 21854 21856
addS 21519 0
law 21858
subst 21787 21849 21846 21857 21859
refl 21783
law 21861
subst 21847 21783 21846 21860 21862
= 21513 193
= 21512 1
* 1 7799
+ 21866 5
+ 1 21867
* 17 21868
* 5 10315
+ 21870 17
+ 5 21871
* 112 21872
= 21873 1
* 17 21867
+ 70 21875
* 112 21871
+ 148 21877
= 21878 1
+ 8087 21875
+ 8075 21877
= 21881 21545
= 21877 1
* 17 21866
+ 21884 69
* 112 21870
+ 21886 419
= 21887 1
+ 21517 69
+ 21534 419
= 21890 21543
refl 21889
law 21892
subst 21891 69 7799 10359 21893
+ 1 419
= 21887 21895
= 21886 1
* 17 7799
* 1 21898
* 5 20904
= 21900 59
= 20904 1
* 7799 17
spec 10368 17 10369
* 69 17
= 20910 10341
refl 21905
law 21907
subst 21906 69 7799 10359 21908
= 1 20910
* 419 1
* 112 70
= 21911 21912
spec 20470 5 20471
spec 21913 17 21914
subst 21910 21905 21898 21915 21908
subst 21902 21905 21903 21909 21916
subst 21902 21903 21516 21904 21917
refl 21899
law 21919
subst 21901 21898 21516 21918 21920
* 8087 7799
spec 21620 7799 21621
* 70 7799
* 148 10315
= 21925 20236
refl 21924
law 21927
subst 21926 70 8087 21626 21928
= 1 21925
spec 10334 7799 21631
subst 21930 21924 21884 21931 21928
subst 21897 21924 21922 21929 21932
subst 21897 21922 21899 21923 21933
subst 21897 21899 21517 21921 21934
refl 21885
law 21936
subst 21896 21884 21517 21935 21937
subst 21888 21889 21532 21894 21938
+ 21870 1
* 112 21940
+ 21886 324
= 21941 21942
spec 20437 21866 20438
spec 21943 5 21944
subst 21883 21885 21532 21939 21945
refl 21880
law 21947
subst 21882 21875 21532 21946 21948
+ 1 21877
= 21878 21950
refl 21876
law 21952
subst 21951 70 8087 21626 21953
subst 21879 21880 21538 21949 21954
spec 20437 1 20438
spec 13799 21867 21956
subst 21874 21876 21538 21955 21957
subst 21874 21538 21519 21555 21958
= 21512 324
= 21511 1
+ 21867 1
+ 21871 5
= 21963 1
+ 21866 13
+ 21870 8
+ 5 21940
= 21966 21967
* 17 20257
+ 21969 8
+ 21969 1
+ 5 21971
= 21970 21972
all 21973
spec 34 21866 2620
spec 21974 1 21975
spec 21968 5 21976
+ 21866 8
+ 21870 18
= 21979 21940
refl 21978
law 21981
subst 21980 8 13 19839 21982
+ 21871 1
+ 21870 25
= 21984 21985
+ 21969 5
+ 21987 1
= 21988 21970
all 21989
spec 23 21866 2620
spec 21990 5 21991
spec 21986 1 21992
subst 21964 21978 21965 21983 21993
subst 21964 21965 21868 21977 21994
= 21511 13
= 21510 1
* 5 21526
* 17 21529
= 21999 1
+ 5 21866
spec 19013 21866 19014
* 5 8087
+ 10221 22003
* 17 8075
+ 19655 22005
= 22006 1
+ 5 22003
+ 17 22005
= 22009 25
= 22005 1
* 64 17
spec 8082 17 8084
* 59 17
* 69 112
= 22015 10341
refl 22014
law 22017
subst 22016 59 64 8090 22018
= 1 22015
spec 84 17 13405
subst 22020 22014 22003 22021 22018
subst 22011 22014 22012 22019 22022
subst 22011 22012 21866 22013 22023
refl 22008
law 22025
subst 22010 22003 21866 22024 22026
+ 1 22005
= 22006 22028
refl 22004
law 22030
subst 22029 10221 5 19673 22031
subst 22007 22008 22001 22027 22032
spec 19680 8087 19681
subst 22000 22004 22001 22033 22034
subst 22000 22001 21867 22002 22035
= 21510 70
refl 474
law 22038
subst 22037 473 21526 21742 22039
subst 21997 21998 21867 22036 22040
refl 475
law 22042
subst 21996 474 21867 22041 22043
subst 21961 21962 21868 21995 22044
refl 476
law 22046
subst 21960 475 21868 22045 22047
subst 21865 21869 21519 21959 22048
refl 477
law 22050
subst 21864 476 21519 22049 22051
subst 21514 21846 21783 21863 22052
subst 21514 21783 21520 21845 22053
subst 21514 21520 479 21782 22054
gen 22055
gen 22056
gen 22057
mp 483 21508 22058
intro 22059
* 16411 5
* 17019 1
s 22062
= 22061 22063
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
all 22068
imp 22069 89
= 58 435
imp 22071 89
all 22072
spec 17791 193 2620
spec 306 1 2620
mp 306 22074 22075
imp 706 186
imp 17655 22077
spec 21174 17 21175
spec 22078 112 22079
+ 193 5
= 22081 17
spec 492 5 2620
+ 6 17
= 22084 1
+ 51 13
+ 168 5
= 1 22087
= 22087 1
+ 51 17
+ 22090 5
= 22091 1
+ 51 18
= 22093 302
refl 11856
law 22095
subst 22094 8 13 19839 22096
+ 22090 1
+ 51 25
= 22098 22099
spec 11858 5 11859
spec 22100 1 22101
subst 22092 11856 22086 22097 22102
= 22087 13
= 168 1
spec 19013 51 19014
= 1 2517
= 2517 1
s 9993
= 22109 193
refl 6889
law 22111
subst 22110 6888 5 10216 22112
addS 5 0
law 22114
subst 22108 6889 6 22113 22115
subst 22107 2589 6 22116 6671
subst 22105 2589 6070 22106 22117
refl 7
law 22119
subst 22104 6 6070 22118 22120
subst 22089 11855 22086 22103 22121
subst 22088 7 22086 22122 22120
+ 302 5
spec 11858 1 11859
spec 11857 5 22125
= 22084 42
refl 22081
law 22128
subst 22127 193 302 6902 22129
subst 22085 22124 22086 22126 22130
subst 22085 22086 7 22123 22131
subst 22085 7 17 2620 22132
mp 22082 22083 22133
intro 22134
mp 494 22080 22135
mp 1770 22136 2620
mp 9746 22076 22137
* 17937 5
s 21431
= 22139 22140
imp 22141 89
all 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
* 16411 1
* 16410 16410
* 16410 22149
s 22150
= 22148 22151
imp 22152 89
all 22153
= 302 16410
imp 22155 89
all 22156
imp 22157 89
spec 417 451 2620
spec 11061 435 11062
mp 7061 22160 11064
mp 17838 22161 2620
mp 22158 22159 22162
* 634 761
s 22164
* 22165 5
s 21416
= 22166 22167
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
* 632 17
* 632 17936
* 22175 22176
+ 22177 5
* 17937 22178
= 22179 22140
imp 22180 89
all 22181
imp 22182 89
* 369 16410
* 14675 22184
+ 22185 1
spec 22172 22186 2620
* 16411 22186
* 17019 22185
s 22189
= 22188 22190
spec 22181 22185 2620
= 22179 1
* 16411 22185
+ 22194 22148
* 17937 22177
+ 22196 22139
= 22197 1
+ 22194 22151
* 17936 17936
* 17936 22200
s 22201
+ 22196 22202
= 22203 1
* 584 22185
s 22205
+ 22194 22206
* 16957 22177
s 22208
+ 22196 22209
= 22210 1
+ 16411 584
* 22212 22185
s 22213
+ 17937 16957
* 22215 22177
s 22216
* 1 22177
s 22218
= 22217 22219
= 1 17048
= 17048 1
+ 369 168
* 22223 583
s 22224
+ 632 369
* 22226 590
s 22227
= 22228 1
+ 16410 584
s 22230
= 1 22215
+ 17937 1
+ 17936 1
s 22234
= 22233 22235
spec 11 16410 2620
spec 22236 584 22237
refl 22212
law 22239
subst 22232 22212 22231 22238 22240
= 22228 193
* 22226 1
+ 642 374
= 22243 22244
+ 634 5
* 22246 1
+ 11191 59
= 22247 22248
all 22249
spec 80 369 2620
spec 22250 168 22251
spec 22245 583 22252
refl 22225
law 22254
subst 22242 22224 22230 22253 22255
subst 22229 22231 22212 22241 22256
s 6000
= 17048 22258
s 1455
= 1 22226
addS 369 17
law 22262
refl 22223
law 22264
subst 22261 22223 22260 22263 22265
= 634 193
+ 632 112
= 1 22268
refl 1455
law 22270
subst 22269 1455 127 2620 22271
refl 632
law 22273
subst 22267 127 1455 22272 22274
subst 19808 22260 22223 22266 22275
refl 17019
law 22277
subst 22259 632 22223 22276 22278
subst 22222 22225 22212 22257 22279
subst 22221 17019 22212 22280 22278
refl 22214
law 22282
subst 22220 22212 17019 22281 22283
+ 22194 22205
s 22285
+ 22196 22208
s 22287
= 22288 193
= 1 22216
* 22215 1
* 17937 1
* 16957 1
+ 22292 22293
= 22291 22294
+ 22165 5
* 22296 1
* 22165 1
+ 22298 59
= 22297 22299
all 22300
spec 80 16411 2620
spec 22301 584 22302
spec 22295 22185 22303
refl 22213
law 22305
subst 22290 22213 22285 22304 22306
refl 22286
law 22308
subst 22289 22285 22213 22307 22309
addS 22194 22205
law 22311
subst 22211 22286 22214 22310 22312
subst 22211 22214 22190 22284 22313
+ 22196 193
= 22203 22315
= 1 22208
= 22208 1
* 168 14675
* 583 22184
* 22319 22320
* 590 22176
* 1 22322
= 22323 22201
* 369 22175
= 1 22325
= 22325 1
* 369 267
* 632 16180
= 22329 642
refl 22328
law 22331
subst 22330 267 583 2620 22332
+ 21870 8075
+ 7799 22334
+ 5 22335
= 1 22329
= 22329 1
+ 5 7799
* 2456 22339
* 6957 20240
= 22341 1
+ 22339 22334
+ 20240 1
+ 17 21577
= 22344 22345
spec 19561 7799 19562
spec 22346 22334 22347
* 51 22339
* 112 22339
+ 22349 22350
* 51 20240
* 127 20240
+ 22352 22353
= 22354 1
+ 22339 22350
+ 20240 22353
= 22357 22344
= 22353 1
+ 8075 21870
+ 1 12714
= 21549 22361
spec 15 8075 2620
spec 22362 21870 22363
* 112 7799
+ 148 22365
* 127 10315
+ 146 22367
= 22368 1
+ 8075 22365
+ 12714 22367
= 22371 21549
= 22367 1
* 5 419
* 17 2126
= 22375 70
refl 22374
law 22377
subst 22376 419 10315 20611 22378
* 8075 17
* 12714 1
* 17 3245
= 22381 22382
spec 10335 112 10336
spec 22383 17 22384
* 148 17
* 146 112
= 22387 10341
refl 22386
law 22389
subst 22388 148 8075 20943 22390
= 1 22387
* 146 1
* 127 70
= 22393 22394
spec 3172 5 3173
spec 22395 17 22396
subst 22392 22386 22365 22397 22390
subst 22373 22386 22380 22391 22398
subst 22373 22380 22374 22385 22399
subst 22373 22374 21870 22379 22400
refl 22370
law 22402
subst 22372 22365 21870 22401 22403
+ 1 22367
= 22368 22405
refl 22366
law 22407
subst 22406 148 8075 20943 22408
subst 22369 22370 22360 22404 22409
* 127 25
+ 146 3245
= 22411 22412
* 435 8
+ 2841 6008
= 22414 22415
all 22416
spec 74 112 2620
spec 22417 5 22418
spec 22413 7799 22419
subst 22359 22366 22360 22410 22420
subst 22359 22360 22334 22364 22421
refl 22356
law 22423
subst 22358 22350 22334 22422 22424
+ 1 22353
= 22354 22426
= 22352 1
* 51 7799
+ 233 22429
+ 12096 20988
= 22431 1
+ 5 22429
+ 17 20988
= 22434 25
spec 56 7799 2620
refl 22433
law 22437
subst 22435 22429 7799 22436 22438
+ 1 20988
= 22431 22440
refl 22430
law 22442
subst 22441 233 5 13455 22443
subst 22432 22433 22339 22439 22444
spec 21008 7799 21009
subst 22428 22430 22339 22445 22446
refl 22351
law 22448
subst 22427 22349 22339 22447 22449
subst 22355 22356 22343 22425 22450
spec 21103 22339 21104
subst 22342 22351 22343 22451 22452
subst 22342 22343 22336 22348 22453
* 2456 267
* 6957 16180
= 22456 21101
= 16180 1
* 22090 5
* 2456 17
= 22460 1
+ 233 69
+ 12096 419
= 22463 1
+ 5 69
+ 17 419
= 22466 25
refl 22465
law 22468
subst 22467 69 7799 10359 22469
= 22463 21895
refl 22462
law 22472
subst 22471 233 5 13455 22473
subst 22464 22465 22339 22470 22474
= 21082 21085
spec 6074 17 6075
spec 22476 5 22477
subst 22461 22462 22339 22475 22478
= 16180 8087
= 369 1
spec 17470 51 17471
= 1 6237
= 6237 1
= 20570 193
add0 17
law 22486
refl 22109
law 22488
subst 22485 9993 17 22487 22489
addS 17 0
law 22491
subst 22484 22109 168 22490 22492
refl 2517
law 22494
subst 22483 2517 168 22493 22495
subst 22481 2517 22090 22482 22496
refl 267
law 22498
subst 22480 168 22090 22497 22499
subst 22458 22459 22339 22479 22500
refl 22455
law 22502
subst 22457 267 22339 22501 22503
* 1 16180
= 22329 22505
subst 22506 369 2456 20583 22332
subst 22338 22455 22340 22504 22507
subst 22338 22340 22336 22454 22508
subst 22337 22328 22336 22509 22332
+ 5 8075
* 22090 22511
+ 17 12714
* 2456 22513
= 22514 1
+ 7799 21870
+ 22511 22516
+ 10315 21969
+ 22513 22518
= 22519 1
+ 8075 22516
+ 5 22521
+ 12714 22518
+ 17 22523
= 22524 25
= 22523 1
+ 7799 22360
+ 12714 21969
+ 10315 22528
= 22529 21577
refl 22527
law 22531
subst 22530 22360 22334 22364 22532
+ 12714 21577
+ 10315 21549
= 22534 22535
+ 3144 8
+ 3144 1
+ 5 22538
= 22537 22539
all 22540
spec 34 8075 2620
spec 22541 7799 22542
spec 22536 21870 22543
subst 22526 22527 22335 22533 22544
refl 22522
law 22546
subst 22525 22521 22335 22545 22547
+ 22513 1
+ 17 21549
= 22549 22550
spec 19561 8075 19562
spec 22551 22516 22552
subst 22520 22522 22336 22548 22553
* 51 22511
* 17 22511
+ 22555 22556
* 51 22513
* 112 22513
+ 22558 22559
= 22560 1
+ 22511 22556
+ 22513 22559
= 22563 22549
= 22559 1
+ 69 22005
* 112 12714
+ 419 22567
= 22568 1
+ 7799 22005
+ 10315 22567
= 22571 21577
= 22567 1
* 7799 112
spec 10368 112 10369
* 419 127
= 22576 3299
refl 22015
law 22578
subst 22577 69 7799 10359 22579
= 1 22576
spec 21913 112 21914
subst 22581 22015 22005 22582 22579
subst 22573 22015 22574 22580 22583
subst 22573 22574 21870 22575 22584
refl 22570
law 22586
subst 22572 22005 21870 22585 22587
+ 1 22567
= 22568 22589
refl 22566
law 22591
subst 22590 69 7799 10359 22592
subst 22569 22570 22516 22588 22593
* 112 25
+ 419 324
= 22595 22596
spec 20437 5 20438
spec 22597 8075 22598
subst 22565 22566 22516 22594 22599
refl 22562
law 22601
subst 22564 22556 22516 22600 22602
+ 1 22559
= 22560 22604
= 22558 1
+ 233 21674
* 51 12714
+ 12096 22608
= 22609 1
+ 5 21674
+ 17 22608
= 22612 25
spec 56 8075 2620
refl 22611
law 22615
subst 22613 21674 8075 22614 22616
+ 1 22608
= 22609 22618
refl 22607
law 22620
subst 22619 233 5 13455 22621
subst 22610 22611 22511 22617 22622
spec 21008 8075 21009
subst 22606 22607 22511 22623 22624
refl 22557
law 22626
subst 22605 22555 22511 22625 22627
subst 22561 22562 22517 22603 22628
spec 22476 22511 22477
subst 22515 22557 22517 22629 22630
subst 22515 22517 22336 22554 22631
* 22090 14675
* 2456 22175
= 22634 21082
= 22175 1
* 2456 5
* 6957 17
= 22638 1
+ 233 148
+ 12096 146
= 22641 1
+ 5 148
+ 17 146
= 22644 25
refl 22643
law 22646
subst 22645 148 8075 20943 22647
+ 1 146
= 22641 22649
refl 22640
law 22651
subst 22650 233 5 13455 22652
subst 22642 22643 22511 22648 22653
spec 21103 5 21104
subst 22639 22640 22511 22654 22655
= 22175 8087
refl 14675
law 22658
subst 22657 369 2456 20583 22659
subst 22636 22637 22511 22656 22660
refl 22633
law 22662
subst 22635 14675 22511 22661 22663
* 1 22175
= 22325 22665
refl 22319
law 22667
subst 22666 168 22090 22497 22668
subst 22327 22633 22512 22664 22669
subst 22327 22512 22336 22632 22670
subst 22327 22336 22328 22510 22671
subst 22327 22328 16410 22333 22672
subst 22326 22319 16410 22673 22668
* 17936 1
= 22675 22201
= 1 22322
= 22322 1
* 583 369
* 22679 16410
* 590 632
* 22681 17936
* 1 17936
= 22682 22683
spec 6001 369 6002
refl 22680
law 22686
subst 22684 22679 16410 22685 22687
= 1 22682
* 22681 1
* 590 642
= 22690 22691
spec 6013 369 6014
spec 22692 16410 22693
subst 22689 22680 22320 22694 22687
subst 22678 22680 22149 22688 22695
refl 22320
law 22697
subst 22677 22320 22149 22696 22698
refl 22150
law 22700
subst 22676 22149 22320 22699 22701
subst 22324 16410 22319 22674 22702
* 22175 1
* 16957 22704
* 22325 3291
= 22705 22706
* 17003 59
* 639 3263
= 22708 22709
all 22710
* 12071 59
* 1376 70
= 22712 22713
all 22714
all 22715
spec 425 168 2620
spec 22716 583 22717
spec 22711 14675 22718
spec 22707 22184 22719
subst 22318 22321 22150 22703 22720
refl 22205
law 22722
subst 22317 22205 22150 22721 22723
refl 22199
law 22725
subst 22316 22150 22205 22724 22726
subst 22204 22207 22190 22314 22727
+ 22196 1
= 22197 22729
refl 22195
law 22731
subst 22730 22148 22151 2620 22732
subst 22198 22199 22190 22728 22733
+ 22177 1
* 17937 22735
+ 22196 22292
= 22736 22737
* 22165 8
+ 22166 22298
= 22739 22740
all 22741
spec 74 16411 2620
spec 22742 22185 22743
spec 22738 1 22744
subst 22193 22195 22190 22734 22745
mp 22191 22192 22746
intro 22747
mp 22183 22187 22748
intro 22749
mp 22174 2620 22750
intro 22751
gen 22752
mp 22154 22163 22753
intro 22754
dne 22755
mp 22147 2620 22756
intro 22757
gen 22758
mp 22073 22138 22759
intro 22760
dne 22761
mp 22070 2620 22762
intro 22763
gen 22764
mp 449 2620 22765
intro 22766
dne 22767
intro 22768
intro 22769
intro 22770
intro 22771
gen 22772
gen 22773
gen 22774
gen 22775
mp 472 22060 22776
intro 22777
* 2126 69
= 22779 1
* 112 83
* 112 69
* 127 22782
= 22783 1
* 112 8081
* 146 148
= 1 22786
spec 22395 70 22396
refl 421
law 22789
subst 22787 421 22785 22788 22790
= 22783 3245
= 22782 1
* 17 148
= 1 22794
= 22794 1
= 22794 70
refl 8081
law 22798
subst 22797 70 8087 21626 22799
subst 22796 22003 21866 22024 22800
subst 22795 8081 21866 22801 22799
* 17 64
= 22365 1
* 1 69
= 22374 59
refl 22805
law 22807
subst 22806 69 7799 10359 22808
* 8087 5
spec 21620 5 21621
* 70 5
= 22386 8087
refl 22812
law 22814
subst 22813 70 8087 21626 22815
= 1 22386
spec 10334 5 21631
subst 22817 22812 22803 22818 22815
subst 22804 22812 22810 22816 22819
subst 22804 22810 22805 22811 22820
subst 22804 22805 21866 22809 22821
= 22782 324
refl 83
law 22824
subst 22823 59 64 8090 22825
subst 22793 22803 21866 22822 22826
subst 22793 21866 8081 22802 22827
refl 22781
law 22829
subst 22792 83 8081 22828 22830
subst 22784 22785 421 22791 22831
spec 20919 59 20920
subst 22780 22781 421 22832 22833
gen 22834
gen 22835
gen 22836
gen 22837
mp 426 22778 22838
intro 22839
spec 408 1 2620
mp 315 22841 2620
* 17 21515
s 22843
= 1403 22844
imp 22845 89
all 22846
imp 22847 89
s 59
* 6 22849
= 22850 412
spec 22846 22849 2620
s 64
* 193 22853
* 1 1
* 1 22855
s 22856
= 22854 22857
subst 2847 5 193 2620 3139
* 6 5
s 22860
* 6682 22861
= 22862 1
+ 22855 22856
+ 22855 22864
+ 22855 22865
+ 1 22866
+ 1 22867
+ 1 22868
+ 51 22869
+ 51 22870
* 193 193
* 193 22872
s 22873
* 6 6
* 6 22875
s 22876
= 1 22877
= 22877 1
+ 22870 51
+ 410 411
+ 410 22881
+ 410 22882
+ 5 22883
+ 5 22884
+ 5 22885
+ 51 22886
+ 22887 51
= 22888 1
+ 22869 51
+ 51 22890
+ 22886 51
+ 51 22892
= 22893 302
= 22892 1
+ 51 22868
+ 1 22896
spec 21038 22868 21040
+ 22868 51
+ 1 22899
+ 22885 51
+ 5 22901
= 22902 8
= 22901 1
+ 51 22867
+ 1 22905
spec 21038 22867 21040
+ 22867 51
+ 1 22908
+ 22884 51
+ 5 22910
= 22911 8
= 22910 1
+ 51 22866
+ 1 22914
spec 21038 22866 21040
+ 22866 51
+ 1 22917
+ 22883 51
+ 5 22919
= 22920 8
= 22919 1
+ 51 22865
+ 22855 22923
+ 410 302
+ 410 1
+ 51 22926
= 22925 22927
+ 21515 8
+ 21515 1
+ 5 22930
= 22929 22931
all 22932
spec 34 22855 2620
spec 22933 51 22934
spec 22928 22865 22935
+ 22865 51
+ 22855 22937
+ 22882 51
+ 410 22939
= 22940 22926
= 22939 1
+ 51 22864
+ 22855 22943
spec 22928 22864 22935
+ 22864 51
+ 22855 22946
+ 22881 51
+ 410 22948
= 22949 22926
= 22948 1
+ 51 22856
+ 22855 22952
spec 22928 22856 22935
+ 22856 51
+ 22855 22955
+ 411 51
+ 410 22957
= 22958 22926
+ 411 1
+ 1 411
= 22960 22961
spec 15 22856 2620
spec 22962 51 22963
refl 22956
law 22965
subst 22959 22955 22952 22964 22966
+ 22881 1
+ 410 22960
= 22968 22969
+ 21515 5
+ 22971 1
= 22972 22929
all 22973
spec 23 22855 2620
spec 22974 22856 22975
spec 22970 51 22976
subst 22951 22956 22953 22967 22977
subst 22951 22953 22943 22954 22978
refl 22947
law 22980
subst 22950 22946 22943 22979 22981
+ 22882 1
+ 410 22968
= 22983 22984
spec 22974 22864 22975
spec 22985 51 22986
subst 22942 22947 22944 22982 22987
subst 22942 22944 22923 22945 22988
refl 22938
law 22990
subst 22941 22937 22923 22989 22991
+ 22883 1
+ 410 22983
= 22993 22994
spec 22974 22865 22975
spec 22995 51 22996
subst 22922 22938 22924 22992 22997
subst 22922 22924 22914 22936 22998
refl 22918
law 23000
subst 22921 22917 22914 22999 23001
+ 22884 1
+ 5 22993
= 23003 23004
spec 22 22866 19602
spec 23005 51 23006
subst 22913 22918 22915 23002 23007
subst 22913 22915 22905 22916 23008
refl 22909
law 23010
subst 22912 22908 22905 23009 23011
+ 22885 1
+ 5 23003
= 23013 23014
spec 22 22867 19602
spec 23015 51 23016
subst 22904 22909 22906 23012 23017
subst 22904 22906 22896 22907 23018
refl 22900
law 23020
subst 22903 22899 22896 23019 23021
+ 22886 1
+ 5 23013
= 23023 23024
spec 22 22868 19602
spec 23025 51 23026
subst 22895 22900 22897 23022 23027
subst 22895 22897 22870 22898 23028
refl 22891
law 23030
subst 22894 22890 22870 23029 23031
+ 22887 1
+ 51 23023
= 23033 23034
spec 11858 22869 11859
spec 23035 51 23036
subst 22889 22891 22871 23032 23037
s 22870
= 1 22888
+ 22870 0
s 23041
+ 22887 0
s 23043
= 23044 193
add0 22870
law 23046
refl 23042
law 23048
subst 23045 23041 22870 23047 23049
addS 22870 0
law 23051
subst 22889 23042 23039 23050 23052
refl 22880
law 23054
subst 23040 22880 23039 23053 23055
= 22877 193
= 22876 1
+ 1 22855
+ 1 23059
+ 51 23060
* 302 23061
+ 5 410
+ 5 23063
+ 51 23064
* 6070 23065
= 23066 1
+ 1 22865
+ 23061 23068
+ 5 22882
+ 23065 23070
= 23071 1
+ 23060 23068
+ 51 23073
+ 23064 23070
+ 51 23075
= 23076 302
= 23075 1
+ 23059 23068
+ 1 23079
+ 23063 23070
+ 5 23081
= 23082 8
= 23081 1
+ 22855 23068
+ 1 23085
+ 410 23070
+ 5 23087
= 23088 8
+ 410 8
+ 5 22926
= 23090 23091
spec 22933 1 22934
spec 23092 22865 23093
refl 23086
law 23095
subst 23089 23085 22867 23094 23096
+ 23063 1
= 23098 23091
spec 22 22855 19602
spec 23099 23068 23100
subst 23084 23086 22868 23097 23101
refl 23080
law 23103
subst 23083 23079 22868 23102 23104
+ 23064 1
+ 5 23098
= 23106 23107
spec 22 23059 19602
spec 23108 23068 23109
subst 23078 23080 22869 23105 23110
refl 23074
law 23112
subst 23077 23073 22869 23111 23113
+ 23065 1
+ 51 23106
= 23115 23116
spec 11858 23060 11859
spec 23117 23068 23118
subst 23072 23074 22870 23114 23119
* 51 23061
* 1 23061
+ 23121 23122
* 51 23065
* 5 23065
+ 23124 23125
= 23126 1
+ 23061 23122
+ 23065 23125
= 23129 23115
= 23125 1
* 1 23060
+ 52 23132
* 5 23064
+ 10221 23134
= 23135 1
+ 1 23132
+ 5 23134
= 23138 8
= 23134 1
* 1 23059
+ 22855 23141
* 5 23063
+ 410 23143
= 23144 22926
* 5 8
+ 410 59
= 23146 23147
spec 73 1 19701
spec 23148 22855 23149
refl 23142
law 23151
subst 23145 23141 22864 23150 23152
spec 23148 23059 23149
subst 23140 23142 22865 23153 23154
refl 23137
law 23156
subst 23139 23132 22865 23155 23157
+ 1 23134
= 23135 23159
refl 23133
law 23161
subst 23160 52 1 10224 23162
subst 23136 23137 23068 23158 23163
spec 19715 23060 19716
subst 23131 23133 23068 23164 23165
refl 23128
law 23167
subst 23130 23122 23068 23166 23168
+ 1 23125
= 23126 23170
= 23124 1
* 51 23060
+ 21671 23173
* 51 23064
+ 21671 23175
= 23176 1
+ 51 23173
+ 51 23175
= 23179 302
= 23175 1
* 51 23059
+ 55 23182
* 51 23063
+ 233 23184
= 23185 1
+ 1 23182
+ 5 23184
= 23188 8
= 23184 1
* 51 22855
+ 55 23191
* 51 410
+ 233 23193
= 23194 1
+ 1 23191
+ 5 23193
= 23197 8
spec 56 22855 2620
refl 23196
law 23200
subst 23198 23191 22855 23199 23201
+ 1 23193
= 23194 23203
refl 23192
law 23205
subst 23204 55 1 13818 23206
subst 23195 23196 23059 23202 23207
spec 13300 1 13301
spec 13299 22855 23209
subst 23190 23192 23059 23208 23210
refl 23187
law 23212
subst 23189 23182 23059 23211 23213
+ 1 23184
= 23185 23215
refl 23183
law 23217
subst 23216 55 1 13818 23218
subst 23186 23187 23060 23214 23219
spec 13299 23059 23209
subst 23181 23183 23060 23220 23221
refl 23178
law 23223
subst 23180 23173 23060 23222 23224
+ 1 23175
= 23176 23226
refl 23174
law 23228
subst 23227 21671 51 21686 23229
subst 23177 23178 23061 23225 23230
spec 21693 23060 21694
subst 23172 23174 23061 23231 23232
refl 23123
law 23234
subst 23171 23121 23061 23233 23235
subst 23127 23128 23069 23169 23236
spec 6074 1 6075
spec 6073 23061 23238
subst 23067 23123 23069 23237 23239
subst 23067 23069 22870 23120 23240
* 302 22872
* 6070 22875
= 23243 6071
= 22875 1
* 302 302
* 6070 6070
= 23247 1
+ 302 23059
spec 11857 23059 22125
* 1 302
+ 21691 23251
* 51 6070
* 5 6070
+ 23253 23254
= 23255 1
+ 302 23251
+ 6070 23254
= 23258 11855
= 23254 1
+ 52 22855
+ 10221 410
+ 1 410
= 23262 23263
refl 23261
law 23265
subst 23264 52 1 10224 23266
spec 19715 1 19716
subst 23260 23261 23059 23267 23268
refl 23257
law 23270
subst 23259 23251 23059 23269 23271
+ 1 23254
= 23255 23273
= 23253 1
+ 21671 233
= 23276 1
+ 51 55
+ 51 233
= 23279 302
refl 23278
law 23281
subst 23280 55 1 13818 23282
+ 1 233
= 23276 23284
refl 21692
law 23286
subst 23285 21671 51 21686 23287
subst 23277 23278 302 23283 23288
spec 21693 1 21694
subst 23275 21692 302 23289 23290
refl 23252
law 23292
subst 23274 21691 302 23291 23293
subst 23256 23257 23249 23272 23294
spec 6073 302 23238
subst 23248 23252 23249 23295 23296
subst 23248 23249 23061 23250 23297
* 302 193
* 6070 6
= 23300 6071
refl 23299
law 23302
subst 23301 193 302 6902 23303
* 1 6
= 22875 23305
refl 22872
law 23307
subst 23306 193 302 6902 23308
subst 23245 23299 23246 23304 23309
subst 23245 23246 23061 23298 23310
refl 23242
law 23312
subst 23244 22872 23061 23311 23313
* 1 22875
= 22876 23315
refl 22873
law 23317
subst 23316 193 302 6902 23318
subst 23058 23242 23062 23314 23319
subst 23058 23062 22870 23241 23320
refl 22874
law 23322
subst 23057 22873 22870 23321 23323
subst 22879 23039 22880 23056 23324
subst 22879 22880 22871 23038 23325
subst 22878 22874 22871 23326 23323
+ 51 302
+ 51 23059
* 23328 23329
+ 51 6070
+ 51 23063
* 23331 23332
= 23333 1
+ 1 23068
+ 51 23335
+ 23329 23336
+ 5 23070
+ 51 23338
+ 23332 23339
= 23340 1
+ 23059 23336
+ 51 23342
+ 23063 23339
+ 51 23344
= 23345 302
= 23344 1
+ 22855 23336
+ 1 23348
+ 410 23339
+ 5 23350
= 23351 8
= 23350 1
+ 22855 23335
+ 51 23354
+ 410 23338
+ 51 23356
= 23357 302
= 23356 1
spec 23092 23068 23093
subst 23359 23086 22868 23097 23360
refl 23355
law 23362
subst 23358 23354 22868 23361 23363
spec 22928 23335 22935
subst 23353 23355 22896 23364 23365
refl 23349
law 23367
subst 23352 23348 22896 23366 23368
spec 23099 23336 23100
subst 23347 23349 22897 23369 23370
subst 23347 22897 22870 22898 23371
refl 23343
law 23373
subst 23346 23342 22870 23372 23374
+ 23332 1
+ 51 23098
= 23376 23377
spec 11858 23059 11859
spec 23378 23336 23379
subst 23341 23343 22871 23375 23380
* 51 23329
* 302 23329
+ 23382 23383
* 51 23332
* 6070 23332
+ 23385 23386
= 23387 1
+ 23329 23383
+ 23332 23386
= 23390 23376
= 23386 1
+ 1 22864
+ 23329 23393
+ 5 22881
+ 23332 23395
= 23396 1
+ 23059 23393
+ 51 23398
+ 23063 23395
+ 51 23400
= 23401 302
= 23400 1
+ 22855 23393
+ 1 23404
+ 410 23395
+ 5 23406
= 23407 8
spec 23092 22864 23093
refl 23405
law 23410
subst 23408 23404 23068 23409 23411
spec 23099 23393 23100
subst 23403 23405 23335 23412 23413
refl 23399
law 23415
subst 23402 23398 23335 23414 23416
spec 23378 23393 23379
subst 23397 23399 23336 23417 23418
* 1 23329
+ 23382 23420
* 5 23332
+ 23385 23422
= 23423 1
+ 23329 23420
+ 23332 23422
= 23426 23376
= 23422 1
+ 52 23141
+ 10221 23143
= 23430 1
+ 1 23141
+ 5 23143
= 23433 8
refl 23432
law 23435
subst 23434 23141 22864 23150 23436
+ 1 23143
= 23430 23438
refl 23429
law 23440
subst 23439 52 1 10224 23441
subst 23431 23432 23393 23437 23442
spec 19715 23059 19716
subst 23428 23429 23393 23443 23444
refl 23425
law 23446
subst 23427 23420 23393 23445 23447
+ 1 23422
= 23423 23449
= 23385 1
+ 21671 23182
+ 21671 23184
= 23453 1
+ 51 23182
+ 51 23184
= 23456 302
refl 23455
law 23458
subst 23457 23182 23059 23211 23459
= 23453 23215
refl 23452
law 23462
subst 23461 21671 51 21686 23463
subst 23454 23455 23329 23460 23464
spec 21693 23059 21694
subst 23451 23452 23329 23465 23466
refl 23421
law 23468
subst 23450 23382 23329 23467 23469
subst 23424 23425 23394 23448 23470
spec 6073 23329 23238
subst 23392 23421 23394 23471 23472
subst 23392 23394 23336 23419 23473
refl 23389
law 23475
subst 23391 23383 23336 23474 23476
+ 1 23386
= 23387 23478
refl 23384
law 23480
subst 23479 23382 23329 23467 23481
subst 23388 23389 23337 23477 23482
* 23331 1
+ 55 6071
= 23484 23485
spec 6074 302 6075
spec 23486 23329 23487
subst 23334 23384 23337 23483 23488
subst 23334 23337 22871 23381 23489
* 193 1
s 23491
* 23328 23492
* 23331 22861
= 23494 23484
= 22861 1
+ 23059 51
+ 23063 51
= 23498 1
+ 51 22855
+ 1 23500
spec 21038 22855 21040
+ 22855 51
+ 1 23503
+ 410 51
+ 5 23505
= 23506 8
= 22926 23263
spec 15 22855 2620
spec 23508 51 23509
refl 23504
law 23511
subst 23507 23503 23500 23510 23512
spec 23099 51 23100
subst 23499 23504 23501 23513 23514
subst 23499 23501 23329 23502 23515
s 23059
= 1 23498
+ 23059 0
s 23519
+ 23063 0
s 23521
= 23522 193
add0 23059
law 23524
refl 23520
law 23526
subst 23523 23519 23059 23525 23527
addS 23059 0
law 23529
subst 23499 23520 23517 23528 23530
refl 23497
law 23532
subst 23518 23497 23517 23531 23533
= 22861 193
= 22860 1
* 302 1
* 6070 5
= 23538 1
+ 55 22855
+ 233 410
= 23541 23263
refl 23540
law 23543
subst 23542 55 1 13818 23544
spec 6073 1 23238
subst 23539 23540 23059 23545 23546
= 22860 64
refl 23491
law 23549
subst 23548 193 302 6902 23550
subst 23536 23537 23059 23547 23551
refl 23492
law 23553
subst 23535 23491 23059 23552 23554
subst 23496 23517 23497 23534 23555
subst 23496 23497 23329 23516 23556
refl 23493
law 23558
subst 23495 23492 23329 23557 23559
* 1 22861
= 22862 23561
s 193
= 6682 1
+ 302 51
+ 6070 51
= 23566 1
+ 51 6882
+ 51 2589
= 23569 302
refl 23568
law 23571
subst 23570 6882 302 6884 23572
spec 11857 51 22125
subst 23567 23568 23328 23573 23574
s 302
= 1 23566
+ 302 0
s 23578
+ 6070 0
s 23580
= 23581 193
add0 302
law 23583
refl 23579
law 23585
subst 23582 23578 302 23584 23586
addS 302 0
law 23588
subst 23567 23579 23576 23587 23589
refl 23565
law 23591
subst 23577 23565 23576 23590 23592
= 6682 193
refl 23563
law 23595
subst 23594 193 302 6902 23596
subst 23564 23576 23565 23593 23597
subst 23564 23565 23328 23575 23598
* 23563 23492
refl 23600
law 23601
subst 23562 23563 23328 23599 23602
subst 22863 23493 23330 23560 23603
subst 22863 23330 22871 23490 23604
subst 22863 22871 22874 23327 23605
subst 22858 193 5 22859 23606
mp 22851 22852 23607
intro 23608
mp 22848 2620 23609
intro 23610
gen 23611
mp 196 22842 23612
intro 23613
dne 23614
intro 23615
gen 23616
mp 418 22840 23617
intro 23618
spec 2801 1 2802
mp 315 23620 2620
mp 2799 23621 8242
intro 23622
mp 192 8254 23623
intro 23624
gen 23625
mp 409 23619 23626
intro 23627
imp 396 89
all 23629
= 18308 17
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
imp 687 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
* 193 5
spec 386 23641 2620
spec 23640 17 23642
imp 695 89
all 23644
imp 23645 89
spec 23644 1 2620
imp 18315 695
* 452 1
+ 23649 5
= 23650 583
imp 23651 89
all 23652
imp 23653 89
imp 23654 89
imp 16145 23655
imp 23656 89
imp 23657 16154
all 23658
= 389 590
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
imp 257 23664
imp 23665 89
= 590 259
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
imp 257 23671
imp 23672 89
imp 23666 23673
all 23674
all 23675
spec 400 112 2620
spec 23676 17 23677
spec 23659 5 23678
spec 23648 1 23679
mp 396 23680 2620
mp 266 23647 23681
intro 23682
mp 23646 2620 23683
intro 23684
gen 23685
mp 23630 23643 23686
intro 23687
dne 23688
gen 23689
gen 23690
gen 23691
mp 407 23628 23692
intro 23693
mp 395 2620 18454
intro 23695
dne 23696
mp 257 2620 23697
mp 393 2620 2620
intro 23699
intro 23700
mp 395 2620 23701
intro 23702
dne 23703
spec 535 1 2620
= 1 18467
subst 23706 389 127 2620 18475
subst 14638 389 259 18476 23707
mp 260 23705 23708
intro 23709
mp 537 2620 23710
intro 23711
gen 23712
mp 392 23704 23713
intro 23714
dne 23715
mp 263 23698 23716
intro 23717
intro 23718
gen 23719
gen 23720
gen 23721
gen 23722
mp 401 23694 23723
intro 23724
= 375 168
imp 23726 89
all 23727
imp 23728 89
imp 23729 89
imp 373 23730
imp 23731 89
imp 23732 89
all 23733
imp 23734 89
imp 385 23735
all 23736
= 7 168
imp 23738 89
all 23739
imp 23740 89
+ 1403 5
= 23742 0
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
imp 23741 23747
imp 23748 89
imp 23749 89
all 23750
imp 23751 89
ind 385
+ 58 0
= 23754 0
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
imp 306 23759
imp 23760 89
spec 23750 0 2620
mp 306 2620 22075
* 193 0
+ 23764 0
= 23765 0
spec 23756 0 2620
* 6 0
+ 23768 0
= 23769 1
mul0 193
law 23771
add0 23764
law 23773
subst 23770 23764 0 23772 23774
mp 23766 23767 23775
intro 23776
mp 23758 23763 23777
intro 23778
mp 23761 23762 23779
intro 23780
mp 23752 23753 23781
+ 642 5
= 23783 369
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
imp 9786 23788
imp 23789 89
imp 23790 89
all 23791
imp 23792 89
mp 379 2620 2620
intro 23794
intro 23795
mp 381 2620 23796
intro 23797
dne 23798
+ 11191 5
= 23800 632
imp 23801 89
all 23802
imp 23803 89
imp 23804 89
imp 21279 23805
imp 23806 89
imp 23807 89
all 23808
imp 23809 89
= 6 369
imp 23811 89
= 6848 632
imp 23813 89
all 23814
imp 23815 89
+ 642 168
= 23817 369
imp 23818 89
all 23819
imp 23820 89
imp 23821 89
imp 23816 23822
imp 23823 89
spec 23808 6 2620
imp 22105 89
imp 23826 8919
imp 15251 23827
spec 210 6 2620
spec 23828 369 23829
mp 17672 23830 2620
mp 23812 23831 2620
mp 23816 2620 23832
+ 374 6
= 23834 168
spec 23819 1 2620
+ 639 168
= 23837 1
s 375
s 18497
= 23840 193
refl 23839
law 23842
subst 23841 375 17 2620 23843
addS 374 5
law 23845
subst 23838 23839 168 23844 23846
mp 23835 23836 23847
intro 23848
mp 23821 23833 23849
intro 23850
mp 23824 23825 23851
intro 23852
mp 23810 2620 23853
intro 23854
+ 642 0
= 23856 369
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
imp 11055 23861
imp 23862 89
spec 23808 0 2620
spec 306 112 2620
mp 11055 2620 23865
* 369 193
+ 23867 0
= 23868 168
spec 23858 193 2620
+ 18899 0
= 23871 1
+ 374 369
= 18744 1
+ 64 1
+ 64 168
= 23875 23876
= 1 632
= 1 168
refl 6
law 23880
subst 23879 6 369 2620 23881
refl 369
law 23883
subst 23878 369 6 23882 23884
+ 58 6
refl 23886
law 23887
subst 23877 6 369 23885 23888
subst 23874 23834 168 23847 23889
mulS 369 1
law 23891
add0 23867
law 23893
subst 23872 23867 23873 23892 23894
subst 23872 23873 168 23890 23895
mp 23869 23870 23896
intro 23897
mp 23860 23866 23898
intro 23899
mp 23863 23864 23900
intro 23901
mp 23810 2620 23902
intro 23903
mp 23812 23855 23904
intro 23905
dne 23906
mp 23810 2620 23907
intro 23908
gen 23909
mp 378 23799 23910
intro 23911
dne 23912
intro 23913
mp 381 2620 18636
intro 23915
dne 23916
mp 373 23914 23917
mp 23793 2620 23918
intro 23919
gen 23920
mp 384 2620 23921
intro 23922
dne 23923
intro 23924
gen 23925
mp 23737 23782 23926
gen 23927
mp 387 23725 23928
intro 23929
imp 8924 354
imp 315 23931
all 23932
imp 23933 358
imp 23934 89
imp 23935 89
imp 315 23936
imp 23937 89
imp 23938 89
all 23939
imp 23940 89
imp 366 23941
all 23942
imp 6819 354
imp 315 23944
all 23945
imp 23946 200
imp 23947 89
imp 23948 89
imp 315 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
ind 366
= 59 168
imp 23956 89
all 23957
imp 23958 89
imp 6819 23959
imp 315 23960
all 23961
imp 102 89
imp 23962 23963
imp 23964 89
imp 23965 89
imp 306 23966
imp 23967 89
spec 23952 193 2620
spec 181 0 2620
imp 108 315
imp 311 23971
all 23972
spec 125 51 2620
spec 23973 1 23974
spec 23972 0 23975
mp 315 23976 2620
mp 6819 23977 2620
mp 6765 23970 23978
intro 23979
dne 23980
intro 23981
intro 23982
gen 23983
mp 23962 2620 23984
mp 102 23985 18290
intro 23986
mp 23965 23763 23987
intro 23988
mp 23968 23969 23989
intro 23990
mp 23954 23955 23991
= 8 632
imp 23993 89
all 23994
imp 23995 89
imp 23996 354
imp 315 23997
all 23998
imp 706 89
imp 23999 24000
imp 24001 89
imp 24002 89
imp 315 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
* 5 168
= 302 24009
imp 24010 89
all 24011
imp 24012 89
* 17 369
= 59 24014
imp 24015 89
all 24016
imp 24017 89
imp 8924 24018
imp 315 24019
all 24020
= 113 24009
imp 24022 89
all 24023
imp 24024 89
imp 24025 89
imp 24021 24026
imp 24027 89
imp 24028 89
imp 24013 24029
imp 24030 89
spec 24006 23305 2620
spec 322 1 2620
spec 321 6 24033
mp 315 24034 2620
spec 306 5 2620
mp 6857 24035 24036
mp 24013 2620 24037
imp 23879 89
= 70 112
imp 24040 89
all 24041
imp 24042 89
= 70 148
imp 24044 89
all 24045
imp 24046 89
imp 24043 24047
spec 335 1 2620
spec 334 5 24049
spec 24048 168 24050
imp 434 487
imp 315 24052
spec 24053 1 2620
mp 315 24054 2620
spec 337 17 21397
spec 209 168 18987
mp 8924 24057 2620
mp 24039 24058 2620
mp 373 24056 24059
mp 350 24055 24060
mp 354 24051 24061
mp 24018 2620 24062
intro 24063
= 64 24009
spec 24016 5 2620
= 8087 24014
subst 8239 1 168 2620 8241
* 1 369
= 374 24069
spec 66 168 2620
spec 24070 5 24071
subst 24067 168 1 24068 24072
mp 24065 24066 24073
intro 24074
mp 24018 2620 24075
intro 24076
mp 24039 24064 24077
intro 24078
dne 24079
intro 24080
intro 24081
gen 24082
mp 24021 2620 24083
= 8 24009
imp 24085 89
all 24086
imp 24087 89
spec 17462 1 17463
spec 19142 23305 24089
mp 121 24090 2620
spec 345 1 2620
spec 344 6 24092
mp 6857 24093 24036
mp 24088 24091 24094
mp 24025 24084 24095
intro 24096
mp 24028 24038 24097
intro 24098
mp 24031 24032 24099
intro 24100
intro 24101
mp 121 2620 2620
intro 24103
intro 24104
mp 359 2620 24105
intro 24106
dne 24107
mp 121 24102 24108
intro 24109
mp 357 2620 2620
intro 24111
intro 24112
mp 359 2620 24113
intro 24114
dne 24115
mp 357 24110 24116
intro 24117
mp 360 2620 2620
intro 24119
intro 24120
mp 362 2620 24121
intro 24122
dne 24123
mp 360 24118 24124
intro 24125
mp 362 2620 17633
intro 24127
dne 24128
mp 315 24126 24129
intro 24130
mp 363 24131 2620
mp 24008 2620 24132
intro 24133
gen 24134
mp 365 2620 24135
intro 24136
dne 24137
intro 24138
gen 24139
mp 23943 23992 24140
gen 24141
mp 368 23930 24142
intro 24143
+ 19655 1
= 24145 69
imp 24146 89
all 24147
imp 24148 89
= 25 19655
imp 24150 89
all 24151
imp 24152 89
= 113 20423
imp 24154 89
all 24155
imp 24156 89
+ 20423 1
= 24158 5
imp 24159 89
all 24160
imp 24161 89
imp 24162 121
imp 24157 24163
spec 19143 10221 19144
spec 24164 59 24165
= 5 10221
spec 18994 10221 18995
= 1 19655
refl 10221
law 24170
subst 24169 10221 5 19673 24171
mp 24167 24168 24172
mp 24153 24166 24173
= 24158 148
imp 24175 89
all 24176
imp 24177 89
imp 315 24178
imp 9523 24179
= 147 20434
imp 24181 89
all 24182
imp 24183 89
imp 108 24184
imp 9579 24185
all 24186
= 6029 112
imp 24188 89
all 24189
imp 24190 89
+ 10318 1
= 24192 148
imp 24193 89
all 24194
imp 24195 89
imp 108 24196
imp 24191 24197
all 24198
all 24199
spec 157 5 2620
spec 24200 5 24201
spec 24187 51 24202
spec 24180 1 24203
mp 9964 24204 17666
mp 315 24205 2620
mp 24149 24174 24206
intro 24207
gen 24208
gen 24209
mp 346 24144 24210
intro 24211
+ 2517 1
= 24213 2589
imp 24214 89
all 24215
imp 24216 89
= 12220 18
imp 24218 89
all 24219
imp 24220 89
imp 24221 19140
all 24222
spec 166 5 2620
spec 24223 1 24224
spec 164 51 24225
= 169 2589
imp 24227 89
all 24228
imp 24229 89
= 24213 168
imp 24231 89
all 24232
imp 24233 89
+ 6237 1
= 24235 369
imp 24236 89
all 24237
imp 24238 89
= 24235 5
imp 24240 89
all 24241
imp 24242 89
imp 15251 24243
imp 24239 24244
+ 6333 1
= 24246 17
imp 24247 89
all 24248
imp 24249 89
= 24246 5
imp 24251 89
all 24252
imp 24253 89
imp 108 24254
imp 24250 24255
all 24256
spec 125 2589 2620
spec 24257 6 24258
spec 24245 6882 24259
= 2589 6
imp 22108 24243
spec 110 2589 2620
spec 24262 6 24263
subst 23879 6 6070 22118 23881
subst 22108 6070 6 24265 22106
mp 24261 24264 24266
mp 24234 24260 24267
= 7 2589
imp 24269 89
all 24270
imp 24271 89
= 736 168
imp 24273 89
all 24274
imp 24275 89
imp 186 15251
imp 24276 24277
spec 15256 193 15257
spec 24278 6882 24279
mp 173 24280 2620
= 193 6882
imp 6881 186
spec 110 193 2620
spec 24283 6882 24284
subst 2590 6882 302 6884 6900
subst 6881 302 6882 24286 6902
mp 24282 24285 24287
mp 24272 24281 24288
mp 24230 24268 24289
mp 24217 24226 24290
intro 24291
gen 24292
gen 24293
mp 339 24212 24294
intro 24295
= 3245 419
imp 24297 89
all 24298
imp 24299 89
* 112 64
= 24301 69
spec 24298 64 2620
* 127 7799
= 24304 1
* 324 5
* 20434 17
= 24307 8087
refl 24306
law 24309
subst 24308 324 17 2620 24310
= 1 24307
spec 3172 1 3173
spec 20469 5 24313
subst 24312 24306 24301 24314 24310
subst 24305 24306 69 24311 24315
mp 24302 24303 24316
intro 24317
mp 24300 2620 24318
intro 24319
gen 24320
mp 327 2620 24321
intro 24322
dne 24323
intro 24324
gen 24325
gen 24326
gen 24327
mp 336 24296 24328
intro 24329
+ 21671 1
= 24331 69
imp 24332 89
all 24333
imp 24334 89
= 302 21671
imp 24336 89
all 24337
imp 24338 89
= 24331 5
imp 24340 89
all 24341
imp 24342 89
imp 24343 315
imp 24339 24344
spec 23973 21671 23974
spec 24345 59 24346
= 51 21671
= 51 1
imp 24349 315
spec 110 51 2620
spec 24350 21671 24351
= 1 21671
refl 21671
law 24354
subst 24353 21671 51 21686 24355
mp 24348 24352 24356
mp 24339 24347 24357
= 24331 148
imp 24359 89
all 24360
imp 24361 89
imp 315 24362
imp 564 24363
= 19199 20434
imp 24365 89
all 24366
imp 24367 89
imp 108 24368
imp 430 24369
all 24370
spec 19214 5 19215
spec 24371 51 24372
spec 24364 1 24373
mp 311 24374 2620
mp 315 24375 2620
mp 24335 24358 24376
intro 24377
intro 24378
gen 24379
gen 24380
mp 323 24330 24381
intro 24382
imp 97 306
spec 175 0 2620
spec 24384 1 24385
mp 97 24386 8203
gen 24387
mp 307 24383 24388
intro 24389
= 51 240
imp 24391 89
all 24392
imp 24393 89
imp 24394 89
imp 238 24395
imp 24396 89
= 51 259
imp 24398 89
all 24399
imp 24400 89
imp 24401 89
imp 257 24402
imp 24403 89
= 51 278
imp 24405 89
all 24406
imp 24407 89
imp 24408 89
imp 276 24409
imp 24410 89
imp 24404 24411
imp 251 24412
all 24413
all 24414
imp 24397 89
imp 24415 24416
imp 24417 89
imp 24418 89
imp 24397 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
spec 299 51 2620
s 21671
= 232 24426
imp 24427 89
all 24428
imp 24429 89
* 1 24426
+ 24431 51
= 51 24432
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
imp 24430 24437
imp 24438 89
* 168 51
s 24440
= 7 24441
imp 24442 89
all 24443
imp 24444 89
* 1 24441
+ 24446 5
= 51 24447
imp 24448 89
all 24449
imp 24450 89
imp 24451 89
imp 24445 24452
imp 24453 89
* 270 51
s 24455
= 269 24456
imp 24457 89
all 24458
imp 24459 89
* 1 24456
+ 24461 267
= 51 24462
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
imp 24460 24467
imp 24468 89
imp 24454 24469
imp 251 24470
all 24471
all 24472
imp 24439 89
imp 24473 24474
imp 24475 89
imp 24476 89
imp 24439 24477
imp 24478 89
spec 24422 51 2620
+ 231 0
= 24481 24426
spec 24428 0 2620
= 24481 1
+ 51 51
= 1 24426
= 24426 1
= 1 24485
= 24485 1
+ 51 0
s 24490
= 24491 193
refl 24491
law 24493
subst 24492 24490 51 9794 24494
addS 51 0
law 24496
subst 24489 24491 231 24495 24497
refl 24485
law 24499
subst 24488 24485 231 24498 24500
= 24426 193
refl 24426
law 24503
subst 24502 21671 51 21686 24504
subst 24487 231 24485 24501 24505
subst 24486 24426 24485 24506 24504
+ 24485 0
add0 24485
law 24509
= 24481 6886
refl 24481
law 24512
subst 24511 231 24485 24501 24513
subst 24484 24508 24485 24510 24514
subst 24484 24485 24426 24507 24515
mp 24482 24483 24516
intro 24517
mp 24430 2620 24518
* 0 24426
+ 24520 51
= 51 24521
spec 24434 0 2620
= 1 24521
= 24521 1
+ 0 51
spec 3 51 2620
= 24521 6882
= 24520 1
* 0 24485
spec 49 24485 2620
= 24520 48
refl 24520
law 24533
subst 24532 24426 24485 24506 24534
subst 24529 24530 0 24531 24535
refl 24521
law 24537
subst 24528 24520 0 24536 24538
subst 24525 24526 51 24527 24539
subst 24524 24521 51 24540 24538
mp 24522 24523 24541
intro 24542
mp 24436 24519 24543
intro 24544
mp 24439 2620 24545
mp 24473 2620 17715
mp 24439 24547 24545
intro 24548
mp 24476 24546 24549
intro 24550
mp 24479 24480 24551
intro 24552
mp 24424 24425 24553
intro 24554
mp 301 24390 24555
intro 24556
imp 117 89
= 221 220
* 112 193
= 220 24560
imp 24561 8965
imp 1770 24562
= 24560 221
= 112 5
imp 24564 24565
imp 19140 24566
all 24567
spec 226 5 2620
spec 24568 17 24569
spec 24563 1 24570
imp 24000 434
spec 206 17 2620
spec 24572 5 24573
mp 24558 24574 2620
mp 446 24571 24575
* 112 6
= 1 24577
refl 220
law 24579
subst 24578 220 221 2620 24580
mp 24559 24576 24581
subst 2847 5 17 24582 3139
mp 37 2620 24583
intro 24584
= 24560 220
imp 24586 8963
imp 132 24587
* 127 193
= 24589 221
= 127 5
imp 24590 24591
imp 17459 24592
all 24593
spec 226 17 2620
spec 24594 5 24595
spec 24588 1 24596
mp 117 24597 2620
mp 222 24598 2620
mp 37 2620 24599
intro 24600
mp 24558 24585 24601
intro 24602
dne 24603
intro 24604
gen 24605
gen 24606
gen 24607
mp 230 24557 24608
intro 24609
= 23305 0
= 127 128
= 1 10082
refl 10001
law 24614
subst 24613 10001 112 20573 24615
subst 24612 0 1 8242 24616
subst 10305 113 17 2620 24617
intro 24618
= 23875 0
= 13390 0
imp 24621 191
spec 218 64 2620
spec 24622 1 24623
+ 7799 5
= 24625 1
= 1 24009
mulS 1 5
law 24628
refl 23305
law 24630
subst 24627 23305 23875 24629 24631
subst 24626 23305 0 2620 24632
mp 24620 24624 24633
mp 191 24619 24634
intro 24635
+ 24577 23305
+ 24577 0
= 24637 24638
+ 1 24009
= 24640 6886
= 24009 0
imp 24641 24642
+ 1 24014
= 24644 13
= 24014 5
imp 24645 24646
all 24647
spec 46 23305 2620
spec 24648 0 24649
spec 24643 24577 24650
* 127 168
+ 24652 24009
= 24653 1
* 113 6
* 12219 168
= 24656 1
* 17 6
* 112 168
= 24659 1
+ 24652 0
= 1 24661
add0 24577
law 24663
refl 24638
law 24665
subst 24662 24638 24577 24664 24666
= 1 24652
refl 24577
law 24669
subst 24668 24577 24658 2620 24670
subst 24660 24577 24638 24667 24671
* 1 168
= 24656 24673
refl 24655
law 24675
subst 24674 113 17 2620 24676
subst 24657 24658 24638 24672 24677
+ 8075 112
+ 64 24679
+ 1 24680
= 1 24656
* 17469 6070
+ 5 127
* 24684 22090
= 24685 1
+ 1 64
+ 24687 24679
+ 22339 1
+ 5 13390
= 24689 24690
spec 22 64 19602
spec 24691 24679 24692
* 1 6070
* 112 6070
+ 24694 24695
* 5 22090
* 127 22090
+ 24697 24698
= 24699 1
+ 24687 24695
+ 22339 24698
= 24702 24689
= 24698 1
+ 112 8075
spec 20026 8075 20027
+ 20423 148
* 127 51
+ 24708 146
= 24709 1
+ 112 148
+ 127 146
= 24712 128
refl 24711
law 24714
subst 24713 148 8075 20943 24715
= 24709 22649
spec 53 112 2620
refl 24707
law 24719
subst 24717 20423 112 24718 24720
subst 24710 24711 24705 24716 24721
* 127 302
+ 24708 3245
= 24723 24724
spec 22417 51 22418
spec 24725 5 24726
subst 24704 24707 24705 24722 24727
subst 24704 24705 24679 24706 24728
refl 24701
law 24730
subst 24703 24695 24679 24729 24731
+ 1 24698
= 24699 24733
= 24697 1
+ 52 64
+ 10221 7799
+ 1 7799
= 24737 24738
refl 24736
law 24740
subst 24739 52 1 10224 24741
spec 19715 5 19716
subst 24735 24736 24687 24742 24743
refl 24696
law 24745
subst 24734 24694 24687 24744 24746
subst 24700 24701 24688 24732 24747
* 24684 1
+ 59 3245
= 24749 24750
spec 79 112 19726
spec 24751 6070 24752
subst 24686 24696 24688 24748 24753
subst 24686 24688 24681 24693 24754
* 17469 6
* 24684 168
= 24757 24749
refl 24756
law 24759
subst 24758 6 6070 22118 24760
spec 20026 1 20027
subst 24674 113 17469 24762 24676
subst 24657 24756 24683 24761 24763
subst 24657 24683 24681 24755 24764
subst 24682 24655 24681 24765 24676
+ 24679 24687
+ 12714 127
+ 24768 22339
= 24769 1
+ 64 112
+ 1 24771
+ 8075 24772
+ 7799 127
+ 5 24774
+ 12714 24775
= 24776 1
+ 8075 24771
+ 1 24778
+ 12714 24774
+ 5 24780
= 24781 8
+ 12714 13390
+ 7799 21549
= 24783 24784
spec 22541 64 22542
spec 24785 112 24786
refl 24779
law 24788
subst 24782 24778 24680 24787 24789
spec 22541 1 22542
spec 21551 24771 24791
subst 24777 24779 24681 24790 24792
+ 112 24687
+ 8075 24794
+ 127 22339
+ 12714 24796
= 24797 21549
= 24796 1
+ 112 64
+ 1 24800
+ 127 7799
+ 5 24802
= 24803 8
spec 20026 64 20027
refl 24801
law 24806
subst 24804 24800 24771 24805 24807
spec 20047 64 20048
subst 24799 24801 24772 24808 24809
refl 24795
law 24811
subst 24798 24794 24772 24810 24812
+ 24768 1
+ 12714 128
= 24814 24815
+ 3144 5
+ 24817 1
= 24818 22537
all 24819
spec 23 8075 2620
spec 24820 112 24821
spec 24816 24687 24822
subst 24770 24795 24773 24813 24823
subst 24770 24773 24681 24793 24824
+ 24679 23305
+ 24768 24009
= 24827 24814
= 24009 1
= 24009 59
subst 24830 6 6070 22118 24631
subst 24829 24694 24687 24744 24831
refl 24826
law 24833
subst 24828 23305 24687 24832 24834
= 24653 24640
= 24652 1
= 24652 3245
subst 24838 6 6070 22118 24670
subst 24837 24695 24679 24729 24839
refl 24637
law 24841
subst 24836 24577 24679 24840 24842
subst 24654 24826 24767 24835 24843
subst 24654 24767 24681 24825 24844
subst 24654 24681 24655 24766 24845
subst 24654 24655 24638 24678 24846
mp 24639 24651 24847
mp 24611 24636 24848
mp 8963 2620 24849
intro 24850
gen 24851
mp 116 2620 24852
intro 24853
dne 24854
intro 24855
intro 24856
gen 24857
gen 24858
gen 24859
mp 227 24610 24860
intro 24861
+ 5 193
= 24863 0
imp 24864 6688
imp 217 24865
all 24866
= 6886 0
imp 24868 890
ind 217
mp 24869 24870 16007
= 9 0
nz 8
law 24873
s 18
= 24875 1
+ 17 6
= 1 24877
addS 5 1
law 24879
refl 24863
law 24881
subst 24878 24863 9 24880 24882
subst 24876 24863 0 2620 24883
mp 24872 24874 24884
intro 24885
dne 24886
intro 24887
intro 24888
gen 24889
mp 24867 24871 24890
gen 24891
mp 219 24862 24892
intro 24893
spec 16628 1 16629
mp 108 24895 2620
mp 187 24896 2620
mp 186 16013 24897
mp 204 24898 2620
mp 9959 16009 24899
intro 24900
dne 24901
intro 24902
intro 24903
gen 24904
gen 24905
mp 215 24894 24906
intro 24907
spec 1763 1 2620
= 9066 1
= 1 133
refl 135
law 24912
subst 24911 135 17 2620 24913
subst 5768 17 135 24914 5959
= 9066 128
+ 51 17469
+ 112 193
+ 127 6
= 1 24919
= 24919 1
+ 112 302
+ 127 6070
= 24923 1
+ 51 113
+ 51 12219
= 24926 302
refl 24925
law 24928
subst 24927 113 17469 24762 24929
+ 127 302
+ 51 128
= 24931 24932
spec 20038 51 20039
spec 24933 1 24934
subst 24924 24925 24917 24930 24935
= 24919 128
refl 24918
law 24938
subst 24937 193 302 6902 24939
subst 24921 24922 24917 24936 24940
subst 24920 24918 24917 24941 24939
+ 2456 1
+ 6957 5
= 24944 1
+ 6957 1
= 24946 24932
spec 11858 112 11859
spec 24947 1 24948
subst 24945 24925 24917 24930 24949
= 9066 13
refl 736
law 24952
subst 24951 369 2456 20583 24953
subst 24910 24943 24917 24950 24954
subst 24910 24917 24918 24942 24955
subst 24916 193 5 22859 24956
subst 24910 135 17 24915 24957
mp 1728 24909 24958
intro 24959
mp 1765 2620 24960
intro 24961
gen 24962
mp 196 8255 24963
intro 24964
dne 24965
mp 1731 2620 24966
intro 24967
= 112 113
= 1 10001
refl 9993
law 24971
subst 24970 9993 17 22487 24972
subst 24969 0 1 8242 24973
subst 5820 25 5 2620 24974
mp 37 2620 24975
intro 24976
dne 24977
mp 1731 2620 24978
intro 24979
mp 192 24968 24980
intro 24981
dne 24982
mp 1731 2620 24983
intro 24984
gen 24985
mp 107 2620 24986
intro 24987
dne 24988
intro 24989
intro 24990
gen 24991
gen 24992
mp 211 24908 24993
intro 24994
imp 1314 8892
all 24996
imp 206 24997
all 24998
imp 97 89
imp 25000 6819
all 25001
ind 206
mp 97 2620 8203
intro 25004
dne 25005
intro 25006
gen 25007
mp 25002 25003 25008
spec 175 1 2620
spec 174 17 25010
spec 24572 1 2620
= 633 6
imp 25013 89
all 25014
imp 25015 89
imp 706 25016
spec 175 17 2620
spec 25017 1 25018
mp 121 25019 2620
subst 8971 193 5 22859 25020
mp 1731 2620 25021
intro 25022
mp 358 25012 25023
mp 350 25011 25024
subst 23996 193 5 22859 25025
mp 8136 2620 25026
intro 25027
gen 25028
mp 196 8255 25029
intro 25030
dne 25031
mp 8892 2620 25032
intro 25033
spec 97 6 2620
subst 8924 0 1 8242 25035
mp 8892 2620 25036
intro 25037
mp 192 25034 25038
intro 25039
dne 25040
intro 25041
gen 25042
intro 25043
gen 25044
mp 24999 25009 25045
mp 207 24995 25046
intro 25047
imp 6688 89
= 6 193
imp 25050 89
all 25051
imp 25052 89
imp 25049 25053
imp 198 25054
all 25055
imp 890 89
= 0 193
imp 25058 89
all 25059
imp 25060 89
imp 25057 25061
ind 198
mp 890 2620 8206
intro 25064
dne 25065
intro 25066
mp 25062 25063 25067
= 193 193
spec 25051 1 2620
mp 25069 25070 6904
intro 25071
intro 25072
intro 25073
gen 25074
mp 25056 25068 25075
mp 199 25048 25076
intro 25077
spec 110 1 2620
spec 109 5 25079
subst 2847 5 1 2620 3139
mp 8239 25080 25081
mp 204 16014 25082
mp 9959 16009 25083
intro 25084
intro 25085
gen 25086
gen 25087
mp 190 25078 25088
intro 25089
nz 1
law 25091
= 24863 6888
+ 1 6
= 25094 6886
= 6 0
imp 25095 25096
+ 1 168
= 25098 13
= 168 5
imp 25099 25100
all 25101
spec 46 193 2620
spec 25102 0 25103
spec 25097 5 25104
= 24877 1
= 1 9993
refl 6888
law 25108
subst 25107 6888 5 10216 25109
subst 22089 5 6888 25110 2620
+ 17 6070
= 25112 1
+ 17 302
= 25114 22099
spec 19881 51 19882
spec 25115 1 25116
subst 25113 11856 22086 22097 25117
= 24877 25
subst 25119 193 302 6902 24882
subst 25106 21037 22086 25118 25120
subst 25106 22086 7 22123 25121
subst 25106 7 6888 25111 25122
mp 25093 25105 25123
mp 6688 25092 25124
mp 89 2620 25125
intro 25126
gen 25127
mp 179 2620 25128
intro 25129
dne 25130
intro 25131
gen 25132
mp 182 25090 25133
intro 25134
spec 24274 1 2620
+ 369 5
= 25137 193
= 1 135
refl 25
law 25140
subst 25139 25 5 2620 25141
subst 2847 5 25 25142 3139
= 25137 1
+ 51 42
s 25
s 135
= 1 25147
= 25147 1
+ 42 51
+ 5 112
+ 25151 51
= 25152 1
+ 1 22090
spec 21038 17 21040
+ 1 2517
+ 5 6237
= 25157 8
refl 25156
law 25159
subst 25158 2517 22090 22482 25160
+ 25151 1
= 25162 19879
spec 22 17 19602
spec 25163 51 25164
subst 25153 25156 25154 25161 25165
subst 25153 25154 25145 25155 25166
s 42
= 1 25152
+ 42 0
s 25170
+ 25151 0
s 25172
= 25173 193
add0 42
law 25175
refl 25171
law 25177
subst 25174 25170 42 25176 25178
addS 42 0
law 25180
subst 25153 25171 25168 25179 25181
refl 25150
law 25183
subst 25169 25150 25168 25182 25184
= 25147 193
spec 17470 1 17471
refl 25146
law 25188
subst 25186 25 42 25187 25189
subst 25149 25168 25150 25185 25190
subst 25149 25150 25145 25167 25191
subst 25148 25146 25145 25192 25189
+ 2456 5
= 25194 1
+ 51 135
= 25196 302
refl 22099
law 25198
subst 25197 25 42 25187 25199
= 24943 24925
spec 11858 17 11859
spec 25201 1 25202
subst 25195 22099 25145 25200 25203
= 25137 13
refl 169
law 25206
subst 25205 168 22090 22497 25207
subst 25144 22098 25145 25204 25208
subst 25144 25145 25146 25193 25209
subst 25138 25 5 25143 25210
mp 170 25136 25211
intro 25212
mp 24276 2620 25213
intro 25214
gen 25215
mp 107 2620 25216
intro 25217
dne 25218
intro 25219
gen 25220
gen 25221
mp 176 25135 25222
intro 25223
spec 130 1 2620
+ 113 5
= 25226 18
= 12220 113
= 12219 112
imp 25228 25229
= 17165 8
= 17164 5
imp 25231 25232
all 25233
spec 40 113 2620
spec 25234 17 25235
spec 25230 5 25236
+ 12219 17
= 25238 1
+ 1 25151
+ 133 5
= 1 25241
= 25241 1
+ 17 127
+ 25244 5
= 25245 1
+ 5 17469
spec 32 112 19897
+ 17 12219
= 25249 25
refl 19879
law 25251
subst 25250 113 17469 24762 25252
+ 25244 1
+ 17 128
= 25254 25255
spec 19561 112 19562
spec 25256 1 25257
subst 25246 19879 25247 25253 25258
subst 25246 25247 25240 25248 25259
= 25241 13
spec 20026 5 20027
refl 159
law 25263
subst 25261 135 25151 25262 25264
subst 25243 25162 25240 25260 25265
subst 25242 159 25240 25266 25264
+ 17469 5
+ 24684 17
= 25269 1
+ 1 135
+ 5 133
= 25272 8
refl 25271
law 25274
subst 25273 135 25151 25262 25275
+ 24684 1
= 25277 20046
spec 22 112 19602
spec 25278 5 25279
subst 25270 25271 25240 25276 25280
= 25238 42
refl 25226
law 25283
subst 25282 113 17469 24762 25284
subst 25239 25268 25240 25281 25285
subst 25239 25240 159 25267 25286
subst 25239 159 18 2620 25287
mp 25227 25237 25288
mp 114 25225 25289
intro 25290
mp 132 2620 25291
intro 25292
gen 25293
mp 162 2620 25294
intro 25295
dne 25296
intro 25297
gen 25298
gen 25299
gen 25300
mp 167 25224 25301
intro 25302
+ 2786 1
= 25304 146
imp 25305 89
all 25306
imp 25307 89
+ 2813 1
= 25309 2786
imp 25310 89
all 25311
imp 25312 89
+ 8075 3245
+ 2786 25314
= 25315 146
spec 25311 25314 2620
+ 12714 64
+ 2813 25318
= 25319 10341
= 1 19459
refl 546
law 25322
subst 25321 546 127 2620 25323
subst 14637 127 546 25324 14727
* 19459 5
+ 12714 25326
+ 2813 25327
* 19459 1
= 25328 25329
= 1 12219
refl 113
law 25332
subst 25331 113 17 2620 25333
subst 5768 17 113 25334 5959
= 25328 1
+ 8075 3144
+ 6079 25337
+ 64 25338
* 546 113
* 19459 12219
= 1 25341
= 25341 1
+ 5 435
* 25344 17469
+ 17 583
* 25346 24684
= 25347 1
+ 64 8075
+ 6079 3144
+ 25349 25350
+ 7799 12714
+ 10891 3151
+ 25352 25353
= 25354 1
+ 8075 25350
+ 64 25356
+ 12714 25353
+ 7799 25358
= 25359 13390
+ 12714 19533
+ 10891 21549
= 25361 25362
spec 22541 6079 22542
spec 25363 3144 25364
refl 25357
law 25366
subst 25360 25356 25338 25365 25367
+ 25352 1
= 25369 24784
spec 14279 8075 14280
spec 25370 25350 25371
subst 25355 25357 25339 25368 25372
* 5 17469
* 435 17469
+ 25374 25375
* 17 24684
* 583 24684
+ 25377 25378
= 25379 1
+ 25349 25375
+ 25352 25378
= 25382 25369
= 25378 1
+ 6008 2786
+ 5989 2813
= 25386 1
+ 6079 2786
+ 10891 2813
= 25389 19533
refl 25388
law 25391
subst 25390 2786 3144 3210 25392
+ 1 2813
= 25386 25394
refl 25385
law 25396
subst 25395 6008 6079 13197 25397
subst 25387 25388 25350 25393 25398
* 583 8
+ 5989 2843
= 25400 25401
spec 3322 1 3323
spec 25402 112 25403
subst 25384 25385 25350 25399 25404
refl 25381
law 25406
subst 25383 25375 25350 25405 25407
+ 1 25378
= 25379 25409
= 25377 1
+ 59 8075
+ 69 12714
= 25413 22361
refl 25412
law 25415
subst 25414 59 64 8090 25416
spec 72 112 13802
subst 25411 25412 25349 25417 25418
refl 25376
law 25420
subst 25410 25374 25349 25419 25421
subst 25380 25381 25351 25408 25422
* 25346 1
+ 70 2843
= 25424 25425
spec 13434 435 13435
spec 25426 17469 25427
subst 25348 25376 25351 25423 25428
subst 25348 25351 25339 25373 25429
* 25344 113
* 25346 12219
= 25432 25424
refl 25431
law 25434
subst 25433 113 17469 24762 25435
* 1 12219
= 25341 25437
spec 7788 5 7789
refl 25340
law 25440
subst 25438 546 25344 25439 25441
subst 25343 25431 25345 25436 25442
subst 25343 25345 25339 25430 25443
subst 25342 25340 25339 25444 25441
+ 6079 8075
+ 64 25446
+ 3144 25447
+ 10891 12714
+ 7799 25449
+ 3151 25450
= 25451 1
+ 3144 25446
+ 64 25453
+ 3151 25449
+ 7799 25455
= 25456 13390
= 25455 1
+ 3144 8075
+ 6079 25459
+ 3151 12714
+ 10891 25461
= 25462 19533
+ 1 3151
= 3164 25464
spec 15 3144 2620
spec 25465 8075 25466
refl 25460
law 25468
subst 25463 25459 25337 25467 25469
+ 3151 19533
+ 10891 3164
= 25471 25472
+ 3145 8
+ 5 5983
= 25474 25475
all 25476
spec 34 3144 2620
spec 25477 6079 25478
spec 25473 8075 25479
subst 25458 25460 25338 25470 25480
refl 25454
law 25482
subst 25457 25453 25338 25481 25483
+ 3151 13390
+ 7799 3164
= 25485 25486
spec 25477 64 25478
spec 25487 25446 25488
subst 25452 25454 25339 25484 25489
* 546 1
+ 8075 25491
+ 3144 25492
+ 3151 25327
= 25494 3164
= 25327 1
+ 64 6079
+ 8075 25497
+ 7799 10891
+ 12714 25499
= 25500 1
+ 8075 6079
+ 64 25502
+ 12714 10891
+ 7799 25504
= 25505 13390
spec 22362 6079 22363
refl 25503
law 25508
subst 25506 25502 25446 25507 25509
spec 24785 6079 24786
subst 25501 25503 25447 25510 25511
= 25327 21549
= 25326 1
* 25344 1
* 25346 5
= 25516 1
+ 59 6008
+ 69 5989
= 25519 1
+ 64 6008
+ 7799 5989
= 25522 13390
refl 25521
law 25524
subst 25523 6008 6079 13197 25525
= 25519 13816
refl 25518
law 25528
subst 25527 59 64 8090 25529
subst 25520 25521 25497 25526 25530
spec 25426 1 25427
subst 25517 25518 25497 25531 25532
= 25326 64
refl 25491
law 25535
subst 25534 546 25344 25439 25536
subst 25514 25515 25497 25533 25537
refl 25492
law 25539
subst 25513 25491 25497 25538 25540
subst 25496 25498 25447 25512 25541
refl 25493
law 25543
subst 25495 25492 25447 25542 25544
+ 1 25327
= 25328 25546
+ 2786 25492
refl 25548
law 25549
subst 25547 2786 3144 3210 25550
subst 25336 25493 25448 25545 25551
subst 25336 25448 25339 25490 25552
subst 25336 25339 25340 25445 25553
subst 25330 113 17 25335 25554
subst 25320 546 127 25325 25555
mp 25316 25317 25556
intro 25557
mp 25313 2620 25558
intro 25559
gen 25560
mp 116 2620 25561
intro 25562
dne 25563
mp 25308 2620 25564
intro 25565
gen 25566
mp 131 2620 25567
intro 25568
dne 25569
intro 25570
intro 25571
gen 25572
gen 25573
gen 25574
gen 25575
mp 158 25303 25576
intro 25577
+ 1033 1
= 25579 133
imp 25580 89
all 25581
imp 25582 89
+ 8604 1
= 25584 1033
imp 25585 89
all 25586
imp 25587 89
+ 1033 8
= 25589 133
spec 25586 8 2620
+ 8604 18
= 25592 17469
+ 19459 1
= 25592 25594
= 25592 1
+ 112 435
+ 5 25597
+ 1 25598
+ 546 113
+ 19459 12219
= 1 25601
= 25601 1
+ 25344 17469
+ 25346 24684
= 25605 1
+ 1 25597
+ 5 25607
spec 32 25597 19897
+ 435 17469
+ 5 25610
+ 583 24684
+ 17 25612
= 25613 25
= 25612 1
+ 1 1033
+ 5 8604
= 25617 8
spec 7788 112 7789
refl 25616
law 25620
subst 25618 1033 25597 25619 25621
+ 583 8
+ 5 1104
= 25623 25624
spec 11824 1 11825
spec 25625 112 25626
subst 25615 25616 25607 25622 25627
refl 25611
law 25629
subst 25614 25610 25607 25628 25630
+ 25346 1
+ 17 1104
= 25632 25633
spec 19561 435 19562
spec 25634 17469 25635
subst 25606 25611 25608 25631 25636
subst 25606 25608 25599 25609 25637
+ 25344 113
+ 25346 12219
= 25640 25632
refl 25639
law 25642
subst 25641 113 17469 24762 25643
+ 1 12219
= 25601 25645
refl 25600
law 25647
subst 25646 546 25344 25439 25648
subst 25603 25639 25604 25644 25649
subst 25603 25604 25599 25638 25650
subst 25602 25600 25599 25651 25648
+ 25597 13
+ 127 583
+ 25654 19611
= 25655 1
+ 1 25344
+ 112 25657
+ 5 25346
+ 127 25659
= 25660 1
+ 112 25344
+ 1 25662
+ 127 25346
+ 5 25664
= 25665 8
+ 127 25
= 25667 25255
spec 20038 5 20039
spec 25668 435 25669
refl 25663
law 25671
subst 25666 25662 25598 25670 25672
spec 20047 25344 20048
subst 25661 25663 25599 25673 25674
+ 435 13
+ 112 25676
+ 583 19611
+ 127 25678
= 25679 128
= 25678 1
+ 1 546
+ 5 19459
= 25683 8
refl 25682
law 25685
subst 25684 546 25344 25439 25686
spec 25625 5 25626
subst 25681 25682 25657 25687 25688
refl 25677
law 25690
subst 25680 25676 25657 25689 25691
+ 25654 1
+ 127 1104
= 25693 25694
+ 546 1
= 25696 20035
all 25697
spec 23 112 2620
spec 25698 435 25699
spec 25695 13 25700
subst 25656 25677 25658 25692 25701
subst 25656 25658 25599 25675 25702
+ 25597 8
+ 25654 18
= 25705 25693
refl 25704
law 25707
subst 25706 8 13 19839 25708
+ 1 18
= 25592 25710
refl 25589
law 25712
subst 25711 1033 25597 25619 25713
subst 25596 25704 25653 25709 25714
subst 25596 25653 25599 25703 25715
subst 25596 25599 25600 25652 25716
subst 25595 113 17 25335 25717
subst 25593 546 127 25325 25718
mp 25590 25591 25719
intro 25720
mp 25588 2620 25721
intro 25722
gen 25723
mp 116 2620 25724
intro 25725
dne 25726
mp 25583 2620 25727
intro 25728
gen 25729
mp 131 2620 25730
intro 25731
dne 25732
intro 25733
intro 25734
gen 25735
gen 25736
gen 25737
gen 25738
mp 145 25578 25739
intro 25740
= 12221 17
spec 24189 8 2620
+ 435 18
= 25744 1
= 25744 13
= 1 17164
subst 25747 12219 112 2620 17293
subst 8559 112 12219 25748 8561
+ 1 24684
+ 17164 5
= 1 25751
= 25751 1
+ 17466 5
= 25754 1
+ 5 14704
spec 32 127 19897
+ 17 546
= 25758 25
spec 14259 1 14260
refl 20046
law 25761
subst 25759 128 14704 25760 25762
+ 17466 1
+ 17 6029
= 25764 25765
spec 19561 127 19562
spec 25766 1 25767
subst 25755 20046 25756 25763 25768
subst 25755 25756 25750 25757 25769
= 25751 13
spec 14259 5 14260
refl 12220
law 25773
subst 25771 12219 24684 25772 25774
subst 25753 25277 25750 25770 25775
subst 25752 12220 25750 25776 25774
+ 127 13
+ 435 19611
= 25779 1
+ 5 17164
= 25781 8
refl 25645
law 25783
subst 25782 12219 24684 25772 25784
all 25625
spec 34 127 2620
spec 25786 1 25787
spec 20037 5 25788
subst 25780 25645 25750 25785 25789
= 25744 6029
refl 12221
law 25792
subst 25791 8 13 19839 25793
subst 25745 25778 25750 25790 25794
subst 25745 25750 12220 25777 25795
subst 25746 12219 112 25749 25796
subst 25745 113 17 25335 25797
mp 25742 25743 25798
intro 25799
mp 24191 2620 25800
intro 25801
gen 25802
mp 116 2620 25803
intro 25804
dne 25805
mp 19140 2620 25806
intro 25807
gen 25808
mp 116 2620 25809
intro 25810
dne 25811
intro 25812
intro 25813
gen 25814
gen 25815
gen 25816
mp 126 25741 25817
intro 25818
= 6888 1
spec 106 0 2620
= 9993 1
subst 25822 5 1 2620 10216
mp 25820 25821 25823
intro 25824
intro 25825
gen 25826
gen 25827
mp 111 25819 25828
intro 25829
= 6882 193
spec 100 51 2620
subst 6885 302 193 6905 6884
mp 25831 25832 25833
intro 25834
gen 25835
mp 103 25830 25836
intro 25837
spec 95 1 2620
spec 3 1 2620
mp 3 25839 25840
intro 25841
gen 25842
mp 98 25838 25843
intro 25844
= 6886 1
spec 90 0 2620
mp 25846 25847 6892
intro 25848
gen 25849
mp 93 25845 25850
intro 25851
* 69 193
* 17 221
= 25853 25854
imp 84 25855
all 25856
* 1 0
* 5 25858
= 1000 25859
ind 84
* 69 0
= 25862 1
* 5 0
* 17 0
= 25865 70
= 1 25864
mul0 1
law 25868
refl 25858
law 25870
subst 25867 25858 0 25869 25871
refl 25864
law 25873
subst 25866 0 25858 25872 25874
= 1 25865
mul0 5
law 25877
subst 25876 25864 0 25878 25874
subst 2799 25864 25859 25875 25879
mul0 59
law 25881
subst 25863 0 25859 25880 25882
mp 25860 25861 25883
* 419 6
= 25885 1
+ 82 69
* 419 5
+ 25888 419
= 25889 1
+ 83 69
+ 22782 419
= 25892 1
+ 59 5
* 17 25894
+ 69 17
* 112 25896
= 25897 324
= 1 24658
mulS 5 1
law 25900
refl 221
law 25902
subst 25899 221 25894 25901 25903
refl 25895
law 25905
subst 25898 25894 221 25904 25906
= 1 25897
+ 69 1
* 112 25909
+ 22782 324
= 25910 25911
spec 20437 59 20438
spec 25912 5 25913
subst 25908 25895 25891 25914 25906
subst 25893 25895 25854 25907 25915
= 25889 21895
refl 25887
law 25918
subst 25917 82 83 2620 25919
subst 25890 25891 25854 25916 25920
mulS 69 1
law 25922
subst 25886 25887 25854 25921 25923
intro 25924
gen 25925
mp 25857 25884 25926
gen 25927
gen 25928
mp 87 25852 25929
intro 25930
* 11127 5
= 25932 1
* 1 18
* 5 11127
= 25935 1
+ 8087 64
+ 8075 7799
= 25938 1
+ 70 64
+ 148 7799
+ 148 1
= 25941 25942
spec 66 1 2620
spec 65 5 25944
refl 25940
law 25946
subst 25943 64 59 25945 25947
= 25938 24738
spec 65 17 25944
refl 25937
law 25951
subst 25949 8087 70 25950 25952
subst 25939 25940 77 25948 25953
* 5 113
+ 8075 59
= 25955 25956
spec 73 17 19701
spec 25957 5 25958
subst 25936 25937 77 25954 25959
* 11127 1
* 1 11127
= 25961 25962
spec 66 18 2620
spec 25963 1 25964
subst 25933 25934 77 25960 25965
gen 25966
gen 25967
gen 25968
mp 81 25931 25969
intro 25970
* 17 24863
+ 69 220
= 25972 25973
imp 72 25974
all 25975
* 5 6886
+ 59 25864
= 25977 25978
ind 72
* 17 6888
= 25981 1
= 69 1
+ 59 0
+ 69 0
= 25985 25909
refl 25984
law 25987
subst 25986 0 25864 25879 25988
= 1 25985
add0 59
law 25991
subst 25990 25984 59 25992 25988
subst 25983 25984 25978 25989 25993
= 25981 70
refl 25977
law 25996
subst 25995 6886 1 6892 25997
subst 25982 59 25978 25994 25998
mp 25979 25980 25999
* 112 24877
= 26001 1
* 17 9
* 112 24875
= 26004 1
+ 68 17
* 112 18
+ 26007 112
= 26008 1
+ 71 17
+ 419 148
+ 26011 112
= 26012 1
+ 70 17
+ 69 26014
+ 148 112
+ 419 26016
+ 419 1
= 26017 26018
mulS 17 1
law 26020
subst 24578 220 26014 26021 24580
refl 26015
law 26023
subst 26019 26014 220 26022 26024
+ 26011 1
+ 419 25942
= 26026 26027
+ 2126 5
+ 26029 1
+ 2126 8
= 26030 26031
all 26032
spec 23 69 2620
spec 26033 70 26034
spec 26028 17 26035
subst 26013 26015 25973 26025 26036
= 26008 17469
refl 26006
law 26039
subst 26038 68 71 2620 26040
subst 26009 26010 25973 26037 26041
mulS 17 8
law 26043
subst 26005 26006 25973 26042 26044
= 26001 324
refl 25972
law 26047
subst 26046 24863 9 24880 26048
subst 26002 26003 25973 26045 26049
intro 26050
gen 26051
mp 25976 26000 26052
gen 26053
gen 26054
mp 75 25971 26055
intro 26056
= 221 23641
imp 65 26058
all 26059
= 25858 48
ind 65
= 25864 1
* 0 5
= 1 26064
spec 49 1 2620
refl 48
law 26067
subst 26065 48 0 26066 26068
subst 26063 0 48 26069 25869
mp 26061 26062 26070
= 24658 1
= 25896 1
+ 64 5
= 1 16644
spec 62 1 2620
spec 61 5 26076
refl 23641
law 26078
subst 26075 23641 26074 26077 26079
= 25896 42
refl 25894
law 26082
subst 26081 59 64 2620 26083
subst 26073 26074 23641 26080 26084
subst 26072 25894 23641 26085 25901
intro 26086
gen 26087
mp 26060 26071 26088
gen 26089
mp 67 26057 26090
intro 26091
* 6 193
+ 221 193
= 26093 26094
imp 61 26095
all 26096
+ 25858 0
= 23764 26098
ind 61
= 23768 1
+ 25864 0
= 1 26102
add0 25858
law 26104
refl 26098
law 26106
subst 26103 26098 25858 26105 26107
subst 2799 25858 26098 26108 25872
subst 26101 0 26098 26109 23772
mp 26099 26100 26110
* 168 6
= 26112 1
+ 267 168
= 26114 1
+ 60 6
+ 69 5
+ 26117 168
= 26118 1
+ 60 5
s 26120
+ 26117 17
s 26122
= 26123 1
+ 25894 1
s 26125
+ 25896 5
s 26127
= 26128 1
+ 25894 193
+ 25896 6
= 26131 25094
refl 26130
law 26133
subst 26132 25894 221 25904 26134
= 1 26131
addS 25894 1
law 26137
subst 26136 26130 26126 26138 26134
subst 26129 26130 26094 26135 26139
= 26123 193
+ 26117 1
+ 25909 5
= 26142 26143
+ 516 1
+ 26018 5
= 26145 26146
all 26147
spec 29 59 2620
spec 26148 1 26149
spec 26144 5 26150
refl 26121
law 26152
subst 26141 26120 26125 26151 26153
subst 26124 26126 26094 26140 26154
addS 60 5
law 26156
subst 26119 26121 26094 26155 26157
= 26114 25098
subst 26159 58 60 2620 23888
subst 26115 26116 26094 26158 26160
mulS 6 1
law 26162
subst 26113 23886 26094 26161 26163
intro 26164
gen 26165
mp 26097 26111 26166
gen 26167
mp 63 26092 26168
intro 26169
* 51 193
= 26171 193
imp 56 26172
all 26173
* 51 0
= 26175 0
ind 56
mul0 51
law 26178
mp 26176 26177 26179
* 51 6
= 26181 1
+ 55 51
+ 233 51
= 26184 1
+ 55 0
s 26186
+ 233 0
s 26188
= 26189 1
s 55
= 234 193
refl 26191
law 26193
subst 26192 55 1 2620 26194
= 26189 193
add0 55
law 26197
refl 26187
law 26199
subst 26196 26186 55 26198 26200
subst 26190 26191 193 26195 26201
addS 55 0
law 26203
subst 26185 26187 193 26202 26204
mulS 51 1
law 26206
subst 26182 26183 193 26205 26207
intro 26208
gen 26209
mp 26174 26180 26210
mp 57 26170 26211
intro 26212
= 10221 1
+ 25858 1
+ 25864 5
= 26216 1
= 26216 13
refl 26215
law 26219
subst 26218 25858 0 25869 26220
subst 26217 2 1 25840 26221
mulS 1 0
law 26223
subst 26214 26215 1 26222 26224
gen 26225
mp 54 26213 26226
intro 26227
* 0 193
= 26229 0
imp 49 26230
all 26231
* 0 0
= 26233 0
ind 49
mul0 0
law 26236
mp 26234 26235 26237
* 0 6
= 26239 1
+ 48 0
+ 26064 0
= 26242 1
add0 48
law 26244
subst 26243 48 0 2620 26245
mulS 0 1
law 26247
subst 26240 26241 0 26246 26248
intro 26249
gen 26250
mp 26232 26238 26251
mp 50 26228 26252
intro 26253
= 113 25
imp 26255 8963
= 128 8
imp 26257 24591
all 26258
spec 40 17 2620
spec 26259 5 26260
spec 26256 1 26261
= 135 1
= 25151 1
spec 14 5 6883
subst 26264 13 8 26265 2620
subst 26263 42 8 26266 25187
mp 36 26262 26267
intro 26268
gen 26269
gen 26270
gen 26271
mp 47 26254 26272
intro 26273
+ 17 193
= 26275 24863
imp 26276 37
imp 38 26277
all 26278
= 6888 6886
imp 26280 104
ind 38
subst 25822 6886 1 6892 2620
subst 2848 6888 1 26283 25110
intro 26284
mp 26281 26282 26285
= 25146 9
inj 25 8
law 26288
+ 112 6
= 26290 1
subst 26291 24863 9 24880 2620
= 1 26290
addS 17 1
law 26294
refl 26275
law 26296
subst 26293 26275 25146 26295 26297
subst 25149 26275 9 26292 26298
mp 26287 26289 26299
mp 36 2620 26300
intro 26301
intro 26302
gen 26303
mp 26279 26286 26304
gen 26305
gen 26306
mp 41 26274 26307
intro 26308
+ 112 18
= 26310 1
+ 11127 5
= 26312 1
+ 19611 1
+ 17 112
+ 26315 1
= 26316 20298
spec 19561 17 19562
spec 26317 1 26318
= 26312 13
spec 17470 5 17471
refl 19
law 26322
subst 26320 18 19611 26321 26323
subst 26313 26314 31 26319 26324
= 1 26312
+ 11127 1
= 26327 20297
spec 12223 5 12224
spec 26328 1 26329
subst 26326 19 20 26330 26323
subst 26311 19 31 26325 26331
gen 26332
gen 26333
gen 26334
mp 35 26309 26335
intro 26336
+ 17 13
+ 135 17
= 1 26339
spec 12223 1 12224
spec 19560 5 26341
refl 26
law 26343
subst 26340 26 26338 26342 26344
= 26310 113
refl 20
law 26347
subst 26346 8 13 19839 26348
subst 26311 26338 26 26345 26349
subst 26313 20 26 26350 26330
gen 26351
gen 26352
gen 26353
mp 30 26337 26354
intro 26355
+ 18 193
+ 17 24863
= 26357 26358
imp 21 26359
all 26360
+ 8 0
+ 5 6886
= 26362 26363
ind 21
+ 18 0
= 26366 1
= 18 25
= 1 6888
refl 6886
law 26370
subst 26369 6886 1 6892 26371
subst 26368 1 6886 26372 9798
add0 8
law 26374
subst 26367 8 26363 26373 26375
mp 26364 26365 26376
+ 11127 6
= 26378 1
s 19
s 26312
= 26381 1
s 20
s 26310
= 26384 1
+ 17 9
+ 112 24875
= 26387 113
refl 26386
law 26389
subst 26388 9 24863 24883 26390
= 1 26387
addS 17 8
law 26393
subst 26392 26386 26383 26394 26390
subst 26385 26386 26358 26391 26395
= 26381 193
refl 26380
law 26398
subst 26397 19 20 2620 26399
subst 26382 26383 26358 26396 26400
addS 18 1
law 26402
subst 26379 26380 26358 26401 26403
intro 26404
gen 26405
mp 26361 26377 26406
gen 26407
gen 26408
mp 24 26356 26409
intro 26410
= 24863 22081
imp 14 26412
all 26413
= 6886 2
ind 14
= 1 15657
refl 2
law 26418
subst 26417 2 1 25840 26419
subst 25820 1 2 26420 6892
mp 26415 26416 26421
s 13
= 1 22084
spec 11 1 2620
spec 10 5 26425
subst 26424 22081 26423 26426 22129
= 24875 193
refl 9
law 26429
subst 26428 8 13 2620 26430
subst 24876 26423 22081 26427 26431
subst 25106 9 22081 26432 24880
intro 26433
gen 26434
mp 26414 26422 26435
gen 26436
mp 16 26411 26437
intro 26438
+ 6 193
s 24863
= 26440 26441
imp 10 26442
all 26443
+ 193 0
= 26445 6887
ind 10
+ 6 0
= 26448 1
subst 25050 1 6886 26372 6904
add0 193
law 26451
subst 26449 193 6887 26450 26452
mp 26446 26447 26453
+ 168 6
= 26455 1
s 7
s 22087
= 26458 1
s 9
s 24875
= 26461 193
refl 26460
law 26463
subst 26462 9 24863 24883 26464
= 26458 193
refl 26457
law 26467
subst 26466 7 9 2620 26468
subst 26459 26460 26441 26465 26469
addS 6 1
law 26471
subst 26456 26457 26441 26470 26472
intro 26473
gen 26474
mp 26444 26454 26475
gen 26476
mp 12 26439 26477
intro 26478
+ 0 193
= 26480 193
imp 3 26481
all 26482
+ 0 0
= 26484 0
ind 3
mp 26485 26486 9894
+ 0 6
= 26488 1
s 2
s 15657
= 26491 193
refl 26490
law 26493
subst 26492 2 1 2620 26494
addS 0 1
law 26496
subst 26489 26490 193 26495 26497
intro 26498
gen 26499
mp 26483 26487 26500
mp 4 26479 26501"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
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
    (link Peanis.Theory.pa target part10.rest 10 result11 bodyOk))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n4) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n4)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n11) → False)) → False) → ((((n11 * n12) + n15) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ n3) + n15) = n4) → False)) → False) → (n13 = 0)) → ((((∀ n15 : Nat, (((n4 + n15) = n3) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n4 + n15) = n3) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n3) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n3) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n13) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)) → False)) → False) → False)) → False) → ((n5 = ((n12 * n13) * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n4) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n3) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n9)) → False)) → False) → False)) → False) → ((n5 * n7) = ((n6 * n8) * n9)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n3)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n14))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n9 = 0) → (n10 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n9) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n9) → False)) → False) → ((((n9 * n10) + n13) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ n3)) + n13) = n3) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n3 + n13) = (Nat.succ n3)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n3 + n13) = (Nat.succ n3)) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n3)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n3) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n3) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n3) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n3) * n1))) + n12)) → False)) → False) → False)) → False) → ((n4 = ((n10 * n11) * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 * n6) = (n5 * n7)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n4) + n10) = n2)) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n4))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n11)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n11)) ∧ (((n11 * n12) + n15) = n10))))) ∧ ((((∃ n15 : Nat, (((Nat.succ n3) + n15) = n4)) → (n13 = 0)) ∧ ((∃ n15 : Nat, ((n4 + n15) = n3)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n4 + n15) = n3) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n3)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n3) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n13) = n16))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)))) ∧ (n5 = ((n12 * n13) * n14)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n4))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)))))))) → ((((∃ n10 : Nat, (((Nat.succ n3) + n10) = n4)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n3) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n9)))) → ((n5 * n7) = ((n6 * n8) * n9)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n8)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n3))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n14))) + n9)))))))) ∧ ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n9)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n9)) ∧ (((n9 * n10) + n13) = n8))))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ n3)) + n13) = n3)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n3 + n13) = (Nat.succ n3))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n3 + n13) = (Nat.succ n3)) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n3))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n3)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n3) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n3) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n3) * n1))) + n12)))) ∧ (n4 = ((n10 * n11) * n12)))))))))))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))))))) → ((n4 * n6) = (n5 * n7)))))))))))))))) :=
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
