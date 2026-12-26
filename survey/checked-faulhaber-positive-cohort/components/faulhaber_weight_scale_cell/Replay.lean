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
= 32 394
imp 602 6
all 603
imp 604 6
imp 605 76
all 606
all 607
* 430 14
s 609
= 202 610
imp 611 6
all 612
imp 613 6
* 2 610
+ 615 157
= 21 616
imp 617 6
all 618
imp 619 6
imp 620 6
imp 614 621
imp 622 6
imp 623 6
imp 608 624
imp 625 6
imp 626 6
imp 30 627
imp 628 6
imp 629 6
all 630
imp 631 6
imp 632 6
all 633
imp 634 6
s 353
= 32 636
imp 637 6
all 638
imp 639 6
imp 640 76
all 641
all 642
s 81
* 644 14
s 645
= 241 646
imp 647 6
all 648
imp 649 6
* 2 646
+ 651 47
= 21 652
imp 653 6
all 654
imp 655 6
imp 656 6
imp 650 657
imp 658 6
imp 659 6
imp 643 660
imp 661 6
imp 662 6
imp 30 663
imp 664 6
imp 665 6
all 666
imp 667 6
imp 668 6
all 669
imp 670 6
s 1
+ 672 2
= 673 157
imp 674 6
all 675
imp 676 6
= 2 10
imp 677 678
+ 157 2
= 680 1
imp 681 6
all 682
imp 683 6
+ 4 40
= 685 636
s 190
= 32 687
imp 688 6
all 689
imp 690 6
imp 691 76
all 692
all 693
s 176
* 695 14
s 696
= 202 697
imp 698 6
all 699
imp 700 6
* 2 697
+ 702 157
= 21 703
imp 704 6
all 705
imp 706 6
imp 707 6
imp 701 708
imp 709 6
imp 710 6
imp 694 711
imp 712 6
imp 713 6
imp 30 714
imp 715 6
imp 716 6
all 717
imp 718 6
imp 719 6
all 720
imp 721 6
= 32 119
imp 723 6
all 724
imp 725 6
imp 726 76
all 727
all 728
* 337 14
s 730
= 241 731
imp 732 6
all 733
imp 734 6
* 2 731
+ 736 47
= 21 737
imp 738 6
all 739
imp 740 6
imp 741 6
imp 735 742
imp 743 6
imp 744 6
imp 729 745
imp 746 6
imp 747 6
imp 30 748
imp 749 6
imp 750 6
all 751
imp 752 6
imp 753 6
all 754
imp 755 6
* 306 47
= 757 21
imp 758 6
imp 305 759
imp 760 6
imp 761 6
imp 756 762
imp 763 6
imp 764 6
imp 722 765
imp 766 6
imp 767 6
imp 686 768
imp 769 6
imp 770 6
all 771
imp 772 6
imp 773 6
all 774
imp 775 6
imp 776 6
all 777
imp 778 6
imp 779 6
all 780
imp 781 6
imp 684 782
imp 783 6
imp 679 784
imp 785 6
= 3 513
imp 787 6
all 788
imp 789 6
+ 518 0
= 21 791
imp 792 6
all 793
imp 794 6
imp 795 6
imp 790 796
imp 797 6
imp 798 6
imp 511 799
imp 800 6
imp 801 6
imp 30 802
imp 803 6
imp 804 6
all 805
imp 806 6
imp 807 6
all 808
imp 809 6
= 32 120
imp 811 6
all 812
imp 813 6
imp 814 76
all 815
all 816
s 337
* 818 14
s 819
= 202 820
imp 821 6
all 822
imp 823 6
* 2 820
+ 825 157
= 21 826
imp 827 6
all 828
imp 829 6
imp 830 6
imp 824 831
imp 832 6
imp 833 6
imp 817 834
imp 835 6
imp 836 6
imp 30 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 150 183
= 152 40
imp 847 6
all 848
imp 849 6
= 39 47
imp 851 6
all 852
imp 853 6
* 40 21
+ 855 2
= 856 47
imp 857 6
imp 854 858
imp 859 6
imp 860 6
all 861
imp 862 6
imp 850 863
imp 864 6
imp 846 865
imp 866 6
s 395
+ 868 2
= 869 353
imp 870 6
all 871
imp 872 6
imp 873 678
+ 353 2
= 875 395
imp 876 6
all 877
imp 878 6
+ 175 40
= 880 120
= 32 204
imp 882 6
all 883
imp 884 6
imp 885 76
all 886
all 887
v n16
s 889
s 890
* 891 14
s 892
= 202 893
imp 894 6
all 895
imp 896 6
* 2 893
+ 898 157
= 21 899
imp 900 6
all 901
imp 902 6
imp 903 6
imp 897 904
imp 905 6
imp 906 6
imp 888 907
imp 908 6
imp 909 6
imp 30 910
imp 911 6
imp 912 6
all 913
imp 914 6
imp 915 6
all 916
imp 917 6
= 241 86
imp 919 6
all 920
imp 921 6
+ 91 47
= 21 923
imp 924 6
all 925
imp 926 6
imp 927 6
imp 922 928
imp 929 6
imp 930 6
imp 79 931
imp 932 6
imp 933 6
imp 30 934
imp 935 6
imp 936 6
all 937
imp 938 6
imp 939 6
all 940
imp 941 6
imp 942 762
imp 943 6
imp 944 6
imp 918 945
imp 946 6
imp 947 6
imp 881 948
imp 949 6
imp 950 6
all 951
imp 952 6
imp 953 6
all 954
imp 955 6
imp 956 6
all 957
imp 958 6
imp 959 6
all 960
imp 961 6
imp 879 962
imp 963 6
imp 874 964
imp 965 6
= 80 306
imp 967 6
imp 966 968
imp 969 6
imp 970 6
imp 867 971
imp 972 6
imp 973 6
imp 845 974
imp 975 6
imp 976 6
imp 810 977
imp 978 6
imp 979 6
all 980
imp 981 6
imp 982 6
all 983
imp 984 6
imp 985 6
all 986
imp 987 6
imp 988 6
all 989
imp 990 6
* 21 2
= 579 992
imp 991 993
imp 786 994
imp 671 995
imp 635 996
imp 601 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
= 3 80
imp 1005 6
all 1006
imp 1007 6
= 32 889
imp 1009 6
all 1010
imp 1011 6
imp 1012 76
all 1013
all 1014
* 687 14
s 1016
= 82 1017
imp 1018 6
all 1019
imp 1020 6
* 2 1017
+ 1022 80
= 21 1023
imp 1024 6
all 1025
imp 1026 6
imp 1027 6
imp 1021 1028
imp 1029 6
imp 1030 6
imp 1015 1031
imp 1032 6
imp 1033 6
imp 30 1034
imp 1035 6
imp 1036 6
all 1037
imp 1038 6
imp 1039 6
all 1040
imp 1041 6
= 3 697
imp 1043 6
all 1044
imp 1045 6
+ 702 0
= 21 1047
imp 1048 6
all 1049
imp 1050 6
imp 1051 6
imp 1046 1052
imp 1053 6
imp 1054 6
imp 694 1055
imp 1056 6
imp 1057 6
imp 30 1058
imp 1059 6
imp 1060 6
all 1061
imp 1062 6
imp 1063 6
all 1064
imp 1065 6
+ 818 2
= 1067 394
imp 1068 6
all 1069
imp 1070 6
imp 1071 183
+ 394 2
= 1073 337
imp 1074 6
all 1075
imp 1076 6
+ 119 40
= 1078 687
s 232
= 32 1080
imp 1081 6
all 1082
imp 1083 6
imp 1084 76
all 1085
all 1086
s 242
* 1088 14
s 1089
= 202 1090
imp 1091 6
all 1092
imp 1093 6
* 2 1090
+ 1095 157
= 21 1096
imp 1097 6
all 1098
imp 1099 6
imp 1100 6
imp 1094 1101
imp 1102 6
imp 1103 6
imp 1087 1104
imp 1105 6
imp 1106 6
imp 30 1107
imp 1108 6
imp 1109 6
all 1110
imp 1111 6
imp 1112 6
all 1113
imp 1114 6
= 32 203
imp 1116 6
all 1117
imp 1118 6
imp 1119 76
all 1120
all 1121
* 890 14
s 1123
= 241 1124
imp 1125 6
all 1126
imp 1127 6
* 2 1124
+ 1129 47
= 21 1130
imp 1131 6
all 1132
imp 1133 6
imp 1134 6
imp 1128 1135
imp 1136 6
imp 1137 6
imp 1122 1138
imp 1139 6
imp 1140 6
imp 30 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
imp 1146 6
all 1147
imp 1148 6
imp 1149 312
imp 1150 6
imp 1151 6
imp 1115 1152
imp 1153 6
imp 1154 6
imp 1079 1155
imp 1156 6
imp 1157 6
all 1158
imp 1159 6
imp 1160 6
all 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1077 1169
imp 1170 6
imp 1072 1171
imp 1172 6
* 395 119
s 1174
= 39 1175
imp 1176 6
all 1177
imp 1178 6
* 2 1175
+ 1180 14
= 190 1181
imp 1182 6
all 1183
imp 1184 6
imp 1185 6
imp 1179 1186
imp 1187 6
= 4 355
imp 1189 6
imp 1188 1190
imp 1191 6
imp 1192 6
imp 1173 1193
imp 1194 6
imp 1195 6
imp 174 1196
imp 1197 6
imp 1198 6
imp 1066 1199
imp 1200 6
imp 1201 6
imp 1042 1202
imp 1203 6
imp 1204 6
all 1205
imp 1206 6
imp 1207 6
all 1208
imp 1209 6
imp 1210 6
all 1211
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
* 81 394
s 1220
= 32 1221
imp 1222 6
all 1223
imp 1224 6
* 2 1221
+ 1226 21
= 178 1227
imp 1228 6
all 1229
imp 1230 6
imp 1231 6
imp 1225 1232
imp 1233 6
= 3 1017
imp 1235 6
all 1236
imp 1237 6
+ 1022 0
= 21 1239
imp 1240 6
all 1241
imp 1242 6
imp 1243 6
imp 1238 1244
imp 1245 6
imp 1246 6
imp 1015 1247
imp 1248 6
imp 1249 6
imp 30 1250
imp 1251 6
imp 1252 6
all 1253
imp 1254 6
imp 1255 6
all 1256
imp 1257 6
= 202 123
imp 1259 6
all 1260
imp 1261 6
+ 128 157
= 21 1263
imp 1264 6
all 1265
imp 1266 6
imp 1267 6
imp 1262 1268
imp 1269 6
imp 1270 6
imp 118 1271
imp 1272 6
imp 1273 6
imp 30 1274
imp 1275 6
imp 1276 6
all 1277
imp 1278 6
imp 1279 6
all 1280
imp 1281 6
+ 695 2
= 1283 178
imp 1284 6
all 1285
imp 1286 6
imp 1287 678
= 185 176
imp 1289 6
all 1290
imp 1291 6
= 191 84
s 193
= 32 1294
imp 1295 6
all 1296
imp 1297 6
imp 1298 76
all 1299
all 1300
s 204
* 1302 14
s 1303
= 202 1304
imp 1305 6
all 1306
imp 1307 6
* 2 1304
+ 1309 157
= 21 1310
imp 1311 6
all 1312
imp 1313 6
imp 1314 6
imp 1308 1315
imp 1316 6
imp 1317 6
imp 1301 1318
imp 1319 6
imp 1320 6
imp 30 1321
imp 1322 6
imp 1323 6
all 1324
imp 1325 6
imp 1326 6
all 1327
imp 1328 6
imp 269 762
imp 1330 6
imp 1331 6
imp 1329 1332
imp 1333 6
imp 1334 6
imp 1293 1335
imp 1336 6
imp 1337 6
all 1338
imp 1339 6
imp 1340 6
all 1341
imp 1342 6
imp 1343 6
all 1344
imp 1345 6
imp 1346 6
all 1347
imp 1348 6
imp 1292 1349
imp 1350 6
imp 1288 1351
imp 1352 6
= 47 306
imp 1354 6
imp 1353 1355
imp 1356 6
imp 1357 6
imp 867 1358
imp 1359 6
imp 1360 6
imp 1282 1361
imp 1362 6
imp 1363 6
imp 1258 1364
imp 1365 6
imp 1366 6
all 1367
imp 1368 6
imp 1369 6
all 1370
imp 1371 6
imp 1372 6
all 1373
imp 1374 6
imp 1375 6
all 1376
imp 1377 6
* 2 14
= 47 1379
imp 1380 6
imp 1378 1381
imp 1382 6
imp 1383 6
imp 1234 1384
imp 1385 6
imp 1386 6
all 1387
imp 1388 6
imp 1389 6
all 1390
imp 1391 6
= 32 178
imp 1393 6
all 1394
imp 1395 6
imp 1396 76
all 1397
all 1398
* 636 14
s 1400
= 241 1401
imp 1402 6
all 1403
imp 1404 6
* 2 1401
+ 1406 47
= 21 1407
imp 1408 6
all 1409
imp 1410 6
imp 1411 6
imp 1405 1412
imp 1413 6
imp 1414 6
imp 1399 1415
imp 1416 6
imp 1417 6
imp 30 1418
imp 1419 6
imp 1420 6
all 1421
imp 1422 6
imp 1423 6
all 1424
imp 1425 6
= 278 610
imp 1427 6
all 1428
imp 1429 6
+ 615 40
= 21 1431
imp 1432 6
all 1433
imp 1434 6
imp 1435 6
imp 1430 1436
imp 1437 6
imp 1438 6
imp 608 1439
imp 1440 6
imp 1441 6
imp 30 1442
imp 1443 6
imp 1444 6
all 1445
imp 1446 6
imp 1447 6
all 1448
imp 1449 6
* 40 2
* 14 21
= 1451 1452
imp 1450 1453
imp 1426 1454
imp 1392 1455
imp 1219 1456
imp 1008 1457
imp 601 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
all 1465
all 1466
all 1467
imp 1004 1468
imp 597 1469"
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
= 902 583
imp 2413 89
all 2414
imp 2415 89
= 169 1043
imp 2417 89
all 2418
imp 2419 89
imp 2420 286
all 2421
all 2422
s 938
* 2424 5
s 2425
= 633 2426
imp 2427 89
all 2428
imp 2429 89
* 1 2426
+ 2431 127
= 17 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2430 2437
imp 2438 89
imp 2439 89
imp 2423 2440
imp 2441 89
imp 2442 89
imp 247 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
s 844
+ 2452 1
= 2453 435
imp 2454 89
all 2455
imp 2456 89
imp 2457 191
+ 435 1
= 2459 844
imp 2460 89
all 2461
imp 2462 89
+ 761 112
= 2464 1043
s 1148
= 169 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 286
all 2471
all 2472
s 1157
* 2474 5
s 2475
= 902 2476
imp 2477 89
all 2478
imp 2479 89
* 1 2476
+ 2481 435
= 17 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2480 2487
imp 2488 89
imp 2489 89
imp 2473 2490
imp 2491 89
imp 2492 89
imp 247 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
= 633 1478
imp 2502 89
all 2503
imp 2504 89
+ 1483 127
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
imp 2513 89
imp 1475 2514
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
imp 2525 1618
imp 2526 89
imp 2527 89
imp 2501 2528
imp 2529 89
imp 2530 89
imp 2465 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2463 2545
imp 2546 89
imp 2458 2547
imp 2548 89
= 2043 1159
imp 2550 89
all 2551
imp 2552 89
+ 1164 583
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2553 2559
imp 2560 89
imp 2561 89
imp 1155 2562
imp 2563 89
imp 2564 89
imp 247 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2120 1461
= 7 127
imp 2575 89
all 2576
imp 2577 89
+ 419 1
= 2579 127
imp 2580 89
imp 2578 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 564 2586
imp 2587 89
imp 2574 2588
imp 2589 89
+ 1587 1
= 2591 794
imp 2592 89
all 2593
imp 2594 89
imp 2595 191
+ 794 1
= 2597 1511
imp 2598 89
all 2599
imp 2600 89
+ 1156 112
= 2602 1120
= 169 2161
imp 2604 89
all 2605
imp 2606 89
imp 2607 286
all 2608
all 2609
v n16
s 2611
s 2612
* 2613 5
s 2614
= 902 2615
imp 2616 89
all 2617
imp 2618 89
* 1 2615
+ 2620 435
= 17 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2619 2626
imp 2627 89
imp 2628 89
imp 2610 2629
imp 2630 89
imp 2631 89
imp 247 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
= 633 2058
imp 2641 89
all 2642
imp 2643 89
+ 2063 127
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2644 2650
imp 2651 89
imp 2652 89
imp 2055 2653
imp 2654 89
imp 2655 89
imp 247 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 1618
imp 2665 89
imp 2666 89
imp 2640 2667
imp 2668 89
imp 2669 89
imp 2603 2670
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
imp 2681 89
all 2682
imp 2683 89
imp 2601 2684
imp 2685 89
imp 2596 2686
imp 2687 89
= 590 59
imp 2689 89
imp 2688 2690
imp 2691 89
imp 2692 89
imp 2590 2693
imp 2694 89
imp 2695 89
imp 1685 2696
imp 2697 89
imp 2698 89
imp 2573 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
= 148 70
imp 2713 2714
imp 2549 2715
imp 2451 2716
imp 930 2717
imp 2416 2718
all 2719
all 2720
all 2721
all 2722
all 2723
all 2724
imp 2725 2725
* 938 894
s 2727
= 169 2728
imp 2729 89
all 2730
imp 2731 89
* 1 2728
+ 2733 17
= 1035 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2732 2739
imp 2740 89
= 169 2611
imp 2742 89
all 2743
imp 2744 89
imp 2745 286
all 2746
all 2747
* 2466 5
s 2749
= 2043 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 583
= 17 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
imp 2763 89
imp 2748 2764
imp 2765 89
imp 2766 89
imp 247 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
= 902 2093
imp 2776 89
all 2777
imp 2778 89
+ 2098 435
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 2787 89
imp 2090 2788
imp 2789 89
imp 2790 89
imp 247 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
+ 2474 1
= 2800 1035
imp 2801 89
all 2802
imp 2803 89
imp 2804 191
= 2145 1157
imp 2806 89
all 2807
imp 2808 89
= 2150 2056
s 2152
= 169 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 286
all 2816
all 2817
s 2161
* 2819 5
s 2820
= 902 2821
imp 2822 89
all 2823
imp 2824 89
* 1 2821
+ 2826 435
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
imp 247 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2224 1618
imp 2847 89
imp 2848 89
imp 2846 2849
imp 2850 89
imp 2851 89
imp 2810 2852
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
imp 2809 2866
imp 2867 89
imp 2805 2868
imp 2869 89
= 127 59
imp 2871 89
imp 2870 2872
imp 2873 89
imp 2874 89
imp 2590 2875
imp 2876 89
imp 2877 89
imp 2799 2878
imp 2879 89
imp 2880 89
imp 2775 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
= 127 64
imp 2896 89
imp 2895 2897
imp 2898 89
imp 2899 89
imp 2741 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
hyp
* 127 5
* 17 112
= 2909 2910
* 435 17
* 112 127
= 2912 2913
= 736 1589
imp 2915 89
all 2916
imp 2917 89
+ 1594 112
= 17 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2918 2924
imp 2925 89
imp 2926 89
imp 1586 2927
imp 2928 89
imp 2929 89
imp 247 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
spec 888 844 2908
* 583 112
* 127 435
= 2942 2943
imp 2688 89
all 2945
+ 1658 1
= 2947 17
imp 2948 89
all 2949
imp 2950 89
imp 2951 191
= 25 1476
imp 2953 89
all 2954
imp 2955 89
= 1033 2466
s 2189
= 169 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 286
all 2963
all 2964
s 2197
* 2966 5
s 2967
= 902 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 435
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
imp 2981 89
imp 2965 2982
imp 2983 89
imp 2984 89
imp 247 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 1735
imp 2994 89
imp 2995 89
imp 2957 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 2956 3010
imp 3011 89
imp 2952 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
spec 2041 903 2908
spec 3017 590 3018
* 590 127
* 435 583
= 3020 3021
= 17 193
imp 3023 89
all 3024
imp 1461 89
spec 198 5 2908
= 0 5
= 0 1
imp 3029 89
imp 315 3030
spec 189 0 2908
spec 3031 5 3032
= 633 1660
imp 3034 89
all 3035
imp 3036 89
+ 1665 127
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3037 3043
imp 3044 89
imp 3045 89
imp 1657 3046
imp 3047 89
imp 3048 89
imp 247 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
= 736 2476
imp 3058 89
all 3059
imp 3060 89
+ 2481 112
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
imp 3069 89
imp 2473 3070
imp 3071 89
imp 3072 89
imp 247 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 315
spec 1726 903 2908
spec 3082 5 3083
mp 3057 3084 2908
mp 311 3033 3085
= 1 17
refl 5
law 3088
subst 3087 5 0 2908 3089
mp 3028 3086 3090
intro 3091
mp 3026 3027 3092
* 761 435
* 583 590
= 3094 3095
* 3094 193
* 3095 193
= 3097 3098
* 794 583
* 3100 193
* 590 761
* 3102 193
= 3101 3103
= 3100 3102
imp 3104 3105
* 894 590
* 3107 193
= 3108 221
= 3107 5
imp 3109 3110
all 3111
spec 229 3094 2908
spec 3112 3095 3113
spec 3106 1 3114
* 3100 1
* 3102 1
= 3116 3117
* 3100 112
= 3119 1
* 761 17
* 3121 435
* 3095 17
* 794 112
* 3124 583
= 3125 1
* 583 5
* 3127 127
* 3128 435
* 590 17
* 3130 435
* 3131 583
= 3132 1
* 435 5
* 3134 127
* 583 3135
* 583 17
* 3137 435
* 590 3138
= 3139 1
* 583 3130
* 761 112
* 590 3142
= 3143 1
* 17 3095
* 3102 112
= 1 3146
= 3146 1
* 17 590
* 583 3149
* 112 761
* 590 3151
= 3152 1
* 17 583
* 3154 590
* 112 590
* 3156 1
* 590 1
* 112 3158
= 3157 3159
* 2909 1
* 127 59
= 3161 3162
all 3163
spec 86 17 2908
spec 3164 583 3165
spec 3160 590 3166
* 3137 590
* 590 112
* 3169 761
* 1 761
= 3170 3171
* 1 590
= 3158 3173
spec 66 583 2908
spec 3174 17 3175
refl 3168
law 3177
subst 3172 3137 3154 3176 3178
= 1 3170
* 3169 1
* 590 324
= 3181 3182
* 761 5
* 3184 1
* 761 59
= 3185 3186
all 3187
spec 86 583 2908
spec 3188 17 3189
spec 3183 590 3190
subst 3180 3168 3150 3191 3178
subst 3153 3168 3155 3179 3192
subst 3153 3155 3145 3167 3193
= 3143 3158
* 761 1
= 3196 3171
spec 66 590 2908
spec 3197 17 3198
refl 3141
law 3200
subst 3195 3130 3149 3199 3201
* 590 3196
= 3117 3203
spec 3188 590 3189
spec 3204 17 3205
subst 3148 3141 3150 3202 3206
subst 3148 3150 3145 3194 3207
refl 3123
law 3209
subst 3147 3123 3145 3208 3210
subst 3144 3150 3145 3194 3202
subst 3144 3145 3123 3211 3212
= 3158 3143
= 1 3138
= 1 3142
= 3142 1
* 2913 17
* 2943 112
= 3219 1
* 419 127
* 1 435
= 3222 3138
= 1 2126
= 2043 2199
imp 3225 89
all 3226
imp 3227 89
+ 2204 583
= 17 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3228 3234
imp 3235 89
imp 3236 89
imp 2196 3237
imp 3238 89
imp 3239 89
imp 247 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
s 2056
+ 3249 1
= 3250 1148
imp 3251 89
all 3252
imp 3253 89
imp 3254 191
+ 1148 1
= 3256 2056
imp 3257 89
all 3258
imp 3259 89
+ 2048 112
= 3261 2161
v n23
s 3263
= 169 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 286
all 3269
all 3270
v n21
s 3272
s 3273
* 3274 5
s 3275
= 902 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 435
= 17 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
imp 3289 89
imp 3271 3290
imp 3291 89
imp 3292 89
imp 247 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
v n22
= 169 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 286
all 3307
all 3308
* 2811 5
s 3310
= 633 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 127
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
imp 3324 89
imp 3309 3325
imp 3326 89
imp 3327 89
imp 247 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 1618
imp 3337 89
imp 3338 89
imp 3301 3339
imp 3340 89
imp 3341 89
imp 3262 3342
imp 3343 89
imp 3344 89
all 3345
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
imp 3260 3356
imp 3357 89
imp 3255 3358
imp 3359 89
imp 3360 2690
imp 3361 89
imp 3362 89
imp 2590 3363
imp 3364 89
imp 3365 89
imp 2640 3366
imp 3367 89
imp 3368 89
imp 3248 3369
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
imp 3380 89
all 3381
imp 3382 89
= 2947 894
imp 3384 89
all 3385
imp 3386 89
imp 3387 1461
+ 894 1
= 3389 1476
imp 3390 89
all 3391
imp 3392 89
+ 1119 112
= 3394 2466
= 169 2160
imp 3396 89
all 3397
imp 3398 89
imp 3399 286
all 3400
all 3401
* 2612 5
s 3403
= 633 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 127
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
imp 3417 89
imp 3402 3418
imp 3419 89
imp 3420 89
imp 247 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 1544
imp 3430 89
imp 3431 89
imp 2993 3432
imp 3433 89
imp 3434 89
imp 3395 3435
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
imp 3446 89
all 3447
imp 3448 89
imp 3393 3449
imp 3450 89
imp 3388 3451
imp 3452 89
+ 903 1
= 3454 1122
imp 3455 89
all 3456
imp 3457 89
+ 1127 761
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
imp 3466 89
imp 1118 3467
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
+ 1511 1
= 3479 1035
imp 3480 89
all 3481
imp 3482 89
+ 1476 1
= 3484 1156
imp 3485 89
all 3486
imp 3487 89
+ 1043 1
= 3489 2750
imp 3490 89
all 3491
imp 3492 89
+ 2755 794
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3500 89
imp 3501 89
imp 2748 3502
imp 3503 89
imp 3504 89
imp 247 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
= 2043 2163
imp 3514 89
all 3515
imp 3516 89
+ 2168 583
= 17 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 3525 89
imp 2159 3526
imp 3527 89
imp 3528 89
imp 247 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
+ 2613 1
= 3538 1111
imp 3539 89
all 3540
imp 3541 89
imp 3542 191
+ 1111 1
= 3544 2612
imp 3545 89
all 3546
imp 3547 89
+ 2160 112
= 3549 2958
v n24
s 3551
= 169 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 286
all 3557
all 3558
s 3302
s 3560
* 3561 5
s 3562
= 902 3563
imp 3564 89
all 3565
imp 3566 89
* 1 3563
+ 3568 435
= 17 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
imp 3576 89
imp 3559 3577
imp 3578 89
imp 3579 89
imp 247 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
= 169 3263
imp 3589 89
all 3590
imp 3591 89
imp 3592 286
all 3593
all 3594
* 3273 5
s 3596
= 633 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 127
= 17 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
imp 3610 89
imp 3595 3611
imp 3612 89
imp 3613 89
imp 247 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 1618
imp 3623 89
imp 3624 89
imp 3588 3625
imp 3626 89
imp 3627 89
imp 3550 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3548 3642
imp 3643 89
imp 3543 3644
imp 3645 89
= 761 59
imp 3647 89
imp 3646 3648
imp 3649 89
imp 3650 89
imp 2590 3651
imp 3652 89
imp 3653 89
imp 2993 3654
imp 3655 89
imp 3656 89
imp 3537 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
* 583 1
= 2126 3672
imp 3671 3673
imp 2870 3674
imp 2118 3675
imp 3513 3676
imp 3488 3677
= 2139 1119
imp 3679 89
all 3680
imp 3681 89
= 3479 2058
imp 3683 89
all 3684
imp 3685 89
+ 2063 894
= 17 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3686 3692
imp 3693 89
imp 3694 89
imp 2055 3695
imp 3696 89
imp 3697 89
imp 247 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
= 169 2612
imp 3707 89
all 3708
imp 3709 89
imp 3710 286
all 3711
all 3712
s 2466
* 3714 5
s 3715
= 633 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 127
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
imp 3729 89
imp 3713 3730
imp 3731 89
imp 3732 89
imp 247 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
+ 2091 1
= 3742 1156
imp 3743 89
all 3744
imp 3745 89
imp 3746 191
+ 1156 1
= 3748 1120
imp 3749 89
all 3750
imp 3751 89
+ 1111 112
= 3753 2612
= 169 3273
imp 3755 89
all 3756
imp 3757 89
imp 3758 286
all 3759
all 3760
s 2958
* 3762 5
s 3763
= 902 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 435
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
imp 3777 89
imp 3761 3778
imp 3779 89
imp 3780 89
imp 247 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
= 633 2163
imp 3790 89
all 3791
imp 3792 89
+ 2168 127
= 17 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3793 3799
imp 3800 89
imp 3801 89
imp 2159 3802
imp 3803 89
imp 3804 89
imp 247 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 1618
imp 3814 89
imp 3815 89
imp 3789 3816
imp 3817 89
imp 3818 89
imp 3754 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3752 3833
imp 3834 89
imp 3747 3835
imp 3836 89
= 169 3272
imp 3838 89
all 3839
imp 3840 89
imp 3841 286
all 3842
all 3843
* 2958 5
s 3845
= 2043 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 583
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
imp 3859 89
imp 3844 3860
imp 3861 89
imp 3862 89
imp 247 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
+ 2966 1
= 3872 2611
imp 3873 89
all 3874
imp 3875 89
imp 3876 191
+ 2611 1
= 3878 2197
imp 3879 89
all 3880
imp 3881 89
+ 2189 112
= 3883 2811
v n25
s 3885
= 169 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 286
all 3891
all 3892
s 3264
* 3894 5
s 3895
= 902 3896
imp 3897 89
all 3898
imp 3899 89
* 1 3896
+ 3901 435
= 17 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3900 3907
imp 3908 89
imp 3909 89
imp 3893 3910
imp 3911 89
imp 3912 89
imp 247 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
= 169 3551
imp 3922 89
all 3923
imp 3924 89
imp 3925 286
all 3926
all 3927
* 3560 5
s 3929
= 633 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 127
= 17 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
imp 3943 89
imp 3928 3944
imp 3945 89
imp 3946 89
imp 247 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 1618
imp 3956 89
imp 3957 89
imp 3921 3958
imp 3959 89
imp 3960 89
imp 3884 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3882 3975
imp 3976 89
imp 3877 3977
imp 3978 89
= 794 59
imp 3980 89
imp 3979 3981
imp 3982 89
imp 3983 89
imp 2590 3984
imp 3985 89
imp 3986 89
imp 2846 3987
imp 3988 89
imp 3989 89
imp 3871 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
= 3134 3158
imp 4004 4005
imp 3837 4006
imp 3741 4007
imp 3706 4008
imp 3682 4009
all 4010
+ 1120 1
= 4012 1148
imp 4013 89
all 4014
imp 4015 89
= 902 3404
imp 4017 89
all 4018
imp 4019 89
+ 3409 435
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 3402 4029
imp 4030 89
imp 4031 89
imp 247 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
= 169 2197
imp 4041 89
all 4042
imp 4043 89
imp 4044 286
all 4045
all 4046
* 3249 5
s 4048
= 633 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 127
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
imp 4062 89
imp 4047 4063
imp 4064 89
imp 4065 89
imp 247 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
+ 3714 1
= 4075 1119
imp 4076 89
all 4077
imp 4078 89
imp 4079 191
+ 1119 1
= 4081 2466
imp 4082 89
all 4083
imp 4084 89
+ 2611 112
= 4086 2197
= 169 3560
imp 4088 89
all 4089
imp 4090 89
imp 4091 286
all 4092
all 4093
s 2811
* 4095 5
s 4096
= 902 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 435
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
imp 4110 89
imp 4094 4111
imp 4112 89
imp 4113 89
imp 247 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
= 633 3846
imp 4123 89
all 4124
imp 4125 89
+ 3851 127
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4126 4132
imp 4133 89
imp 4134 89
imp 3844 4135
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
imp 4146 1618
imp 4147 89
imp 4148 89
imp 4122 4149
imp 4150 89
imp 4151 89
imp 4087 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4085 4166
imp 4167 89
imp 4080 4168
imp 4169 89
= 2043 3311
imp 4171 89
all 4172
imp 4173 89
+ 3316 583
= 17 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
imp 4182 89
imp 3309 4183
imp 4184 89
imp 4185 89
imp 247 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
+ 2819 1
= 4195 2048
imp 4196 89
all 4197
imp 4198 89
imp 4199 191
+ 2048 1
= 4201 2161
imp 4202 89
all 4203
imp 4204 89
+ 2152 112
= 4206 3273
v n26
s 4208
= 169 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 286
all 4214
all 4215
s 3552
* 4217 5
s 4218
= 902 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 435
= 17 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 4232 89
imp 4216 4233
imp 4234 89
imp 4235 89
imp 247 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
= 169 3885
imp 4245 89
all 4246
imp 4247 89
imp 4248 286
all 4249
all 4250
* 3264 5
s 4252
= 633 4253
imp 4254 89
all 4255
imp 4256 89
* 1 4253
+ 4258 127
= 17 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4257 4264
imp 4265 89
imp 4266 89
imp 4251 4267
imp 4268 89
imp 4269 89
imp 247 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 1618
imp 4279 89
imp 4280 89
imp 4244 4281
imp 4282 89
imp 4283 89
imp 4207 4284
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
imp 4295 89
all 4296
imp 4297 89
imp 4205 4298
imp 4299 89
imp 4200 4300
imp 4301 89
= 894 59
imp 4303 89
imp 4302 4304
imp 4305 89
imp 4306 89
imp 2590 4307
imp 4308 89
imp 4309 89
imp 3789 4310
imp 4311 89
imp 4312 89
imp 4194 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
= 3127 70
imp 4327 4328
imp 4170 4329
imp 4074 4330
imp 4040 4331
imp 4016 4332
all 4333
all 4334
+ 2466 1
= 4336 1111
imp 4337 89
all 4338
imp 4339 89
= 902 2199
imp 4341 89
all 4342
imp 4343 89
+ 2204 435
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 89
imp 2196 4353
imp 4354 89
imp 4355 89
imp 247 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
= 633 2615
imp 4365 89
all 4366
imp 4367 89
+ 2620 127
= 17 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 89
imp 2610 4377
imp 4378 89
imp 4379 89
imp 247 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
= 2043 3597
imp 4389 89
all 4390
imp 4391 89
+ 3602 583
= 17 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4392 4398
imp 4399 89
imp 4400 89
imp 3595 4401
imp 4402 89
imp 4403 89
imp 247 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
+ 3762 1
= 4413 2160
imp 4414 89
all 4415
imp 4416 89
imp 4417 191
+ 2160 1
= 4419 2958
imp 4420 89
all 4421
imp 4422 89
+ 3272 112
= 4424 3560
v n27
s 4426
= 169 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 286
all 4432
all 4433
s 3886
* 4435 5
s 4436
= 902 4437
imp 4438 89
all 4439
imp 4440 89
* 1 4437
+ 4442 435
= 17 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4441 4448
imp 4449 89
imp 4450 89
imp 4434 4451
imp 4452 89
imp 4453 89
imp 247 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
= 169 4208
imp 4463 89
all 4464
imp 4465 89
imp 4466 286
all 4467
all 4468
* 3552 5
s 4470
= 633 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 127
= 17 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
imp 4484 89
imp 4469 4485
imp 4486 89
imp 4487 89
imp 247 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 1618
imp 4497 89
imp 4498 89
imp 4462 4499
imp 4500 89
imp 4501 89
imp 4425 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4423 4516
imp 4517 89
imp 4418 4518
imp 4519 89
imp 4520 2690
imp 4521 89
imp 4522 89
imp 2590 4523
imp 4524 89
imp 4525 89
imp 4122 4526
imp 4527 89
imp 4528 89
imp 4412 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 2714
imp 3360 4544
imp 4388 4545
imp 4364 4546
imp 4340 4547
all 4548
all 4549
all 4550
= 902 2611
imp 4552 89
all 4553
imp 4554 89
= 3538 435
imp 4556 89
all 4557
imp 4558 89
imp 4559 191
= 2459 2612
imp 4561 89
all 4562
imp 4563 89
= 2464 2958
imp 3588 2528
imp 4566 89
imp 4567 89
imp 4565 4568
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
imp 4564 4582
imp 4583 89
imp 4560 4584
imp 4585 89
= 2043 3930
imp 4587 89
all 4588
imp 4589 89
+ 3935 583
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
imp 3928 4599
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
+ 4095 1
= 4611 794
imp 4612 89
all 4613
imp 4614 89
imp 4615 191
= 2597 2811
imp 4617 89
all 4618
imp 4619 89
= 2602 3264
v n28
s 4622
= 169 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 286
all 4628
all 4629
s 4209
* 4631 5
s 4632
= 902 4633
imp 4634 89
all 4635
imp 4636 89
* 1 4633
+ 4638 435
= 17 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4637 4644
imp 4645 89
imp 4646 89
imp 4630 4647
imp 4648 89
imp 4649 89
imp 247 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 2667
imp 4659 89
imp 4660 89
imp 4621 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4620 4675
imp 4676 89
imp 4616 4677
imp 4678 89
imp 4679 2690
imp 4680 89
imp 4681 89
imp 2590 4682
imp 4683 89
imp 4684 89
imp 1685 4685
imp 4686 89
imp 4687 89
imp 4610 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 2714
imp 4586 4703
imp 2451 4704
imp 2188 4705
imp 4555 4706
all 4707
all 4708
all 4709
all 4710
mp 2725 2908 2908
spec 2724 894 4712
spec 4711 794 4713
spec 4551 112 4714
spec 4335 435 4715
spec 4011 17 4716
spec 3678 5 4717
mp 3483 4718 2908
mp 3478 4719 2908
mp 2501 4720 2908
mp 3453 4721 2908
mp 3383 4722 2908
refl 419
law 4724
subst 3224 419 3134 4723 4725
refl 3135
law 4727
subst 3223 3134 419 4726 4728
* 17 2913
* 2126 435
= 1 4731
= 4731 1
* 2910 127
* 2913 1
* 127 1
* 112 4736
= 4735 4737
spec 3164 112 3165
spec 4738 127 4739
= 4731 3222
* 1 127
= 4736 4742
spec 66 112 2908
spec 4743 17 4744
refl 3221
law 4746
subst 4741 419 2910 4745 4747
subst 4733 4734 4730 4740 4748
subst 4732 3221 4730 4749 4747
* 17 127
* 112 4751
* 112 435
* 127 4753
= 4754 1
* 2126 1
* 127 324
= 4756 4757
* 3134 1
* 435 59
= 4759 4760
all 4761
spec 86 112 2908
spec 4762 17 4763
spec 4758 127 4764
subst 4732 3221 4752 4765 4747
subst 4755 3221 4734 4748 4766
subst 4755 4734 4730 4740 4767
* 112 146
* 435 112
* 127 4770
= 4771 4736
* 435 1
= 4773 3222
spec 66 127 2908
spec 4774 17 4775
refl 4769
law 4777
subst 4772 146 4751 4776 4778
* 2943 1
* 127 4773
= 4780 4781
spec 4762 127 4763
spec 4782 17 4783
subst 3220 4769 4752 4779 4784
subst 3220 4752 4730 4768 4785
subst 3220 4730 3221 4750 4786
subst 3220 3221 3135 4729 4787
* 1 112
= 4789 3219
= 1 761
refl 590
law 4792
subst 4791 590 2913 2908 4793
refl 3218
law 4795
subst 4790 2913 590 4794 4796
subst 3217 3218 3135 4788 4797
refl 3130
law 4799
subst 3216 3130 3135 4798 4800
subst 3215 3135 3130 4801 4728
subst 3214 3130 3135 4802 3201
subst 3140 3141 3123 3213 4803
* 127 3021
* 5 4805
= 1 3139
* 5 2943
* 583 4808
* 17 3021
* 590 4810
= 4811 1
* 583 2943
* 5 4813
* 590 3021
* 17 4815
= 4816 70
= 4815 1
* 583 435
* 127 4819
* 590 583
* 435 4821
= 4822 4773
spec 3174 435 3175
refl 4820
law 4825
subst 4823 4819 3021 4824 4826
* 127 583
* 4828 435
* 435 590
* 4830 1
* 435 3158
= 4831 4832
* 3127 1
* 583 59
= 4834 4835
all 4836
spec 86 127 2908
spec 4837 583 4838
spec 4833 435 4839
* 583 127
* 4841 435
* 590 435
* 4843 583
* 1 583
= 4844 4845
spec 3174 127 3175
refl 4842
law 4848
subst 4846 4841 4828 4847 4849
= 1 4844
* 4843 1
* 590 4773
= 4852 4853
spec 3188 127 3189
spec 4854 435 4855
subst 4851 4842 4813 4856 4849
subst 4818 4842 4829 4850 4857
subst 4818 4829 4820 4840 4858
subst 4818 4820 4805 4827 4859
refl 4814
law 4861
subst 4817 4813 4805 4860 4862
* 5 583
* 4864 2943
* 3149 1
* 17 3158
= 4866 4867
* 112 59
= 2394 4869
all 4870
spec 86 5 2908
spec 4871 583 4872
spec 4868 2943 4873
* 3127 2943
* 3130 3021
* 1 3021
= 4876 4877
spec 3174 5 3175
refl 4875
law 4880
subst 4878 3127 4864 4879 4881
= 1 4876
* 3130 1
* 590 70
= 4884 4885
spec 3188 5 3189
spec 4886 2943 4887
subst 4883 4875 4809 4888 4881
subst 4812 4875 4865 4882 4889
subst 4812 4865 4814 4874 4890
subst 4812 4814 4806 4863 4891
= 3139 3158
= 3138 1
* 5 435
* 4895 127
* 3154 435
= 4897 1
* 435 127
* 5 4899
* 17 4819
= 4901 70
= 3672 4845
spec 66 435 2908
spec 4903 127 4904
refl 4900
law 4906
subst 4902 4899 2943 4905 4907
* 3154 1
* 17 3672
= 4909 4910
spec 4871 435 4872
spec 4911 127 4912
subst 4898 4900 4808 4908 4913
= 3138 3222
spec 4903 5 4904
subst 4915 3134 4895 4916 4728
subst 4894 4896 4808 4914 4917
refl 3136
law 4919
subst 4893 3135 4808 4918 4920
subst 3140 4809 4806 4892 4921
subst 4807 3136 4806 4922 4920
* 5 4828
* 4924 435
* 17 4830
* 4926 583
= 4927 1
* 5 4829
* 4830 583
* 17 4930
= 4931 70
= 4930 1
subst 4933 4820 4805 4827 4840
refl 4929
law 4935
subst 4932 4829 4805 4934 4936
* 4926 1
* 17 4831
= 4938 4939
spec 4871 4828 4872
spec 4940 435 4941
subst 4928 4929 4806 4937 4942
= 3132 4845
= 3131 1
* 4864 127
* 3149 435
= 4947 1
* 5 4841
* 17 4843
= 4950 70
refl 4949
law 4952
subst 4951 4841 4828 4847 4953
spec 4868 127 4873
subst 4948 4949 4924 4954 4955
= 3131 3222
refl 3128
law 4958
subst 4957 3127 4864 4879 4959
subst 4945 4946 4924 4956 4960
refl 3129
law 4962
subst 4944 3128 4924 4961 4963
subst 3133 4925 4806 4943 4964
subst 3133 4806 3136 4923 4965
subst 3133 3136 3123 4804 4966
= 4845 3132
= 1 3124
* 1511 1119
s 4970
= 902 4971
imp 4972 89
all 4973
imp 4974 89
* 1 4971
+ 4976 435
= 1148 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4975 4982
imp 4983 89
= 1097 3846
imp 4985 89
all 4986
imp 4987 89
+ 3851 590
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4988 4994
imp 4995 89
imp 4996 89
imp 3844 4997
imp 4998 89
imp 4999 89
imp 247 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
= 2043 2968
imp 5009 89
all 5010
imp 5011 89
+ 2973 583
= 17 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 5020 89
imp 2965 5021
imp 5022 89
imp 5023 89
imp 247 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 3542 1461
imp 3622 1544
imp 5034 89
imp 5035 89
imp 3588 5036
imp 5037 89
imp 5038 89
imp 3550 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 3548 5053
imp 5054 89
imp 5033 5055
imp 5056 89
* 2056 2160
s 5058
= 7 5059
imp 5060 89
all 5061
imp 5062 89
* 1 5059
+ 5064 5
= 2189 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
= 1119 82
imp 5073 89
imp 5072 5074
imp 5075 89
imp 5076 89
imp 5057 5077
imp 5078 89
imp 5079 89
imp 2138 5080
imp 5081 89
imp 5082 89
imp 5032 5083
imp 5084 89
imp 5085 89
imp 5008 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
= 3479 1156
imp 5104 89
all 5105
imp 5106 89
= 3484 1119
imp 5108 89
all 5109
imp 5110 89
= 1097 3311
imp 5112 89
all 5113
imp 5114 89
+ 3316 590
= 17 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
imp 5123 89
imp 3309 5124
imp 5125 89
imp 5126 89
imp 247 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
= 2043 2821
imp 5136 89
all 5137
imp 5138 89
+ 2826 583
= 17 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5139 5145
imp 5146 89
imp 5147 89
imp 2818 5148
imp 5149 89
imp 5150 89
imp 247 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 3876 1461
imp 3955 1544
imp 5161 89
imp 5162 89
imp 3921 5163
imp 5164 89
imp 5165 89
imp 3884 5166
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
imp 3882 5180
imp 5181 89
imp 5160 5182
imp 5183 89
* 2612 2189
s 5185
= 7 5186
imp 5187 89
all 5188
imp 5189 89
* 1 5186
+ 5191 5
= 2152 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5190 5197
imp 5198 89
= 1148 82
imp 5200 89
imp 5199 5201
imp 5202 89
imp 5203 89
imp 5184 5204
imp 5205 89
imp 5206 89
imp 2138 5207
imp 5208 89
imp 5209 89
imp 5159 5210
imp 5211 89
imp 5212 89
imp 5135 5213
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
imp 5227 89
all 5228
imp 5229 89
imp 2804 2120
* 59 583
= 5232 17
imp 5233 89
imp 999 5234
imp 5235 89
imp 5236 89
imp 2224 5237
imp 5238 89
imp 5239 89
imp 2846 5240
imp 5241 89
imp 5242 89
imp 2810 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 2809 5257
imp 5258 89
imp 5231 5259
imp 5260 89
= 3124 4884
imp 2263 5262
imp 5261 5263
imp 2118 5264
imp 3706 5265
imp 5230 5266
imp 5111 5267
= 2139 1148
imp 5269 89
all 5270
imp 5271 89
= 1097 3597
imp 5273 89
all 5274
imp 5275 89
+ 3602 590
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
imp 5284 89
imp 3595 5285
imp 5286 89
imp 5287 89
imp 247 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
= 2043 3764
imp 5297 89
all 5298
imp 5299 89
+ 3769 583
= 17 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5300 5306
imp 5307 89
imp 5308 89
imp 3761 5309
imp 5310 89
imp 5311 89
imp 247 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 4199 1461
imp 4278 1544
imp 5322 89
imp 5323 89
imp 4244 5324
imp 5325 89
imp 5326 89
imp 4207 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 4205 5341
imp 5342 89
imp 5321 5343
imp 5344 89
* 2197 2152
s 5346
= 7 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 5
= 3272 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
= 1111 82
imp 5361 89
imp 5360 5362
imp 5363 89
imp 5364 89
imp 5345 5365
imp 5366 89
imp 5367 89
imp 2138 5368
imp 5369 89
imp 5370 89
imp 5320 5371
imp 5372 89
imp 5373 89
imp 5296 5374
imp 5375 89
imp 5376 89
all 5377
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
= 3484 3404
imp 5392 89
all 5393
imp 5394 89
+ 3409 1035
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 5403 89
imp 3402 5404
imp 5405 89
imp 5406 89
imp 247 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
= 1097 3716
imp 5416 89
all 5417
imp 5418 89
+ 3721 590
= 17 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5419 5425
imp 5426 89
imp 5427 89
imp 3713 5428
imp 5429 89
imp 5430 89
imp 247 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 3746 1461
imp 3813 1544
imp 5441 89
imp 5442 89
imp 3789 5443
imp 5444 89
imp 5445 89
imp 3754 5446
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
imp 3752 5460
imp 5461 89
imp 5440 5462
imp 5463 89
* 1157 1111
s 5465
= 7 5466
imp 5467 89
all 5468
imp 5469 89
* 1 5466
+ 5471 5
= 2611 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5470 5477
imp 5478 89
* 894 127
= 5480 3185
imp 5479 5481
imp 5464 5482
imp 5439 5483
imp 5415 5484
imp 5391 5485
imp 5272 5486
all 5487
= 4012 1111
imp 5489 89
all 5490
imp 5491 89
= 1097 3930
imp 5493 89
all 5494
imp 5495 89
+ 3935 590
= 17 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5496 5502
imp 5503 89
imp 5504 89
imp 3928 5505
imp 5506 89
imp 5507 89
imp 247 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
= 2043 4097
imp 5517 89
all 5518
imp 5519 89
+ 4102 583
= 17 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5520 5526
imp 5527 89
imp 5528 89
imp 4094 5529
imp 5530 89
imp 5531 89
imp 247 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 4417 1461
imp 4496 1544
imp 5542 89
imp 5543 89
imp 4462 5544
imp 5545 89
imp 5546 89
imp 4425 5547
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
imp 4423 5561
imp 5562 89
imp 5541 5563
imp 5564 89
* 2161 3272
s 5566
= 7 5567
imp 5568 89
all 5569
imp 5570 89
* 1 5567
+ 5572 5
= 3302 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5571 5578
imp 5579 89
= 2611 82
imp 5581 89
imp 5580 5582
imp 5583 89
imp 5584 89
imp 5565 5585
imp 5586 89
imp 5587 89
imp 2138 5588
imp 5589 89
imp 5590 89
imp 5540 5591
imp 5592 89
imp 5593 89
imp 5516 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
= 2139 2199
imp 5612 89
all 5613
imp 5614 89
+ 2204 1156
= 17 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5615 5621
imp 5622 89
imp 5623 89
imp 2196 5624
imp 5625 89
imp 5626 89
imp 247 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
= 902 4049
imp 5636 89
all 5637
imp 5638 89
+ 4054 435
= 17 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5639 5645
imp 5646 89
imp 5647 89
imp 4047 5648
imp 5649 89
imp 5650 89
imp 247 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 4079 1461
imp 4146 1544
imp 5661 89
imp 5662 89
imp 4122 5663
imp 5664 89
imp 5665 89
imp 4087 5666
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
imp 4085 5680
imp 5681 89
imp 5660 5682
imp 5683 89
* 1120 2611
s 5685
= 7 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 5
= 2048 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
* 1035 17
* 794 5
* 5701 1
= 5700 5702
imp 5699 5703
imp 5684 5704
imp 5659 5705
imp 5635 5706
imp 5611 5707
imp 5492 5708
all 5709
all 5710
= 4336 2611
imp 5712 89
all 5713
imp 5714 89
= 1097 4253
imp 5716 89
all 5717
imp 5718 89
+ 4258 590
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5719 5725
imp 5726 89
imp 5727 89
imp 4251 5728
imp 5729 89
imp 5730 89
imp 247 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
= 2043 3276
imp 5740 89
all 5741
imp 5742 89
+ 3281 583
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 89
imp 3271 5752
imp 5753 89
imp 5754 89
imp 247 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
= 4611 2189
imp 5764 89
all 5765
imp 5766 89
imp 5767 1461
+ 2189 1
= 5769 2811
imp 5770 89
all 5771
imp 5772 89
+ 3302 112
= 5774 3264
= 169 4426
imp 5776 89
all 5777
imp 5778 89
imp 5779 286
all 5780
all 5781
* 3886 5
s 5783
= 633 5784
imp 5785 89
all 5786
imp 5787 89
* 1 5784
+ 5789 127
= 17 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5788 5795
imp 5796 89
imp 5797 89
imp 5782 5798
imp 5799 89
imp 5800 89
imp 247 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 1544
imp 5810 89
imp 5811 89
imp 4658 5812
imp 5813 89
imp 5814 89
imp 5775 5815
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
imp 5773 5829
imp 5830 89
imp 5768 5831
imp 5832 89
* 2958 3302
s 5834
= 7 5835
imp 5836 89
all 5837
imp 5838 89
* 1 5835
+ 5840 5
= 3263 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5839 5846
imp 5847 89
= 2048 82
imp 5849 89
imp 5848 5850
imp 5851 89
imp 5852 89
imp 5833 5853
imp 5854 89
imp 5855 89
imp 2138 5856
imp 5857 89
imp 5858 89
imp 5763 5859
imp 5860 89
imp 5861 89
imp 5739 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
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
imp 3254 1461
imp 3336 1544
imp 5881 89
imp 5882 89
imp 3301 5883
imp 5884 89
imp 5885 89
imp 3262 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 3260 5900
imp 5901 89
imp 5880 5902
imp 5903 89
* 2466 2048
s 5905
= 7 5906
imp 5907 89
all 5908
imp 5909 89
* 1 5906
+ 5911 5
= 2160 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5910 5917
imp 5918 89
* 1156 17
= 5920 2394
imp 5919 5921
imp 5904 5922
imp 2640 5923
imp 3537 5924
imp 5879 5925
imp 5715 5926
all 5927
all 5928
all 5929
+ 2056 1
= 5931 2048
imp 5932 89
all 5933
imp 5934 89
= 1097 4471
imp 5936 89
all 5937
imp 5938 89
+ 4476 590
= 17 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5939 5945
imp 5946 89
imp 5947 89
imp 4469 5948
imp 5949 89
imp 5950 89
imp 247 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
= 2043 3563
imp 5960 89
all 5961
imp 5962 89
+ 3568 583
= 17 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
imp 5971 89
imp 3559 5972
imp 5973 89
imp 5974 89
imp 247 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
+ 3274 1
= 5984 2152
imp 5985 89
all 5986
imp 5987 89
imp 5988 1461
+ 2152 1
= 5990 3273
imp 5991 89
all 5992
imp 5993 89
+ 3263 112
= 5995 3552
v n29
s 5997
= 169 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 286
all 6003
all 6004
s 4427
* 6006 5
s 6007
= 902 6008
imp 6009 89
all 6010
imp 6011 89
* 1 6008
+ 6013 435
= 17 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6012 6019
imp 6020 89
imp 6021 89
imp 6005 6022
imp 6023 89
imp 6024 89
imp 247 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
= 169 4622
imp 6034 89
all 6035
imp 6036 89
imp 6037 286
all 6038
all 6039
* 4209 5
s 6041
= 633 6042
imp 6043 89
all 6044
imp 6045 89
* 1 6042
+ 6047 127
= 17 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6046 6053
imp 6054 89
imp 6055 89
imp 6040 6056
imp 6057 89
imp 6058 89
imp 247 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 1544
imp 6068 89
imp 6069 89
imp 6033 6070
imp 6071 89
imp 6072 89
imp 5996 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 5994 6087
imp 6088 89
imp 5989 6089
imp 6090 89
* 2811 3263
s 6092
= 7 6093
imp 6094 89
all 6095
imp 6096 89
* 1 6093
+ 6098 5
= 3551 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
imp 6106 2265
imp 6107 89
imp 6108 89
imp 6091 6109
imp 6110 89
imp 6111 89
imp 2138 6112
imp 6113 89
imp 6114 89
imp 5983 6115
imp 6116 89
imp 6117 89
imp 5959 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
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
imp 5072 2395
imp 5057 6136
imp 2993 6137
imp 3871 6138
imp 6135 6139
imp 5935 6140
all 6141
all 6142
all 6143
all 6144
= 2043 2160
imp 6146 89
all 6147
imp 6148 89
= 1097 5784
imp 6150 89
all 6151
imp 6152 89
+ 5789 590
= 17 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
imp 6161 89
imp 5782 6162
imp 6163 89
imp 6164 89
imp 247 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
+ 3561 1
= 6174 1035
imp 6175 89
all 6176
imp 6177 89
imp 6178 1461
= 2145 3560
imp 6180 89
all 6181
imp 6182 89
= 2150 3886
v n30
s 6185
= 169 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 286
all 6191
all 6192
s 4623
* 6194 5
s 6195
= 902 6196
imp 6197 89
all 6198
imp 6199 89
* 1 6196
+ 6201 435
= 17 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6200 6207
imp 6208 89
imp 6209 89
imp 6193 6210
imp 6211 89
imp 6212 89
imp 247 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 2227
imp 6222 89
imp 6223 89
imp 6184 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6183 6238
imp 6239 89
imp 6179 6240
imp 6241 89
* 1476 3551
s 6243
= 7 6244
imp 6245 89
all 6246
imp 6247 89
* 1 6244
+ 6249 5
= 3885 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6248 6255
imp 6256 89
imp 6257 2265
imp 6258 89
imp 6259 89
imp 6242 6260
imp 6261 89
imp 6262 89
imp 2138 6263
imp 6264 89
imp 6265 89
imp 2118 6266
imp 6267 89
imp 6268 89
imp 6173 6269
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
imp 6283 89
all 6284
imp 6285 89
= 3872 583
imp 6287 89
all 6288
imp 6289 89
imp 6290 1461
= 1104 2197
imp 6292 89
all 6293
imp 6294 89
= 1109 2811
imp 3921 2357
imp 6297 89
imp 6298 89
imp 6296 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6295 6313
imp 6314 89
imp 6291 6315
imp 6316 89
* 844 2189
s 6318
= 7 6319
imp 6320 89
all 6321
imp 6322 89
* 1 6319
+ 6324 5
= 2152 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6323 6330
imp 6331 89
imp 6332 2395
imp 6317 6333
imp 2353 6334
imp 4194 6335
imp 6286 6336
imp 6149 6337
all 6338
all 6339
all 6340
all 6341
all 6342
= 2043 2189
imp 6344 89
all 6345
imp 6346 89
= 1097 6042
imp 6348 89
all 6349
imp 6350 89
+ 6047 590
= 17 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6359 89
imp 6040 6360
imp 6361 89
imp 6362 89
imp 247 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
* 1476 3885
s 6372
= 7 6373
imp 6374 89
all 6375
imp 6376 89
* 1 6373
+ 6378 5
= 4208 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6377 6384
imp 6385 89
imp 6386 2265
imp 6387 89
imp 6388 89
imp 2248 6389
imp 6390 89
imp 6391 89
imp 2138 6392
imp 6393 89
imp 6394 89
imp 2118 6395
imp 6396 89
imp 6397 89
imp 6371 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
* 844 2152
s 6416
= 7 6417
imp 6418 89
all 6419
imp 6420 89
* 1 6417
+ 6422 5
= 3272 6423
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 6421 6428
imp 6429 89
imp 6430 2395
imp 2378 6431
imp 2353 6432
imp 4412 6433
imp 6415 6434
imp 6347 6435
all 6436
all 6437
all 6438
all 6439
all 6440
all 6441
* 1476 4208
s 6443
= 7 6444
imp 6445 89
all 6446
imp 6447 89
* 1 6444
+ 6449 5
= 4426 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6448 6455
imp 6456 89
imp 6457 2265
imp 6458 89
imp 6459 89
imp 2248 6460
imp 6461 89
imp 6462 89
imp 2138 6463
imp 6464 89
imp 6465 89
imp 2118 6466
imp 6467 89
imp 6468 89
imp 2083 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
* 844 3272
s 6487
= 7 6488
imp 6489 89
all 6490
imp 6491 89
* 1 6488
+ 6493 5
= 3302 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6492 6499
imp 6500 89
imp 6501 2395
imp 2378 6502
imp 2353 6503
imp 2318 6504
imp 6486 6505
imp 2047 6506
all 6507
all 6508
all 6509
all 6510
all 6511
all 6512
all 6513
= 4622 2256
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 2254 6519
imp 6520 89
imp 6521 2265
imp 6522 89
imp 6523 89
imp 2248 6524
imp 6525 89
imp 6526 89
imp 2138 6527
imp 6528 89
imp 6529 89
imp 2118 6530
imp 6531 89
imp 6532 89
imp 2083 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
= 3263 2386
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 2384 6555
imp 6556 89
imp 6557 2395
imp 2378 6558
imp 2353 6559
imp 2318 6560
imp 6550 6561
imp 2047 6562
all 6563
all 6564
all 6565
all 6566
all 6567
all 6568
all 6569
all 6570
mp 2411 2908 2908
spec 2410 1119 6572
spec 6571 1156 6573
spec 6514 1035 6574
spec 6442 1511 6575
spec 6343 794 6576
spec 6145 761 6577
spec 5930 583 6578
spec 5711 17 6579
spec 5488 5 6580
spec 5268 127 6581
= 3748 5
imp 6583 89
all 6584
imp 6585 89
= 3484 5
imp 6587 89
all 6588
imp 6589 89
imp 6586 6590
imp 3488 6591
= 2139 17
imp 6593 89
all 6594
imp 6595 89
= 2139 5
imp 6597 89
all 6598
imp 6599 89
imp 108 6600
imp 6596 6601
all 6602
spec 125 1043 2908
spec 6603 894 6604
spec 6592 1035 6605
mp 3483 6606 2908
= 2145 1476
imp 6608 89
all 6609
imp 6610 89
= 3748 1157
imp 6612 89
all 6613
imp 6614 89
imp 6600 6586
imp 6615 6616
= 4081 17
imp 6618 89
all 6619
imp 6620 89
= 4081 5
imp 6622 89
all 6623
imp 6624 89
imp 108 6625
imp 6621 6626
all 6627
spec 125 894 2908
spec 6628 1511 6629
spec 6617 1035 6630
spec 102 894 2908
mp 6611 6631 6632
mp 3488 6633 2908
mp 2149 6607 6634
mp 5107 6582 6635
mp 5103 6636 2908
mp 3513 6637 2908
mp 2501 6638 2908
mp 3453 6639 2908
mp 4984 6640 2908
refl 3121
law 6642
subst 4969 3121 3128 6641 6643
subst 4968 3128 3121 6644 4963
subst 3126 3129 3123 4967 6645
* 435 761
* 17 6647
= 1 3125
* 17 761
* 6650 435
* 112 794
* 6652 583
= 6653 1
* 17 3094
* 112 3100
= 6656 324
* 794 1
* 1 794
= 6658 6659
spec 66 761 2908
spec 6660 435 6661
refl 6655
law 6663
subst 6657 3094 6647 6662 6664
* 6652 1
* 112 6658
= 6666 6667
spec 3164 761 3165
spec 6668 435 6669
subst 6654 6655 6648 6665 6670
= 3125 4845
spec 6660 17 6661
refl 3122
law 6674
subst 6672 3121 6650 6673 6675
subst 3126 6651 6648 6671 6676
subst 6649 3122 6648 6677 6675
* 6647 17
* 583 794
* 6680 112
= 6681 1
* 435 6650
* 583 6652
= 6684 1
* 17 435
* 6686 761
* 112 583
* 6688 1
* 112 3672
= 6689 6690
spec 3164 435 3165
spec 6691 761 6692
* 2912 761
* 2942 794
= 6695 6659
spec 4903 17 4904
refl 6694
law 6698
subst 6696 2912 6686 6697 6699
= 1 6695
* 2942 1
* 583 324
= 6702 6703
* 590 5
* 6705 1
* 590 59
= 6706 6707
all 6708
spec 86 435 2908
spec 6709 17 6710
spec 6704 761 6711
subst 6701 6694 6683 6712 6699
subst 6685 6694 6687 6700 6713
subst 6685 6687 6648 6693 6714
* 435 3121
* 583 3124
= 6717 3672
refl 6716
law 6719
subst 6718 3121 6650 6673 6720
* 6680 1
* 583 6658
= 6722 6723
spec 6709 761 6710
spec 6724 17 6725
subst 6682 6716 6683 6721 6726
subst 6682 6683 6648 6715 6727
= 3119 4789
* 3094 17
refl 6730
law 6731
subst 6729 3094 6647 6662 6732
subst 3120 6679 6648 6728 6733
subst 3120 6648 3122 6678 6734
subst 3120 3122 3123 6646 6735
subst 3118 17 193 2908 6736
mp 3099 3115 6737
mp 3096 2908 6738
intro 6739
gen 6740
mp 3025 3093 6741
intro 6742
dne 6743
mp 3022 2908 6744
intro 6745
gen 6746
mp 2946 3019 6747
intro 6748
dne 6749
mp 2944 2908 6750
intro 6751
gen 6752
mp 2940 2941 6753
intro 6754
dne 6755
intro 6756
mp 2896 2908 2908
intro 6758
intro 6759
mp 2898 2908 6760
intro 6761
dne 6762
mp 2896 6757 6763
intro 6764
mp 2895 2908 2908
intro 6766
intro 6767
mp 2898 2908 6768
intro 6769
dne 6770
mp 2895 6765 6771
intro 6772
mp 2899 2908 2908
intro 6774
intro 6775
mp 2901 2908 6776
intro 6777
dne 6778
mp 2899 6773 6779
intro 6780
mp 2741 2908 2908
intro 6782
intro 6783
mp 2901 2908 6784
intro 6785
dne 6786
mp 2741 6781 6787
intro 6788
mp 2902 6789 2908
mp 2914 2908 6790
intro 6791
gen 6792
mp 2904 2908 6793
intro 6794
dne 6795
mp 2911 2908 6796
intro 6797
gen 6798
mp 2907 2908 6799
intro 6800
dne 6801
intro 6802
intro 6803
intro 6804
intro 6805
intro 6806
intro 6807
gen 6808
gen 6809
gen 6810
gen 6811
gen 6812
gen 6813
gen 6814
gen 6815
gen 6816
intro 6817
intro 6818
intro 6819
intro 2908
mp 2726 6820 6821
intro 6822
mp 2412 6823 6821
intro 6824
s 369
+ 6826 1
= 6827 17
imp 6828 89
all 6829
imp 6830 89
imp 6831 191
= 25 369
imp 6833 89
all 6834
imp 6835 89
= 1033 844
= 902 1923
imp 6838 89
all 6839
imp 6840 89
+ 1928 435
= 17 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6841 6847
imp 6848 89
imp 6849 89
imp 1920 6850
imp 6851 89
imp 6852 89
imp 247 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 1735
imp 6862 89
imp 6863 89
imp 6837 6864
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
imp 6875 89
all 6876
imp 6877 89
imp 6836 6878
imp 6879 89
imp 6832 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
all 6885
imp 2041 6886
all 6887
imp 311 191
= 25 0
imp 6890 89
all 6891
imp 6892 89
= 1033 0
= 902 234
imp 6895 89
all 6896
imp 6897 89
+ 239 435
= 17 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
imp 6906 89
imp 289 6907
imp 6908 89
imp 6909 89
imp 247 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 1735
imp 6919 89
imp 6920 89
imp 6894 6921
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
imp 6893 6935
imp 6936 89
imp 6889 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
all 6942
ind 2041
imp 315 890
imp 216 89
all 6946
imp 6947 89
= 892 0
imp 6918 1008
imp 6950 89
imp 6951 89
imp 6949 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6948 6966
imp 6967 89
imp 6945 6968
imp 6969 89
spec 6940 0 2908
imp 315 6970
spec 1031 0 2908
spec 6972 1 6973
imp 3030 315
imp 97 6975
spec 210 0 2908
spec 6976 1 6977
spec 97 1 2908
mp 97 6978 6979
refl 0
law 6981
subst 191 0 1 2908 6982
mp 191 2908 6983
intro 6984
mp 3030 6980 6985
mp 315 6974 6986
mp 6970 6971 6987
intro 6988
mp 6942 2908 6989
intro 6990
imp 315 1231
imp 6918 1880
imp 6993 89
imp 6994 89
imp 6949 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 6948 7009
imp 7010 89
imp 6992 7011
imp 7012 89
spec 6940 51 2908
= 1 5
refl 1
law 7016
subst 7015 1 0 2908 7017
spec 1312 0 2908
subst 7013 0 1 7018 7019
mp 7013 7014 7020
intro 7021
mp 6942 2908 7022
intro 7023
mp 192 6991 7024
intro 7025
dne 7026
gen 7027
mp 6943 6944 7028
spec 198 1 2908
mp 192 7030 2908
= 1973 112
imp 7032 89
all 7033
imp 7034 89
imp 7035 191
= 113 632
imp 7037 89
all 7038
imp 7039 89
= 1771 938
imp 2007 1848
imp 7042 89
imp 7043 89
imp 7041 7044
imp 7045 89
imp 7046 89
all 7047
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
imp 7040 7058
imp 7059 89
imp 7036 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
= 633 17
imp 7066 89
all 7067
imp 7068 89
imp 7069 191
= 25 127
imp 7071 89
all 7072
imp 7073 89
= 1033 590
imp 1796 1735
imp 7076 89
imp 7077 89
imp 7075 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7074 7092
imp 7093 89
imp 7070 7094
imp 7095 89
imp 7096 89
all 7097
= 902 17
imp 7099 89
all 7100
imp 7101 89
imp 7102 191
= 25 435
imp 7104 89
all 7105
imp 7106 89
= 1033 761
imp 1503 1735
imp 7109 89
imp 7110 89
imp 7108 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7107 7125
imp 7126 89
imp 7103 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
spec 7132 1 2908
= 1644 127
imp 7134 89
all 7135
imp 7136 89
imp 7137 191
= 128 634
imp 7139 89
all 7140
imp 7141 89
= 1467 903
imp 1538 1618
imp 7144 89
imp 7145 89
imp 1685 7146
imp 7147 89
imp 7148 89
imp 7143 7149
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
imp 7142 7163
imp 7164 89
imp 7138 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
= 902 369
imp 7171 89
all 7172
imp 7173 89
imp 7174 191
= 736 435
imp 7176 89
all 7177
imp 7178 89
= 1912 761
imp 1503 1951
imp 7181 89
imp 7182 89
imp 7180 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7179 7197
imp 7198 89
imp 7175 7199
imp 7200 89
imp 7201 89
all 7202
= 2043 17
imp 7204 89
all 7205
imp 7206 89
imp 7207 191
= 25 583
imp 7209 89
all 7210
imp 7211 89
= 1033 794
= 902 1159
imp 7214 89
all 7215
imp 7216 89
+ 1164 435
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7217 7223
imp 7224 89
imp 7225 89
imp 1155 7226
imp 7227 89
imp 7228 89
imp 247 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 1735
imp 7238 89
imp 7239 89
imp 7213 7240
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
imp 7212 7254
imp 7255 89
imp 7208 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
spec 7261 6 2908
imp 2549 89
all 7263
imp 7264 89
imp 7137 216
imp 1538 1692
imp 7267 89
imp 7268 89
imp 1685 7269
imp 7270 89
imp 7271 89
imp 7143 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7142 7286
imp 7287 89
imp 7266 7288
imp 7289 89
spec 7263 8 2908
= 2453 5
imp 7292 89
all 7293
imp 7294 89
= 18 0
imp 7295 7296
= 8 844
imp 7298 89
all 7299
imp 7300 89
= 892 1043
+ 583 435
* 59 7303
= 7304 17
imp 7305 89
imp 999 7306
imp 7307 89
imp 7308 89
imp 965 7309
imp 7310 89
imp 7311 89
imp 2501 7312
imp 7313 89
imp 7314 89
imp 7302 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7301 7329
imp 7330 89
imp 7297 7331
imp 7332 89
= 1 127
refl 112
law 7335
subst 7334 112 168 2908 7336
= 902 112
imp 7338 89
all 7339
imp 7340 89
imp 7341 1461
= 113 435
imp 7343 89
all 7344
imp 7345 89
= 1771 761
imp 1503 1823
imp 7348 89
imp 7349 89
imp 7347 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7346 7364
imp 7365 89
imp 7342 7366
imp 7367 89
= 2043 127
imp 7369 89
all 7370
imp 7371 89
imp 7372 2120
= 128 583
imp 7374 89
all 7375
imp 7376 89
= 1467 794
imp 1538 5237
imp 7379 89
imp 7380 89
imp 7237 7381
imp 7382 89
imp 7383 89
imp 7378 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7377 7398
imp 7399 89
imp 7373 7400
imp 7401 89
= 2043 632
imp 7403 89
all 7404
imp 7405 89
imp 7406 191
= 633 583
imp 7408 89
all 7409
imp 7410 89
= 1578 794
imp 7237 1621
imp 7413 89
imp 7414 89
imp 7412 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7411 7429
imp 7430 89
imp 7407 7431
imp 7432 89
= 2453 632
imp 7434 89
all 7435
imp 7436 89
imp 7437 6890
= 633 844
imp 7439 89
all 7440
imp 7441 89
= 1578 1043
+ 583 127
* 59 7444
= 7445 17
imp 7446 89
imp 999 7447
imp 7448 89
imp 7449 89
imp 1614 7450
imp 7451 89
imp 7452 89
imp 2501 7453
imp 7454 89
imp 7455 89
imp 7443 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7442 7470
imp 7471 89
imp 7438 7472
imp 7473 89
imp 7433 7474
imp 7402 7475
= 1097 435
imp 7477 89
all 7478
imp 7479 89
imp 7480 1461
= 2459 590
imp 7482 89
all 7483
imp 7484 89
= 2464 894
imp 2525 1544
imp 7487 89
imp 7488 89
imp 1147 7489
imp 7490 89
imp 7491 89
imp 7486 7492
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
imp 7485 7506
imp 7507 89
imp 7481 7508
imp 7509 89
= 1097 634
imp 7511 89
all 7512
imp 7513 89
imp 7514 191
= 902 590
imp 7516 89
all 7517
imp 7518 89
+ 903 112
= 7520 894
imp 3057 1618
imp 7522 89
imp 7523 89
imp 1147 7524
imp 7525 89
imp 7526 89
imp 7521 7527
imp 7528 89
imp 7529 89
all 7530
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
imp 7519 7541
imp 7542 89
imp 7515 7543
imp 7544 89
+ 2424 1
= 7546 634
imp 7547 89
all 7548
imp 7549 89
imp 7550 216
= 902 938
imp 7552 89
all 7553
imp 7554 89
= 7520 1511
imp 3057 1692
imp 7557 89
imp 7558 89
imp 2799 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7555 7576
imp 7577 89
imp 7551 7578
imp 7579 89
imp 7545 7580
imp 7510 7581
all 7582
= 3454 112
imp 7584 89
all 7585
imp 7586 89
imp 7587 1461
= 113 761
imp 7589 89
all 7590
imp 7591 89
= 1771 1035
= 902 2750
imp 7594 89
all 7595
imp 7596 89
+ 2755 435
= 17 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7597 7603
imp 7604 89
imp 7605 89
imp 2748 7606
imp 7607 89
imp 7608 89
imp 247 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 1823
imp 7618 89
imp 7619 89
imp 7593 7620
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
imp 7592 7634
imp 7635 89
imp 7588 7636
imp 7637 89
= 3454 369
imp 7639 89
all 7640
imp 7641 89
imp 7642 191
= 736 761
imp 7644 89
all 7645
imp 7646 89
= 1912 1035
imp 7617 1951
imp 7649 89
imp 7650 89
imp 7648 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7647 7665
imp 7666 89
imp 7643 7667
imp 7668 89
+ 2326 1
= 7670 369
imp 7671 89
all 7672
imp 7673 89
imp 7674 216
= 736 903
imp 7676 89
all 7677
imp 7678 89
= 1912 1476
= 902 3716
imp 7681 89
all 7682
imp 7683 89
+ 3721 435
= 17 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7684 7690
imp 7691 89
imp 7692 89
imp 3713 7693
imp 7694 89
imp 7695 89
imp 247 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 2010
imp 7705 89
imp 7706 89
imp 7680 7707
imp 7708 89
imp 7709 89
all 7710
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
imp 7679 7721
imp 7722 89
imp 7675 7723
imp 7724 89
imp 7669 7725
imp 7638 7726
all 7727
all 7728
spec 2036 127 2908
spec 7729 17 7730
spec 7583 5 7731
spec 7476 1 7732
mp 7368 7733 2908
mp 7201 7734 2908
subst 7333 168 112 7337 7735
mp 7290 7291 7736
intro 7737
mp 7265 2908 7738
intro 7739
gen 7740
mp 7203 7262 7741
intro 7742
dne 7743
mp 7170 2908 7744
intro 7745
gen 7746
mp 7098 7133 7747
intro 7748
dne 7749
mp 7065 2908 7750
intro 7751
gen 7752
mp 196 7031 7753
intro 7754
dne 7755
mp 6885 2908 7756
intro 7757
+ 270 1
= 7759 5
imp 7760 89
all 7761
imp 7762 89
imp 7763 1231
= 8 168
imp 7765 89
all 7766
imp 7767 89
= 892 634
imp 2353 1880
imp 7770 89
imp 7771 89
imp 7769 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7768 7786
imp 7787 89
imp 7764 7788
imp 7789 89
spec 6883 51 2908
= 6827 5
imp 7792 89
all 7793
imp 7794 89
imp 7795 1231
= 8 369
imp 7797 89
all 7798
imp 7799 89
= 892 844
imp 6861 1880
imp 7802 89
imp 7803 89
imp 7801 7804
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
imp 7800 7818
imp 7819 89
imp 7796 7820
imp 7821 89
spec 1312 6 2908
subst 7822 0 1 7018 7823
mp 7790 7791 7824
intro 7825
mp 6885 2908 7826
intro 7827
mp 192 7758 7828
intro 7829
dne 7830
gen 7831
intro 7832
gen 7833
mp 6888 7029 7834
mp 2042 6825 7835
intro 7836
imp 1765 89
= 112 17
imp 7839 89
= 17 112
imp 7841 89
= 112 1
imp 7843 89
= 633 5
imp 7845 89
all 7846
imp 7847 89
imp 7844 7848
imp 706 7849
spec 210 17 2908
spec 7850 112 7851
= 902 5
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
= 8 435
imp 7858 89
all 7859
imp 7860 89
imp 7857 7861
spec 1316 112 2908
spec 7862 17 7863
mp 7838 7864 2908
mp 1770 7852 7865
= 1 112
refl 17
law 7868
subst 7867 17 112 2908 7869
mp 7839 2908 7870
intro 7871
mp 7842 7866 7872
imp 1648 7296
imp 1614 7309
imp 7875 89
imp 7876 89
imp 1685 7877
imp 7878 89
imp 7879 89
imp 1650 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 638 7894
imp 7895 89
imp 7874 7896
imp 7897 89
imp 1572 1461
imp 1614 1544
imp 7900 89
imp 7901 89
imp 1503 7902
imp 7903 89
imp 7904 89
imp 1579 7905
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
imp 1577 7919
imp 7920 89
imp 7899 7921
imp 7922 89
imp 1460 2120
imp 1503 7381
imp 7925 89
imp 7926 89
imp 1468 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 1466 7941
imp 7942 89
imp 7924 7943
imp 7944 89
+ 632 5
= 7946 435
= 2043 435
imp 7948 89
all 7949
imp 7950 89
imp 7951 2119
= 2459 583
imp 7953 89
all 7954
imp 7955 89
= 2464 794
* 59 590
= 7958 17
imp 7959 89
imp 999 7960
imp 7961 89
imp 7962 89
imp 2525 7963
imp 7964 89
imp 7965 89
imp 7237 7966
imp 7967 89
imp 7968 89
imp 7957 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7956 7983
imp 7984 89
imp 7952 7985
imp 7986 89
= 2043 634
imp 7988 89
all 7989
imp 7990 89
imp 7991 191
= 7520 794
imp 7237 7524
imp 7994 89
imp 7995 89
imp 7993 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 2416 8010
imp 8011 89
imp 7992 8012
imp 8013 89
= 2453 634
imp 8015 89
all 8016
imp 8017 89
= 113 0
imp 8018 8019
= 902 844
imp 8021 89
all 8022
imp 8023 89
= 7520 1043
+ 590 127
* 59 8026
= 8027 17
imp 8028 89
imp 999 8029
imp 8030 89
imp 8031 89
imp 3057 8032
imp 8033 89
imp 8034 89
imp 2501 8035
imp 8036 89
imp 8037 89
imp 8025 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8024 8052
imp 8053 89
imp 8020 8054
imp 8055 89
imp 8014 8056
imp 7987 8057
imp 7947 8058
+ 634 17
= 8060 583
= 1097 844
imp 8062 89
all 8063
imp 8064 89
imp 8065 191
= 2043 590
imp 8067 89
all 8068
imp 8069 89
+ 1043 112
= 8071 894
= 633 2476
imp 8073 89
all 8074
imp 8075 89
+ 2481 127
= 17 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8076 8082
imp 8083 89
imp 8084 89
imp 2473 8085
imp 8086 89
imp 8087 89
imp 247 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 1618
imp 8097 89
imp 8098 89
imp 1147 8099
imp 8100 89
imp 8101 89
imp 8072 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8070 8116
imp 8117 89
imp 8066 8118
imp 8119 89
= 7546 844
imp 8121 89
all 8122
imp 8123 89
imp 8124 216
= 2043 938
imp 8126 89
all 8127
imp 8128 89
= 8071 1511
imp 8096 1692
imp 8131 89
imp 8132 89
imp 2799 8133
imp 8134 89
imp 8135 89
imp 8130 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8129 8150
imp 8151 89
imp 8125 8152
imp 8153 89
imp 8120 8154
imp 2378 8155
imp 8061 8156
all 8157
+ 844 17
= 8159 590
= 3454 590
imp 8161 89
all 8162
imp 8163 89
imp 8164 1461
+ 590 1
= 8166 761
imp 8167 89
all 8168
imp 8169 89
+ 894 112
= 8171 1035
= 633 1122
imp 8173 89
all 8174
imp 8175 89
+ 1127 127
= 17 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8176 8182
imp 8183 89
imp 8184 89
imp 1118 8185
imp 8186 89
imp 8187 89
imp 247 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 1544
imp 8197 89
imp 8198 89
imp 7617 8199
imp 8200 89
imp 8201 89
imp 8172 8202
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
imp 8170 8216
imp 8217 89
imp 8165 8218
imp 8219 89
= 3454 938
imp 8221 89
all 8222
imp 8223 89
imp 8224 191
= 1097 761
imp 8226 89
all 8227
imp 8228 89
+ 1511 112
= 8230 1035
= 633 2093
imp 8232 89
all 8233
imp 8234 89
+ 2098 127
= 17 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8235 8241
imp 8242 89
imp 8243 89
imp 2090 8244
imp 8245 89
imp 8246 89
imp 247 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 1618
imp 8256 89
imp 8257 89
imp 7617 8258
imp 8259 89
imp 8260 89
imp 8231 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8229 8275
imp 8276 89
imp 8225 8277
imp 8278 89
= 7670 938
imp 8280 89
all 8281
imp 8282 89
imp 8283 216
= 1097 903
imp 8285 89
all 8286
imp 8287 89
= 8230 1476
imp 8255 1692
imp 8290 89
imp 8291 89
imp 7704 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8288 8309
imp 8310 89
imp 8284 8311
imp 8312 89
imp 8279 8313
imp 8220 8314
imp 8160 8315
all 8316
all 8317
= 1455 761
= 3489 127
imp 8320 89
all 8321
imp 8322 89
imp 8323 1461
= 128 794
imp 8325 89
all 8326
imp 8327 89
= 1467 1156
= 902 2058
imp 8330 89
all 8331
imp 8332 89
+ 2063 435
= 17 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8333 8339
imp 8340 89
imp 8341 89
imp 2055 8342
imp 8343 89
imp 8344 89
imp 247 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 1547
imp 8354 89
imp 8355 89
imp 8329 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8328 8370
imp 8371 89
imp 8324 8372
imp 8373 89
= 3489 632
imp 8375 89
all 8376
imp 8377 89
imp 8378 191
= 633 794
imp 8380 89
all 8381
imp 8382 89
= 1578 1156
imp 8353 1621
imp 8385 89
imp 8386 89
imp 8384 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8383 8401
imp 8402 89
imp 8379 8403
imp 8404 89
+ 1921 1
= 8406 632
imp 8407 89
all 8408
imp 8409 89
imp 8410 216
= 633 1043
imp 8412 89
all 8413
imp 8414 89
= 1578 1157
imp 5659 1695
imp 8417 89
imp 8418 89
imp 8416 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8415 8433
imp 8434 89
imp 8411 8435
imp 8436 89
imp 8405 8437
imp 8374 8438
imp 8319 8439
all 8440
all 8441
all 8442
spec 1723 127 2908
spec 8443 112 8444
spec 8318 1 8445
spec 8158 17 8446
spec 8059 5 8447
mp 1908 8448 2908
mp 7945 8449 2908
mp 7923 8450 2908
mp 7898 2908 8451
intro 8452
gen 8453
mp 1910 7873 8454
intro 8455
dne 8456
mp 2031 2908 8457
intro 8458
imp 1648 191
imp 1685 1621
imp 8461 89
imp 8462 89
imp 1650 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 638 8477
imp 8478 89
imp 8460 8479
imp 8480 89
= 1 18
= 13 51
= 736 112
imp 8484 89
all 8485
imp 8486 89
imp 8487 1231
= 113 112
imp 8489 89
all 8490
imp 8491 89
= 1771 583
imp 1820 1288
imp 8494 89
imp 8495 89
imp 1070 8496
imp 8497 89
imp 8498 89
imp 8493 8499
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
imp 8492 8513
imp 8514 89
imp 8488 8515
imp 8516 89
imp 8487 1461
imp 1070 1823
imp 8519 89
imp 8520 89
imp 8493 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8492 8535
imp 8536 89
imp 8518 8537
imp 8538 89
= 633 127
imp 8540 89
all 8541
imp 8542 89
imp 8543 2120
= 128 127
imp 8545 89
all 8546
imp 8547 89
= 1467 590
imp 1796 7381
imp 8550 89
imp 8551 89
imp 8549 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8548 8566
imp 8567 89
imp 8544 8568
imp 8569 89
imp 8543 191
imp 1796 7146
imp 8572 89
imp 8573 89
imp 8549 8574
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
imp 8548 8588
imp 8589 89
imp 8571 8590
imp 8591 89
= 17 1
imp 8592 8593
imp 8570 8594
= 902 435
imp 8596 89
all 8597
imp 8598 89
imp 8599 1461
= 2459 435
imp 8601 89
all 8602
imp 8603 89
= 2464 761
imp 1503 7489
imp 8606 89
imp 8607 89
imp 8605 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8604 8622
imp 8623 89
imp 8600 8624
imp 8625 89
imp 8599 191
imp 1503 2528
imp 8628 89
imp 8629 89
imp 8605 8630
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
imp 8604 8644
imp 8645 89
imp 8627 8646
imp 8647 89
imp 8648 104
imp 8626 8649
all 8650
= 2043 112
imp 8652 89
all 8653
imp 8654 89
imp 8655 1461
= 113 583
imp 8657 89
all 8658
imp 8659 89
= 1771 794
imp 7237 1823
imp 8662 89
imp 8663 89
imp 8661 8664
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
imp 8675 89
all 8676
imp 8677 89
imp 8660 8678
imp 8679 89
imp 8656 8680
imp 8681 89
imp 8655 191
imp 7237 1848
imp 8684 89
imp 8685 89
imp 8661 8686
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
imp 8660 8700
imp 8701 89
imp 8683 8702
imp 8703 89
imp 8704 104
imp 8682 8705
all 8706
all 8707
spec 1874 17 2908
spec 8708 17 8709
spec 8651 5 8710
spec 8595 51 8711
imp 2578 2120
= 1467 127
imp 1258 7381
imp 8715 89
imp 8716 89
imp 8714 8717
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
imp 706 8731
imp 8732 89
imp 8713 8733
imp 8734 89
subst 8735 112 17 2908 2908
mp 8539 8712 8736
spec 1901 17 2908
mp 8517 8737 8738
subst 3087 5 51 8739 3089
= 302 51
imp 1642 191
imp 1572 8742
imp 7258 191
imp 7207 8744
all 8745
spec 1760 112 2908
spec 8746 168 8747
spec 8743 1 8748
= 7 632
imp 8750 89
all 8751
imp 8752 89
subst 7334 112 17 2908 7336
spec 92 168 2908
subst 8753 17 112 8754 8755
mp 1906 8749 8756
mp 1972 8757 2908
subst 7015 1 0 8758 7017
add0 51
law 8760
subst 8741 0 1 8759 8761
subst 8483 51 5 8740 8762
refl 8
law 8764
subst 8482 8 51 8763 8765
imp 8753 1231
= 1578 127
imp 1614 1288
imp 8769 89
imp 8770 89
imp 1258 8771
imp 8772 89
imp 8773 89
imp 8768 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 7848 8788
imp 8789 89
imp 8767 8790
imp 8791 89
= 369 193
refl 168
law 8794
subst 8793 17 112 8754 8795
spec 1901 168 2908
subst 8792 168 369 8796 8797
subst 8481 51 8 8766 8798
mp 2031 2908 8799
intro 8800
mp 7840 8459 8801
intro 8802
dne 8803
mp 2031 2908 8804
intro 8805
= 13 0
imp 1460 191
imp 1503 7146
imp 8809 89
imp 8810 89
imp 1468 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 1466 8825
imp 8826 89
imp 8808 8827
imp 8828 89
imp 8829 191
imp 1460 8830
spec 8746 17 8747
spec 8831 5 8832
mp 1765 8833 2908
mp 1844 8834 2908
subst 3087 5 0 8835 3089
= 2 0
= 113 369
imp 8838 89
all 8839
imp 8840 89
imp 706 7856
imp 1460 8842
= 2043 5
imp 8844 89
all 8845
imp 8846 89
imp 108 8847
imp 7207 8848
all 8849
spec 125 369 2908
spec 8850 17 8851
spec 8843 168 8852
mp 1765 8853 2908
spec 102 17 2908
mp 8841 8854 8855
mp 1906 8749 8856
mp 1972 8857 2908
subst 7015 1 0 8858 7017
add0 0
law 8860
subst 8837 0 1 8859 8861
subst 8807 0 5 8836 8862
subst 8482 8 0 8863 8765
= 1644 5
imp 8865 89
all 8866
imp 8867 89
imp 8868 890
= 8 634
imp 8870 89
all 8871
imp 8872 89
= 892 903
imp 1685 1008
imp 8875 89
imp 8876 89
imp 8874 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8873 8891
imp 8892 89
imp 8869 8893
imp 8894 89
imp 8868 8895
spec 1031 369 2908
spec 8896 168 8897
= 1644 6
imp 8899 89
all 8900
imp 8901 89
imp 7856 8902
spec 175 369 2908
spec 8903 17 8904
mp 1765 8905 2908
mp 1977 8898 8906
subst 8481 0 8 8864 8907
mp 2031 2908 8908
intro 8909
mp 7838 8806 8910
intro 8911
dne 8912
intro 8913
intro 8914
gen 8915
gen 8916
gen 8917
gen 8918
mp 2037 7837 8919
intro 8920
spec 888 1 2908
= 169 17
imp 8923 89
all 8924
imp 8925 89
imp 8926 1231
= 25 17
imp 8928 89
all 8929
imp 8930 89
= 1033 435
imp 1094 1288
imp 8933 89
imp 8934 89
imp 930 8935
imp 8936 89
imp 8937 89
imp 8932 8938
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
imp 8949 89
all 8950
imp 8951 89
imp 8931 8952
imp 8953 89
imp 8927 8954
imp 8955 89
* 52 51
= 8957 1
+ 5 0
= 8959 5
+ 17 0
= 8961 17
= 1283 5
imp 8963 8517
imp 1341 8964
imp 1437 8965
imp 1437 8966
imp 8962 8967
+ 112 0
= 8969 112
= 902 974
imp 8971 89
all 8972
imp 8973 89
+ 979 435
= 17 8975
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 8974 8980
imp 8981 89
imp 8982 89
imp 972 8983
imp 8984 89
imp 8985 89
imp 247 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
= 633 974
imp 8995 89
all 8996
imp 8997 89
+ 979 127
= 17 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8998 9004
imp 9005 89
imp 9006 89
imp 972 9007
imp 9008 89
imp 9009 89
imp 247 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 8543 1231
imp 1538 1288
imp 9020 89
imp 9021 89
imp 1796 9022
imp 9023 89
imp 9024 89
imp 8549 9025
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
imp 8548 9039
imp 9040 89
imp 9019 9041
imp 9042 89
imp 1284 9043
imp 1341 9044
imp 9018 9045
imp 8994 9046
imp 8970 9047
all 9048
+ 127 0
= 9050 127
imp 8599 1231
imp 2525 1288
imp 9053 89
imp 9054 89
imp 1503 9055
imp 9056 89
imp 9057 89
imp 8605 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 8604 9072
imp 9073 89
imp 9052 9074
imp 9075 89
imp 1284 9076
imp 1341 9077
imp 965 9078
imp 1258 9079
imp 9051 9080
all 9081
all 9082
= 2043 583
imp 9084 89
all 9085
imp 9086 89
imp 9087 1231
= 1104 583
imp 9089 89
all 9090
imp 9091 89
= 1109 794
imp 1184 1288
imp 9094 89
imp 9095 89
imp 7237 9096
imp 9097 89
imp 9098 89
imp 9093 9099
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
imp 9110 89
all 9111
imp 9112 89
imp 9092 9113
imp 9114 89
imp 9088 9115
imp 9116 89
imp 1284 9117
imp 999 9118
imp 1094 9119
imp 930 9120
imp 8932 9121
all 9122
all 9123
all 9124
= 1097 590
imp 9126 89
all 9127
imp 9128 89
imp 9129 1102
= 8166 590
imp 9131 89
all 9132
imp 9133 89
= 8171 894
imp 8196 1190
imp 9136 89
imp 9137 89
imp 1147 9138
imp 9139 89
imp 9140 89
imp 9135 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9134 9155
imp 9156 89
imp 9130 9157
imp 9158 89
imp 1096 9159
imp 999 9160
imp 1820 9161
imp 1070 9162
imp 8493 9163
all 9164
all 9165
all 9166
all 9167
= 3454 583
imp 9169 89
all 9170
imp 9171 89
imp 9172 1102
= 1104 761
imp 9174 89
all 9175
imp 9176 89
= 1109 1035
imp 7617 1193
imp 9179 89
imp 9180 89
imp 9178 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9177 9195
imp 9196 89
imp 9173 9197
imp 9198 89
imp 1096 9199
imp 999 9200
imp 1094 9201
imp 1796 9202
imp 7075 9203
all 9204
all 9205
all 9206
all 9207
all 9208
spec 1225 5 2908
spec 9209 5 9210
spec 9168 51 9211
spec 9125 0 9212
spec 9083 1 9213
spec 9049 1 9214
spec 8968 51 9215
add0 5
law 9217
mp 8960 9216 9218
mp 843 9219 2908
mp 843 9220 2908
mp 301 9221 2908
* 5 51
* 9223 51
= 9224 1
spec 53 1 2908
= 9224 52
refl 8957
law 9228
subst 9227 52 1 9226 9229
subst 9225 52 1 9226 9230
mp 8958 9222 9231
mp 8956 2908 9232
intro 9233
gen 9234
mp 887 8922 9235
intro 9236
dne 9237
gen 9238
mp 1902 8921 9239
intro 9240
= 736 905
imp 9242 89
all 9243
imp 9244 89
+ 910 112
= 17 9246
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 9245 9251
imp 9252 89
imp 9253 89
imp 901 9254
imp 9255 89
imp 9256 89
imp 247 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
spec 888 127 2908
= 127 112
imp 999 89
all 9270
spec 888 17 2908
= 435 127
= 69 193
imp 9274 89
all 9275
= 59 0
imp 9277 89
spec 198 59 2908
= 0 59
spec 3031 59 3032
= 302 148
imp 9282 89
all 9283
imp 9284 89
imp 315 9285
imp 564 9286
spec 322 5 2908
spec 9287 1 9288
= 736 1513
imp 9290 89
all 9291
imp 9292 89
+ 1518 112
= 17 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9293 9299
imp 9300 89
imp 9301 89
imp 1510 9302
imp 9303 89
imp 9304 89
imp 247 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 315
spec 1726 583 2908
spec 9314 5 9315
mp 1820 9316 2908
mp 311 9289 9317
= 736 940
imp 9319 89
all 9320
imp 9321 89
+ 945 112
= 17 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9322 9328
imp 9329 89
imp 9330 89
imp 937 9331
imp 9332 89
imp 9333 89
imp 247 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 315
spec 1726 112 2908
spec 9343 1 9344
mp 999 9345 2908
mp 315 9318 9346
mp 319 9281 9347
= 1 69
refl 59
law 9350
subst 9349 59 0 2908 9351
mp 9280 9348 9352
intro 9353
mp 9278 9279 9354
= 583 435
* 583 193
* 435 193
= 9357 9358
* 590 193
= 9360 9357
= 590 583
imp 9361 9362
* 761 193
= 9364 221
= 761 5
imp 9365 9366
all 9367
spec 229 583 2908
spec 9368 435 9369
spec 9363 1 9370
= 3158 3672
* 590 419
= 9373 1
* 69 583
* 435 69
* 419 590
= 9377 1
= 127 1
* 69 435
* 419 583
= 9381 1
* 5 6686
* 583 419
= 1 9384
= 9384 1
* 5 17
* 435 9387
* 583 2910
= 9389 1
* 5 2912
* 17 2942
= 9392 70
refl 9391
law 9394
subst 9393 2912 6686 6697 9395
* 4895 17
spec 4911 17 4912
* 3134 17
* 3137 112
= 9400 4789
refl 9399
law 9402
subst 9401 3134 4895 4916 9403
= 1 9400
* 3137 1
* 583 70
= 9406 9407
spec 6709 5 6710
spec 9408 17 9409
subst 9405 9399 9388 9410 9403
subst 9390 9399 9397 9404 9411
subst 9390 9397 9391 9398 9412
subst 9390 9391 9383 9396 9413
= 9384 3672
= 324 4789
spec 66 17 2908
spec 9416 5 9417
refl 9376
law 9419
subst 9415 69 9387 9418 9420
subst 9386 9388 9383 9414 9421
subst 9385 9376 9383 9422 9420
* 9387 435
* 2910 1
* 17 324
= 9425 9426
spec 4871 17 4872
spec 9427 435 9428
= 9381 4845
refl 9380
law 9431
subst 9430 69 9387 9418 9432
subst 9382 9424 9383 9429 9433
subst 9382 9383 9376 9423 9434
= 1 9381
= 2043 1478
imp 9437 89
all 9438
imp 9439 89
+ 1483 583
= 17 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9440 9446
imp 9447 89
imp 9448 89
imp 1475 9449
imp 9450 89
imp 9451 89
imp 247 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
= 8026 761
= 3489 761
imp 9462 89
all 9463
imp 9464 89
= 435 0
imp 9465 9466
+ 761 1
= 9468 794
imp 9469 89
all 9470
imp 9471 89
+ 1035 112
= 9473 1156
= 633 2750
imp 9475 89
all 9476
imp 9477 89
+ 2755 127
= 17 9479
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 9478 9484
imp 9485 89
imp 9486 89
imp 2748 9487
imp 9488 89
imp 9489 89
imp 247 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
* 59 794
= 9499 17
imp 9500 89
imp 999 9501
imp 9502 89
imp 9503 89
imp 9498 9504
imp 9505 89
imp 9506 89
imp 8353 9507
imp 9508 89
imp 9509 89
imp 9474 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9472 9524
imp 9525 89
imp 9467 9526
imp 9527 89
= 3479 794
imp 9529 89
all 9530
imp 9531 89
= 583 0
imp 9532 9533
= 2597 894
imp 9535 89
all 9536
imp 9537 89
= 2602 1119
* 59 894
= 9540 17
imp 9541 89
imp 999 9542
imp 9543 89
imp 9544 89
imp 2664 9545
imp 9546 89
imp 9547 89
imp 4040 9548
imp 9549 89
imp 9550 89
imp 9539 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9538 9565
imp 9566 89
imp 9534 9567
imp 9568 89
+ 761 435
= 9570 794
= 1097 1159
imp 9572 89
all 9573
imp 9574 89
+ 1164 590
= 17 9576
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 9575 9581
imp 9582 89
imp 9583 89
imp 1155 9584
imp 9585 89
imp 9586 89
imp 247 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
* 324 583
= 9596 127
imp 9265 9597
imp 9460 9598
imp 9595 9599
imp 9571 9600
imp 9569 9601
= 3484 894
imp 9603 89
all 9604
imp 9605 89
= 590 0
imp 9606 9607
= 3389 1035
imp 9609 89
all 9610
imp 9611 89
= 3394 1148
* 59 1035
= 9614 17
imp 9615 89
imp 999 9616
imp 9617 89
imp 9618 89
imp 3429 9619
imp 9620 89
imp 9621 89
imp 4364 9622
imp 9623 89
imp 9624 89
imp 9613 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9612 9639
imp 9640 89
imp 9608 9641
imp 9642 89
+ 794 583
= 9644 894
= 736 1045
imp 9646 89
all 9647
imp 9648 89
+ 1050 112
= 17 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9649 9655
imp 9656 89
imp 9657 89
imp 1042 9658
imp 9659 89
imp 9660 89
imp 247 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
= 7958 435
imp 9669 9670
imp 1184 9671
imp 3478 9672
imp 9645 9673
imp 9643 9674
all 9675
= 761 0
imp 2143 9677
* 59 1156
= 9679 17
imp 9680 89
imp 999 9681
imp 9682 89
imp 9683 89
imp 2224 9684
imp 9685 89
imp 9686 89
imp 2188 9687
imp 9688 89
imp 9689 89
imp 2151 9690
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
imp 2149 9704
imp 9705 89
imp 9678 9706
imp 9707 89
+ 894 590
= 9709 1035
imp 9313 1186
imp 8196 9711
imp 7617 9712
imp 9710 9713
imp 9708 9714
all 9715
all 9716
= 4012 1156
imp 9718 89
all 9719
imp 9720 89
= 794 0
imp 9721 9722
= 3748 1119
imp 9724 89
all 9725
imp 9726 89
= 3753 2611
= 902 3846
imp 9729 89
all 9730
imp 9731 89
+ 3851 435
= 17 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9732 9738
imp 9739 89
imp 9740 89
imp 3844 9741
imp 9742 89
imp 9743 89
imp 247 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
* 59 1119
= 9753 17
imp 9754 89
imp 999 9755
imp 9756 89
imp 9757 89
imp 3813 9758
imp 9759 89
imp 9760 89
imp 9752 9761
imp 9762 89
imp 9763 89
imp 9728 9764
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
imp 9727 9778
imp 9779 89
imp 9723 9780
imp 9781 89
imp 999 9500
imp 9498 9783
imp 8353 9784
imp 9474 9785
imp 9782 9786
all 9787
all 9788
all 9789
= 4336 1119
imp 9791 89
all 9792
imp 9793 89
imp 9794 1102
= 4081 1148
imp 9796 89
all 9797
imp 9798 89
= 4086 2048
= 902 3311
imp 9801 89
all 9802
imp 9803 89
+ 3316 435
= 17 9805
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 9804 9810
imp 9811 89
imp 9812 89
imp 3309 9813
imp 9814 89
imp 9815 89
imp 247 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 4146 1190
imp 9825 89
imp 9826 89
imp 9824 9827
imp 9828 89
imp 9829 89
imp 9800 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9799 9844
imp 9845 89
imp 9795 9846
imp 9847 89
imp 2664 1443
imp 4040 9849
imp 9539 9850
imp 9848 9851
all 9852
all 9853
all 9854
all 9855
= 5931 583
imp 9857 89
all 9858
imp 9859 89
imp 9860 1102
= 1104 1111
imp 9862 89
all 9863
imp 9864 89
= 1109 2160
= 902 3597
imp 9867 89
all 9868
imp 9869 89
+ 3602 435
= 17 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
imp 9878 89
imp 3595 9879
imp 9880 89
imp 9881 89
imp 247 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 1193
imp 9891 89
imp 9892 89
imp 9866 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9865 9907
imp 9908 89
imp 9861 9909
imp 9910 89
= 1033 1148
imp 4364 1444
imp 9912 9913
imp 9911 9914
all 9915
all 9916
all 9917
all 9918
all 9919
spec 1453 761 2908
spec 9920 590 9921
spec 9856 435 9922
spec 9790 127 9923
spec 9717 112 9924
spec 9676 17 9925
spec 9602 5 9926
mp 9528 9927 2908
mp 9461 9928 2908
mp 9460 9929 2908
mp 1796 9930 2908
mp 965 9931 2908
subst 9436 9380 112 9932 9432
subst 9379 9380 9376 9435 9933
imp 9465 9533
imp 9498 9545
imp 9936 89
imp 9937 89
imp 8353 9938
imp 9939 89
imp 9940 89
imp 9474 9941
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
imp 9472 9955
imp 9956 89
imp 9935 9957
imp 9958 89
imp 9532 9607
imp 2664 9619
imp 9961 89
imp 9962 89
imp 4040 9963
imp 9964 89
imp 9965 89
imp 9539 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9538 9980
imp 9981 89
imp 9960 9982
imp 9983 89
* 324 590
= 9985 127
imp 9265 9986
imp 9460 9987
imp 9595 9988
imp 9571 9989
imp 9984 9990
imp 9606 9677
imp 3429 9684
imp 9993 89
imp 9994 89
imp 4364 9995
imp 9996 89
imp 9997 89
imp 9613 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 9612 10012
imp 10013 89
imp 9992 10014
imp 10015 89
= 1185 435
imp 9669 10017
imp 1184 10018
imp 3478 10019
imp 9645 10020
imp 10016 10021
all 10022
imp 2143 9722
imp 2224 9758
imp 10025 89
imp 10026 89
imp 2188 10027
imp 10028 89
imp 10029 89
imp 2151 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 2149 10044
imp 10045 89
imp 10024 10046
imp 10047 89
imp 9313 9500
imp 8196 10049
imp 7617 10050
imp 9710 10051
imp 10048 10052
all 10053
all 10054
= 894 0
imp 9721 10056
* 59 1148
= 10058 17
imp 10059 89
imp 999 10060
imp 10061 89
imp 10062 89
imp 3813 10063
imp 10064 89
imp 10065 89
imp 9752 10066
imp 10067 89
imp 10068 89
imp 9728 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 9727 10083
imp 10084 89
imp 10057 10085
imp 10086 89
imp 999 9541
imp 9498 10088
imp 8353 10089
imp 9474 10090
imp 10087 10091
all 10092
all 10093
all 10094
spec 9856 583 9922
spec 10095 127 10096
spec 10055 112 10097
spec 10023 17 10098
spec 9991 5 10099
mp 9959 10100 2908
mp 9461 10101 2908
mp 9460 10102 2908
mp 1796 10103 2908
mp 965 10104 2908
subst 9378 112 9376 9934 10105
* 5 3154
= 1 9377
* 9387 583
spec 9427 583 9428
= 9377 3173
refl 9375
law 10112
subst 10111 69 9387 9418 10113
subst 9378 10109 10107 10110 10114
subst 10108 9375 10107 10115 10113
* 583 9387
* 590 2910
= 10118 1
* 5 3137
* 17 3169
= 10121 70
refl 10120
law 10123
subst 10122 3137 3154 3176 10124
* 4864 17
spec 4868 17 4873
* 3127 17
* 3130 112
= 10129 4789
refl 10128
law 10131
subst 10130 3127 4864 4879 10132
= 1 10129
spec 4886 17 4887
subst 10134 10128 10117 10135 10132
subst 10119 10128 10126 10133 10136
subst 10119 10126 10120 10127 10137
subst 10119 10120 10107 10125 10138
= 9373 3158
* 583 69
refl 10141
law 10142
subst 10140 69 9387 9418 10143
subst 9374 10117 10107 10139 10144
subst 9374 10107 9375 10116 10145
subst 9374 9375 9376 10106 10146
subst 9372 69 193 2908 10147
mp 9359 9371 10148
mp 9356 2908 10149
intro 10150
gen 10151
mp 9276 9355 10152
intro 10153
dne 10154
mp 9273 2908 10155
intro 10156
gen 10157
mp 9271 9272 10158
intro 10159
dne 10160
mp 9269 2908 10161
intro 10162
gen 10163
mp 9267 9268 10164
intro 10165
dne 10166
mp 7839 2908 10167
intro 10168
gen 10169
mp 9267 9268 10170
intro 10171
dne 10172
mp 37 2908 10173
intro 10174
gen 10175
mp 1769 7865 10176
intro 10177
dne 10178
mp 104 2908 10179
intro 10180
spec 8831 1 8832
mp 1765 10182 2908
mp 1869 10183 2908
subst 7015 1 0 10184 7017
subst 8593 0 1 10185 8835
mp 104 2908 10186
intro 10187
mp 7838 10181 10188
intro 10189
dne 10190
intro 10191
intro 10192
gen 10193
gen 10194
gen 10195
gen 10196
mp 1875 9241 10197
intro 10198
mp 1732 2908 2908
intro 10200
intro 10201
mp 1755 2908 10202
intro 10203
dne 10204
mp 1731 10205 2908
intro 10206
intro 10207
gen 10208
gen 10209
gen 10210
mp 1761 10199 10211
intro 10212
imp 1368 315
all 10214
imp 1726 10215
all 10216
imp 1341 315
all 10218
ind 1726
spec 1343 1 2908
mp 1341 10221 2908
subst 7015 1 51 10222 7017
spec 306 0 2908
subst 315 51 1 10223 10224
intro 10225
gen 10226
mp 10219 10220 10227
= 169 938
imp 10229 89
all 10230
imp 10231 89
imp 10232 286
all 10233
all 10234
* 1643 5
s 10236
= 736 10237
imp 10238 89
all 10239
imp 10240 89
* 1 10237
+ 10242 112
= 17 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10241 10248
imp 10249 89
imp 10250 89
imp 10235 10251
imp 10252 89
imp 10253 89
imp 247 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
= 5 374
imp 10263 89
imp 999 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10262 10269
spec 1412 5 2908
spec 10270 1 10271
mp 1368 10272 2908
subst 3087 5 1403 2908 3089
= 302 369
imp 10275 89
all 10276
imp 10277 89
= 302 632
imp 10279 89
all 10280
imp 10281 89
= 302 639
imp 10283 89
all 10284
imp 10285 89
imp 315 10286
imp 10282 10287
spec 322 168 2908
spec 10288 1 10289
spec 306 17 2908
mp 10278 10290 10291
imp 999 315
spec 10293 1 2908
mp 1402 10294 2908
mp 315 10292 10295
subst 315 1403 5 10274 10296
intro 10297
mp 1404 2908 2908
intro 10299
intro 10300
mp 1406 2908 10301
intro 10302
dne 10303
mp 1404 10298 10304
intro 10305
mp 1402 2908 2908
intro 10307
intro 10308
mp 1406 2908 10309
intro 10310
dne 10311
mp 1402 10306 10312
intro 10313
mp 1407 10314 2908
mp 311 2908 10315
intro 10316
gen 10317
mp 1409 10273 10318
intro 10319
dne 10320
intro 10321
gen 10322
intro 10323
gen 10324
mp 10217 10228 10325
mp 1727 10213 10326
intro 10327
imp 8018 7296
imp 3057 7309
imp 10330 89
imp 10331 89
imp 2501 10332
imp 10333 89
imp 10334 89
imp 8025 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 8024 10349
imp 10350 89
imp 10329 10351
imp 10352 89
+ 112 17
= 10354 0
imp 8124 10355
+ 590 583
* 59 10357
= 10358 17
imp 10359 89
imp 999 10360
imp 10361 89
imp 10362 89
imp 8096 10363
imp 10364 89
imp 10365 89
imp 2799 10366
imp 10367 89
imp 10368 89
imp 8130 10369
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
imp 8129 10383
imp 10384 89
imp 10356 10385
imp 10386 89
imp 8283 6949
+ 761 590
* 59 10389
= 10390 17
imp 10391 89
imp 999 10392
imp 10393 89
imp 10394 89
imp 8255 10395
imp 10396 89
imp 10397 89
imp 7704 10398
imp 10399 89
imp 10400 89
imp 8289 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 8288 10415
imp 10416 89
imp 10388 10417
imp 10418 89
* 634 1
* 973 10420
* 10421 892
* 938 17
= 10422 10423
* 903 112
s 10425
+ 10426 1
= 10427 2328
imp 10428 89
all 10429
imp 10430 89
+ 2333 10425
= 17 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10431 10437
imp 10438 89
imp 10439 89
imp 2325 10440
imp 10441 89
imp 10442 89
imp 247 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
* 1043 127
s 10452
+ 10453 1
= 10454 1923
imp 10455 89
all 10456
imp 10457 89
+ 1928 10452
= 17 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 10458 10464
imp 10465 89
imp 10466 89
imp 1920 10467
imp 10468 89
imp 10469 89
imp 247 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
* 1511 435
s 10479
+ 10480 1
= 10481 1589
imp 10482 89
all 10483
imp 10484 89
+ 1594 10479
= 17 10486
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 10485 10491
imp 10492 89
imp 10493 89
imp 1586 10494
imp 10495 89
imp 10496 89
imp 247 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
+ 844 634
= 10506 938
+ 938 844
= 10508 903
* 1476 583
s 10510
+ 10511 1
= 10512 1660
imp 10513 89
all 10514
imp 10515 89
+ 1665 10510
= 17 10517
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 10516 10522
imp 10523 89
imp 10524 89
imp 1657 10525
imp 10526 89
imp 10527 89
imp 247 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
= 736 1923
imp 10537 89
all 10538
imp 10539 89
+ 1928 112
= 17 10541
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 10540 10546
imp 10547 89
imp 10548 89
imp 1920 10549
imp 10550 89
imp 10551 89
imp 247 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
* 10423 1
* 10561 1686
= 10562 10425
= 8406 903
imp 10564 89
all 10565
imp 10566 89
= 1686 0
imp 10567 10568
= 3454 1043
imp 10570 89
all 10571
imp 10572 89
+ 1476 112
= 10574 1157
+ 794 761
* 59 10576
= 10577 17
imp 10578 89
imp 999 10579
imp 10580 89
imp 10581 89
imp 3741 10582
imp 10583 89
imp 10584 89
imp 5659 10585
imp 10586 89
imp 10587 89
imp 10575 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10573 10602
imp 10603 89
imp 10569 10604
imp 10605 89
imp 10563 10606
imp 10560 10607
imp 10505 10608
imp 10536 10609
imp 10509 10610
+ 903 938
= 10612 1043
* 1157 590
s 10614
+ 10615 1
= 10616 2476
imp 10617 89
all 10618
imp 10619 89
+ 2481 10614
= 17 10621
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 10620 10626
imp 10627 89
imp 10628 89
imp 2473 10629
imp 10630 89
imp 10631 89
imp 247 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
= 7304 10452
= 2591 1043
imp 10642 89
all 10643
imp 10644 89
= 7303 0
imp 10645 10646
= 3489 1511
imp 10648 89
all 10649
imp 10650 89
+ 1157 112
= 10652 1120
+ 894 794
* 59 10654
= 10655 17
imp 10656 89
imp 999 10657
imp 10658 89
imp 10659 89
imp 4074 10660
imp 10661 89
imp 10662 89
imp 2640 10663
imp 10664 89
imp 10665 89
imp 10653 10666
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
imp 10677 89
all 10678
imp 10679 89
imp 10651 10680
imp 10681 89
imp 10647 10682
imp 10683 89
imp 10641 10684
imp 2938 10685
imp 3057 10686
imp 10640 10687
imp 10613 10688
all 10689
+ 1043 903
= 10691 1511
= 736 1660
imp 10693 89
all 10694
imp 10695 89
+ 1665 112
= 17 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10696 10702
imp 10703 89
imp 10704 89
imp 1657 10705
imp 10706 89
imp 10707 89
imp 247 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
= 2947 1511
imp 10717 89
all 10718
imp 10719 89
= 10357 0
imp 10720 10721
= 3479 1476
imp 10723 89
all 10724
imp 10725 89
+ 1120 112
= 10727 2466
+ 1035 894
* 59 10729
= 10730 17
imp 10731 89
imp 999 10732
imp 10733 89
imp 10734 89
imp 4388 10735
imp 10736 89
imp 10737 89
imp 2993 10738
imp 10739 89
imp 10740 89
imp 10728 10741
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
imp 10726 10755
imp 10756 89
imp 10722 10757
imp 10758 89
imp 10359 10759
imp 10716 10760
imp 8096 10761
imp 2799 10762
imp 10692 10763
all 10764
all 10765
= 2800 1476
imp 10767 89
all 10768
imp 10769 89
= 10389 0
imp 10770 10771
= 3484 1157
imp 10773 89
all 10774
imp 10775 89
+ 2466 112
= 10777 2056
= 633 2968
imp 10779 89
all 10780
imp 10781 89
+ 2973 127
= 17 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10782 10788
imp 10789 89
imp 10790 89
imp 2965 10791
imp 10792 89
imp 10793 89
imp 247 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
+ 1156 1035
* 59 10803
= 10804 17
imp 10805 89
imp 999 10806
imp 10807 89
imp 10808 89
imp 10802 10809
imp 10810 89
imp 10811 89
imp 2846 10812
imp 10813 89
imp 10814 89
imp 10778 10815
imp 10816 89
imp 10817 89
all 10818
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
imp 10776 10829
imp 10830 89
imp 10772 10831
imp 10832 89
imp 10391 10833
imp 999 10834
imp 8255 10835
imp 7704 10836
imp 8289 10837
all 10838
all 10839
all 10840
= 3742 1157
imp 10842 89
all 10843
imp 10844 89
imp 10845 1102
= 2139 1120
imp 10847 89
all 10848
imp 10849 89
+ 2056 112
= 10851 2612
= 633 2821
imp 10853 89
all 10854
imp 10855 89
+ 2826 127
= 17 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10856 10862
imp 10863 89
imp 10864 89
imp 2818 10865
imp 10866 89
imp 10867 89
imp 247 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 10876 1190
imp 10877 89
imp 10878 89
imp 3789 10879
imp 10880 89
imp 10881 89
imp 10852 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10850 10896
imp 10897 89
imp 10846 10898
imp 10899 89
imp 1096 10900
imp 999 10901
imp 3741 10902
imp 5659 10903
imp 10575 10904
all 10905
all 10906
all 10907
all 10908
= 1033 1120
= 4075 583
imp 10911 89
all 10912
imp 10913 89
imp 10914 1102
= 1104 2466
imp 10916 89
all 10917
imp 10918 89
= 1109 2197
imp 4122 1193
imp 10921 89
imp 10922 89
imp 10920 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10919 10937
imp 10938 89
imp 10915 10939
imp 10940 89
imp 1096 10941
imp 999 10942
imp 1094 10943
imp 2640 10944
imp 10910 10945
all 10946
all 10947
all 10948
all 10949
all 10950
spec 1225 938 2908
spec 10951 844 10952
spec 10909 892 10953
spec 10841 634 10954
spec 10766 10423 10955
spec 10690 973 10956
spec 10611 10420 10957
= 10508 1
+ 844 435
s 10960
+ 938 583
s 10962
= 10963 193
refl 10961
law 10965
subst 10964 10960 590 2908 10966
+ 435 583
+ 51 10968
+ 51 10969
= 1 10963
= 10963 1
+ 10969 51
+ 583 590
+ 51 10974
+ 10975 51
= 10976 1
+ 10968 51
+ 51 10978
+ 10974 51
+ 51 10980
= 10981 302
= 10980 1
+ 51 583
+ 435 10984
+ 583 302
+ 51 1104
= 10986 10987
+ 590 8
+ 5 8166
= 10989 10990
all 10991
spec 34 435 2908
spec 10992 51 10993
spec 10988 583 10994
+ 583 51
+ 435 10996
+ 590 51
+ 583 10998
= 10999 1104
+ 1 590
= 8166 11001
spec 15 583 2908
spec 11002 51 11003
refl 10997
law 11005
subst 11000 10996 10984 11004 11006
+ 10974 1
+ 583 8166
= 11008 11009
+ 590 5
+ 11011 1
= 11012 10989
all 11013
spec 23 435 2908
spec 11014 583 11015
spec 11010 51 11016
subst 10983 10997 10985 11007 11017
subst 10983 10985 10969 10995 11018
refl 10979
law 11020
subst 10982 10978 10969 11019 11021
+ 10975 1
+ 51 11008
= 11023 11024
+ 51 5
+ 11026 1
+ 51 8
= 11027 11028
all 11029
spec 23 51 2908
spec 11030 10968 11031
spec 11025 51 11032
subst 10977 10979 10970 11022 11033
s 10969
= 1 10976
+ 10969 0
s 11037
+ 10975 0
s 11039
= 11040 193
add0 10969
law 11042
refl 11038
law 11044
subst 11041 11037 10969 11043 11045
addS 10969 0
law 11047
subst 10977 11038 11035 11046 11048
refl 10973
law 11050
subst 11036 10973 11035 11049 11051
= 10962 1
+ 10984 435
+ 51 590
+ 11055 583
= 11056 1
+ 51 7303
+ 51 10357
= 11059 302
spec 11002 435 11003
refl 11058
law 11062
subst 11060 7303 10968 11061 11063
+ 11055 1
+ 51 8166
= 11065 11066
spec 11030 583 11031
spec 11067 435 11068
subst 11057 11058 10969 11064 11069
+ 1 583
= 10962 11071
= 938 1
= 1 10998
= 10998 1
+ 583 0
s 11076
+ 590 0
s 11078
= 11079 193
add0 583
law 11081
refl 11077
law 11083
subst 11080 11076 583 11082 11084
addS 583 0
law 11086
subst 11075 11077 844 11085 11087
refl 10996
law 11089
subst 11074 10996 844 11088 11090
subst 11073 10996 10984 11004 11091
refl 10960
law 11093
subst 11072 844 10984 11092 11094
subst 11053 11054 10969 11070 11095
subst 10964 10960 10969 11096 10966
subst 10972 11035 10973 11052 11097
subst 10972 10973 10970 11034 11098
subst 10971 10961 10970 11099 10966
+ 51 435
+ 10984 11101
+ 11055 10984
= 11103 1
+ 583 11101
+ 51 11105
+ 590 10984
+ 51 11107
= 11108 302
= 11107 1
+ 590 302
= 11111 11066
+ 761 8
+ 5 9468
= 11113 11114
all 11115
spec 34 583 2908
spec 11116 51 11117
spec 11112 435 11118
subst 11110 11058 10969 11064 11119
refl 11106
law 11121
subst 11109 11105 10969 11120 11122
spec 11067 11101 11068
subst 11104 11106 10970 11123 11124
+ 10984 634
+ 11055 844
= 11127 11065
= 844 1
+ 435 51
= 1104 11071
spec 15 435 2908
spec 11131 51 11132
= 1 10996
= 10996 1
+ 435 0
s 11136
= 11077 193
add0 435
law 11139
refl 11137
law 11141
subst 11138 11136 435 11140 11142
addS 435 0
law 11144
subst 11135 11137 634 11143 11145
refl 11130
law 11147
subst 11134 11130 634 11146 11148
subst 11129 11130 11101 11133 11149
refl 11126
law 11151
subst 11128 634 11101 11150 11152
+ 1 844
= 10508 11154
refl 10506
law 11156
subst 11155 844 10984 11092 11157
subst 10959 11126 11102 11153 11158
subst 10959 11102 10970 11125 11159
subst 10959 10970 10961 11100 11160
subst 10959 10961 938 10967 11161
mp 10507 10958 11162
= 736 1478
imp 11164 89
all 11165
imp 11166 89
+ 1483 112
= 17 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11167 11173
imp 11174 89
imp 11175 89
imp 1475 11176
imp 11177 89
imp 11178 89
imp 247 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
* 1476 112
s 11188
+ 11189 1
= 11190 1660
imp 11191 89
all 11192
imp 11193 89
+ 1665 11188
= 17 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11194 11200
imp 11201 89
imp 11202 89
imp 1657 11203
imp 11204 89
imp 11205 89
imp 247 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11187 11214
spec 884 590 2908
spec 11215 17 11216
mp 1796 11217 2908
mp 10505 11163 11218
* 1511 112
s 11220
+ 11221 1
= 11222 1589
imp 11223 89
all 11224
imp 11225 89
+ 1594 11220
= 17 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11226 11232
imp 11233 89
imp 11234 89
imp 1586 11235
imp 11236 89
imp 11237 89
imp 247 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 9313 11246
spec 884 583 2908
spec 11247 5 11248
mp 1820 11249 2908
mp 10478 11219 11250
* 1043 112
s 11252
+ 11253 1
= 11254 1923
imp 11255 89
all 11256
imp 11257 89
+ 1928 11252
= 17 11259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11258 11264
imp 11265 89
imp 11266 89
imp 1920 11267
imp 11268 89
imp 11269 89
imp 247 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 9669 11278
spec 884 435 2908
spec 11279 1 11280
mp 9265 11281 2908
mp 10451 11251 11282
* 10423 973
* 11284 1686
= 11285 1
* 5 10420
* 11287 127
* 844 11288
* 973 1
* 11290 112
* 634 11291
+ 11289 11292
* 17 973
* 11294 435
* 938 11295
* 10423 5
* 11297 127
* 844 11298
+ 11296 11299
= 11300 1
* 844 17
* 634 17
+ 11302 11303
* 938 112
* 844 112
+ 11305 11306
* 193 112
= 11307 11308
= 1 10962
subst 11310 10960 590 2908 11094
subst 4791 590 10960 11311 4793
= 11307 1
+ 6686 3154
+ 17 11314
+ 17 11315
* 10961 17
* 10963 112
= 1 11318
= 11318 1
* 10970 17
+ 51 10975
* 11322 112
= 11323 1
* 51 17
* 10969 17
+ 11325 11326
* 51 112
* 10975 112
+ 11328 11329
= 11330 1
+ 17 11326
+ 112 11329
= 11333 113
= 11329 1
* 10968 17
+ 11325 11336
* 10974 112
+ 11328 11338
= 11339 1
+ 17 11336
+ 112 11338
= 11342 113
= 11338 1
+ 2912 3137
+ 2942 3169
= 11346 1
+ 6686 3137
+ 6688 3169
+ 6688 1
= 11349 11350
refl 11348
law 11352
subst 11351 3137 3154 3176 11353
+ 1 3169
= 11346 11355
refl 11345
law 11357
subst 11356 2912 6686 6697 11358
subst 11347 11348 11314 11354 11359
* 10974 1
+ 3672 3158
= 11361 11362
* 11011 1
+ 3158 59
= 11364 11365
all 11366
spec 80 435 2908
spec 11367 583 11368
spec 11363 17 11369
subst 11344 11345 11314 11360 11370
refl 11341
law 11372
subst 11343 11336 11314 11371 11373
+ 1 11338
= 11339 11375
spec 56 17 2908
refl 11337
law 11378
subst 11376 11325 17 11377 11379
subst 11340 11341 11315 11374 11380
* 10975 1
+ 55 11361
= 11382 11383
* 11026 1
+ 55 59
= 11385 11386
all 11387
spec 80 51 2908
spec 11388 10968 11389
spec 11384 17 11390
subst 11335 11337 11315 11381 11391
refl 11332
law 11393
subst 11334 11326 11315 11392 11394
+ 1 11329
= 11330 11396
refl 11327
law 11398
subst 11397 11325 17 11377 11399
subst 11331 11332 11316 11395 11400
* 11322 1
+ 55 11382
= 11402 11403
spec 11388 10969 11389
spec 11404 17 11405
subst 11324 11327 11316 11401 11406
= 11318 4789
refl 11317
law 11409
subst 11408 10961 10970 11099 11410
subst 11320 11321 11316 11407 11411
subst 11319 11317 11316 11412 11410
+ 17 3154
+ 17 6686
+ 11414 11415
+ 112 3156
+ 112 6688
+ 11417 11418
= 11419 1
+ 3154 11415
+ 17 11421
+ 3156 11418
+ 112 11423
= 11424 113
= 11423 1
+ 3154 6686
+ 17 11427
+ 3156 6688
+ 112 11429
= 11430 113
+ 3156 1
+ 1 3156
= 11432 11433
spec 15 3154 2908
spec 11434 6686 11435
refl 11428
law 11437
subst 11431 11427 11314 11436 11438
+ 3156 113
+ 112 11432
= 11440 11441
* 127 761
+ 11443 8
+ 11443 1
+ 5 11445
= 11444 11446
all 11447
spec 34 3154 2908
spec 11448 17 11449
spec 11442 6686 11450
subst 11426 11428 11315 11439 11451
refl 11422
law 11453
subst 11425 11421 11315 11452 11454
+ 11417 1
= 11456 11441
+ 127 5
+ 11458 1
+ 127 8
= 11459 11460
all 11461
spec 23 17 2908
spec 11462 3154 11463
spec 11457 11415 11464
subst 11420 11422 11316 11455 11465
+ 11414 11303
+ 11417 11306
= 11468 11456
= 11306 1
* 11101 17
* 10984 112
= 11472 1
+ 11325 2912
+ 11328 2942
= 11475 1
+ 17 2912
+ 112 2942
= 11478 113
refl 11477
law 11480
subst 11479 2912 6686 6697 11481
+ 1 2942
= 11475 11483
refl 11474
law 11485
subst 11484 11325 17 11377 11486
subst 11476 11477 11415 11482 11487
* 10984 1
+ 55 3672
= 11489 11490
spec 11388 435 11389
spec 11491 17 11492
subst 11473 11474 11415 11488 11493
= 11306 4789
refl 11303
law 11496
subst 11495 634 11101 11150 11497
subst 11470 11471 11415 11494 11498
refl 11467
law 11500
subst 11469 11303 11415 11499 11501
+ 1 11306
= 11307 11503
= 11305 1
* 10984 17
* 11055 112
= 11507 1
+ 11325 3137
+ 11328 3169
= 11510 1
+ 17 3137
+ 112 3169
= 11513 113
refl 11512
law 11515
subst 11514 3137 3154 3176 11516
= 11510 11355
refl 11509
law 11519
subst 11518 11325 17 11377 11520
subst 11511 11512 11414 11517 11521
* 11055 1
+ 55 3158
= 11523 11524
spec 11388 583 11389
spec 11525 17 11526
subst 11508 11509 11414 11522 11527
= 11305 4789
refl 11302
law 11530
subst 11529 844 10984 11092 11531
subst 11505 11506 11414 11528 11532
refl 11304
law 11534
subst 11504 11302 11414 11533 11535
subst 11313 11467 11416 11502 11536
subst 11313 11416 11316 11466 11537
subst 11313 11316 11317 11413 11538
subst 11309 10960 590 11312 11539
* 938 1
+ 11541 11299
= 11542 11307
= 1 11295
+ 583 634
= 11545 590
imp 8164 1102
imp 7617 9138
imp 11548 89
imp 11549 89
imp 8172 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 8170 11564
imp 11565 89
imp 11547 11566
imp 11567 89
+ 590 844
= 11569 761
* 70 435
= 11571 112
imp 10560 11572
imp 1796 11573
imp 9460 11574
imp 11570 11575
imp 9528 11576
+ 761 938
= 11578 794
= 5232 127
imp 2938 11580
imp 2525 11581
imp 9595 11582
imp 11579 11583
imp 9569 11584
all 11585
+ 794 903
= 11587 894
imp 10716 7959
imp 1184 11589
imp 1147 11590
imp 11588 11591
imp 9643 11592
all 11593
all 11594
imp 999 1186
imp 8196 11596
imp 7617 11597
imp 8172 11598
imp 9708 11599
all 11600
all 11601
all 11602
imp 9721 1102
imp 3813 1190
imp 11605 89
imp 11606 89
imp 9752 11607
imp 11608 89
imp 11609 89
imp 9728 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 9727 11624
imp 11625 89
imp 11604 11626
imp 11627 89
imp 9498 1443
imp 8353 11629
imp 9474 11630
imp 11628 11631
all 11632
all 11633
all 11634
all 11635
= 4336 583
imp 11637 89
all 11638
imp 11639 89
imp 11640 1102
= 1104 1148
imp 11642 89
all 11643
imp 11644 89
= 1109 2048
imp 9824 1193
imp 11647 89
imp 11648 89
imp 11646 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11645 11663
imp 11664 89
imp 11641 11665
imp 11666 89
= 1033 1119
imp 4040 1444
imp 11668 11669
imp 11667 11670
all 11671
all 11672
all 11673
all 11674
all 11675
spec 1453 590 2908
spec 11676 583 11677
spec 11636 127 11678
spec 11603 634 11679
spec 11595 17 11680
spec 11586 5 11681
spec 11577 10420 11682
mp 11568 11683 2908
= 11569 1
subst 11310 10960 10969 11096 11094
= 11569 8166
refl 11545
law 11688
subst 11687 634 11101 11150 11689
subst 11685 11105 10969 11120 11690
subst 11685 10969 10960 11686 11691
subst 11685 10960 590 2908 11692
mp 11546 11684 11693
mp 1796 11694 2908
mp 1820 11695 2908
mp 10451 11696 11282
refl 11288
law 11698
subst 11544 11288 17 11697 11699
* 844 1
+ 11305 11701
= 11702 11307
= 1 11298
= 10960 590
imp 8224 2119
imp 8255 7963
imp 11707 89
imp 11708 89
imp 7617 11709
imp 11710 89
imp 11711 89
imp 8231 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 8229 11726
imp 11727 89
imp 11706 11728
imp 11729 89
= 3489 903
imp 11731 89
all 11732
imp 11733 89
imp 11734 1102
= 3454 794
imp 11736 89
all 11737
imp 11738 89
= 10574 1156
imp 3741 1190
imp 11741 89
imp 11742 89
imp 8353 11743
imp 11744 89
imp 11745 89
imp 11740 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11739 11760
imp 11761 89
imp 11735 11762
imp 11763 89
= 10962 761
* 10561 127
= 11766 112
imp 9669 11767
imp 10505 11768
imp 9460 11769
imp 11765 11770
imp 11764 11771
= 3479 1043
imp 11773 89
all 11774
imp 11775 89
imp 11776 9466
= 3489 894
imp 11778 89
all 11779
imp 11780 89
= 10652 1119
imp 4074 9504
imp 11783 89
imp 11784 89
imp 4040 11785
imp 11786 89
imp 11787 89
imp 11782 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11781 11802
imp 11803 89
imp 11777 11804
imp 11805 89
+ 903 590
= 11807 794
= 1539 127
imp 9313 11809
imp 3057 11810
imp 9595 11811
imp 11808 11812
imp 11806 11813
all 11814
= 3484 1511
imp 11816 89
all 11817
imp 11818 89
imp 11819 9533
= 10727 1148
imp 4388 9545
imp 11822 89
imp 11823 89
imp 4364 11824
imp 11825 89
imp 11826 89
imp 11821 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 3483 11841
imp 11842 89
imp 11820 11843
imp 11844 89
+ 1043 761
= 11846 894
imp 11187 5233
imp 8096 11848
imp 1147 11849
imp 11847 11850
imp 11845 11851
all 11852
all 11853
= 2139 1476
imp 11855 89
all 11856
imp 11857 89
imp 11858 9607
= 10777 1111
imp 10802 9619
imp 11861 89
imp 11862 89
imp 2188 11863
imp 11864 89
imp 11865 89
imp 11860 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 3488 11880
imp 11881 89
imp 11859 11882
imp 11883 89
imp 999 7959
imp 8255 11885
imp 7617 11886
imp 8231 11887
imp 11884 11888
all 11889
all 11890
all 11891
= 4012 1157
imp 11893 89
all 11894
imp 11895 89
imp 11896 1102
= 10851 2611
imp 9752 10879
imp 11899 89
imp 11900 89
imp 11898 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
imp 3682 11915
imp 11916 89
imp 11897 11917
imp 11918 89
imp 3741 1443
imp 8353 11920
imp 11740 11921
imp 11919 11922
all 11923
all 11924
all 11925
all 11926
spec 11676 844 11677
spec 11927 112 11928
spec 11892 435 11929
spec 11854 17 11930
spec 11815 973 11931
spec 11772 1 11932
mp 11730 11933 2908
mp 11705 11934 2908
mp 1796 11935 2908
mp 10478 11936 11250
mp 9265 11937 2908
refl 11291
law 11939
subst 11704 11291 17 11938 11940
subst 11703 17 11291 11941 11535
subst 11543 17 11288 11700 11942
subst 11301 11304 10423 11540 11943
* 5 112
* 1 11945
* 5 4753
* 1 11947
* 112 3021
* 5 11949
* 1 11950
* 5 6688
* 1 11952
* 5 127
* 1 11954
* 1 4808
* 1 4806
* 1 4924
+ 11957 11958
+ 11956 11959
+ 11955 11960
+ 11953 11961
+ 11951 11962
+ 11948 11963
+ 11946 11964
= 1 11300
+ 11951 11953
+ 11948 11967
+ 11946 11968
+ 11961 11969
* 5 4810
* 435 3095
* 17 11972
* 5 11973
* 5 4926
+ 11974 11975
+ 11971 11976
+ 9383 11977
* 5 4751
* 17 4828
* 5 11980
* 127 3095
* 17 11982
* 5 11983
* 127 590
* 17 11985
* 5 11986
+ 11984 11987
+ 11981 11988
+ 11979 11989
+ 11978 11990
= 11991 1
+ 11953 11960
+ 11951 11993
+ 11948 11994
+ 11946 11995
+ 11955 11996
+ 11987 11977
+ 11984 11998
+ 11981 11999
+ 11979 12000
+ 9383 12001
= 12002 1
+ 11955 11995
+ 11946 12004
+ 9383 12000
+ 11979 12006
+ 11979 1
= 12007 12008
= 12006 1
+ 11955 11994
+ 11948 12011
+ 9383 11999
+ 11981 12013
+ 11981 1
= 12014 12015
= 12013 1
+ 11955 11993
+ 11951 12018
+ 9383 11998
+ 11984 12020
+ 11984 1
= 12021 12022
+ 11987 1
+ 9383 12024
+ 9383 1
+ 11987 12026
= 12025 12027
* 17 6688
+ 12029 8
+ 12029 1
+ 5 12031
= 12030 12032
all 12033
spec 34 11955 2908
spec 12034 11953 12035
spec 12028 11960 12036
refl 12019
law 12038
subst 12023 12018 11962 12037 12039
+ 9383 12022
+ 11984 12026
= 12041 12042
spec 12034 11951 12035
spec 12043 11993 12044
subst 12017 12019 11963 12040 12045
refl 12012
law 12047
subst 12016 12011 11963 12046 12048
+ 9383 12015
+ 11981 12026
= 12050 12051
spec 12034 11948 12035
spec 12052 11994 12053
subst 12010 12012 11964 12049 12054
refl 12005
law 12056
subst 12009 12004 11964 12055 12057
+ 9383 12008
+ 11979 12026
= 12059 12060
spec 12034 11946 12035
spec 12061 11995 12062
subst 12003 12005 11965 12058 12063
+ 11960 11969
+ 11955 12065
+ 11977 11990
+ 9383 12067
= 12068 12026
= 12067 1
+ 11953 11959
+ 11951 12071
+ 11948 12072
+ 11946 12073
+ 11956 12074
+ 11987 11976
+ 11984 12076
+ 11981 12077
+ 11979 12078
+ 11971 12079
= 12080 1
+ 11956 12073
+ 11946 12082
+ 11971 12078
+ 11979 12084
= 12085 12008
= 12084 1
+ 11956 12072
+ 11948 12088
+ 11971 12077
+ 11981 12090
= 12091 12015
= 12090 1
+ 11956 12071
+ 11951 12094
+ 11971 12076
+ 11984 12096
= 12097 12022
+ 11971 12024
+ 11971 1
+ 11987 12100
= 12099 12101
* 112 3095
* 17 12103
+ 12104 8
+ 12104 1
+ 5 12106
= 12105 12107
all 12108
spec 34 11956 2908
spec 12109 11953 12110
spec 12102 11959 12111
refl 12095
law 12113
subst 12098 12094 11993 12112 12114
+ 11971 12022
+ 11984 12100
= 12116 12117
spec 12109 11951 12110
spec 12118 12071 12119
subst 12093 12095 11994 12115 12120
refl 12089
law 12122
subst 12092 12088 11994 12121 12123
+ 11971 12015
+ 11981 12100
= 12125 12126
spec 12109 11948 12110
spec 12127 12072 12128
subst 12087 12089 11995 12124 12129
refl 12083
law 12131
subst 12086 12082 11995 12130 12132
+ 11971 12008
+ 11979 12100
= 12134 12135
spec 12109 11946 12110
spec 12136 12073 12137
subst 12081 12083 11996 12133 12138
+ 11959 11969
+ 11956 12140
+ 11976 11990
+ 11971 12142
= 12143 12100
= 12142 1
+ 11953 11958
+ 11951 12146
+ 11948 12147
+ 11946 12148
+ 11957 12149
+ 11987 11975
+ 11984 12151
+ 11981 12152
+ 11979 12153
+ 11974 12154
= 12155 1
+ 11957 12148
+ 11946 12157
+ 11974 12153
+ 11979 12159
= 12160 12008
= 12159 1
+ 11957 12147
+ 11948 12163
+ 11974 12152
+ 11981 12165
= 12166 12015
= 12165 1
+ 11957 12146
+ 11951 12169
+ 11974 12151
+ 11984 12171
= 12172 12022
+ 11974 12024
+ 11974 1
+ 11987 12175
= 12174 12176
* 583 3102
* 112 12178
* 17 12179
+ 12180 8
+ 12180 1
+ 5 12182
= 12181 12183
all 12184
spec 34 11957 2908
spec 12185 11953 12186
spec 12177 11958 12187
refl 12170
law 12189
subst 12173 12169 12071 12188 12190
+ 11974 12022
+ 11984 12175
= 12192 12193
spec 12185 11951 12186
spec 12194 12146 12195
subst 12168 12170 12072 12191 12196
refl 12164
law 12198
subst 12167 12163 12072 12197 12199
+ 11974 12015
+ 11981 12175
= 12201 12202
spec 12185 11948 12186
spec 12203 12147 12204
subst 12162 12164 12073 12200 12205
refl 12158
law 12207
subst 12161 12157 12073 12206 12208
+ 11974 12008
+ 11979 12175
= 12210 12211
spec 12185 11946 12186
spec 12212 12148 12213
subst 12156 12158 12074 12209 12214
+ 11958 11969
+ 11957 12216
+ 11975 11990
+ 11974 12218
= 12219 12175
= 12218 1
+ 11958 11968
+ 11946 12222
+ 11975 11989
+ 11979 12224
= 12225 12008
= 12224 1
+ 11958 11967
+ 11948 12228
+ 11975 11988
+ 11981 12230
= 12231 12015
= 12230 1
+ 11958 11953
+ 11951 12234
+ 11975 11987
+ 11984 12236
= 12237 12022
+ 11975 1
+ 1 11975
= 12239 12240
spec 15 11958 2908
spec 12241 11953 12242
refl 12235
law 12244
subst 12238 12234 12146 12243 12245
+ 11975 12022
+ 11984 12239
= 12247 12248
* 583 761
* 112 12250
* 17 12251
+ 12252 8
+ 12252 1
+ 5 12254
= 12253 12255
all 12256
spec 34 11958 2908
spec 12257 11951 12258
spec 12249 11953 12259
subst 12233 12235 12147 12246 12260
refl 12229
law 12262
subst 12232 12228 12147 12261 12263
+ 11975 12015
+ 11981 12239
= 12265 12266
spec 12257 11948 12258
spec 12267 11967 12268
subst 12227 12229 12148 12264 12269
refl 12223
law 12271
subst 12226 12222 12148 12270 12272
+ 11975 12008
+ 11979 12239
= 12274 12275
spec 12257 11946 12258
spec 12276 11968 12277
subst 12221 12223 12149 12273 12278
refl 12217
law 12280
subst 12220 12216 12149 12279 12281
+ 11976 1
+ 11974 12239
= 12283 12284
+ 12180 5
+ 12286 1
= 12287 12181
all 12288
spec 23 11957 2908
spec 12289 11958 12290
spec 12285 11969 12291
subst 12145 12217 12150 12282 12292
subst 12145 12150 12074 12215 12293
refl 12141
law 12295
subst 12144 12140 12074 12294 12296
+ 11977 1
+ 11971 12283
= 12298 12299
+ 12104 5
+ 12301 1
= 12302 12105
all 12303
spec 23 11956 2908
spec 12304 11959 12305
spec 12300 11969 12306
subst 12070 12141 12075 12297 12307
subst 12070 12075 11996 12139 12308
refl 12066
law 12310
subst 12069 12065 11996 12309 12311
+ 11978 1
+ 9383 12298
= 12313 12314
+ 12029 5
+ 12316 1
= 12317 12030
all 12318
spec 23 11955 2908
spec 12319 11960 12320
spec 12315 11969 12321
subst 11992 12066 11997 12312 12322
subst 11992 11997 11965 12064 12323
+ 11961 11292
+ 11978 11299
= 12326 12313
= 11299 1
+ 11946 11953
* 11101 12329
+ 11979 11987
* 10984 12331
= 12332 1
+ 11948 11951
+ 12329 12334
+ 11981 11984
+ 12331 12336
= 12337 1
+ 11953 12334
+ 11946 12339
+ 11987 12336
+ 11979 12341
= 12342 12008
= 12341 1
+ 11953 11951
+ 11948 12345
+ 11987 11984
+ 11981 12347
= 12348 12015
+ 1 11987
= 12024 12350
spec 15 11953 2908
spec 12351 11951 12352
refl 12346
law 12354
subst 12349 12345 11967 12353 12355
+ 11987 12015
+ 11981 12024
= 12357 12358
* 112 6647
* 17 12360
+ 12361 8
+ 12361 1
+ 5 12363
= 12362 12364
all 12365
spec 34 11953 2908
spec 12366 11948 12367
spec 12359 11951 12368
subst 12344 12346 11968 12356 12369
refl 12340
law 12371
subst 12343 12339 11968 12370 12372
+ 12331 1
+ 11979 12024
= 12374 12375
* 17 4753
+ 12377 5
+ 12378 1
+ 12377 8
= 12379 12380
all 12381
spec 23 11946 2908
spec 12382 11953 12383
spec 12376 12334 12384
subst 12338 12340 11969 12373 12385
* 51 12329
* 435 12329
+ 12387 12388
* 51 12331
* 583 12331
+ 12390 12391
= 12392 1
+ 12329 12388
+ 12331 12391
= 12395 12374
= 12391 1
* 435 11946
* 435 11953
+ 12398 12399
* 583 11979
* 583 11987
+ 12401 12402
= 12403 1
+ 11948 12399
+ 11981 12402
= 12406 12015
= 12402 1
* 435 11952
* 1 12409
* 583 11986
* 5 12411
= 12412 59
= 12411 1
* 435 6688
* 5 12415
* 583 11985
* 17 12417
= 12418 70
= 12417 1
* 4753 583
* 4828 1
* 127 3672
= 12422 12423
spec 4762 435 4763
spec 12424 583 12425
* 4770 583
* 4841 590
= 12428 3173
spec 4903 112 4904
refl 12427
law 12431
subst 12429 4770 4753 12430 12432
= 1 12428
* 4841 1
* 583 4736
= 12435 12436
spec 6709 112 6710
spec 12437 583 12438
subst 12434 12427 12415 12439 12432
subst 12420 12427 12421 12433 12440
subst 12420 12421 11949 12426 12441
refl 12416
law 12443
subst 12419 12415 11949 12442 12444
* 4895 6688
spec 4911 6688 4912
* 3134 6688
* 3137 11985
* 1 11985
= 12449 12450
refl 12448
law 12452
subst 12451 3134 4895 4916 12453
= 1 12449
spec 9408 6688 9409
subst 12455 12448 12409 12456 12453
subst 12414 12448 12446 12454 12457
subst 12414 12446 12416 12447 12458
subst 12414 12416 11950 12445 12459
refl 12410
law 12461
subst 12413 12409 11950 12460 12462
* 3222 11952
* 4864 1
* 5 3672
= 12465 12466
spec 86 1 2908
spec 85 435 12468
spec 12467 11952 12469
* 4773 11952
* 3127 11986
* 1 11986
= 12472 12473
spec 4903 1 4904
refl 12471
law 12476
subst 12474 4773 3222 12475 12477
= 1 12472
spec 6709 1 6710
spec 4836 11952 12480
subst 12479 12471 12399 12481 12477
subst 12408 12471 12464 12478 12482
subst 12408 12464 12410 12470 12483
subst 12408 12410 11951 12463 12484
refl 12405
law 12486
subst 12407 12399 11951 12485 12487
+ 1 12402
= 12403 12489
= 12401 1
* 435 11945
* 1 12492
* 583 4751
* 5 12494
= 12495 59
= 12494 1
* 5 4770
* 17 4841
= 12499 70
refl 12498
law 12501
subst 12500 4770 4753 12430 12502
* 4895 112
spec 4911 112 4912
* 3134 112
* 3137 127
= 12507 4742
refl 12506
law 12509
subst 12508 3134 4895 4916 12510
= 1 12507
spec 9408 112 9409
subst 12512 12506 12492 12513 12510
subst 12497 12506 12504 12511 12514
subst 12497 12504 12498 12505 12515
subst 12497 12498 11947 12503 12516
refl 12493
law 12518
subst 12496 12492 11947 12517 12519
* 3222 11945
spec 12467 11945 12469
* 4773 11945
* 3127 4751
* 1 4751
= 12524 12525
refl 12523
law 12527
subst 12526 4773 3222 12475 12528
= 1 12524
spec 4836 11945 12480
subst 12530 12523 12398 12531 12528
subst 12491 12523 12521 12529 12532
subst 12491 12521 12493 12522 12533
subst 12491 12493 11948 12520 12534
refl 12400
law 12536
subst 12490 12398 11948 12535 12537
subst 12404 12405 12334 12488 12538
* 583 12008
+ 12401 3672
= 12540 12541
* 590 8
+ 6705 3158
= 12543 12544
all 12545
spec 74 435 2908
spec 12546 11946 12547
spec 12542 11953 12548
subst 12397 12400 12334 12539 12549
refl 12394
law 12551
subst 12396 12388 12334 12550 12552
+ 1 12391
= 12392 12554
= 12390 1
* 51 11946
* 51 11953
+ 12557 12558
* 51 11979
* 51 11987
+ 12560 12561
= 12562 1
+ 11946 12558
+ 11979 12561
= 12565 12008
spec 56 11953 2908
refl 12564
law 12568
subst 12566 12558 11953 12567 12569
+ 1 12561
= 12562 12571
spec 56 11946 2908
refl 12559
law 12574
subst 12572 12557 11946 12573 12575
subst 12563 12564 12329 12570 12576
* 51 12008
+ 12560 55
= 12578 12579
* 51 8
+ 233 55
= 12581 12582
all 12583
spec 74 51 2908
spec 12584 11946 12585
spec 12580 11953 12586
subst 12556 12559 12329 12577 12587
refl 12389
law 12589
subst 12555 12387 12329 12588 12590
subst 12393 12394 12335 12553 12591
spec 11491 12329 11492
subst 12333 12389 12335 12592 12593
subst 12333 12335 11969 12386 12594
* 11101 11291
* 10984 11298
= 12597 11489
= 11298 1
* 1 4864
+ 64 12600
* 12601 112
* 5 3149
+ 9387 12603
* 12604 127
= 12605 1
* 64 112
* 12600 112
+ 12607 12608
* 9387 127
* 12603 127
+ 12610 12611
= 12612 1
+ 11946 12608
+ 11979 12611
= 12615 12008
= 12611 1
* 4864 112
* 1 12618
* 3149 127
* 5 12620
= 12621 59
= 12620 1
* 5 2942
* 17 3020
= 12625 70
spec 3174 112 3175
refl 12624
law 12628
subst 12626 2942 6688 12627 12629
spec 4868 112 4873
subst 12623 12624 11952 12630 12631
refl 12619
law 12633
subst 12622 12618 11952 12632 12634
* 12603 1
* 5 4866
= 12636 12637
spec 85 4864 12468
spec 12638 112 12639
subst 12617 12619 11953 12635 12640
refl 12614
law 12642
subst 12616 12608 11953 12641 12643
+ 1 12611
= 12612 12645
* 9387 1
* 5 70
= 12647 12648
spec 85 5 12468
spec 12649 112 12650
refl 12609
law 12652
subst 12646 12607 11946 12651 12653
subst 12613 12614 12329 12644 12654
* 12604 1
+ 12647 12636
= 12656 12657
+ 2910 5
* 12659 1
+ 9425 59
= 12660 12661
all 12662
spec 80 64 2908
spec 12663 12600 12664
spec 12658 112 12665
subst 12606 12609 12329 12655 12666
= 11298 4742
= 11297 1
+ 5 4864
* 12670 1
+ 17 3149
* 12672 5
= 12673 1
+ 59 12465
* 3149 5
+ 69 12676
= 12677 1
+ 64 12465
+ 9387 12676
+ 9387 1
= 12680 12681
= 12676 1
* 5 4845
* 5 590
* 17 12685
= 12686 1
* 64 583
spec 12649 583 12650
* 69 590
= 12690 3173
* 1 17
= 70 12692
spec 66 5 2908
spec 12693 1 12694
refl 5232
law 12696
subst 12691 59 64 12695 12697
= 1 12690
spec 4871 1 4872
spec 84 583 12700
subst 12699 5232 12684 12701 12697
subst 12687 5232 12688 12698 12702
subst 12687 12688 12600 12689 12703
* 17 6705
= 12705 70
spec 3174 1 3175
refl 12466
law 12708
subst 12706 3672 4845 12707 12709
spec 4868 1 4873
subst 12683 12466 12684 12710 12711
subst 12683 12684 12600 12704 12712
refl 12679
law 12714
subst 12682 12465 12600 12713 12715
+ 1 12676
= 12677 12717
refl 12675
law 12719
subst 12718 59 64 12695 12720
subst 12678 12679 12601 12716 12721
* 12672 1
+ 70 4866
= 12723 12724
* 135 1
+ 324 59
= 12726 12727
all 12728
spec 80 5 2908
spec 12729 4864 12730
spec 12725 1 12731
subst 12674 12675 12601 12722 12732
= 11297 64
= 10423 1
* 10984 5
* 11055 17
= 12737 1
+ 233 3127
+ 11325 3130
= 12740 1
+ 5 3127
+ 17 3130
= 12743 25
refl 12742
law 12745
subst 12744 3127 4864 4879 12746
+ 1 3130
= 12740 12748
spec 56 5 2908
refl 12739
law 12751
subst 12749 233 5 12750 12752
subst 12741 12742 12670 12747 12753
spec 11525 5 11526
subst 12738 12739 12670 12754 12755
= 10423 12692
refl 973
law 12758
subst 12757 844 10984 11092 12759
subst 12735 12736 12670 12756 12760
refl 11290
law 12762
subst 12734 973 12670 12761 12763
subst 12669 12671 12601 12733 12764
subst 12668 11290 12601 12765 11940
subst 12599 12602 12329 12667 12766
refl 12596
law 12768
subst 12598 11291 12329 12767 12769
* 1 11298
= 11299 12771
refl 11292
law 12773
subst 12772 634 11101 11150 12774
subst 12328 12596 12330 12770 12775
subst 12328 12330 11969 12595 12776
refl 12325
law 12778
subst 12327 11292 11969 12777 12779
+ 1 11299
= 11300 12781
= 11296 1
+ 11955 11956
* 10984 12784
+ 9383 11971
* 11055 12786
= 12787 1
+ 12784 11959
+ 12786 1
+ 9383 12100
= 12790 12791
spec 12319 11956 12320
spec 12792 11959 12793
* 51 12784
* 583 12784
+ 12795 12796
* 51 12786
* 590 12786
+ 12798 12799
= 12800 1
+ 12784 12796
+ 12786 12799
= 12803 12790
= 12799 1
+ 11958 11957
spec 12241 11957 12242
* 583 11955
* 583 11956
+ 12808 12809
* 590 9383
* 590 11971
+ 12811 12812
= 12813 1
+ 11958 12809
+ 11975 12812
= 12816 12239
= 12812 1
* 1 4809
* 5 4811
= 12820 59
refl 12819
law 12822
subst 12821 4809 4806 4892 12823
* 4845 4808
* 12685 1
* 5 3158
= 12826 12827
spec 85 583 12468
spec 12828 4808 12829
* 3672 4808
* 6705 4810
* 1 4810
= 12832 12833
refl 12831
law 12835
subst 12834 3672 4845 12707 12836
= 1 12832
spec 3188 1 3189
spec 6708 4808 12839
subst 12838 12831 12809 12840 12836
subst 12818 12831 12825 12837 12841
subst 12818 12825 12819 12830 12842
subst 12818 12819 11957 12824 12843
refl 12815
law 12845
subst 12817 12809 11957 12844 12846
+ 1 12812
= 12813 12848
= 12811 1
* 583 11954
* 1 12851
* 590 6686
* 5 12853
= 12854 59
= 12853 1
= 1 3131
spec 4886 127 4887
subst 12857 3128 12851 12858 4959
subst 12856 3128 4946 4960 12859
subst 12856 4946 4949 4955 12860
subst 12856 4949 4924 4954 12861
refl 12852
law 12863
subst 12855 12851 4924 12862 12864
* 4845 11954
spec 12828 11954 12829
* 3672 11954
* 6705 6686
* 1 6686
= 12869 12870
refl 12868
law 12872
subst 12871 3672 4845 12707 12873
= 1 12869
spec 6708 11954 12839
subst 12875 12868 12808 12876 12873
subst 12850 12868 12866 12874 12877
subst 12850 12866 12852 12867 12878
subst 12850 12852 11958 12865 12879
refl 12810
law 12881
subst 12849 12808 11958 12880 12882
subst 12814 12815 12806 12847 12883
* 590 12026
+ 12811 3158
= 12885 12886
* 761 8
+ 3184 3196
= 12888 12889
all 12890
spec 74 583 2908
spec 12891 11955 12892
spec 12887 11956 12893
subst 12805 12810 12806 12884 12894
subst 12805 12806 11959 12807 12895
refl 12802
law 12897
subst 12804 12796 11959 12896 12898
+ 1 12799
= 12800 12900
= 12798 1
* 51 11955
* 51 11956
+ 12903 12904
* 51 9383
* 51 11971
+ 12906 12907
= 12908 1
+ 11955 12904
+ 9383 12907
= 12911 12026
spec 56 11956 2908
refl 12910
law 12914
subst 12912 12904 11956 12913 12915
+ 1 12907
= 12908 12917
spec 56 11955 2908
refl 12905
law 12920
subst 12918 12903 11955 12919 12921
subst 12909 12910 12784 12916 12922
* 51 12026
+ 12906 55
= 12924 12925
spec 12584 11955 12585
spec 12926 11956 12927
subst 12902 12905 12784 12923 12928
refl 12797
law 12930
subst 12901 12795 12784 12929 12931
subst 12801 12802 12789 12899 12932
spec 11525 12784 11526
subst 12788 12797 12789 12933 12934
subst 12788 12789 11961 12794 12935
* 10984 11288
* 11055 11295
= 12938 11523
= 11295 1
* 1 4895
+ 64 12941
* 12942 127
+ 9387 10107
* 12944 435
= 12945 1
* 64 127
* 12941 127
+ 12947 12948
* 10107 435
+ 9424 12950
= 12951 1
+ 11955 12948
+ 9383 12950
= 12954 12026
= 12950 1
* 1 4896
* 5 4897
= 12958 59
refl 12957
law 12960
subst 12959 4896 4808 4914 12961
* 10107 1
* 5 4909
= 12963 12964
spec 85 4895 12468
spec 12965 127 12966
subst 12956 12957 11956 12962 12967
refl 12953
law 12969
subst 12955 12948 11956 12968 12970
+ 1 12950
= 12951 12972
spec 12649 127 12650
refl 12949
law 12975
subst 12973 12947 11955 12974 12976
subst 12952 12953 12784 12971 12977
* 12944 1
+ 12647 12963
= 12979 12980
spec 12663 12941 12664
spec 12981 127 12982
subst 12946 12949 12784 12978 12983
= 11295 3222
= 11294 1
+ 1 3222
* 5 12987
* 17 12670
= 12989 1
* 5 3222
+ 59 12991
* 17 4864
+ 69 12993
= 12994 1
+ 64 12991
+ 9387 12993
= 12997 12681
= 12993 1
* 64 435
spec 12649 435 12650
= 9375 4845
refl 1539
law 13003
subst 13002 59 64 12695 13004
= 1 9375
spec 84 435 12700
subst 13006 1539 12991 13007 13004
subst 12999 1539 13000 13005 13008
subst 12999 13000 12941 13001 13009
refl 12996
law 13011
subst 12998 12991 12941 13010 13012
+ 1 12993
= 12994 13014
refl 12992
law 13016
subst 13015 59 64 12695 13017
subst 12995 12996 12942 13013 13018
* 112 8
+ 148 324
= 13020 13021
all 13022
spec 74 5 2908
spec 13023 1 13024
spec 72 3222 13025
subst 12990 12992 12942 13019 13026
= 11294 70
= 973 1
* 11101 1
= 12736 1
+ 55 4773
= 12739 1
+ 1 4773
= 12742 8
refl 13034
law 13036
subst 13035 4773 3222 12475 13037
+ 1 3127
= 12739 13039
spec 56 1 2908
refl 13032
law 13042
subst 13040 55 1 13041 13043
subst 13033 13034 12987 13038 13044
spec 11491 1 11492
subst 13031 13032 12987 13045 13046
= 973 64
refl 10420
law 13049
subst 13048 634 11101 11150 13050
subst 13029 13030 12987 13047 13051
refl 11287
law 13053
subst 13028 10420 12987 13052 13054
subst 12986 12988 12942 13027 13055
subst 12985 11287 12942 13056 11699
subst 12940 12943 12784 12984 13057
refl 12937
law 13059
subst 12939 11288 12784 13058 13060
* 1 11295
= 11296 13062
refl 11289
law 13064
subst 13063 844 10984 11092 13065
subst 12783 12937 12785 13061 13066
subst 12783 12785 11961 12936 13067
refl 11293
law 13069
subst 12782 11289 11961 13068 13070
subst 11301 12325 11970 12780 13071
subst 11301 11970 11965 12324 13072
subst 11966 11293 11965 13073 13070
* 5 3021
* 1 13075
+ 13076 12600
+ 12941 13077
+ 64 13078
+ 112 127
* 13079 13080
* 5 3145
+ 13082 12603
+ 10107 13083
+ 9387 13084
+ 127 435
* 13085 13086
= 13087 1
+ 11946 11955
+ 13089 11995
+ 11979 9383
+ 13091 12000
= 13092 1
+ 13091 1
= 13094 12060
spec 12382 11955 12383
spec 13095 11995 13096
subst 13093 12005 11965 12058 13097
* 64 13080
* 13078 13080
+ 13099 13100
* 9387 13086
* 13084 13086
+ 13102 13103
= 13104 1
+ 13089 13100
+ 13091 13103
= 13107 13094
= 13103 1
+ 11948 11956
+ 13110 12072
+ 11981 11971
+ 13112 12077
= 13113 1
+ 13112 1
= 13115 12126
* 112 4830
* 17 13117
+ 13118 5
+ 13119 1
+ 13118 8
= 13120 13121
all 13122
spec 23 11948 2908
spec 13123 11956 13124
spec 13116 12072 13125
subst 13114 12089 11995 12124 13126
* 12941 13080
* 13077 13080
+ 13128 13129
* 10107 13086
* 13083 13086
+ 13131 13132
= 13133 1
+ 13110 13129
+ 13112 13132
= 13136 13115
= 13132 1
+ 11951 11957
+ 13139 12146
+ 11984 11974
+ 13141 12151
= 13142 1
+ 13141 1
= 13144 12193
* 435 3102
* 112 13146
* 17 13147
+ 13148 5
+ 13149 1
+ 13148 8
= 13150 13151
all 13152
spec 23 11951 2908
spec 13153 11957 13154
spec 13145 12146 13155
subst 13143 12170 12072 12191 13156
* 13076 13080
* 12600 13080
+ 13158 13159
* 13082 13086
* 12603 13086
+ 13161 13162
= 13163 1
+ 13139 13159
+ 13141 13162
= 13166 13144
= 13162 1
* 12600 127
+ 12608 13169
* 12603 435
+ 12611 13171
= 13172 1
+ 11953 13169
+ 11987 13171
= 13175 12024
= 13171 1
* 1 4946
* 5 4947
= 13179 59
refl 13178
law 13181
subst 13180 4946 4924 4956 13182
spec 12638 127 12639
subst 13177 13178 11958 13183 13184
refl 13174
law 13186
subst 13176 13169 11958 13185 13187
+ 1 13171
= 13172 13189
refl 13170
law 13191
subst 13190 12608 11953 12641 13192
subst 13173 13174 12146 13188 13193
* 12603 128
+ 12611 12636
= 13195 13196
* 17 3151
* 13198 8
* 13198 5
* 13198 1
+ 13200 13201
= 13199 13202
all 13203
spec 74 12600 2908
spec 13204 112 13205
spec 13197 127 13206
subst 13168 13170 12146 13194 13207
refl 13165
law 13209
subst 13167 13159 12146 13208 13210
+ 1 13162
= 13163 13212
= 13161 1
* 13076 112
* 13076 127
+ 13215 13216
* 13082 127
* 13082 435
+ 13218 13219
= 13220 1
+ 11951 13216
+ 11984 13219
= 13223 12022
= 13219 1
* 13075 127
* 1 13226
* 3145 435
* 5 13228
= 13229 59
= 13228 1
* 3021 127
* 5 13232
* 3095 435
* 17 13234
= 13235 70
= 13234 1
* 435 4828
* 583 4830
= 13239 1
* 2943 583
* 3021 1
* 435 3672
= 13242 13243
spec 4837 435 4838
spec 13244 583 13245
* 4899 583
* 4819 590
= 13248 3173
refl 13247
law 13250
subst 13249 4899 2943 4905 13251
= 1 13248
* 4819 1
* 583 4773
= 13254 13255
spec 6709 127 6710
spec 13256 583 13257
subst 13253 13247 13238 13258 13251
subst 13240 13247 13241 13252 13259
subst 13240 13241 4805 13246 13260
* 435 4841
* 583 4843
= 13263 3672
refl 13262
law 13265
subst 13264 4841 4828 4847 13266
* 3095 1
* 583 3158
= 13268 13269
spec 6709 583 6710
spec 13270 127 13271
subst 13237 13262 13238 13267 13272
subst 13237 13238 4805 13261 13273
refl 13233
law 13275
subst 13236 13232 4805 13274 13276
* 3145 1
* 17 13268
= 13278 13279
spec 4871 3021 4872
spec 13280 127 13281
subst 13231 13233 4806 13277 13282
refl 13227
law 13284
subst 13230 13226 4806 13283 13285
* 13082 1
* 5 13278
= 13287 13288
spec 85 13075 12468
spec 13289 127 13290
subst 13225 13227 11957 13286 13291
refl 13222
law 13293
subst 13224 13216 11957 13292 13294
+ 1 13219
= 13220 13296
= 13218 1
* 13075 112
* 1 13299
* 3145 127
* 5 13301
= 13302 59
= 13301 1
* 3021 112
* 5 13305
* 3095 127
* 17 13307
= 13308 70
= 13307 1
* 435 2942
* 583 3020
= 13312 3672
refl 13311
law 13314
subst 13313 2942 6688 12627 13315
spec 13270 112 13271
subst 13310 13311 12415 13316 13317
subst 13310 12415 11949 12442 13318
refl 13306
law 13320
subst 13309 13305 11949 13319 13321
spec 13280 112 13281
subst 13304 13306 11950 13322 13323
refl 13300
law 13325
subst 13303 13299 11950 13324 13326
spec 13289 112 13290
subst 13298 13300 11951 13327 13328
refl 13217
law 13330
subst 13297 13215 11951 13329 13331
subst 13221 13222 13139 13295 13332
* 13082 128
+ 13218 13287
= 13334 13335
* 112 3102
* 17 13337
* 13338 8
* 13338 5
* 13338 1
+ 13340 13341
= 13339 13342
all 13343
spec 74 13076 2908
spec 13344 112 13345
spec 13336 127 13346
subst 13214 13217 13139 13333 13347
refl 13160
law 13349
subst 13213 13158 13139 13348 13350
subst 13164 13165 13140 13211 13351
* 13083 1
+ 13287 12636
= 13353 13354
+ 13338 5
* 13356 1
+ 13341 59
= 13357 13358
all 13359
spec 80 13076 2908
spec 13360 12600 13361
spec 13355 13080 13362
subst 13138 13160 13140 13352 13363
subst 13138 13140 12072 13157 13364
refl 13135
law 13366
subst 13137 13129 12072 13365 13367
+ 1 13132
= 13133 13369
= 13131 1
* 12941 112
+ 13372 12948
* 10107 127
+ 13374 12950
= 13375 1
+ 11948 12948
+ 11981 12950
= 13378 12015
refl 13377
law 13380
subst 13379 12948 11956 12968 13381
= 13375 12972
= 13374 1
* 1 12504
* 3154 127
* 5 13386
= 13387 59
= 13386 1
subst 13389 12498 11947 12503 12505
refl 13385
law 13391
subst 13388 12504 11947 13390 13392
spec 12965 112 12966
subst 13384 13385 11948 13393 13394
refl 13373
law 13396
subst 13383 13372 11948 13395 13397
subst 13376 13377 13110 13382 13398
* 10107 128
+ 13374 12963
= 13400 13401
* 17 3156
* 13403 8
* 13403 5
* 13403 1
+ 13405 13406
= 13404 13407
all 13408
spec 74 12941 2908
spec 13409 112 13410
spec 13402 127 13411
subst 13371 13373 13110 13399 13412
refl 13130
law 13414
subst 13370 13128 13110 13413 13415
subst 13134 13135 13111 13368 13416
* 13084 1
+ 12963 13353
= 13418 13419
+ 13403 5
* 13421 1
+ 13406 59
= 13422 13423
all 13424
spec 80 12941 2908
spec 13425 13077 13426
spec 13420 13080 13427
subst 13109 13130 13111 13417 13428
subst 13109 13111 11995 13127 13429
refl 13106
law 13431
subst 13108 13100 11995 13430 13432
+ 1 13103
= 13104 13434
= 13102 1
+ 12607 12947
+ 12610 9424
= 13438 1
+ 11946 12947
+ 11979 9424
= 13441 12008
refl 13440
law 13443
subst 13442 12947 11955 12974 13444
+ 1 9424
= 13438 13446
refl 13437
law 13448
subst 13447 12607 11946 12651 13449
subst 13439 13440 13089 13445 13450
* 9387 128
+ 12610 12647
= 13452 13453
* 2910 8
* 2910 5
+ 13456 9425
= 13455 13457
all 13458
spec 74 64 2908
spec 13459 112 13460
spec 13454 127 13461
subst 13436 13437 13089 13451 13462
refl 13101
law 13464
subst 13435 13099 13089 13463 13465
subst 13105 13106 13090 13433 13466
* 13085 1
+ 12647 13418
= 13468 13469
spec 12663 13078 12664
spec 13470 13080 13471
subst 13088 13101 13090 13467 13472
subst 13088 13090 11965 13098 13473
* 13079 892
* 13085 1686
= 13476 13468
+ 1 435
= 2459 13478
spec 15 127 2908
spec 13479 112 13480
refl 13475
law 13482
subst 13477 892 13080 13481 13483
* 1 1686
= 11285 13485
= 11284 1
* 12670 12987
* 12672 12670
= 13489 1
+ 12942 13077
+ 12944 1
+ 10107 1
+ 9387 13493
= 13492 13494
+ 12659 1
+ 2910 8
= 13496 13497
all 13498
spec 23 64 2908
spec 13499 12941 13500
spec 13495 13077 13501
* 4864 12987
+ 12988 13503
* 3149 12670
+ 12989 13505
= 13506 1
+ 12942 13503
+ 12944 13505
= 13509 13492
= 13505 1
+ 12600 13076
+ 12603 1
+ 1 12603
= 13513 13514
spec 15 12600 2908
spec 13515 13076 13516
* 4864 3222
+ 12465 13518
* 3149 4864
+ 12676 13520
= 13521 1
+ 12600 13518
+ 12603 13520
= 13524 13513
= 13520 1
* 5 4877
* 5 3095
* 17 13528
= 13529 1
* 64 3021
spec 12649 3021 12650
* 59 3021
* 69 3095
* 1 3095
= 13534 13535
refl 13533
law 13537
subst 13536 59 64 12695 13538
= 1 13534
spec 84 3021 12700
subst 13540 13533 13527 13541 13538
subst 13530 13533 13531 13539 13542
subst 13530 13531 13076 13532 13543
* 583 3222
* 5 13545
* 590 4864
* 17 13547
= 13548 70
= 13547 1
* 1 4819
* 5 4821
= 13552 59
refl 13551
law 13554
subst 13553 4819 3021 4824 13555
* 4845 435
spec 12828 435 12829
* 3672 435
* 6705 583
= 13560 4845
refl 13559
law 13562
subst 13561 3672 4845 12707 13563
= 1 13560
spec 6708 435 12839
subst 13565 13559 13545 13566 13563
subst 13550 13559 13557 13564 13567
subst 13550 13557 13551 13558 13568
subst 13550 13551 4877 13556 13569
refl 13546
law 13571
subst 13549 13545 4877 13570 13572
spec 4868 3222 4873
subst 13526 13546 13527 13573 13574
subst 13526 13527 13076 13544 13575
refl 13523
law 13577
subst 13525 13518 13076 13576 13578
+ 1 13520
= 13521 13580
refl 13519
law 13582
subst 13581 12465 12600 12713 13583
subst 13522 13523 13512 13579 13584
* 3149 8
+ 12676 4866
= 13586 13587
* 3151 8
* 3151 5
* 3151 1
+ 13590 13591
= 13589 13592
all 13593
spec 74 4864 2908
spec 13594 1 13595
spec 13588 3222 13596
subst 13511 13519 13512 13585 13597
subst 13511 13512 13077 13517 13598
refl 13508
law 13600
subst 13510 13503 13077 13599 13601
+ 1 13505
= 13506 13603
refl 13504
law 13605
subst 13604 12988 12942 13027 13606
subst 13507 13508 13491 13602 13607
spec 12725 12987 12731
subst 13490 13504 13491 13608 13609
subst 13490 13491 13079 13502 13610
* 12670 10420
* 12672 973
= 13613 12723
refl 13612
law 13615
subst 13614 10420 12987 13052 13616
* 1 973
= 11284 13618
refl 10421
law 13620
subst 13619 973 12670 12761 13621
subst 13487 13612 13488 13617 13622
subst 13487 13488 13079 13611 13623
refl 10422
law 13625
subst 13486 10421 13079 13624 13626
subst 11286 13475 13081 13484 13627
subst 11286 13081 11965 13474 13628
subst 11286 11965 11293 13074 13629
subst 11286 11293 10423 11944 13630
mp 10424 11283 13631
mp 10419 2908 13632
intro 13633
gen 13634
mp 9267 9268 13635
intro 13636
dne 13637
mp 10387 2908 13638
intro 13639
gen 13640
mp 9267 9268 13641
intro 13642
dne 13643
mp 10353 2908 13644
intro 13645
gen 13646
mp 9267 9268 13647
intro 13648
dne 13649
intro 13650
intro 13651
intro 13652
gen 13653
gen 13654
gen 13655
gen 13656
gen 13657
mp 1724 10328 13658
intro 13659
mp 1211 2908 2908
intro 13661
intro 13662
mp 1213 2908 13663
intro 13664
dne 13665
spec 1106 112 2908
mp 1034 13667 2908
intro 13668
mp 1108 13666 13669
= 9380 112
= 9381 127
* 2126 590
= 13673 435
* 4899 761
= 13675 583
* 4819 794
= 13677 1
= 1 590
= 3489 1122
imp 13680 89
all 13681
imp 13682 89
+ 1127 794
= 17 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13683 13689
imp 13690 89
imp 13691 89
imp 1118 13692
imp 13693 89
imp 13694 89
imp 247 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
= 3479 2750
imp 13704 89
all 13705
imp 13706 89
+ 2755 894
= 17 13708
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 13707 13713
imp 13714 89
imp 13715 89
imp 2748 13716
imp 13717 89
imp 13718 89
imp 247 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
= 736 2750
imp 13728 89
all 13729
imp 13730 89
+ 2755 112
= 17 13732
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
imp 13731 13737
imp 13738 89
imp 13739 89
imp 2748 13740
imp 13741 89
imp 13742 89
imp 247 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
= 590 1
imp 13751 13752
imp 13727 13753
= 736 2058
imp 13755 89
all 13756
imp 13757 89
+ 2063 112
= 17 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13758 13764
imp 13765 89
imp 13766 89
imp 2055 13767
imp 13768 89
imp 13769 89
imp 247 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13778 104
imp 2664 13779
all 13780
spec 1441 894 2908
spec 13781 583 13782
spec 13754 17 13783
mp 13703 13784 2908
mp 1147 13785 2908
refl 583
law 13787
subst 13679 583 17 13786 13788
* 3222 794
= 13790 112
= 1 583
= 3454 1159
imp 13793 89
all 13794
imp 13795 89
+ 1164 761
= 17 13797
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13796 13802
imp 13803 89
imp 13804 89
imp 1155 13805
imp 13806 89
imp 13807 89
imp 247 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
= 736 1122
imp 13817 89
all 13818
imp 13819 89
+ 1127 112
= 17 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13820 13826
imp 13827 89
imp 13828 89
imp 1118 13829
imp 13830 89
imp 13831 89
imp 247 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
= 583 1
imp 13840 13841
imp 13703 13842
imp 13751 104
imp 9498 13844
all 13845
spec 1441 794 2908
spec 13846 435 13847
spec 13843 5 13848
mp 13816 13849 2908
mp 1184 13850 2908
refl 435
law 13852
subst 13792 435 5 13851 13853
* 70 794
= 13855 112
= 1 435
= 1097 1513
imp 13858 89
all 13859
imp 13860 89
+ 1518 590
= 17 13862
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
imp 13861 13867
imp 13868 89
imp 13869 89
imp 1510 13870
imp 13871 89
imp 13872 89
imp 247 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
= 3454 1478
imp 13882 89
all 13883
imp 13884 89
+ 1483 761
= 17 13886
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 13885 13891
imp 13892 89
imp 13893 89
imp 1475 13894
imp 13895 89
imp 13896 89
imp 247 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
= 435 1
imp 11187 13906
imp 13905 13907
= 736 1159
imp 13909 89
all 13910
imp 13911 89
+ 1164 112
= 17 13913
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 13912 13918
imp 13919 89
imp 13920 89
imp 1155 13921
imp 13922 89
imp 13923 89
imp 247 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13932 104
imp 1184 13933
all 13934
spec 1441 590 2908
spec 13935 127 13936
spec 13908 1 13937
mp 13881 13938 2908
imp 582 286
all 13940
all 13941
* 369 5
s 13943
= 633 13944
imp 13945 89
all 13946
imp 13947 89
* 1 13944
+ 13949 127
= 17 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13948 13955
imp 13956 89
imp 13957 89
imp 13942 13958
imp 13959 89
imp 13960 89
imp 247 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
+ 794 590
= 1109 13970
+ 1 127
+ 1 761
= 13972 13973
= 127 761
imp 13974 13975
= 13478 13
= 435 5
imp 13977 13978
all 13979
spec 46 112 2908
spec 13980 590 13981
spec 13976 794 13982
+ 894 127
= 13984 1
+ 894 761
= 1 13986
refl 13970
law 13988
subst 13987 13970 894 2908 13989
subst 13985 894 13970 13990 2908
mp 13971 13983 13991
subst 13969 112 590 13992 2908
mp 9313 13939 13993
refl 127
law 13995
subst 13857 127 1 13994 13996
subst 13856 1 127 13997 2908
subst 13791 5 435 13854 13998
subst 13678 17 583 13789 13999
intro 14000
mp 1186 2908 2908
intro 14002
intro 14003
mp 1188 2908 14004
intro 14005
dne 14006
mp 1186 14001 14007
intro 14008
mp 999 2908 2908
intro 14010
intro 14011
mp 1188 2908 14012
intro 14013
dne 14014
mp 999 14009 14015
intro 14016
mp 1189 2908 2908
intro 14018
intro 14019
mp 1191 2908 14020
intro 14021
dne 14022
mp 1189 14017 14023
intro 14024
mp 1184 2908 2908
intro 14026
intro 14027
mp 1191 2908 14028
intro 14029
dne 14030
mp 1184 14025 14031
intro 14032
mp 1192 2908 2908
intro 14034
intro 14035
mp 1194 2908 14036
intro 14037
dne 14038
mp 1192 14033 14039
intro 14040
mp 1147 2908 2908
intro 14042
intro 14043
mp 1194 2908 14044
intro 14045
dne 14046
mp 1147 14041 14047
intro 14048
mp 1195 2908 2908
intro 14050
intro 14051
mp 1197 2908 14052
intro 14053
dne 14054
mp 1195 14049 14055
intro 14056
mp 1110 2908 2908
intro 14058
intro 14059
mp 1197 2908 14060
intro 14061
dne 14062
mp 1110 14057 14063
intro 14064
mp 1198 14065 2908
mp 13676 2908 14066
intro 14067
gen 14068
mp 1200 2908 14069
intro 14070
dne 14071
mp 13674 2908 14072
intro 14073
gen 14074
mp 1203 2908 14075
intro 14076
dne 14077
mp 13672 2908 14078
intro 14079
gen 14080
mp 1206 2908 14081
intro 14082
dne 14083
mp 13671 2908 14084
intro 14085
gen 14086
mp 1209 13670 14087
intro 14088
dne 14089
intro 14090
intro 14091
intro 14092
intro 14093
intro 14094
gen 14095
gen 14096
gen 14097
gen 14098
gen 14099
gen 14100
gen 14101
mp 1454 13660 14102
intro 14103
= 633 10237
imp 14105 89
all 14106
imp 14107 89
+ 10242 127
= 17 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 14108 14114
imp 14115 89
imp 14116 89
imp 10235 14117
imp 14118 89
imp 14119 89
imp 247 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 10262 104
imp 14128 14129
all 14130
all 14131
imp 1441 14132
all 14133
imp 1341 104
imp 1282 14135
all 14136
all 14137
ind 1441
spec 1343 5 2908
mp 1282 14140 2908
subst 8593 51 1 10223 14141
intro 14142
intro 14143
gen 14144
gen 14145
mp 14138 14139 14146
= 17 374
imp 14148 89
imp 999 14149
imp 14150 89
imp 14151 89
all 14152
= 169 903
imp 14154 89
all 14155
imp 14156 89
imp 14157 286
all 14158
all 14159
* 2452 5
s 14161
= 736 14162
imp 14163 89
all 14164
imp 14165 89
* 1 14162
+ 14167 112
= 17 14168
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
imp 14166 14173
imp 14174 89
imp 14175 89
imp 14160 14176
imp 14177 89
imp 14178 89
imp 247 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
= 5 642
imp 14188 89
imp 9342 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14187 14194
spec 1412 17 2908
spec 14195 5 14196
mp 14128 14197 2908
= 17 642
imp 14199 89
imp 9342 14200
imp 14201 89
imp 14202 89
all 14203
= 633 14162
imp 14205 89
all 14206
imp 14207 89
+ 14167 127
= 17 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14208 14214
imp 14215 89
imp 14216 89
imp 14160 14217
imp 14218 89
imp 14219 89
imp 247 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
= 736 2426
imp 14229 89
all 14230
imp 14231 89
+ 2431 112
= 17 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
imp 14240 89
imp 2423 14241
imp 14242 89
imp 14243 89
imp 247 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
= 5 10420
imp 14253 89
imp 9265 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 14252 14259
spec 1412 112 2908
spec 14260 5 14261
mp 14228 14262 2908
= 11303 1
mp 14199 2908 2908
intro 14265
intro 14266
mp 14201 2908 14267
intro 14268
dne 14269
subst 7867 17 642 14270 7869
= 11303 10420
imp 9265 8593
imp 930 14273
imp 9669 104
imp 1820 14275
all 14276
spec 14277 5 2908
spec 14274 1 14278
= 112 639
imp 14280 89
imp 965 14281
mp 965 2908 2908
intro 14283
intro 14284
mp 14282 2908 14285
intro 14286
dne 14287
mp 965 14279 14288
mp 9342 2908 2908
intro 14290
intro 14291
mp 14201 2908 14292
intro 14293
dne 14294
mp 9342 14289 14295
refl 639
law 14297
subst 14272 5 1 14296 14298
subst 14264 642 17 14271 14299
mp 14280 2908 2908
intro 14301
intro 14302
mp 14282 2908 14303
intro 14304
dne 14305
subst 9379 639 17 14300 14306
mp 7839 2908 14307
intro 14308
gen 14309
mp 14204 14263 14310
intro 14311
dne 14312
mp 37 2908 14313
intro 14314
gen 14315
mp 14153 14198 14316
intro 14317
dne 14318
intro 14319
intro 14320
gen 14321
gen 14322
intro 14323
gen 14324
mp 14134 14147 14325
mp 1442 14104 14326
intro 14327
imp 14153 89
= 112 642
imp 14330 89
imp 9342 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
s 11303
= 7 14337
imp 14338 89
all 14339
imp 14340 89
* 1 14337
+ 14342 5
= 112 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14341 14348
imp 14349 89
imp 14350 89
all 14351
= 435 259
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 257 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
all 14362
spec 406 5 2908
spec 14363 1 14364
spec 404 112 14365
= 127 10420
imp 14367 89
imp 9265 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
spec 14371 1 2908
= 127 240
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 238 14379
imp 14380 89
= 583 259
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 257 14386
imp 14387 89
= 583 278
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 276 14393
imp 14394 89
imp 14388 14395
imp 969 14396
all 14397
all 14398
= 169 974
imp 14400 89
all 14401
imp 14402 89
+ 979 17
= 127 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 14403 14409
imp 14410 89
imp 14411 89
imp 14399 14412
imp 14413 89
imp 14414 89
imp 14381 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
spec 9340 17 2908
s 11325
= 232 14422
imp 14423 89
all 14424
imp 14425 89
* 1 14422
+ 14427 51
= 112 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14426 14433
imp 14434 89
* 270 127
s 14436
= 269 14437
imp 14438 89
all 14439
imp 14440 89
* 1 14437
+ 14442 267
= 435 14443
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 14441 14448
imp 14449 89
imp 818 14450
imp 1372 14451
all 14452
all 14453
imp 14454 14351
imp 14455 89
imp 14456 89
imp 14435 14457
imp 14458 89
spec 14418 5 2908
mp 14435 2908 2908
= 7 455
imp 14462 89
all 14463
imp 14464 89
* 1 455
+ 14466 5
= 583 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 14465 14472
imp 14473 89
+ 13944 1
* 6826 435
s 14476
= 14475 14477
imp 14478 89
all 14479
imp 14480 89
* 1 14477
+ 14482 13943
= 583 14483
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
imp 14481 14488
imp 14489 89
imp 14474 14490
imp 7679 14491
* 270 583
s 14493
= 269 14494
imp 14495 89
all 14496
imp 14497 89
* 1 14494
+ 14499 267
= 590 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14498 14505
imp 14506 89
imp 599 14507
imp 2420 14508
all 14509
spec 14510 5 2908
spec 14492 1 14511
= 8166 938
imp 14513 89
all 14514
imp 14515 89
= 9468 5
imp 14517 89
all 14518
imp 14519 89
= 736 5
imp 14521 89
all 14522
imp 14523 89
imp 14520 14524
imp 7647 14525
imp 108 7848
imp 7069 14527
all 14528
spec 125 6 2908
spec 14529 583 14530
spec 14526 844 14531
mp 1372 14532 2908
spec 102 583 2908
mp 14516 14533 14534
mp 10232 14512 14535
mp 818 14536 2908
intro 14537
intro 14538
gen 14539
gen 14540
mp 14454 2908 14541
mp 14350 14542 2908
intro 14543
mp 14456 14461 14544
intro 14545
mp 14459 14460 14546
intro 14547
mp 14420 14421 14548
intro 14549
mp 9342 2908 14550
+ 1377 1
* 1643 17
s 14553
= 14552 14554
imp 14555 89
all 14556
imp 14557 89
* 1 14554
+ 14559 1376
= 112 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 14558 14565
imp 14566 89
= 633 14554
imp 14568 89
all 14569
imp 14570 89
+ 14559 127
= 112 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 14571 14577
imp 14578 89
* 2452 112
s 14580
= 902 14581
imp 14582 89
all 14583
imp 14584 89
* 1 14581
+ 14586 435
= 127 14587
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 14585 14592
imp 14593 89
= 7 14581
imp 14595 89
all 14596
imp 14597 89
+ 14586 5
= 127 14599
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 14598 14604
imp 14605 89
imp 14606 9379
imp 14594 14607
* 2424 127
s 14609
= 169 14610
imp 14611 89
all 14612
imp 14613 89
* 1 14610
+ 14615 17
= 435 14616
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
= 435 14628
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 14627 14633
imp 14634 89
imp 14635 104
imp 14623 14636
all 14637
= 169 455
imp 14639 89
all 14640
imp 14641 89
+ 14466 17
= 583 14643
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 14642 14648
imp 14649 89
imp 14474 104
imp 14650 14651
all 14652
all 14653
= 590 533
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 531 14659
imp 14660 89
= 590 688
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
imp 687 14666
imp 14667 89
imp 14668 104
imp 14661 14669
all 14670
all 14671
all 14672
spec 701 17 2908
spec 14673 5 14674
spec 14654 632 14675
spec 14638 112 14676
spec 14608 642 14677
mp 14579 14678 2908
= 902 634
imp 14680 89
all 14681
imp 14682 89
= 2043 844
imp 14684 89
all 14685
imp 14686 89
s 11306
= 7 14688
imp 14689 89
all 14690
imp 14691 89
* 1 14688
+ 14693 5
= 127 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14692 14699
imp 14700 89
+ 974 1
= 14702 14581
imp 14703 89
all 14704
imp 14705 89
+ 14586 973
= 127 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14706 14712
imp 14713 89
imp 14701 14714
imp 14687 14715
imp 10232 14451
all 14717
spec 14718 127 2908
spec 14716 1 14719
spec 92 632 2908
mp 14683 14720 14721
mp 14350 14722 2908
mp 14567 14679 14723
mp 14330 14551 14724
intro 14725
mp 14333 14374 14726
intro 14727
mp 14373 2908 14728
intro 14729
gen 14730
mp 14352 14366 14731
intro 14732
dne 14733
intro 14734
mp 1356 2908 2908
intro 14736
intro 14737
mp 1358 2908 14738
intro 14739
dne 14740
mp 1356 14735 14741
intro 14742
mp 851 2908 2908
intro 14744
intro 14745
mp 1358 2908 14746
intro 14747
dne 14748
mp 851 14743 14749
intro 14750
mp 1359 2908 2908
intro 14752
intro 14753
mp 1361 2908 14754
intro 14755
dne 14756
mp 1359 14751 14757
intro 14758
mp 247 2908 2908
intro 14760
intro 14761
mp 1361 2908 14762
intro 14763
dne 14764
mp 247 14759 14765
intro 14766
mp 1362 14767 2908
mp 14336 2908 14768
intro 14769
gen 14770
mp 1364 2908 14771
intro 14772
dne 14773
mp 14329 2908 14774
intro 14775
gen 14776
mp 1367 2908 14777
intro 14778
dne 14779
intro 14780
gen 14781
gen 14782
mp 1413 14328 14783
intro 14784
= 5 51
= 17 51
= 633 14422
imp 14788 89
all 14789
imp 14790 89
+ 14427 127
= 112 14792
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 14791 14797
imp 14798 89
= 7 14422
imp 14800 89
all 14801
imp 14802 89
+ 14427 5
= 112 14804
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 14803 14809
imp 14810 89
imp 14811 7843
imp 14799 14812
s 11328
= 169 14814
imp 14815 89
all 14816
imp 14817 89
* 1 14814
+ 14819 17
= 127 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 14818 14825
imp 14826 89
= 7 14814
imp 14828 89
all 14829
imp 14830 89
+ 14819 5
= 127 14832
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
imp 14831 14837
imp 14838 89
imp 14839 104
imp 14827 14840
all 14841
= 583 533
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 531 14847
imp 14848 89
= 583 688
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 687 14854
imp 14855 89
imp 14856 104
imp 14849 14857
all 14858
all 14859
all 14860
spec 701 5 2908
spec 14861 1 14862
spec 699 0 14863
spec 14842 17 14864
spec 14813 51 14865
mp 1329 14866 2908
mp 247 14867 2908
intro 14868
mp 1329 2908 2908
intro 14870
intro 14871
mp 1331 2908 14872
intro 14873
dne 14874
mp 1329 14869 14875
intro 14876
mp 289 2908 2908
intro 14878
intro 14879
mp 1331 2908 14880
intro 14881
dne 14882
mp 289 14877 14883
intro 14884
mp 1332 2908 2908
intro 14886
intro 14887
mp 1334 2908 14888
intro 14889
dne 14890
mp 1332 14885 14891
intro 14892
mp 1334 2908 14762
intro 14894
dne 14895
mp 247 14893 14896
intro 14897
mp 1335 14898 2908
mp 14787 2908 14899
intro 14900
gen 14901
mp 1337 2908 14902
intro 14903
dne 14904
mp 14786 2908 14905
intro 14906
gen 14907
mp 1340 2908 14908
intro 14909
dne 14910
intro 14911
gen 14912
mp 1344 14785 14913
intro 14914
imp 204 89
spec 630 1 2908
spec 629 5 14917
mp 14916 14918 2908
mp 186 2908 14919
intro 14920
dne 14921
intro 14922
gen 14923
gen 14924
mp 1317 14915 14925
intro 14926
imp 251 1231
= 2 17
imp 14929 89
all 14930
imp 14931 89
= 1233 435
imp 930 1291
imp 14934 89
imp 14935 89
imp 14933 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14932 14950
imp 14951 89
imp 14928 14952
imp 14953 89
* 55 51
= 14955 1
+ 0 5
= 14957 5
+ 0 17
= 14959 17
= 14955 5
= 736 0
imp 14962 89
all 14963
imp 14964 89
imp 14965 1231
= 2 112
imp 14967 89
all 14968
imp 14969 89
= 1233 583
imp 1070 1291
imp 14972 89
imp 14973 89
imp 14971 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14970 14988
imp 14989 89
imp 14966 14990
imp 14991 89
imp 14961 14992
imp 1402 14993
imp 301 14994
imp 1437 14995
imp 14960 14996
= 1233 112
= 633 0
imp 14999 89
all 15000
imp 15001 89
imp 15002 1231
= 2 127
imp 15004 89
all 15005
imp 15006 89
= 1233 590
imp 1796 1291
imp 15009 89
imp 15010 89
imp 15008 15011
imp 15012 89
imp 15013 89
all 15014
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
imp 15007 15025
imp 15026 89
imp 15003 15027
imp 15028 89
imp 1284 15029
imp 999 15030
imp 1282 15031
imp 8994 15032
imp 14998 15033
all 15034
+ 0 127
= 15036 127
= 902 0
imp 15038 89
all 15039
imp 15040 89
imp 15041 1231
= 2 435
imp 15043 89
all 15044
imp 15045 89
= 1233 761
imp 1503 1291
imp 15048 89
imp 15049 89
imp 15047 15050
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
imp 15046 15064
imp 15065 89
imp 15042 15066
imp 15067 89
imp 1284 15068
imp 9342 15069
imp 1282 15070
imp 1258 15071
imp 15037 15072
all 15073
all 15074
= 2043 0
imp 15076 89
all 15077
imp 15078 89
imp 15079 1231
= 2 583
imp 15081 89
all 15082
imp 15083 89
= 1233 794
imp 7237 1291
imp 15086 89
imp 15087 89
imp 15085 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15084 15102
imp 15103 89
imp 15080 15104
imp 15105 89
imp 1284 15106
imp 999 15107
imp 1282 15108
imp 930 15109
imp 14933 15110
all 15111
all 15112
all 15113
= 1097 0
imp 15115 89
all 15116
imp 15117 89
imp 15118 1102
= 2 590
imp 15120 89
all 15121
imp 15122 89
= 1233 894
imp 1282 1190
imp 15125 89
imp 15126 89
imp 1147 15127
imp 15128 89
imp 15129 89
imp 15124 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
imp 15123 15144
imp 15145 89
imp 15119 15146
imp 15147 89
imp 1096 15148
imp 999 15149
imp 1282 15150
imp 1070 15151
imp 14971 15152
all 15153
all 15154
all 15155
all 15156
spec 9209 0 9210
spec 15157 51 15158
spec 15114 5 15159
spec 15075 1 15160
spec 15035 51 15161
spec 14997 1 15162
spec 3 5 2908
mp 14958 15163 15164
mp 843 15165 2908
mp 301 15166 2908
mp 843 15167 2908
* 233 51
= 15169 1
= 15169 52
refl 14955
law 15172
subst 15171 55 1 13041 15173
subst 15170 52 1 9226 15174
mp 14956 15168 15175
mp 14954 2908 15176
intro 15177
gen 15178
mp 887 8922 15179
intro 15180
dne 15181
gen 15182
mp 1313 14927 15183
intro 15184
spec 181 583 2908
= 8166 5
imp 15187 89
all 15188
imp 15189 89
= 3454 5
imp 15191 89
all 15192
imp 15193 89
imp 15190 15194
imp 8164 15195
= 3489 17
imp 15197 89
all 15198
imp 15199 89
= 3489 5
imp 15201 89
all 15202
imp 15203 89
imp 108 15204
imp 15200 15205
all 15206
spec 125 844 2908
spec 15207 435 15208
spec 15196 583 15209
mp 1101 15210 2908
mp 1108 15211 13669
mp 9129 15186 15212
intro 15213
dne 15214
intro 15215
mp 1103 2908 15216
+ 761 583
= 15218 794
imp 9669 7960
imp 15220 89
imp 15221 89
imp 2525 15222
imp 15223 89
imp 15224 89
imp 7237 15225
imp 15226 89
imp 15227 89
imp 15219 15228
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
spec 1208 112 2908
+ 590 435
= 15241 761
= 1097 1478
imp 15243 89
all 15244
imp 15245 89
+ 1483 590
= 17 15247
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
imp 15246 15252
imp 15253 89
imp 15254 89
imp 1475 15255
imp 15256 89
imp 15257 89
imp 247 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 11580 89
imp 9265 15267
imp 15268 89
imp 15269 89
imp 1538 15270
imp 15271 89
imp 15272 89
imp 15266 15273
imp 15274 89
imp 15275 89
imp 15242 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
all 15282
imp 15283 89
spec 15237 17 2908
= 7444 590
imp 11572 89
imp 9342 15287
imp 15288 89
imp 15289 89
imp 1070 15290
imp 15291 89
imp 15292 89
imp 2318 15293
imp 15294 89
imp 15295 89
imp 15286 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
spec 15282 5 2908
spec 15299 1 2908
mp 1034 2908 2908
mp 1070 2908 2908
mp 1094 2908 2908
mp 1096 14010 2908
intro 15307
mp 1617 15306 15308
intro 15309
mp 1734 15305 15310
intro 15311
mp 1737 15304 15312
intro 15313
mp 1740 15303 15314
intro 15315
mp 15301 15302 15316
intro 15317
mp 15284 15285 15318
intro 15319
mp 15239 15240 15320
intro 15321
intro 15322
mp 1211 15217 15323
intro 15324
intro 15325
intro 15326
intro 15327
intro 15328
intro 15329
gen 15330
gen 15331
gen 15332
gen 15333
gen 15334
gen 15335
gen 15336
mp 1226 15185 15337
intro 15338
intro 6982
mp 891 2908 15340
spec 181 5 2908
imp 108 14524
imp 1731 15343
spec 14529 1 14530
spec 15344 5 15345
mp 186 15346 2908
mp 204 15347 2908
mp 8926 15342 15348
intro 15349
dne 15350
intro 15351
mp 1026 15341 15352
intro 15353
intro 15354
gen 15355
gen 15356
mp 1032 15339 15357
intro 15358
imp 1368 89
all 15360
imp 15361 89
imp 888 15362
all 15363
imp 1341 89
all 15365
imp 15366 89
ind 888
spec 15365 51 2908
mp 301 15369 2908
intro 15370
mp 15367 15368 15371
imp 10262 89
all 15373
imp 15374 89
spec 15373 58 2908
* 634 112
s 15377
+ 15378 1
= 15379 10237
imp 15380 89
all 15381
imp 15382 89
+ 10242 15377
= 17 15384
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
imp 15383 15389
imp 15390 89
imp 15391 89
imp 10235 15392
imp 15393 89
imp 15394 89
imp 247 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 1402 15403
spec 884 5 2908
spec 15404 1 15405
mp 843 15406 2908
mp 882 15376 15407
intro 15408
mp 15375 2908 15409
intro 15410
gen 15411
mp 887 2908 15412
intro 15413
dne 15414
intro 15415
gen 15416
mp 15364 15372 15417
mp 889 15359 15418
intro 15419
* 634 127
s 15421
+ 15422 1
= 15423 10237
imp 15424 89
all 15425
imp 15426 89
+ 10242 15421
= 17 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 15427 15433
imp 15434 89
imp 15435 89
imp 10235 15436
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
* 844 435
s 15448
+ 15449 1
= 15450 14162
imp 15451 89
all 15452
imp 15453 89
+ 14167 15448
= 17 15455
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
imp 15454 15460
imp 15461 89
imp 15462 89
imp 14160 15463
imp 15464 89
imp 15465 89
imp 247 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
= 7 452
imp 15475 89
all 15476
imp 15477 89
* 1 452
+ 15479 5
= 583 15480
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
imp 15478 15485
imp 15486 89
imp 15487 266
imp 14157 15488
all 15489
all 15490
imp 15491 89
imp 15462 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
all 15498
imp 599 266
imp 2420 15500
all 15501
all 15502
imp 15503 89
imp 14240 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
* 369 17
= 794 763
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 760 15518
imp 15519 89
imp 15520 266
imp 754 15521
all 15522
all 15523
imp 15524 89
imp 750 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
all 15533
all 15534
spec 786 5 2908
spec 15535 1 15536
spec 784 369 15537
spec 15512 15513 15538
* 938 583
s 15540
+ 15541 1
= 15542 2426
imp 15543 89
all 15544
imp 15545 89
+ 2431 15540
= 17 15547
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 15546 15552
imp 15553 89
imp 15554 89
imp 2423 15555
imp 15556 89
imp 15557 89
imp 247 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
* 903 590
s 15567
+ 15568 1
= 15569 2328
imp 15570 89
all 15571
imp 15572 89
+ 2333 15567
= 17 15574
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 15573 15579
imp 15580 89
imp 15581 89
imp 2325 15582
imp 15583 89
imp 15584 89
imp 247 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
= 112 240
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
imp 238 15598
imp 15599 89
= 435 278
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 276 15605
imp 15606 89
imp 14359 15607
imp 2420 15608
all 15609
all 15610
= 112 15547
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 15546 15616
imp 15617 89
imp 15618 89
imp 15611 15619
imp 15620 89
imp 15621 89
imp 15600 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
spec 15591 5 2908
spec 15625 1 2908
= 232 14814
imp 15630 89
all 15631
imp 15632 89
+ 14819 51
= 127 15634
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 15633 15639
imp 15640 89
= 302 844
imp 15642 89
all 15643
imp 15644 89
= 302 938
imp 15646 89
all 15647
imp 15648 89
* 51 127
s 15650
= 7 15651
imp 15652 89
all 15653
imp 15654 89
* 1 15651
+ 15656 5
= 435 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15655 15662
imp 15663 89
imp 15664 14811
imp 15649 15665
spec 15490 0 2908
spec 15666 51 15667
spec 306 435 2908
mp 15645 15668 15669
mp 15641 15670 2908
mp 247 2908 15671
= 5 590
imp 15673 89
* 270 435
s 15675
= 269 15676
imp 15677 89
all 15678
imp 15679 89
* 1 15676
+ 15681 267
= 583 15682
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 15680 15687
imp 15688 89
= 7759 903
imp 15690 89
all 15691
imp 15692 89
= 6827 1043
imp 15694 89
all 15695
imp 15696 89
* 6826 583
s 15698
= 7 15699
imp 15700 89
all 15701
imp 15702 89
* 1 15699
+ 15704 5
= 590 15705
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 15703 15710
imp 15711 89
* 6826 127
s 15713
= 7 15714
imp 15715 89
all 15716
imp 15717 89
* 1 15714
+ 15719 5
= 435 15720
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
imp 15718 15725
imp 15726 89
imp 15712 15727
imp 15697 15728
imp 770 15487
imp 2322 15730
all 15731
spec 15732 6 2908
spec 15729 58 15733
= 6827 6
imp 15735 89
all 15736
imp 15737 89
imp 14524 15738
spec 175 6 2908
spec 15739 590 15740
mp 969 15741 2908
mp 15693 15734 15742
= 736 794
imp 15744 89
all 15745
imp 15746 89
* 369 583
s 15748
= 7 15749
imp 15750 89
all 15751
imp 15752 89
* 1 15749
+ 15754 5
= 590 15755
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 15753 15760
imp 15761 89
= 14475 15699
imp 15763 89
all 15764
imp 15765 89
+ 15704 13943
= 590 15767
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 15766 15772
imp 15773 89
imp 15762 15774
imp 15747 15775
* 270 590
s 15777
= 269 15778
imp 15779 89
all 15780
imp 15781 89
* 1 15778
+ 15783 267
= 761 15784
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 15782 15789
imp 15790 89
imp 770 15791
imp 898 15792
all 15793
spec 15794 5 2908
spec 15776 1 15795
mp 969 15796 2908
all 15732
imp 1917 804
all 15799
all 15800
= 736 1043
imp 15802 89
all 15803
imp 15804 89
imp 695 15762
imp 15805 15806
imp 15801 15807
* 168 794
s 15809
= 7 15810
imp 15811 89
all 15812
imp 15813 89
* 1 15810
+ 15815 5
= 894 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15814 15821
imp 15822 89
imp 15823 770
imp 1583 15824
all 15825
all 15826
imp 15487 770
imp 2322 15828
imp 15827 15829
all 15830
* 168 894
s 15832
= 7 15833
imp 15834 89
all 15835
imp 15836 89
* 1 15833
+ 15838 5
= 1035 15839
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 15837 15844
imp 15845 89
imp 15846 803
imp 582 15847
all 15848
all 15849
imp 599 803
imp 811 15851
imp 15850 15852
all 15853
all 15854
* 168 1035
s 15856
= 7 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 5
= 1156 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
= 894 592
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 589 15875
imp 15876 89
imp 15870 15877
imp 582 15878
all 15879
all 15880
= 761 714
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 712 15886
imp 15887 89
imp 15888 15823
imp 811 15889
imp 15881 15890
all 15891
all 15892
all 15893
* 168 1156
s 15895
= 7 15896
imp 15897 89
all 15898
imp 15899 89
* 1 15896
+ 15901 5
= 1119 15902
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
imp 15900 15907
imp 15908 89
imp 15909 599
imp 582 15910
all 15911
all 15912
imp 818 15846
imp 811 15914
imp 15913 15915
all 15916
all 15917
all 15918
all 15919
= 1148 796
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
imp 793 15925
imp 15926 89
imp 15927 599
imp 582 15928
all 15929
all 15930
= 1156 592
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 589 15936
imp 15937 89
imp 818 15938
imp 811 15939
imp 15931 15940
all 15941
all 15942
all 15943
all 15944
all 15945
spec 827 435 2908
spec 15946 127 15947
spec 15920 112 15948
spec 15894 17 15949
spec 15855 938 15950
spec 15831 5 15951
spec 15808 1 15952
mp 15798 15953 2908
mp 14157 15954 2908
mp 266 15955 2908
mp 15487 15797 15956
mp 15689 15743 15957
intro 15958
= 25 761
imp 15960 89
all 15961
imp 15962 89
imp 8593 89
imp 15964 14524
imp 121 15965
spec 210 5 2908
spec 15966 590 15967
= 736 6
imp 15969 89
all 15970
imp 15971 89
imp 15972 121
spec 338 5 2908
spec 15973 590 15974
mp 14157 15975 2908
mp 15963 15968 15976
mp 15674 15977 2908
mp 969 15959 15978
mp 285 2908 15979
intro 15980
* 6 17
s 15982
+ 15983 1
s 6
* 15985 127
s 15986
= 15984 15987
imp 15988 89
all 15989
imp 15990 89
* 1 15987
+ 15992 15982
= 435 15993
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
imp 15991 15998
imp 15999 89
subst 3087 5 590 2908 3089
+ 1045 1
* 1921 127
s 16003
= 16002 16004
imp 16005 89
all 16006
imp 16007 89
* 1 16004
+ 16009 1044
= 435 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16008 16015
imp 16016 89
= 7 10426
imp 16018 89
all 16019
imp 16020 89
* 1 10426
+ 16022 5
= 127 16023
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
imp 16021 16028
imp 16029 89
= 1097 10426
imp 16031 89
all 16032
imp 16033 89
+ 16022 590
= 127 16035
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 16034 16040
imp 16041 89
= 3454 10453
imp 16043 89
all 16044
imp 16045 89
* 1 10453
+ 16047 761
= 435 16048
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
imp 16046 16053
imp 16054 89
= 7 10453
imp 16056 89
all 16057
imp 16058 89
+ 16047 5
= 435 16060
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
imp 16059 16065
imp 16066 89
imp 16067 13752
imp 16055 16068
= 169 10480
imp 16070 89
all 16071
imp 16072 89
* 1 10480
+ 16074 17
= 583 16075
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
imp 16073 16080
imp 16081 89
= 7 10480
imp 16083 89
all 16084
imp 16085 89
+ 16074 5
= 583 16087
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 16086 16092
imp 16093 89
imp 16094 104
imp 16082 16095
all 16096
= 169 15749
imp 16098 89
all 16099
imp 16100 89
+ 15754 17
= 590 16102
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
imp 16101 16107
imp 16108 89
imp 15762 104
imp 16109 16110
all 16111
all 16112
= 761 533
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 531 16118
imp 16119 89
= 761 688
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
imp 687 16125
imp 16126 89
imp 16127 104
imp 16120 16128
all 16129
all 16130
all 16131
spec 701 112 2908
spec 16132 17 16133
spec 16113 590 16134
spec 16097 583 16135
spec 16069 1 16136
* 903 435
s 16138
= 1097 16139
imp 16140 89
all 16141
imp 16142 89
* 1 16139
+ 16144 590
= 583 16145
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 16143 16150
imp 16151 89
= 3454 903
imp 16153 89
all 16154
imp 16155 89
= 3489 1043
imp 16157 89
all 16158
imp 16159 89
* 1043 583
s 16161
= 7 16162
imp 16163 89
all 16164
imp 16165 89
* 1 16162
+ 16167 5
= 590 16168
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 16166 16173
imp 16174 89
imp 16175 16067
imp 16160 16176
spec 15732 590 2908
spec 16177 583 16178
spec 92 938 2908
mp 16156 16179 16180
mp 16152 16181 2908
mp 16042 16137 16182
= 169 496
imp 16184 89
all 16185
imp 16186 89
* 1 496
+ 16188 17
= 435 16189
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 16187 16194
imp 16195 89
subst 16196 5 590 2908 2908
mp 16030 16183 16197
subst 16017 583 1 16198 2908
subst 16000 590 5 16001 16199
mp 285 2908 16200
intro 16201
mp 15674 15981 16202
intro 16203
dne 16204
intro 16205
intro 16206
gen 16207
gen 16208
mp 14160 2908 16209
mp 15462 16210 2908
intro 16211
mp 15465 15672 16212
intro 16213
mp 15468 15629 16214
intro 16215
mp 15627 15628 16216
intro 16217
intro 16218
mp 15491 2908 2908
intro 16220
intro 16221
mp 15493 2908 16222
intro 16223
dne 16224
mp 15491 16219 16225
intro 16226
mp 15462 2908 2908
intro 16228
intro 16229
mp 15493 2908 16230
intro 16231
dne 16232
mp 15462 16227 16233
intro 16234
mp 15494 16235 2908
mp 15593 2908 16236
intro 16237
gen 16238
mp 15496 2908 16239
intro 16240
dne 16241
mp 15566 2908 16242
intro 16243
gen 16244
mp 15499 15539 16245
intro 16246
dne 16247
intro 16248
mp 750 2908 2908
intro 16250
intro 16251
mp 833 2908 16252
intro 16253
dne 16254
mp 750 16249 16255
intro 16256
mp 831 2908 2908
intro 16258
intro 16259
mp 833 2908 16260
intro 16261
dne 16262
mp 831 16257 16263
intro 16264
mp 834 2908 2908
intro 16266
intro 16267
mp 836 2908 16268
intro 16269
dne 16270
mp 834 16265 16271
intro 16272
mp 836 2908 14762
intro 16274
dne 16275
mp 247 16273 16276
intro 16277
mp 837 16278 2908
mp 15474 2908 16279
intro 16280
gen 16281
mp 839 2908 16282
intro 16283
dne 16284
mp 15447 2908 16285
intro 16286
gen 16287
mp 842 2908 16288
intro 16289
dne 16290
intro 16291
gen 16292
gen 16293
mp 885 15420 16294
intro 16295
* 369 590
s 16297
= 7 16298
imp 16299 89
all 16300
imp 16301 89
* 1 16298
+ 16303 5
= 761 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16302 16309
imp 16310 89
imp 16311 89
all 16312
imp 803 89
all 16314
imp 16315 89
= 894 259
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
imp 257 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
all 16326
spec 406 583 2908
spec 16327 435 16328
spec 16316 5 16329
= 169 16298
imp 16331 89
all 16332
imp 16333 89
+ 16303 17
= 761 16335
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 16334 16340
imp 16341 89
* 632 761
s 16343
= 7 16344
imp 16345 89
all 16346
imp 16347 89
* 1 16344
+ 16349 5
= 794 16350
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
imp 16348 16355
imp 16356 89
* 632 583
s 16358
= 169 16359
imp 16360 89
all 16361
imp 16362 89
* 1 16359
+ 16364 17
= 590 16365
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 16363 16370
imp 16371 89
= 7 16359
imp 16373 89
all 16374
imp 16375 89
+ 16364 5
= 590 16377
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 16376 16382
imp 16383 89
imp 16384 104
imp 16372 16385
* 634 590
s 16387
= 169 16388
imp 16389 89
all 16390
imp 16391 89
* 1 16388
+ 16393 17
= 761 16394
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
imp 16392 16399
imp 16400 89
= 7 16388
imp 16402 89
all 16403
imp 16404 89
+ 16393 5
= 761 16406
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
imp 16405 16411
imp 16412 89
imp 16413 104
imp 16401 16414
all 16415
* 369 761
s 16417
= 169 16418
imp 16419 89
all 16420
imp 16421 89
* 1 16418
+ 16423 17
= 794 16424
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
imp 16422 16429
imp 16430 89
= 7 16418
imp 16432 89
all 16433
imp 16434 89
+ 16423 5
= 794 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 16435 16441
imp 16442 89
imp 16443 104
imp 16431 16444
all 16445
all 16446
= 894 533
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 531 16452
imp 16453 89
= 894 688
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
imp 687 16459
imp 16460 89
imp 16461 104
imp 16454 16462
all 16463
all 16464
all 16465
spec 701 435 2908
spec 16466 127 16467
spec 16447 17 16468
spec 16416 1 16469
spec 16386 5 16470
imp 16357 16384
imp 1577 16472
imp 754 15824
all 16474
spec 16475 17 2908
spec 16473 1 16476
mp 1911 16477 2908
mp 16311 16478 2908
mp 14474 16471 16479
mp 14650 16480 2908
subst 16357 1 5 16481 2908
mp 16342 2908 16482
intro 16483
gen 16484
mp 16313 16330 16485
intro 16486
dne 16487
intro 16488
intro 16489
intro 16490
gen 16491
gen 16492
gen 16493
gen 16494
gen 16495
gen 16496
gen 16497
mp 828 16296 16498
intro 16499
imp 434 354
imp 315 16501
all 16502
+ 435 17
+ 16504 1
= 16505 5
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 16503 16510
imp 16511 89
imp 16512 89
imp 315 16513
imp 16514 89
imp 16515 89
all 16516
+ 1771 1
= 16518 5
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
imp 357 16523
imp 16524 89
imp 16525 89
imp 315 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
spec 367 113 2908
spec 16531 5 16532
imp 803 266
imp 1372 16534
all 16535
all 16536
imp 16537 89
imp 1425 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 770 721
imp 754 16547
all 16548
all 16549
imp 16550 89
all 16551
= 2459 5
imp 16553 89
all 16554
imp 16555 89
imp 7861 354
imp 315 16557
all 16558
= 1104 5
imp 16560 89
all 16561
imp 16562 89
imp 803 721
imp 1372 16564
all 16565
all 16566
imp 16567 89
all 16568
imp 16569 89
imp 16563 16570
imp 16559 16571
imp 315 16572
imp 15823 721
imp 582 16574
all 16575
all 16576
imp 16577 89
all 16578
imp 16579 89
imp 15190 16580
imp 357 16581
imp 315 16582
all 16583
= 1035 592
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
imp 589 16589
imp 16590 89
imp 16591 721
imp 582 16592
all 16593
all 16594
imp 16595 89
all 16596
imp 16597 89
imp 14520 16598
imp 357 16599
imp 315 16600
all 16601
all 16602
spec 734 127 2908
spec 16603 112 16604
spec 16584 17 16605
spec 16573 1 16606
mp 315 16607 2908
mp 16503 16608 2908
= 2459 16504
imp 16610 89
all 16611
imp 16612 89
= 1104 1771
imp 16614 89
all 16615
imp 16616 89
imp 16522 16563
imp 16617 16618
= 8166 17
imp 16620 89
all 16621
imp 16622 89
imp 108 15190
imp 16623 16624
all 16625
spec 125 127 2908
spec 16626 11458 16627
spec 16619 1 16628
= 11458 11458
spec 16611 5 2908
refl 11458
law 16632
mp 16630 16631 16633
intro 16634
mp 16613 16629 16635
mp 16509 16636 2908
mp 16556 16609 16637
imp 15823 266
imp 969 16639
all 16640
all 16641
imp 16642 89
imp 8982 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
= 633 15378
imp 16652 89
all 16653
imp 16654 89
* 1 15378
+ 16656 127
= 5 16657
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 16655 16662
imp 16663 89
= 127 15480
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
imp 15478 16669
imp 16670 89
= 112 15480
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 15478 16676
imp 16677 89
imp 16671 16678
imp 1372 16679
all 16680
all 16681
imp 16682 89
imp 16664 16683
imp 16684 89
imp 16685 89
all 16686
imp 7861 487
imp 315 16688
all 16689
= 8 583
imp 16691 89
all 16692
imp 16693 89
imp 16694 568
imp 315 16695
all 16696
* 844 127
s 16698
= 169 16699
imp 16700 89
all 16701
imp 16702 89
* 1 16699
+ 16704 17
= 5 16705
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 16703 16710
imp 16711 89
= 435 592
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 589 16717
imp 16718 89
imp 16719 606
imp 969 16720
all 16721
all 16722
imp 16723 89
imp 16712 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 350 16729
imp 16697 16730
imp 564 16731
imp 350 439
imp 315 16733
all 16734
= 5 14643
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 14642 16740
imp 16741 89
= 583 763
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 760 16747
imp 16748 89
= 112 763
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 760 16754
imp 16755 89
imp 16749 16756
imp 582 16757
all 16758
all 16759
imp 16760 89
imp 16742 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
imp 434 16766
imp 16735 16767
imp 430 16768
all 16769
spec 622 1 2908
spec 621 5 16771
spec 16770 112 16772
spec 16732 17 16773
mp 311 16774 2908
mp 16690 16775 2908
= 16518 17
imp 16777 89
all 16778
imp 16779 89
= 113 1771
imp 16781 89
all 16782
imp 16783 89
= 128 8026
imp 16785 89
all 16786
imp 16787 89
+ 8026 1
= 16789 5
imp 16790 89
all 16791
imp 16792 89
imp 16793 706
imp 16788 16794
= 2459 17
imp 16796 89
all 16797
imp 16798 89
imp 108 16556
imp 16799 16800
all 16801
spec 125 17 2908
spec 16802 16504 16803
spec 16795 5 16804
+ 17 435
= 16806 16504
spec 16782 435 2908
+ 1 112
= 113 16809
spec 15 17 2908
spec 16810 435 16811
mp 16807 16808 16812
intro 16813
mp 16784 16805 16814
mp 16780 16815 2908
mp 117 16776 16816
= 2043 940
imp 16818 89
all 16819
imp 16820 89
+ 945 583
= 17 16822
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
imp 16821 16827
imp 16828 89
imp 15846 266
imp 934 16830
all 16831
all 16832
imp 16833 89
imp 16829 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
spec 16840 1 2908
imp 803 16678
imp 1372 16844
all 16845
all 16846
imp 16847 89
imp 16664 16848
imp 16849 89
spec 16646 17 2908
mp 16664 2908 2908
= 435 15755
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 15753 16857
imp 16858 89
= 127 15755
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 15753 16864
imp 16865 89
imp 16859 16866
imp 7647 16867
= 435 763
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
imp 760 16873
imp 16874 89
imp 16749 16875
imp 934 16876
all 16877
spec 16878 5 2908
spec 16868 1 16879
mp 1372 16880 2908
* 369 794
s 16882
= 7 16883
imp 16884 89
all 16885
imp 16886 89
* 1 16883
+ 16888 5
= 894 16889
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
imp 16887 16894
imp 16895 89
imp 16896 16859
imp 7647 16897
imp 15846 16749
imp 934 16899
all 16900
spec 16901 5 2908
spec 16898 1 16902
mp 1372 16903 2908
mp 803 16904 2908
mp 16671 16881 16905
intro 16906
intro 16907
gen 16908
gen 16909
mp 16847 16852 16910
intro 16911
mp 16850 16851 16912
intro 16913
mp 16648 16843 16914
intro 16915
intro 16916
mp 16682 2908 2908
intro 16918
intro 16919
mp 16684 2908 16920
intro 16921
dne 16922
mp 16682 16917 16923
intro 16924
intro 16852
intro 16926
mp 16684 2908 16927
intro 16928
dne 16929
mp 16664 16925 16930
intro 16931
mp 16685 16932 2908
mp 16842 2908 16933
intro 16934
gen 16935
mp 16687 16817 16936
intro 16937
dne 16938
mp 16651 2908 16939
intro 16940
gen 16941
mp 16552 16638 16942
intro 16943
dne 16944
intro 16945
mp 16509 2908 2908
intro 16947
intro 16948
mp 16511 2908 16949
intro 16950
dne 16951
mp 16509 16946 16952
intro 16953
mp 16503 2908 2908
intro 16955
intro 16956
mp 16511 2908 16957
intro 16958
dne 16959
mp 16503 16954 16960
intro 16961
mp 16512 2908 2908
intro 16963
intro 16964
mp 16514 2908 16965
intro 16966
dne 16967
mp 16512 16962 16968
intro 16969
mp 315 2908 2908
intro 16971
intro 16972
mp 16514 2908 16973
intro 16974
dne 16975
mp 315 16970 16976
intro 16977
mp 16515 16978 2908
mp 16546 2908 16979
intro 16980
gen 16981
mp 16517 16533 16982
intro 16983
dne 16984
gen 16985
gen 16986
gen 16987
gen 16988
mp 787 16500 16989
intro 16990
= 169 127
imp 16992 89
all 16993
imp 16994 89
imp 770 16678
imp 16995 16996
all 16997
all 16998
imp 16999 89
all 17000
imp 17001 89
imp 350 17002
all 17003
spec 17003 5 2908
spec 92 5 2908
mp 8931 17005 17006
intro 17007
= 169 632
imp 17009 89
all 17010
imp 17011 89
imp 17012 16996
all 17013
all 17014
imp 17015 89
all 17016
imp 17017 89
imp 494 17018
imp 17003 17019
all 17020
imp 251 722
all 17022
all 17023
imp 17024 89
all 17025
imp 17026 89
imp 14932 17027
ind 17003
= 0 259
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 257 17034
imp 17035 89
imp 15487 17036
imp 251 17037
all 17038
all 17039
spec 17025 0 2908
imp 97 14524
imp 14965 17042
spec 14529 0 14530
spec 17043 5 17044
mp 251 17045 2908
spec 97 5 2908
mp 14932 17046 17047
mp 8926 15342 17048
intro 17049
dne 17050
intro 17051
intro 17052
gen 17053
gen 17054
mp 17040 17041 17055
intro 17056
intro 17057
mp 17028 17029 17058
mp 350 2908 2908
= 169 634
imp 17061 89
all 17062
imp 17063 89
imp 803 606
imp 17064 17065
all 17066
all 17067
imp 17068 89
all 17069
imp 17070 89
imp 15762 89
all 17072
imp 770 89
all 17074
imp 17075 89
= 794 259
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
imp 257 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
all 17086
spec 406 435 2908
spec 17087 127 17088
spec 17076 5 17089
imp 15823 16756
imp 848 17091
all 17092
all 17093
imp 17094 89
all 17095
imp 17096 89
* 632 435
s 17098
= 169 17099
imp 17100 89
all 17101
imp 17102 89
* 1 17099
+ 17104 17
= 5 17105
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
imp 17103 17110
imp 17111 89
imp 16875 16756
imp 754 17113
all 17114
all 17115
imp 17116 89
imp 17112 17117
imp 17118 89
imp 17119 89
all 17120
= 302 435
imp 17122 89
all 17123
imp 17124 89
= 59 583
imp 17126 89
all 17127
imp 17128 89
imp 7861 17129
imp 315 17130
all 17131
* 634 583
s 17133
= 169 17134
imp 17135 89
all 17136
imp 17137 89
* 1 17134
+ 17139 17
= 5 17140
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 17138 17145
imp 17146 89
= 583 796
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
imp 793 17152
imp 17153 89
= 112 796
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
imp 793 17159
imp 17160 89
imp 17154 17161
imp 1372 17162
all 17163
all 17164
imp 17165 89
imp 17147 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 7861 17171
imp 17132 17172
imp 17125 17173
= 302 583
imp 17175 89
all 17176
imp 17177 89
= 59 590
imp 17179 89
all 17180
imp 17181 89
imp 350 17182
imp 315 17183
all 17184
= 5 16335
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
imp 16334 17190
imp 17191 89
= 590 15816
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 15814 17197
imp 17198 89
= 112 15816
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 15814 17204
imp 17205 89
imp 17199 17206
imp 582 17207
all 17208
all 17209
imp 17210 89
imp 17192 17211
imp 17212 89
imp 17213 89
all 17214
imp 17215 89
imp 16694 17216
imp 17185 17217
imp 17178 17218
all 17219
= 761 592
imp 17221 89
all 17222
imp 17223 89
imp 17224 89
imp 589 17225
imp 17226 89
imp 17227 606
imp 582 17228
all 17229
all 17230
imp 17231 89
imp 578 17232
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
imp 350 17237
imp 571 17238
imp 564 17239
all 17240
all 17241
spec 622 5 2908
spec 17242 112 17243
spec 17220 17 17244
spec 17174 1 17245
mp 430 17246 2908
= 8 590
imp 17248 89
all 17249
imp 17250 89
imp 17251 17129
imp 315 17252
spec 17253 1 2908
mp 315 17254 2908
imp 16556 108
imp 7107 17256
spec 125 1 2908
spec 124 112 17258
spec 17257 435 17259
mp 434 17260 2908
mp 7377 17261 2908
mp 16694 17255 17262
intro 17263
intro 17264
gen 17265
mp 442 17247 17266
= 8166 127
imp 17268 89
all 17269
imp 17270 89
imp 14520 108
imp 15963 17272
spec 124 583 17258
spec 17273 112 17274
* 632 590
s 17276
= 7 17277
imp 17278 89
all 17279
imp 17280 89
* 1 17277
+ 17282 5
= 761 17283
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
imp 17281 17288
imp 17289 89
= 8 761
imp 17291 89
all 17292
imp 17293 89
imp 17290 17294
= 8 794
imp 17296 89
all 17297
imp 17298 89
imp 803 17299
all 17300
= 8 894
imp 17302 89
all 17303
imp 17304 89
imp 16323 17305
all 17306
all 17307
spec 627 583 2908
spec 17308 435 17309
spec 17301 17 17310
spec 17295 1 17311
mp 15762 17312 2908
mp 17251 17275 17313
mp 17271 17314 2908
mp 434 17267 17315
imp 15846 17161
imp 10232 17317
all 17318
all 17319
imp 17320 89
all 17321
imp 17322 89
spec 17321 1 2908
= 5 435
imp 17325 89
= 736 590
imp 17327 89
all 17328
imp 17329 89
= 583 16436
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
imp 16435 17335
imp 17336 89
= 127 16436
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 16435 17342
imp 17343 89
imp 17337 17344
imp 17330 17345
= 435 15816
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 15814 17351
imp 17352 89
imp 17199 17353
imp 969 17354
all 17355
spec 17356 5 2908
spec 17346 1 17357
mp 754 17358 2908
* 369 894
s 17360
= 7 17361
imp 17362 89
all 17363
imp 17364 89
* 1 17361
+ 17366 5
= 1035 17367
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 17365 17372
imp 17373 89
imp 17374 17337
imp 17330 17375
imp 15870 17199
imp 969 17377
all 17378
spec 17379 5 2908
spec 17376 1 17380
mp 754 17381 2908
mp 15823 17382 2908
mp 16875 17359 17383
intro 17384
spec 15966 435 15967
spec 15973 435 15974
mp 848 17387 2908
mp 7212 17386 17388
mp 17326 17389 2908
mp 754 17385 17390
mp 16756 2908 17391
intro 17392
* 6 761
s 17394
= 169 17395
imp 17396 89
all 17397
imp 17398 89
* 1 17395
+ 17400 17
= 127 17401
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
imp 17399 17406
imp 17407 89
subst 3087 5 435 2908 3089
* 938 761
s 17410
= 7 17411
imp 17412 89
all 17413
imp 17414 89
* 1 17411
+ 17416 5
= 127 17417
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
imp 17415 17422
imp 17423 89
= 633 2380
imp 17425 89
all 17426
imp 17427 89
+ 2385 127
= 894 17429
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
imp 17428 17434
imp 17435 89
= 902 2728
imp 17437 89
all 17438
imp 17439 89
+ 2733 435
= 1035 17441
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 17440 17446
imp 17447 89
= 7 2728
imp 17449 89
all 17450
imp 17451 89
+ 2733 5
= 1035 17453
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 17452 17458
imp 17459 89
imp 17460 9379
imp 17448 17461
* 903 1035
s 17463
= 169 17464
imp 17465 89
all 17466
imp 17467 89
* 1 17464
+ 17469 17
= 1156 17470
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
imp 17468 17475
imp 17476 89
= 7 17464
imp 17478 89
all 17479
imp 17480 89
+ 17469 5
= 1156 17482
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 17481 17487
imp 17488 89
imp 17489 104
imp 17477 17490
all 17491
* 369 1156
s 17493
= 169 17494
imp 17495 89
all 17496
imp 17497 89
* 1 17494
+ 17499 17
= 1119 17500
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
imp 17498 17505
imp 17506 89
= 7 17494
imp 17508 89
all 17509
imp 17510 89
+ 17499 5
= 1119 17512
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
imp 17511 17517
imp 17518 89
imp 17519 104
imp 17507 17520
all 17521
all 17522
= 1148 533
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 531 17528
imp 17529 89
= 1148 688
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 687 17535
imp 17536 89
imp 17537 104
imp 17530 17538
all 17539
all 17540
all 17541
spec 701 794 2908
spec 17542 761 17543
spec 17523 435 17544
spec 17492 112 17545
spec 17462 1 17546
mp 17436 17547 2908
mp 2393 17548 2908
subst 17424 112 1 17549 2908
intro 17550
* 6 894
s 17552
= 169 17553
imp 17554 89
all 17555
imp 17556 89
* 1 17553
+ 17558 17
= 1035 17559
imp 17560 89
all 17561
imp 17562 89
imp 17563 89
imp 17557 17564
imp 17565 89
subst 13792 435 5 17409 13853
subst 17566 5 435 17567 2908
mp 2393 17551 17568
subst 17408 435 5 17409 17569
mp 16756 2908 17570
intro 17571
mp 17326 17393 17572
intro 17573
dne 17574
intro 17575
intro 17576
gen 17577
gen 17578
mp 17094 17324 17579
intro 17580
intro 17581
mp 17116 2908 2908
intro 17583
intro 17584
mp 17118 2908 17585
intro 17586
dne 17587
mp 17116 17582 17588
intro 17589
mp 17112 2908 2908
intro 17591
intro 17592
mp 17118 2908 17593
intro 17594
dne 17595
mp 17112 17590 17596
intro 17597
mp 17119 17598 2908
mp 17323 2908 17599
intro 17600
gen 17601
mp 17121 17316 17602
intro 17603
dne 17604
mp 17097 2908 17605
intro 17606
gen 17607
mp 17073 17090 17608
intro 17609
dne 17610
mp 17071 2908 17611
intro 17612
gen 17613
mp 17001 17060 17614
intro 17615
dne 17616
intro 17617
= 25 168
imp 17619 89
all 17620
imp 17621 89
imp 186 108
imp 17622 17623
spec 124 193 17258
spec 17624 17 17625
spec 102 1 2908
mp 102 17626 17627
mp 494 17628 2908
mp 350 17618 17629
intro 17630
intro 17631
gen 17632
mp 17021 17059 17633
mp 17004 17008 17634
intro 17635
intro 17636
intro 17637
gen 17638
gen 17639
gen 17640
gen 17641
mp 735 16991 17642
intro 17643
+ 541 5
= 17645 435
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
imp 687 17650
imp 17651 89
+ 541 17
= 17653 435
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 531 17658
imp 17659 89
= 736 17099
imp 17661 89
all 17662
imp 17663 89
* 17099 1
+ 17665 112
= 17666 583
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17664 17671
imp 17672 89
= 7 17099
imp 17674 89
all 17675
imp 17676 89
+ 17665 5
= 17678 583
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
imp 17677 17683
imp 17684 89
imp 17685 8593
imp 17673 17686
* 17134 1
+ 17688 17
= 17689 590
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 17138 17694
imp 17695 89
= 7 17134
imp 17697 89
all 17698
imp 17699 89
+ 17688 5
= 17701 590
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
imp 17700 17706
imp 17707 89
imp 17708 104
imp 17696 17709
all 17710
= 658 761
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
imp 657 17716
imp 17717 89
= 375 761
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 373 17723
imp 17724 89
imp 17725 104
imp 17718 17726
all 17727
all 17728
spec 677 127 2908
spec 17729 252 17730
spec 17711 5 17731
spec 17687 1 17732
+ 17104 5
= 583 17734
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
imp 17677 17739
imp 17740 89
imp 17741 17685
* 585 1
+ 17743 5
= 17744 590
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
imp 589 17749
imp 17750 89
imp 599 17751
all 17752
= 761 259
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
imp 257 17758
imp 17759 89
= 389 761
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
imp 257 17765
imp 17766 89
imp 17760 17767
all 17768
all 17769
spec 682 127 2908
spec 17770 112 17771
spec 17753 17 17772
spec 17742 5 17773
mp 540 17774 2908
mp 17660 17733 17775
spec 17742 1 17773
mp 695 17777 2908
mp 17652 17776 17778
intro 17779
intro 17780
gen 17781
gen 17782
gen 17783
gen 17784
gen 17785
mp 702 17644 17786
intro 17787
mp 257 2908 2908
intro 17789
intro 17790
mp 265 2908 17791
intro 17792
dne 17793
mp 257 2908 17794
mp 263 2908 2908
intro 17796
intro 17797
mp 265 2908 17798
intro 17799
dne 17800
spec 17655 1 2908
* 499 5
+ 17803 17
= 17804 1
subst 13857 127 259 2908 13996
= 17804 42
= 541 532
spec 66 253 2908
spec 17808 1 17809
refl 389
law 17811
subst 17807 388 258 17810 17812
subst 17805 259 127 17806 17813
mp 390 17802 17814
intro 17815
mp 17657 2908 17816
intro 17817
gen 17818
mp 262 17801 17819
intro 17820
dne 17821
mp 393 17795 17822
intro 17823
intro 17824
gen 17825
gen 17826
gen 17827
gen 17828
mp 683 17788 17829
intro 17830
imp 644 89
all 17832
+ 639 17
= 640 17834
= 13972 16809
imp 17836 9269
spec 13980 17 13981
spec 17837 639 17838
+ 11303 127
= 17840 1
+ 10420 112
+ 11303 112
= 17842 17843
imp 350 8593
imp 121 17845
spec 214 5 2908
spec 17846 1 17847
= 736 634
imp 17849 89
all 17850
imp 17851 89
+ 1376 112
= 17853 583
+ 10420 127
= 17855 583
imp 17856 204
imp 17854 17857
imp 7442 17858
+ 973 127
= 17860 590
+ 11701 435
= 17862 590
imp 17863 204
imp 17861 17864
imp 7555 17865
all 17866
= 2043 903
imp 17868 89
all 17869
imp 17870 89
+ 939 435
= 17872 761
+ 11541 17
= 17874 761
imp 17875 204
imp 17873 17876
imp 17871 17877
all 17878
all 17879
+ 904 112
= 17881 794
* 903 1
+ 17883 17
= 17884 794
imp 17885 204
imp 17882 17886
imp 8415 17887
all 17888
all 17889
all 17890
= 640 894
= 643 894
imp 17893 204
imp 17892 17894
imp 638 17895
all 17896
all 17897
all 17898
all 17899
spec 652 435 2908
spec 17900 127 17901
spec 17891 17 17902
spec 17880 112 17903
spec 17867 1 17904
spec 17859 5 17905
mp 17852 17906 2908
mp 644 17907 2908
mp 641 17908 2908
mp 108 17848 17909
= 17840 583
= 17842 583
imp 17912 350
imp 17911 17913
imp 8024 17914
+ 973 435
= 17916 590
+ 11701 127
= 17918 590
imp 17919 204
imp 17917 17920
imp 8129 17921
all 17922
+ 939 583
= 17924 761
imp 17925 17876
imp 8288 17926
all 17927
all 17928
spec 17891 112 17902
spec 17929 17 17930
spec 17923 5 17931
spec 17915 1 17932
mp 638 17933 2908
mp 641 17934 2908
mp 644 17935 2908
mp 204 17910 17936
subst 3087 5 1 17937 3089
subst 7015 1 5 17938 7017
refl 17834
law 17940
subst 17844 5 1 17939 17941
= 1 17853
refl 643
law 17944
subst 17943 643 435 2908 17945
subst 13841 643 17834 17942 17946
subst 17841 435 17834 17947 2908
mp 17835 17839 17948
mp 7839 2908 17949
intro 17950
gen 17951
mp 17833 2908 17952
intro 17953
dne 17954
mp 37 2908 17955
intro 17956
gen 17957
mp 661 2908 17958
intro 17959
dne 17960
intro 17961
mp 669 2908 2908
intro 17963
intro 17964
mp 671 2908 17965
intro 17966
dne 17967
mp 669 17962 17968
intro 17969
mp 373 2908 2908
intro 17971
intro 17972
mp 671 2908 17973
intro 17974
dne 17975
mp 373 17970 17976
intro 17977
mp 672 17978 2908
intro 17979
mp 662 2908 2908
intro 17981
intro 17982
mp 664 2908 17983
intro 17984
dne 17985
mp 662 17980 17986
intro 17987
mp 657 2908 2908
intro 17989
intro 17990
mp 664 2908 17991
intro 17992
dne 17993
mp 657 17988 17994
intro 17995
mp 665 17996 2908
intro 17997
intro 17998
gen 17999
gen 18000
gen 18001
gen 18002
mp 678 17831 18003
intro 18004
s 17840
+ 18006 1
= 18007 17840
imp 18008 89
all 18009
imp 18010 89
spec 181 640 2908
+ 17853 1
= 18013 17840
imp 18014 89
all 18015
imp 18016 89
= 18007 17853
imp 18018 89
all 18019
imp 18020 89
+ 11306 435
s 18022
+ 18023 1
+ 11302 127
= 18024 18025
imp 18026 89
all 18027
imp 18028 89
+ 18025 1
= 18030 5
imp 18031 89
all 18032
imp 18033 89
= 18024 5
imp 18035 89
all 18036
imp 18037 89
imp 18034 18038
imp 18029 18039
* 938 127
+ 18041 583
s 18042
+ 18043 1
= 18044 17
imp 18045 89
all 18046
imp 18047 89
= 18044 5
imp 18049 89
all 18050
imp 18051 89
imp 108 18052
imp 18048 18053
all 18054
s 640
spec 125 18056 2908
spec 18055 643 18057
spec 18040 640 18058
+ 11303 634
+ 18060 1
= 18061 17853
imp 18062 89
all 18063
imp 18064 89
= 18007 18060
imp 18066 89
all 18067
imp 18068 89
+ 11306 844
= 18024 18070
imp 18071 89
all 18072
imp 18073 89
+ 18070 1
= 18075 5
imp 18076 89
all 18077
imp 18078 89
imp 18079 18038
imp 18074 18080
+ 639 632
spec 18055 18082 18057
spec 18081 643 18083
+ 11303 632
+ 18085 1
= 18086 18060
imp 18087 89
all 18088
imp 18089 89
= 18007 18085
imp 18091 89
all 18092
imp 18093 89
+ 11306 634
= 18024 18095
imp 18096 89
all 18097
imp 18098 89
+ 18095 1
= 18100 5
imp 18101 89
all 18102
imp 18103 89
imp 18104 18038
imp 18099 18105
+ 639 369
spec 18055 18107 18057
spec 18106 18082 18108
= 18056 18107
= 18006 1
imp 18111 18038
spec 110 18056 2908
spec 18112 18107 18113
= 1 18085
addS 639 112
law 18116
refl 18107
law 18118
subst 18115 18107 18056 18117 18119
mp 18110 18114 18120
mp 18094 18109 18121
+ 11303 1
= 18123 11303
imp 18124 89
all 18125
imp 18126 89
+ 11306 1
= 18128 11306
imp 18129 89
all 18130
imp 18131 89
+ 11306 5
= 18100 18133
imp 18134 89
all 18135
imp 18136 89
imp 7856 18137
imp 18132 18138
+ 18041 1
= 18140 18041
imp 18141 89
all 18142
imp 18143 89
+ 18041 17
+ 18145 1
+ 18041 5
= 18146 18147
imp 18148 89
all 18149
imp 18150 89
imp 108 18151
imp 18144 18152
all 18153
+ 16138 1
= 18155 112
imp 18156 89
all 18157
imp 18158 89
+ 16138 17
+ 18160 1
= 18161 135
imp 18162 89
all 18163
imp 18164 89
imp 108 18165
imp 18159 18166
all 18167
all 18168
spec 144 639 2908
spec 18169 639 18170
spec 18154 369 18171
spec 18139 632 18172
spec 92 639 2908
mp 18127 18173 18174
mp 638 18175 2908
mp 18090 18122 18176
mp 18069 18084 18177
+ 1376 1
= 18179 17853
imp 18180 89
all 18181
imp 18182 89
= 18061 1376
imp 18184 89
all 18185
imp 18186 89
= 18075 11302
imp 18188 89
all 18189
imp 18190 89
+ 11302 1
= 18192 5
imp 18193 89
all 18194
imp 18195 89
imp 18196 18079
imp 18191 18197
+ 18041 938
+ 18199 1
= 18200 17
imp 18201 89
all 18202
imp 18203 89
= 18200 5
imp 18205 89
all 18206
imp 18207 89
imp 108 18208
imp 18204 18209
all 18210
spec 125 18082 2908
spec 18211 642 18212
spec 18198 643 18213
* 634 168
+ 18215 1
= 18216 1376
imp 18217 89
all 18218
imp 18219 89
= 18061 18215
imp 18221 89
all 18222
imp 18223 89
* 844 369
= 18075 18225
imp 18226 89
all 18227
imp 18228 89
+ 18225 1
= 18230 5
imp 18231 89
all 18232
imp 18233 89
imp 18234 18079
imp 18229 18235
* 632 6
spec 18211 18237 18212
spec 18236 642 18238
= 18082 18237
= 18060 1
imp 18241 18079
spec 110 18082 2908
spec 18242 18237 18243
= 1 18215
mulS 632 5
law 18246
refl 18237
law 18248
subst 18245 18237 18082 18247 18249
mp 18240 18244 18250
mp 18224 18239 18251
= 18230 973
imp 18253 89
all 18254
imp 18255 89
imp 14524 18256
imp 14687 18257
= 1097 938
imp 18259 89
all 18260
imp 18261 89
+ 10423 1
= 18263 939
imp 18264 89
all 18265
imp 18266 89
imp 108 18267
imp 18262 18268
all 18269
* 903 17
+ 18271 1
= 18272 148
imp 18273 89
all 18274
imp 18275 89
imp 108 18276
imp 7587 18277
all 18278
all 18279
spec 157 632 2908
spec 18280 632 18281
spec 18270 6 18282
spec 18258 1 18283
mp 14683 18284 14721
mp 186 18285 2908
mp 18220 18252 18286
mp 18187 18214 18287
= 643 643
spec 18181 17 2908
mp 18289 18290 17945
intro 18291
mp 18183 18288 18292
mp 18065 18178 18293
mp 18021 18059 18294
= 643 640
= 17853 1
imp 18297 18034
spec 110 643 2908
spec 18298 640 18299
= 1 17840
refl 640
law 18302
subst 18301 640 435 2908 18303
subst 18297 435 640 18304 2908
mp 18296 18300 18305
mp 18017 18295 18306
mp 18011 18012 18307
intro 18308
mp 186 18309 14919
intro 18310
dne 18311
intro 18312
intro 18313
intro 18314
gen 18315
gen 18316
gen 18317
gen 18318
gen 18319
gen 18320
mp 653 18005 18321
intro 18322
imp 7015 89
spec 210 1 2908
spec 209 5 18325
imp 358 350
spec 206 5 2908
spec 18327 1 18328
mp 200 18329 2908
mp 204 18326 18330
imp 8593 121
spec 110 5 2908
spec 18332 1 18333
subst 7015 1 5 2908 7017
mp 104 18334 18335
mp 108 2908 18336
intro 18337
mp 18324 18331 18338
intro 18339
gen 18340
gen 18341
mp 631 18323 18342
intro 18343
+ 5 258
= 18345 127
spec 7105 258 2908
* 5 499
+ 17 18348
= 18349 1
= 25 42
spec 15 5 2908
spec 18351 258 18352
subst 18350 259 127 17806 18353
mp 18346 18347 18354
intro 18355
mp 7107 2908 18356
intro 18357
gen 18358
mp 262 17801 18359
intro 18360
dne 18361
intro 18362
gen 18363
gen 18364
gen 18365
gen 18366
mp 628 18344 18367
intro 18368
* 6 435
s 18370
* 18371 1
* 17099 17
s 18373
= 18372 18374
imp 18375 89
all 18376
imp 18377 89
imp 2578 18378
all 18379
imp 18380 89
all 18381
imp 204 439
imp 315 18383
all 18384
* 6 583
s 18386
* 18387 1
* 15749 17
s 18389
= 18388 18390
imp 18391 89
all 18392
imp 18393 89
imp 494 18394
all 18395
imp 18396 89
all 18397
imp 18398 89
imp 18385 18399
imp 430 18400
spec 513 17 2908
spec 18401 5 18402
mp 564 18403 2908
mp 571 18404 2908
+ 17104 112
= 5 18406
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
imp 17664 18411
imp 18412 89
imp 770 16756
imp 754 18414
all 18415
all 18416
imp 18417 89
imp 18413 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
s 17803
* 498 435
+ 18425 17
* 18424 18426
+ 435 18427
= 18428 533
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 531 18433
imp 18434 89
* 17134 112
s 18436
* 17133 590
+ 18438 127
* 18437 18439
+ 590 18440
= 18441 592
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
imp 589 18446
imp 18447 89
imp 599 18448
imp 582 18449
all 18450
all 18451
imp 18452 89
imp 18435 18453
imp 18454 89
s 388
* 252 127
+ 18457 5
* 18456 18458
+ 127 18459
spec 18421 18460 2908
= 25 498
imp 18462 89
all 18463
imp 18464 89
imp 121 15972
spec 175 5 2908
spec 18466 252 18467
= 128 498
imp 18469 89
all 18470
imp 18471 89
imp 16556 121
imp 7346 18473
= 128 17
imp 18475 89
all 18476
imp 18477 89
imp 108 706
imp 18478 18479
all 18480
spec 125 5 2908
spec 18481 112 18482
spec 18474 252 18483
mp 7074 18484 2908
+ 15650 1
= 18486 498
imp 18487 89
all 18488
imp 18489 89
= 128 15650
imp 18491 89
all 18492
imp 18493 89
* 51 435
= 2459 18495
imp 18496 89
all 18497
imp 18498 89
+ 18495 1
= 18500 5
imp 18501 89
all 18502
imp 18503 89
imp 18504 16556
imp 18499 18505
= 1104 17
imp 18507 89
all 18508
imp 18509 89
imp 108 16563
imp 18510 18511
all 18512
spec 125 112 2908
spec 18513 11328 18514
spec 18506 252 18515
= 112 11328
imp 9379 16556
spec 110 112 2908
spec 18518 11328 18519
= 1 15650
spec 56 112 2908
refl 11328
law 18523
subst 18521 11328 112 18522 18524
mp 18517 18520 18525
mp 18494 18516 18526
= 18500 639
imp 18528 89
all 18529
imp 18530 89
imp 16556 18531
imp 10282 18532
= 302 634
imp 18534 89
all 18535
imp 18536 89
+ 11325 1
= 18538 1376
imp 18539 89
all 18540
imp 18541 89
imp 108 18542
imp 18537 18543
all 18544
= 18538 148
imp 18546 89
all 18547
imp 18548 89
imp 108 18549
imp 564 18550
all 18551
all 18552
spec 157 51 2908
spec 18553 168 18554
spec 18545 112 18555
spec 18533 112 18556
mp 10278 18557 10291
spec 92 112 2908
mp 8548 18558 18559
mp 18490 18527 18560
mp 18472 18485 18561
mp 18465 18468 18562
mp 531 2908 18563
* 1 18458
+ 18565 127
* 18566 253
+ 18567 5
= 18460 18568
spec 18430 18566 2908
s 541
* 18571 18426
+ 435 18572
* 1 18426
+ 18574 435
* 18575 499
+ 18576 17
= 18573 18577
s 17665
* 17098 583
+ 18580 5
* 18579 18581
+ 583 18582
* 1 18581
+ 18584 583
* 18585 17099
+ 18586 5
= 18583 18587
all 18588
s 17688
* 17133 17
+ 18591 5
* 18590 18592
+ 17 18593
* 1 18592
+ 18595 17
* 18596 17134
+ 18597 5
= 18594 18598
all 18599
all 18600
spec 526 252 2908
spec 18601 127 18602
spec 18589 5 18603
spec 18578 1 18604
mp 18569 18570 18605
intro 18606
mp 18432 18564 18607
intro 18608
mp 18435 2908 18609
= 17743 18440
imp 18611 89
all 18612
imp 18613 89
* 16298 1
= 18615 5
imp 18616 89
all 18617
imp 18618 89
+ 761 5
= 18620 16335
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
imp 16334 18625
imp 18626 89
imp 18619 18627
imp 16342 18628
+ 18580 112
* 18374 18630
= 169 16344
imp 18632 89
all 18633
imp 18634 89
+ 16349 17
= 794 18636
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
imp 18635 18641
imp 18642 89
* 16344 1
= 18644 5
imp 18645 89
all 18646
imp 18647 89
+ 794 5
= 18649 18636
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
imp 18635 18654
imp 18655 89
imp 18648 18656
imp 18643 18657
all 18658
= 169 16883
imp 18660 89
all 18661
imp 18662 89
+ 16888 17
= 894 18664
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 18663 18669
imp 18670 89
* 16883 1
= 18672 5
imp 18673 89
all 18674
imp 18675 89
+ 894 5
= 18677 18664
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
imp 18663 18682
imp 18683 89
imp 18676 18684
imp 18671 18685
all 18686
all 18687
= 1035 533
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
imp 531 18693
imp 18694 89
+ 1035 5
= 18696 533
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 531 18701
imp 18702 89
imp 545 18703
imp 18695 18704
all 18705
all 18706
all 18707
spec 559 583 2908
spec 18708 435 18709
spec 18688 5 18710
spec 18659 1 18711
spec 18629 18631 18712
mp 599 18713 2908
= 17743 18437
imp 18715 89
all 18716
imp 18717 89
* 844 590
s 18719
* 18720 127
s 18721
= 18615 18722
imp 18723 89
all 18724
imp 18725 89
* 18722 5
= 18615 18727
imp 18728 89
all 18729
imp 18730 89
imp 18726 18731
= 18644 17
imp 18733 89
all 18734
imp 18735 89
= 18644 69
imp 18737 89
all 18738
imp 18739 89
imp 18736 18740
all 18741
spec 335 18371 2908
spec 18742 18374 18743
spec 18732 18630 18744
= 7 583
imp 18746 89
all 18747
imp 18748 89
* 6 590
s 18750
* 18751 1
= 18752 18722
imp 18753 89
all 18754
imp 18755 89
imp 18749 18756
spec 18757 5 2908
mp 582 18758 2908
mp 18718 18745 18759
mp 18614 18714 18760
intro 18761
intro 18762
gen 18763
gen 18764
mp 18452 18610 18765
intro 18766
mp 18455 18461 18767
intro 18768
mp 18423 2908 18769
intro 18770
gen 18771
mp 18382 18405 18772
intro 18773
dne 18774
intro 18775
intro 18776
intro 18777
gen 18778
gen 18779
gen 18780
gen 18781
mp 623 18369 18782
intro 18783
mp 531 2908 2908
intro 18785
intro 18786
mp 539 2908 18787
intro 18788
dne 18789
mp 531 2908 18790
mp 537 2908 2908
intro 18792
intro 18793
mp 539 2908 18794
intro 18795
dne 18796
+ 583 17
= 18798 18406
imp 18799 89
all 18800
imp 18801 89
= 17665 17
imp 18803 89
all 18804
+ 17139 127
= 1467 18806
imp 18807 89
all 18808
imp 18809 89
* 8 17099
+ 18811 112
= 18798 18812
spec 18808 8 2908
* 18 17134
+ 18815 127
= 16809 18816
* 5 17099
+ 18818 112
subst 13679 583 18819 2908 13788
* 17 17134
+ 18821 127
+ 18822 1
= 18823 18816
* 17134 5
= 1 18825
refl 17665
law 18827
subst 18826 17665 17 2908 18828
subst 7867 17 17665 18829 7869
+ 18822 18825
= 18831 1
* 1 2943
+ 4895 112
+ 4808 18834
+ 5 18835
+ 3222 18836
+ 18833 18837
+ 1 18838
= 1 18816
= 18816 1
+ 4808 4895
+ 5 18842
+ 3222 18843
+ 18833 18844
+ 1 18845
+ 18846 112
+ 4810 3154
+ 17 18848
+ 4864 18849
+ 13075 18850
+ 5 18851
+ 18852 127
= 18853 1
+ 18845 112
+ 1 18855
+ 18851 127
+ 5 18857
= 18858 8
= 18857 1
+ 18844 112
+ 18833 18861
+ 18850 127
+ 13075 18863
+ 13075 1
= 18864 18865
= 18863 1
+ 18843 112
+ 3222 18868
+ 18849 127
+ 4864 18870
+ 4864 1
= 18871 18872
= 18870 1
+ 18842 112
+ 5 18875
+ 18848 127
+ 17 18877
= 18878 25
+ 18848 1
+ 3154 1
+ 4810 18881
= 18880 18882
+ 12103 5
+ 18884 1
+ 12103 8
= 18885 18886
all 18887
spec 23 4808 2908
spec 18888 4895 18889
spec 18883 112 18890
refl 18876
law 18892
subst 18879 18875 18835 18891 18893
+ 18849 1
+ 17 18880
= 18895 18896
+ 112 8
= 159 18898
all 18899
spec 23 5 2908
spec 18900 18842 18901
spec 18897 112 18902
subst 18874 18876 18836 18894 18903
refl 18869
law 18905
subst 18873 18868 18836 18904 18906
+ 18850 1
+ 4864 18895
= 18908 18909
+ 3149 5
+ 18911 1
+ 3149 8
= 18912 18913
all 18914
spec 23 3222 2908
spec 18915 18843 18916
spec 18910 112 18917
subst 18867 18869 18837 18907 18918
refl 18862
law 18920
subst 18866 18861 18837 18919 18921
+ 18851 1
+ 13075 18908
= 18923 18924
+ 3145 5
+ 18926 1
+ 3145 8
= 18927 18928
all 18929
spec 23 18833 2908
spec 18930 18844 18931
spec 18925 112 18932
subst 18860 18862 18838 18922 18933
refl 18856
law 18935
subst 18859 18855 18838 18934 18936
+ 18852 1
+ 5 18923
= 18938 18939
spec 23 1 2908
spec 22 18845 18941
spec 18940 112 18942
subst 18854 18856 18839 18937 18943
= 18816 13972
= 18815 1
+ 2943 435
+ 51 18947
* 13 18948
+ 5 17
+ 3021 583
+ 51 18951
* 18950 18952
= 18953 1
+ 18833 3222
+ 1 18955
+ 18956 18843
+ 13075 4864
+ 5 18958
+ 18959 18849
= 18960 1
+ 18955 18843
+ 1 18962
+ 18958 18849
+ 5 18964
= 18965 8
+ 18958 1
+ 13075 18872
= 18967 18968
spec 18930 3222 18931
spec 18969 18843 18970
refl 18963
law 18972
subst 18966 18962 18845 18971 18973
+ 18959 1
+ 5 18967
= 18975 18976
spec 22 18955 18941
spec 18977 18843 18978
subst 18961 18963 18846 18974 18979
* 1 18948
* 5 18948
+ 18981 18982
* 5 18952
* 17 18952
+ 18984 18985
= 18986 1
+ 18956 18982
+ 18959 18985
= 18989 18975
= 18985 1
* 5 18947
+ 9223 18992
* 17 51
* 17 18951
+ 18994 18995
= 18996 1
+ 5 18992
+ 17 18995
= 18999 25
+ 3021 1
* 17 19001
+ 4810 70
= 19002 19003
spec 13023 2943 13024
spec 19004 435 19005
refl 18998
law 19007
subst 19000 18992 18842 19006 19008
+ 1 18995
= 18996 19010
spec 53 5 2908
refl 18993
law 19013
subst 19011 9223 5 19012 19014
subst 18997 18998 18843 19009 19015
* 17 302
+ 18994 70
= 19017 19018
spec 13023 51 13024
spec 19019 18947 19020
subst 18991 18993 18843 19016 19021
refl 18988
law 19023
subst 18990 18982 18843 19022 19024
+ 1 18985
= 18986 19026
= 18984 1
* 1 18947
+ 52 19029
* 5 18951
+ 9223 19031
= 19032 1
+ 1 19029
+ 5 19031
= 19035 8
* 5 19001
+ 13075 59
= 19037 19038
spec 74 1 2908
spec 73 2943 19040
spec 19039 435 19041
refl 19034
law 19043
subst 19036 19029 18955 19042 19044
+ 1 19031
= 19032 19046
refl 19030
law 19048
subst 19047 52 1 9226 19049
subst 19033 19034 18956 19045 19050
* 5 302
+ 9223 59
= 19052 19053
spec 73 51 19040
spec 19054 18947 19055
subst 19028 19030 18956 19051 19056
refl 18983
law 19058
subst 19027 18981 18956 19057 19059
subst 18987 18988 18957 19025 19060
* 18950 1
+ 59 70
= 19062 19063
spec 80 1 2908
spec 79 5 19065
spec 19064 18948 19066
subst 18954 18983 18957 19061 19067
subst 18954 18957 18846 18980 19068
* 13 17099
* 18950 17134
= 19071 19062
= 17134 1
+ 18947 51
+ 18951 51
= 19075 1
+ 2943 11101
+ 3021 302
+ 51 19001
= 19078 19079
+ 3095 8
+ 3095 1
+ 5 19082
= 19081 19083
all 19084
spec 34 2943 2908
spec 19085 51 19086
spec 19080 435 19087
+ 2943 11130
+ 3021 10996
= 19090 19001
refl 19089
law 19092
subst 19091 11130 11101 11133 19093
+ 18951 1
+ 3021 1104
= 19095 19096
+ 3095 5
+ 19098 1
= 19099 19081
all 19100
spec 23 2943 2908
spec 19101 435 19102
spec 19097 51 19103
subst 19076 19089 19077 19094 19104
subst 19076 19077 18948 19088 19105
s 18947
= 1 19075
+ 18947 0
s 19109
+ 18951 0
s 19111
= 19112 193
add0 18947
law 19114
refl 19110
law 19116
subst 19113 19109 18947 19115 19117
addS 18947 0
law 19119
subst 19076 19110 19107 19118 19120
refl 19074
law 19122
subst 19108 19074 19107 19121 19123
= 17134 193
= 17133 1
+ 51 127
* 19127 435
* 11101 583
= 19129 1
+ 435 2943
spec 11131 2943 11132
+ 18495 2943
* 51 583
+ 19134 3021
+ 1 3021
= 19135 19136
spec 56 435 2908
refl 19133
law 19139
subst 19137 18495 435 19138 19140
= 13030 13032
spec 11388 127 11389
spec 19142 435 19143
subst 19130 19133 19131 19141 19144
subst 19130 19131 18947 19132 19145
= 17133 4845
= 634 1
+ 127 51
spec 13479 51 13480
= 1 11130
= 11130 1
s 9050
= 11137 193
add0 127
law 19155
refl 19153
law 19157
subst 19154 9050 127 19156 19158
addS 127 0
law 19160
subst 19152 19153 632 19159 19161
refl 19149
law 19163
subst 19151 19149 632 19162 19164
subst 19148 19149 19127 19150 19165
refl 17098
law 19167
subst 19147 632 19127 19166 19168
subst 19126 19128 18947 19146 19169
refl 17099
law 19171
subst 19125 17098 18947 19170 19172
subst 19073 19107 19074 19124 19173
subst 19073 19074 18948 19106 19174
refl 19070
law 19176
subst 19072 17099 18948 19175 19177
= 18815 17139
spec 18351 1 18352
refl 18811
law 19181
subst 19179 8 13 19180 19182
subst 18946 19070 18949 19178 19183
subst 18946 18949 18846 19069 19184
refl 18812
law 19186
subst 18945 18811 18846 19185 19187
subst 18841 18847 18839 18944 19188
subst 18840 18812 18839 19189 19187
+ 18836 18956
+ 3154 127
+ 4810 19192
+ 17 19193
+ 19194 18959
= 19195 1
+ 3222 18835
+ 18833 19197
+ 1 19198
+ 5 19199
+ 4864 19193
+ 13075 19201
+ 5 19202
+ 17 19203
= 19204 1
+ 5 19198
+ 1 19206
+ 17 19202
+ 5 19208
= 19209 8
= 19208 1
+ 5 19197
+ 18833 19212
+ 17 19201
+ 13075 19214
= 19215 18865
+ 17 18872
+ 4864 25
= 19217 19218
+ 5 113
= 18898 19220
all 19221
spec 34 5 2908
spec 19222 3222 19223
spec 19219 18835 19224
refl 19213
law 19226
subst 19216 19212 18837 19225 19227
+ 17 18865
+ 13075 25
= 19229 19230
spec 19222 18833 19223
spec 19231 19197 19232
subst 19211 19213 18838 19228 19233
refl 19207
law 19235
subst 19210 19206 18838 19234 19236
spec 19222 1 19223
spec 32 19198 19238
subst 19205 19207 18839 19237 19239
+ 18835 18956
+ 5 19241
+ 19193 18959
+ 17 19243
= 19244 25
= 19243 1
+ 3222 18834
+ 18833 19247
+ 1 19248
+ 4808 19249
+ 4864 19192
+ 13075 19251
+ 5 19252
+ 4810 19253
= 19254 1
+ 4808 19248
+ 1 19256
+ 4810 19252
+ 5 19258
= 19259 8
= 19258 1
+ 4808 19247
+ 18833 19262
+ 4810 19251
+ 13075 19264
= 19265 18865
+ 4810 18872
+ 4810 1
+ 4864 19268
= 19267 19269
+ 12103 1
+ 5 19271
= 18886 19272
all 19273
spec 34 4808 2908
spec 19274 3222 19275
spec 19270 18834 19276
refl 19263
law 19278
subst 19266 19262 19197 19277 19279
+ 4810 18865
+ 13075 19268
= 19281 19282
spec 19274 18833 19275
spec 19283 19247 19284
subst 19261 19263 19198 19280 19285
refl 19257
law 19287
subst 19260 19256 19198 19286 19288
+ 4810 8
+ 5 19268
= 19290 19291
spec 19274 1 19275
spec 19292 19248 19293
subst 19255 19257 19199 19289 19294
+ 18834 18956
+ 4808 19296
+ 19192 18959
+ 4810 19298
= 19299 19268
= 19298 1
+ 3222 112
+ 18833 19302
+ 1 19303
+ 4895 19304
+ 4864 127
+ 13075 19306
+ 5 19307
+ 3154 19308
= 19309 1
+ 4895 19303
+ 1 19311
+ 3154 19307
+ 5 19313
= 19314 8
= 19313 1
+ 4895 19302
+ 18833 19317
+ 3154 19306
+ 13075 19319
= 19320 18865
+ 3154 18872
+ 4864 18881
= 19322 19323
+ 3156 8
+ 5 11432
= 19325 19326
all 19327
spec 34 4895 2908
spec 19328 3222 19329
spec 19324 112 19330
refl 19318
law 19332
subst 19321 19317 19247 19331 19333
+ 3154 18865
+ 13075 18881
= 19335 19336
spec 19328 18833 19329
spec 19337 19302 19338
subst 19316 19318 19248 19334 19339
refl 19312
law 19341
subst 19315 19311 19248 19340 19342
+ 3154 8
+ 5 18881
= 19344 19345
spec 19328 1 19329
spec 19346 19303 19347
subst 19310 19312 19249 19343 19348
+ 112 18956
+ 4895 19350
+ 127 18959
+ 3154 19352
= 19353 18881
= 19352 1
+ 112 18955
+ 1 19356
+ 127 18958
+ 5 19358
= 19359 8
= 19358 1
+ 112 3222
+ 18833 19362
+ 127 4864
+ 13075 19364
= 19365 18865
= 128 13972
spec 15 112 2908
spec 19367 3222 19368
refl 19363
law 19370
subst 19366 19362 19302 19369 19371
+ 127 18865
+ 13075 128
= 19373 19374
+ 435 8
+ 5 2459
= 19376 19377
all 19378
spec 34 112 2908
spec 19379 18833 19380
spec 19375 3222 19381
subst 19361 19363 19303 19372 19382
refl 19357
law 19384
subst 19360 19356 19303 19383 19385
+ 5 128
= 11460 19387
spec 19379 1 19380
spec 19388 18955 19389
subst 19355 19357 19304 19386 19390
refl 19351
law 19392
subst 19354 19350 19304 19391 19393
+ 19192 1
+ 3154 128
= 19395 19396
+ 3156 5
+ 19398 1
= 19399 19325
all 19400
spec 23 4895 2908
spec 19401 112 19402
spec 19397 18956 19403
subst 19301 19351 19305 19394 19404
subst 19301 19305 19249 19349 19405
refl 19297
law 19407
subst 19300 19296 19249 19406 19408
+ 19193 1
+ 4810 19395
= 19410 19411
spec 18888 18834 18889
spec 19412 18956 19413
subst 19246 19297 19250 19409 19414
subst 19246 19250 19199 19295 19415
refl 19242
law 19417
subst 19245 19241 19199 19416 19418
+ 19194 1
+ 17 19410
= 19420 19421
spec 18900 18835 18901
spec 19422 18956 19423
subst 19196 19242 19200 19419 19424
subst 19196 19200 18839 19240 19425
+ 18836 17665
+ 19194 18825
= 19428 19420
= 18825 1
* 18948 1
* 18952 5
= 19432 1
* 18947 1
+ 55 19434
* 18951 5
+ 233 19436
= 19437 1
+ 1 19434
+ 5 19436
= 19440 8
= 19436 1
+ 4780 4773
* 3021 5
+ 19444 3127
= 19445 1
+ 18833 4773
+ 13075 3127
= 19448 18865
refl 19447
law 19450
subst 19449 4773 3222 12475 19451
= 19445 13039
= 19444 1
* 127 3222
* 435 4864
= 19456 1
* 4742 435
* 4895 1
* 5 4773
= 19459 19460
spec 85 127 12468
spec 19461 435 19462
* 4736 435
* 3134 583
= 19465 4845
spec 4774 1 4775
refl 19464
law 19468
subst 19466 4736 4742 19467 19469
= 1 19465
spec 4837 1 4838
spec 4761 435 19472
subst 19471 19464 19455 19473 19469
subst 19457 19464 19458 19470 19474
subst 19457 19458 18833 19463 19475
* 435 3127
= 19477 4773
refl 4781
law 19479
subst 19478 4773 3222 12475 19480
spec 13244 1 13245
subst 19454 4781 19455 19481 19482
subst 19454 19455 18833 19476 19483
refl 19443
law 19485
subst 19453 4780 18833 19484 19486
subst 19446 19447 18955 19452 19487
* 18951 1
+ 13242 3672
= 19489 19490
* 19098 1
+ 13268 59
= 19492 19493
all 19494
spec 80 2943 2908
spec 19495 435 19496
spec 19491 1 19497
subst 19442 19443 18955 19488 19498
refl 19439
law 19500
subst 19441 19434 18955 19499 19501
+ 1 19436
= 19437 19503
refl 19435
law 19505
subst 19504 55 1 13041 19506
subst 19438 19439 18956 19502 19507
* 18952 1
+ 55 19489
= 19509 19510
spec 11388 18947 11389
spec 19511 1 19512
subst 19433 19435 18956 19508 19513
= 18825 64
subst 19515 17099 18948 19175 18828
subst 19430 19431 18956 19514 19516
refl 19427
law 19518
subst 19429 17665 18956 19517 19519
+ 1 18825
= 18831 19521
= 18822 1
= 18822 13972
= 18821 1
= 18821 70
refl 18818
law 19527
subst 19526 17099 18948 19175 19528
subst 19525 18982 18843 19022 19529
refl 18819
law 19531
subst 19524 18818 18843 19530 19532
subst 19523 18868 18836 18904 19533
+ 18819 17665
refl 19535
law 19536
subst 19522 18819 18836 19534 19537
subst 18832 19427 19191 19520 19538
subst 18832 19191 18839 19426 19539
subst 18832 18839 18812 19190 19540
subst 18824 17665 17 18830 19541
subst 18817 18819 583 18820 19542
mp 18813 18814 19543
intro 19544
mp 18810 2908 19545
intro 19546
gen 19547
mp 18805 2908 19548
intro 19549
dne 19550
mp 18802 2908 19551
intro 19552
gen 19553
mp 536 18797 19554
intro 19555
dne 19556
mp 550 18791 19557
intro 19558
intro 19559
intro 19560
gen 19561
gen 19562
gen 19563
gen 19564
gen 19565
mp 560 18784 19566
intro 19567
+ 2126 17
* 737 19569
+ 112 19570
= 19571 1
* 1 2910
* 112 112
* 17 19574
* 1 19575
+ 17 2910
+ 5 19577
+ 19576 19578
+ 19573 19579
+ 11946 19580
+ 64 19581
* 5 19569
+ 19583 112
* 19584 632
+ 19585 17
= 1 19586
= 19586 1
+ 19576 19577
+ 19573 19589
+ 11946 19590
+ 64 19591
+ 19592 5
* 5 2913
* 127 127
* 112 19595
* 5 19596
+ 112 2913
+ 19597 19598
+ 19594 19599
+ 11979 19600
+ 9387 19601
+ 19602 17
= 19603 1
+ 19591 5
+ 64 19605
+ 19601 17
+ 9387 19607
= 19608 12681
= 19607 1
+ 19590 5
+ 11946 19611
+ 19600 17
+ 11979 19613
= 19614 12008
= 19613 1
+ 19589 5
+ 19573 19617
+ 19599 17
+ 19594 19619
+ 19594 1
= 19620 19621
= 19619 1
+ 19577 5
+ 19576 19624
+ 19598 17
+ 19597 19626
+ 19597 1
= 19627 19628
= 19626 1
+ 5 2910
+ 17 19631
+ 112 25
+ 17 113
= 19633 19634
all 19388
spec 34 17 2908
spec 19636 5 19637
spec 19635 2910 19638
+ 17 12659
+ 2913 17
+ 112 19641
= 19642 113
+ 2913 1
+ 1 2913
= 19644 19645
spec 15 2910 2908
spec 19646 5 19647
refl 19640
law 19649
subst 19643 12659 19631 19648 19650
+ 19598 1
+ 112 19644
= 19652 19653
spec 11462 2910 11463
spec 19654 5 19655
subst 19630 19640 19632 19651 19656
subst 19630 19632 19578 19639 19657
refl 19625
law 19659
subst 19629 19624 19578 19658 19660
+ 19599 1
+ 19597 19652
= 19662 19663
* 435 435
* 127 19665
* 17 19666
+ 19667 5
+ 19668 1
+ 19667 8
= 19669 19670
all 19671
spec 23 19576 2908
spec 19672 19577 19673
spec 19664 5 19674
subst 19623 19625 19579 19661 19675
refl 19618
law 19677
subst 19622 19617 19579 19676 19678
+ 19600 1
+ 19594 19662
= 19680 19681
* 17 2943
+ 19683 5
+ 19684 1
+ 19683 8
= 19685 19686
all 19687
spec 23 19573 2908
spec 19688 19589 19689
spec 19682 5 19690
subst 19616 19618 19580 19679 19691
refl 19612
law 19693
subst 19615 19611 19580 19692 19694
+ 19601 1
+ 11979 19680
= 19696 19697
spec 12382 19590 12383
spec 19698 5 19699
subst 19610 19612 19581 19695 19700
refl 19606
law 19702
subst 19609 19605 19581 19701 19703
+ 19602 1
+ 9387 19696
= 19705 19706
spec 13499 19591 13500
spec 19707 5 19708
subst 19604 19606 19582 19704 19709
= 19586 42
= 19585 1
+ 19573 17
+ 64 19713
+ 51 112
* 19714 19715
+ 19594 112
+ 9387 19717
* 19718 19127
= 19719 1
+ 64 11946
+ 19721 19590
+ 9387 11979
+ 19723 1
+ 9387 12008
= 19724 19725
spec 13499 11946 13500
spec 19726 19590 19727
* 64 19715
* 19713 19715
+ 19729 19730
* 9387 19127
* 19717 19127
+ 19732 19733
= 19734 1
+ 19721 19730
+ 19723 19733
= 19737 19724
= 19733 1
+ 19573 19576
+ 19740 19577
+ 19594 19597
+ 19742 1
+ 19594 19628
= 19743 19744
spec 19688 19576 19689
spec 19745 19577 19746
* 19573 19715
* 17 19715
+ 19748 19749
* 19594 19127
* 112 19127
+ 19751 19752
= 19753 1
+ 19740 19749
+ 19742 19752
= 19756 19743
= 19752 1
+ 18994 2910
* 112 51
+ 19760 2913
= 19761 19645
spec 53 17 2908
refl 19759
law 19764
subst 19762 18994 17 19763 19765
* 112 302
+ 19760 324
= 19767 19768
* 127 8
+ 2909 4736
= 19770 19771
all 19772
spec 74 17 2908
spec 19773 51 19774
spec 19769 112 19775
subst 19758 19759 19577 19766 19776
refl 19755
law 19778
subst 19757 19749 19577 19777 19779
+ 1 19752
= 19753 19781
= 19751 1
* 19573 51
* 19573 112
+ 19784 19785
* 19594 51
* 19594 127
+ 19787 19788
= 19789 1
+ 19573 19785
+ 19594 19788
= 19792 19621
= 19788 1
* 2910 112
* 1 19795
* 2913 127
* 5 19797
= 19798 59
spec 4738 112 4739
refl 19796
law 19801
subst 19799 19795 19575 19800 19802
* 19594 1
* 5 4735
= 19804 19805
spec 85 2910 12468
spec 19806 112 19807
subst 19794 19796 19576 19803 19808
refl 19791
law 19810
subst 19793 19785 19576 19809 19811
+ 1 19788
= 19789 19813
spec 53 19573 2908
refl 19786
law 19816
subst 19814 19784 19573 19815 19817
subst 19790 19791 19740 19812 19818
* 19594 302
+ 19787 19804
= 19820 19821
* 19683 8
* 19683 5
* 19683 1
+ 19824 19825
= 19823 19826
all 19827
spec 74 19573 2908
spec 19828 51 19829
spec 19822 112 19830
subst 19783 19786 19740 19819 19831
refl 19750
law 19833
subst 19782 19748 19740 19832 19834
subst 19754 19755 19741 19780 19835
* 19717 1
+ 19804 324
= 19837 19838
* 19684 1
+ 19825 59
= 19840 19841
all 19842
spec 80 19573 2908
spec 19843 17 19844
spec 19839 19715 19845
subst 19739 19750 19741 19836 19846
subst 19739 19741 19590 19747 19847
refl 19736
law 19849
subst 19738 19730 19590 19848 19850
+ 1 19733
= 19734 19852
= 19732 1
* 64 51
+ 19855 12607
* 9387 51
+ 19857 12610
= 19858 1
+ 64 12607
+ 9387 12610
= 19861 12681
refl 19860
law 19863
subst 19862 12607 11946 12651 19864
+ 1 12610
= 19858 19866
spec 53 64 2908
refl 19856
law 19869
subst 19867 19855 64 19868 19870
subst 19859 19860 19721 19865 19871
* 9387 302
+ 19857 12647
= 19873 19874
spec 13459 51 13460
spec 19875 112 19876
subst 19854 19856 19721 19872 19877
refl 19731
law 19879
subst 19853 19729 19721 19878 19880
subst 19735 19736 19722 19851 19881
* 19718 1
+ 12647 19837
= 19883 19884
spec 12663 19713 12664
spec 19885 19715 19886
subst 19720 19731 19722 19882 19887
subst 19720 19722 19592 19728 19888
* 19714 369
* 19718 632
= 19891 19883
= 632 1
+ 112 51
spec 19367 51 19368
= 1 19149
= 19149 1
s 8969
= 19153 193
add0 112
law 19900
refl 19898
law 19902
subst 19899 8969 112 19901 19903
addS 112 0
law 19905
subst 19897 19898 369 19904 19906
refl 19894
law 19908
subst 19896 19894 369 19907 19909
subst 19893 19894 19715 19895 19910
refl 19890
law 19912
subst 19892 369 19715 19911 19913
* 1 632
= 19585 19915
= 19584 1
+ 64 19573
+ 19918 17
+ 9387 19594
+ 19920 1
+ 9387 19621
= 19921 19922
spec 13499 19573 13500
spec 19923 17 19924
= 19584 16809
= 19583 1
* 1 19631
* 5 25
+ 9387 59
= 19929 19930
spec 73 5 19040
spec 19931 2910 19932
= 19583 59
= 19569 1
= 19569 42
refl 516
law 19937
subst 19936 419 2910 4745 19938
subst 19935 12659 19631 19648 19939
refl 519
law 19941
subst 19934 516 19631 19940 19942
subst 19927 19928 19918 19933 19943
refl 520
law 19945
subst 19926 519 19918 19944 19946
subst 19917 19919 19714 19925 19947
refl 521
law 19949
subst 19916 520 19714 19948 19950
subst 19712 19890 19716 19914 19951
subst 19712 19716 19592 19889 19952
refl 522
law 19954
subst 19711 521 19592 19953 19955
subst 19588 19593 19582 19710 19956
subst 19587 522 19582 19957 19955
+ 19576 19631
+ 19573 19959
+ 11946 19960
+ 64 19961
+ 17 19962
+ 17 2913
+ 19597 19964
+ 19594 19965
+ 11979 19966
+ 9387 19967
+ 112 19968
= 19969 1
+ 17 19961
+ 64 19971
+ 112 19967
+ 9387 19973
= 19974 12681
= 19973 1
+ 17 19960
+ 11946 19977
+ 112 19966
+ 11979 19979
= 19980 12008
= 19979 1
+ 17 19959
+ 19573 19983
+ 112 19965
+ 19594 19985
= 19986 19621
= 19985 1
+ 19576 19632
+ 112 19964
+ 19597 19990
= 19991 19628
refl 19989
law 19993
subst 19992 19632 19578 19639 19994
+ 112 19628
+ 19597 113
= 19996 19997
spec 19636 19576 19637
spec 19998 19631 19999
subst 19988 19989 19579 19995 20000
refl 19984
law 20002
subst 19987 19983 19579 20001 20003
+ 112 19621
+ 19594 113
= 20005 20006
spec 19636 19573 19637
spec 20007 19959 20008
subst 19982 19984 19580 20004 20009
refl 19978
law 20011
subst 19981 19977 19580 20010 20012
+ 112 12008
+ 11979 113
= 20014 20015
spec 19636 11946 19637
spec 20016 19960 20017
subst 19976 19978 19581 20013 20018
refl 19972
law 20020
subst 19975 19971 19581 20019 20021
+ 112 12681
+ 9387 113
= 20023 20024
spec 19636 64 19637
spec 20025 19961 20026
subst 19970 19972 19582 20022 20027
= 19571 113
= 19570 1
+ 1 4789
+ 51 20031
* 20032 19631
+ 5 11954
+ 51 20034
* 20035 19964
= 20036 1
+ 11946 19740
+ 64 20038
+ 19631 20039
+ 11979 19742
+ 9387 20041
+ 19964 20042
= 20043 1
+ 19576 2910
+ 19573 20045
+ 11946 20046
+ 64 20047
+ 5 20048
+ 19597 2913
+ 19594 20050
+ 11979 20051
+ 9387 20052
+ 17 20053
= 20054 1
+ 5 20047
+ 64 20056
+ 17 20052
+ 9387 20058
= 20059 12681
= 20058 1
+ 5 20046
+ 11946 20062
+ 17 20051
+ 11979 20064
= 20065 12008
= 20064 1
+ 5 20045
+ 19573 20068
+ 17 20050
+ 19594 20070
= 20071 19621
+ 17 19628
+ 19597 25
= 20073 20074
spec 19222 19576 19223
spec 20075 2910 20076
refl 20069
law 20078
subst 20072 20068 19959 20077 20079
+ 17 19621
+ 19594 25
= 20081 20082
spec 19222 19573 19223
spec 20083 20045 20084
subst 20067 20069 19960 20080 20085
refl 20063
law 20087
subst 20066 20062 19960 20086 20088
+ 17 12008
+ 11979 25
= 20090 20091
spec 19222 11946 19223
spec 20092 20046 20093
subst 20061 20063 19961 20089 20094
refl 20057
law 20096
subst 20060 20056 19961 20095 20097
+ 17 12681
+ 9387 25
= 20099 20100
spec 19222 64 19223
spec 20101 20047 20102
subst 20055 20057 19962 20098 20103
+ 2910 20039
+ 5 20105
+ 2913 20042
+ 17 20107
= 20108 25
= 20107 1
+ 2910 20038
+ 64 20111
+ 2913 20041
+ 9387 20113
= 20114 12681
= 20113 1
+ 2910 19740
+ 11946 20117
+ 2913 19742
+ 11979 20119
= 20120 12008
= 20119 1
+ 2910 19576
+ 19573 20123
+ 2913 19597
+ 19594 20125
= 20126 19621
spec 19646 19576 19647
refl 20124
law 20129
subst 20127 20123 20045 20128 20130
+ 2913 19621
+ 19594 19644
= 20132 20133
+ 2943 8
+ 2943 1
+ 5 20136
= 20135 20137
all 20138
spec 34 2910 2908
spec 20139 19573 20140
spec 20134 19576 20141
subst 20122 20124 20046 20131 20142
refl 20118
law 20144
subst 20121 20117 20046 20143 20145
+ 2913 12008
+ 11979 19644
= 20147 20148
spec 20139 11946 20140
spec 20149 19740 20150
subst 20116 20118 20047 20146 20151
refl 20112
law 20153
subst 20115 20111 20047 20152 20154
+ 2913 12681
+ 9387 19644
= 20156 20157
spec 20139 64 20140
spec 20158 20038 20159
subst 20110 20112 20048 20155 20160
refl 20106
law 20162
subst 20109 20105 20048 20161 20163
+ 19964 1
+ 17 19644
= 20165 20166
spec 18900 2910 18901
spec 20167 20039 20168
subst 20044 20106 20049 20164 20169
subst 20044 20049 19962 20104 20170
* 51 19631
* 20031 19631
+ 20172 20173
* 51 19964
* 20034 19964
+ 20175 20176
= 20177 1
+ 19631 20173
+ 19964 20176
= 20180 20165
= 20176 1
+ 11946 19576
+ 19918 20183
+ 11979 19597
+ 19920 20185
= 20186 1
+ 19573 20183
+ 64 20188
+ 19594 20185
+ 9387 20190
= 20191 12681
+ 19594 12008
+ 11979 19621
= 20193 20194
+ 19683 1
+ 5 20196
= 19686 20197
all 20198
spec 34 19573 2908
spec 20199 11946 20200
spec 20195 19576 20201
refl 20189
law 20203
subst 20192 20188 20038 20202 20204
spec 19923 20183 19924
subst 20187 20189 20039 20205 20206
* 4789 19631
+ 19928 20208
* 5 19964
* 11954 19964
+ 20210 20211
= 20212 1
+ 19918 20208
+ 19920 20211
= 20215 19921
= 20211 1
* 4789 5
* 4789 2910
+ 20218 20219
* 11954 17
* 11954 2913
+ 20221 20222
= 20223 1
+ 11946 20219
+ 11979 20222
= 20226 12008
= 20222 1
* 112 2910
* 1 20229
* 127 2913
* 5 20231
= 20232 59
= 20231 1
* 419 112
* 2126 127
= 20236 4742
refl 20235
law 20238
subst 20237 419 2910 4745 20239
= 1 20236
spec 4758 112 4764
subst 20241 20235 20229 20242 20239
subst 20234 20235 19795 20240 20243
subst 20234 19795 19575 19800 20244
refl 20230
law 20246
subst 20233 20229 19575 20245 20247
* 11954 1
* 5 4736
= 20249 20250
spec 85 112 12468
spec 20251 2910 20252
subst 20228 20230 19576 20248 20253
refl 20225
law 20255
subst 20227 20219 19576 20254 20256
+ 1 20222
= 20223 20258
= 20221 1
* 1 148
* 5 146
= 20262 59
spec 4743 5 4744
refl 20261
law 20265
subst 20263 148 11945 20264 20266
spec 20251 5 20252
subst 20260 20261 11946 20267 20268
refl 20220
law 20270
subst 20259 20218 11946 20269 20271
subst 20224 20225 20183 20257 20272
* 11954 25
+ 20221 20249
= 20274 20275
* 6686 8
* 6686 5
* 6686 1
+ 20278 20279
= 20277 20280
all 20281
spec 74 4789 2908
spec 20282 5 20283
spec 20276 2910 20284
subst 20217 20220 20183 20273 20285
refl 20214
law 20287
subst 20216 20208 20183 20286 20288
+ 1 20211
= 20212 20290
refl 20209
law 20292
subst 20291 19928 19918 19933 20293
subst 20213 20214 20184 20289 20294
* 20034 1
+ 59 20249
= 20296 20297
spec 79 4789 19065
spec 20298 19631 20299
subst 20182 20209 20184 20295 20300
subst 20182 20184 20039 20207 20301
refl 20179
law 20303
subst 20181 20173 20039 20302 20304
+ 1 20176
= 20177 20306
= 20175 1
* 51 2910
+ 233 20309
* 51 2913
+ 11325 20311
= 20312 1
+ 5 20309
+ 17 20311
= 20315 25
spec 56 2910 2908
refl 20314
law 20318
subst 20316 20309 2910 20317 20319
+ 1 20311
= 20312 20321
refl 20310
law 20323
subst 20322 233 5 12750 20324
subst 20313 20314 19631 20320 20325
* 51 25
+ 11325 55
= 20327 20328
spec 12584 5 12585
spec 20329 2910 20330
subst 20308 20310 19631 20326 20331
refl 20174
law 20333
subst 20307 20172 19631 20332 20334
subst 20178 20179 20040 20305 20335
* 20035 1
+ 55 20296
= 20337 20338
spec 11388 20031 11389
spec 20339 19631 20340
subst 20037 20174 20040 20336 20341
subst 20037 20040 19962 20171 20342
* 20032 516
* 20035 19569
= 20345 20337
refl 20344
law 20347
subst 20346 516 19631 19940 20348
* 1 19569
= 19570 20350
= 737 1
+ 20031 51
+ 20034 51
= 20354 1
+ 51 4789
+ 1 20356
+ 5 302
= 20358 11028
spec 34 1 2908
spec 33 51 20360
spec 20359 4789 20361
+ 4789 51
+ 1 20363
+ 11954 51
+ 5 20365
= 20366 8
+ 11954 1
+ 1 11954
= 20368 20369
spec 15 4789 2908
spec 20370 51 20371
refl 20364
law 20373
subst 20367 20363 20356 20372 20374
+ 20034 1
+ 5 20368
= 20376 20377
spec 22 4789 18941
spec 20378 51 20379
subst 20355 20364 20357 20375 20380
subst 20355 20357 20032 20362 20381
s 20031
= 1 20354
+ 20031 0
s 20385
+ 20034 0
s 20387
= 20388 193
add0 20031
law 20390
refl 20386
law 20392
subst 20389 20385 20031 20391 20393
addS 20031 0
law 20395
subst 20355 20386 20383 20394 20396
refl 20353
law 20398
subst 20384 20353 20383 20397 20399
= 737 193
= 639 1
* 19715 1
* 19127 5
= 20404 1
+ 55 324
+ 233 2909
= 20407 1
+ 1 324
+ 5 2909
= 20410 8
spec 4743 1 4744
refl 20409
law 20413
subst 20411 324 4789 20412 20414
+ 1 2909
= 20407 20416
refl 20406
law 20418
subst 20417 55 1 13041 20419
subst 20408 20409 20031 20415 20420
* 19127 1
+ 55 4736
= 20422 20423
spec 11388 112 11389
spec 20424 1 20425
subst 20405 20406 20031 20421 20426
= 639 64
refl 374
law 20429
subst 20428 369 19715 19911 20430
subst 20402 20403 20031 20427 20431
refl 515
law 20433
subst 20401 374 20031 20432 20434
subst 20352 20383 20353 20400 20435
subst 20352 20353 20032 20382 20436
refl 517
law 20438
subst 20351 515 20032 20437 20439
subst 20030 20344 20033 20349 20440
subst 20030 20033 19962 20343 20441
refl 518
law 20443
subst 20029 517 19962 20442 20444
subst 19572 19963 19582 20028 20445
subst 19572 19582 522 19958 20446
gen 20447
gen 20448
gen 20449
gen 20450
mp 527 19568 20451
intro 20452
imp 494 18378
all 20454
imp 20455 89
all 20456
imp 20457 89
imp 204 20458
all 20459
spec 20459 1 2908
spec 92 1 2908
mp 92 20461 20462
intro 20463
imp 373 18378
all 20465
imp 20466 89
all 20467
imp 20468 89
imp 450 20469
imp 20459 20470
all 20471
imp 1230 505
all 20473
imp 20474 89
all 20475
imp 20476 89
imp 97 20477
ind 20459
* 6 112
s 20480
* 20481 1
* 253 0
s 20483
= 20482 20484
imp 20485 89
all 20486
imp 20487 89
imp 1230 20488
all 20489
spec 20475 0 2908
spec 181 1 2908
imp 97 186
imp 251 20493
all 15344
spec 125 193 2908
spec 20495 0 20496
spec 20494 1 20497
mp 1230 20498 2908
mp 97 20499 6979
mp 180 20492 20500
intro 20501
dne 20502
intro 20503
gen 20504
mp 20490 20491 20505
intro 20506
intro 20507
mp 20478 20479 20508
spec 17624 5 17625
mp 102 20510 17627
mp 450 20511 2908
mp 204 2908 20512
* 17134 17
s 20514
= 18388 20515
imp 20516 89
all 20517
imp 20518 89
imp 8753 20519
all 20520
imp 20521 89
all 20522
imp 20523 89
* 455 5
= 20525 18579
imp 20526 89
all 20527
imp 20528 89
imp 20529 89
all 20530
* 585 5
= 20532 18590
imp 20533 89
all 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 2578 20539
imp 8548 20540
imp 17132 20541
imp 17125 20542
imp 16694 17182
imp 315 20544
all 20545
* 756 5
s 18615
= 20547 20548
imp 20549 89
all 20550
imp 20551 89
imp 20552 89
all 20553
imp 20554 89
imp 450 20555
imp 7107 20556
imp 20546 20557
imp 17178 20558
all 20559
= 302 590
imp 20561 89
all 20562
imp 20563 89
= 59 761
imp 20565 89
all 20566
imp 20567 89
imp 434 20568
imp 315 20569
all 20570
* 789 5
* 16418 1
s 20573
= 20572 20574
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
imp 450 20581
imp 446 20582
imp 20571 20583
imp 20564 20584
all 20585
all 20586
spec 471 112 2908
spec 20587 17 20588
spec 20560 17 20589
spec 20543 5 20590
mp 430 20591 2908
mp 442 20592 2908
spec 92 17 2908
mp 8492 20593 20594
mp 811 20595 2908
= 7 634
imp 20597 89
all 20598
imp 20599 89
* 18720 17
s 20601
= 18752 20602
imp 20603 89
all 20604
imp 20605 89
imp 20600 20606
all 20607
imp 20608 89
all 20609
imp 20610 89
= 7 844
imp 20612 89
all 20613
imp 20614 89
* 17395 1
* 17411 17
s 20617
= 20616 20618
imp 20619 89
all 20620
imp 20621 89
imp 20615 20622
all 20623
imp 20624 89
all 20625
imp 20626 89
* 127 20602
+ 20628 17
* 18720 20629
s 20630
= 18752 20631
imp 20632 89
all 20633
imp 20634 89
imp 20600 20635
all 20636
* 17 18579
+ 20638 1
spec 20625 20639 2908
* 789 1
= 20641 5
imp 20642 89
all 20643
imp 20644 89
s 18825
* 18437 20646
* 112 20646
+ 20648 5
* 17134 20649
s 20650
= 1 20631
* 18720 1
s 20653
* 127 20654
+ 20655 1
* 18720 20656
s 20657
* 18722 20654
= 20658 20659
* 17411 1
s 20661
* 5 20662
+ 20663 1
* 17411 20664
s 20665
* 17411 5
s 20667
* 20668 20662
= 20666 20669
all 20670
spec 482 17134 2908
spec 20671 112 20672
spec 20660 5 20673
refl 20651
law 20675
subst 20652 20651 20647 20674 20676
imp 7334 89
* 18722 20602
= 18752 20679
imp 20680 89
all 20681
imp 20682 89
* 17411 435
s 20684
= 20641 20685
imp 20686 89
all 20687
imp 20688 89
* 20685 5
= 20641 20690
imp 20691 89
all 20692
imp 20693 89
imp 20689 20694
= 18672 17
imp 20696 89
all 20697
imp 20698 89
= 18672 69
imp 20700 89
all 20701
imp 20702 89
imp 20699 20703
all 20704
* 193 583
s 20706
spec 335 20707 2908
spec 20705 18437 20708
spec 20695 20646 20709
= 20616 20685
imp 20711 89
all 20712
imp 20713 89
imp 18749 20714
spec 20715 1 2908
spec 209 127 18325
spec 338 1 2908
spec 337 127 20718
mp 20600 20719 2908
mp 7861 20717 20720
mp 20678 20721 2908
mp 2125 20716 20722
mp 18756 20710 20723
mp 20683 2908 20724
intro 20725
* 17411 112
s 20727
* 20685 20728
= 20616 20729
imp 20730 89
all 20731
imp 20732 89
subst 7015 1 127 2908 7017
* 844 761
s 20735
* 20736 1
= 20737 5
imp 20738 89
all 20739
imp 20740 89
* 20646 18437
= 1 20679
* 18722 1
* 1 18722
= 20744 20745
spec 66 18437 2908
spec 20746 20646 20747
refl 20647
law 20749
subst 20743 20647 20742 20748 20750
* 16388 1
= 20752 20602
imp 20753 89
all 20754
imp 20755 89
= 20737 20728
imp 20757 89
all 20758
imp 20759 89
* 20728 5
= 20737 20761
imp 20762 89
all 20763
imp 20764 89
imp 20760 20765
* 938 794
s 20767
* 20768 1
= 20769 17
imp 20770 89
all 20771
imp 20772 89
= 20769 69
imp 20774 89
all 20775
imp 20776 89
imp 20773 20777
all 20778
spec 335 16359 2908
spec 20779 20646 20780
spec 20766 18437 20781
* 16359 17
= 20783 20646
spec 20754 17 2908
mp 20784 20785 2908
intro 20786
mp 20756 20782 20787
subst 20741 20742 20647 20751 20788
subst 20733 127 1 20734 20789
mp 20683 2908 20790
intro 20791
mp 20678 20726 20792
intro 20793
dne 20794
subst 20645 20647 20651 20677 20795
intro 20796
gen 20797
mp 20637 20640 20798
intro 20799
mp 20627 2908 20800
intro 20801
gen 20802
mp 20528 2908 20803
intro 20804
dne 20805
mp 20611 2908 20806
intro 20807
gen 20808
mp 20531 20596 20809
intro 20810
dne 20811
mp 20524 2908 20812
intro 20813
gen 20814
mp 20457 20513 20815
intro 20816
dne 20817
intro 20818
intro 20819
gen 20820
mp 20472 20509 20821
mp 20460 20464 20822
intro 20823
intro 20824
gen 20825
gen 20826
mp 514 20453 20827
intro 20828
s 148
* 17 20830
+ 20831 5
* 112 20832
s 20833
= 20834 1
* 17 17
* 5 20836
* 1 20837
+ 12692 9387
+ 20838 20839
+ 51 20840
s 419
* 20842 20830
= 1 20843
= 20843 1
+ 51 9387
+ 51 12692
* 20846 20847
+ 51 2910
+ 51 11945
* 20849 20850
= 20851 1
+ 20838 9387
+ 20847 20853
* 5 19575
+ 20855 2910
+ 20850 20856
= 20857 1
+ 12692 20853
+ 51 20859
+ 11945 20856
+ 51 20861
= 20862 302
+ 20855 1
+ 11945 20864
+ 11945 1
+ 20855 20866
= 20865 20867
+ 4751 8
+ 4751 1
+ 5 20870
= 20869 20871
all 20872
spec 34 12692 2908
spec 20873 20838 20874
spec 20868 9387 20875
refl 20860
law 20877
subst 20863 20859 20840 20876 20878
+ 20850 1
+ 51 20866
= 20880 20881
spec 11030 12692 11031
spec 20882 20853 20883
subst 20858 20860 20841 20879 20884
* 51 20847
* 9387 20847
+ 20886 20887
* 51 20850
* 2910 20850
+ 20889 20890
= 20891 1
+ 20847 20887
+ 20850 20890
= 20894 20880
= 20890 1
+ 9387 20838
+ 2910 1
+ 1 2910
= 20898 20899
spec 15 9387 2908
spec 20900 20838 20901
* 9387 12692
+ 19857 20903
* 2910 51
* 2910 11945
+ 20905 20906
= 20907 1
+ 9387 20903
+ 2910 20906
= 20910 20898
= 20906 1
* 1 20836
* 5 20913
* 5 19574
* 17 20915
= 20916 1
* 64 20836
spec 12649 20836 12650
* 59 20836
* 69 19574
* 1 19574
= 20921 20922
refl 20920
law 20924
subst 20923 59 64 12695 20925
= 1 20921
spec 84 20836 12700
subst 20927 20920 20914 20928 20925
subst 20917 20920 20918 20926 20929
subst 20917 20918 20838 20919 20930
* 17 12692
* 5 20932
* 112 11945
* 17 20934
= 20935 70
= 20934 1
* 12692 17
* 11945 1
* 5 324
= 20939 20940
spec 85 17 12468
spec 20941 17 20942
* 70 17
* 148 112
= 20945 4789
spec 9416 1 9417
refl 20944
law 20948
subst 20946 70 12692 20947 20949
= 1 20945
spec 3164 1 3165
spec 4870 17 20952
subst 20951 20944 20932 20953 20949
subst 20937 20944 20938 20950 20954
subst 20937 20938 20913 20943 20955
refl 20933
law 20957
subst 20936 20932 20913 20956 20958
spec 9427 12692 9428
subst 20912 20933 20914 20959 20960
subst 20912 20914 20838 20931 20961
refl 20909
law 20963
subst 20911 20903 20838 20962 20964
+ 1 20906
= 20907 20966
spec 53 9387 2908
refl 20904
law 20969
subst 20967 19857 9387 20968 20970
subst 20908 20909 20897 20965 20971
* 2910 302
+ 20905 9425
= 20973 20974
* 2913 8
* 2913 5
+ 20977 4735
= 20976 20978
all 20979
spec 74 9387 2908
spec 20980 51 20981
spec 20975 12692 20982
subst 20896 20904 20897 20972 20983
subst 20896 20897 20853 20902 20984
refl 20893
law 20986
subst 20895 20887 20853 20985 20987
+ 1 20890
= 20891 20989
= 20889 1
* 51 51
* 51 12692
+ 20992 20993
* 51 11945
+ 20992 20995
= 20996 1
+ 51 20993
+ 51 20995
= 20999 302
spec 56 12692 2908
refl 20998
law 21002
subst 21000 20993 12692 21001 21003
+ 1 20995
= 20996 21005
spec 56 51 2908
refl 20994
law 21008
subst 21006 20992 51 21007 21009
subst 20997 20998 20847 21004 21010
* 51 302
+ 20992 55
= 21012 21013
spec 12584 51 12585
spec 21014 12692 21015
subst 20991 20994 20847 21011 21016
refl 20888
law 21018
subst 20990 20886 20847 21017 21019
subst 20892 20893 20854 20988 21020
* 20849 1
+ 55 9425
= 21022 21023
spec 11388 9387 11389
spec 21024 20847 21025
subst 20852 20888 20854 21021 21026
subst 20852 20854 20841 20885 21027
* 20846 473
* 20849 20830
= 21030 21022
= 20830 1
+ 12692 51
+ 1 11945
= 20866 21034
spec 15 12692 2908
spec 21035 51 21036
s 12692
+ 11945 51
= 1 21039
= 21039 1
+ 12692 0
s 21042
+ 11945 0
s 21044
= 21045 193
add0 12692
law 21047
refl 21043
law 21049
subst 21046 21042 12692 21048 21050
addS 12692 0
law 21052
subst 21041 21043 21038 21051 21053
refl 21033
law 21055
subst 21040 21033 21038 21054 21056
= 20830 193
refl 473
law 21059
subst 21058 70 12692 20947 21060
subst 21032 21038 21033 21057 21061
subst 21032 21033 20847 21037 21062
refl 21029
law 21064
subst 21031 473 20847 21063 21065
* 1 20830
= 20843 21067
= 20842 1
+ 9387 51
spec 20900 51 20901
s 9387
+ 2910 51
= 1 21073
= 21073 1
+ 9387 0
s 21076
+ 2910 0
s 21078
= 21079 193
add0 9387
law 21081
refl 21077
law 21083
subst 21080 21076 9387 21082 21084
addS 9387 0
law 21086
subst 21075 21077 21072 21085 21087
refl 21070
law 21089
subst 21074 21070 21072 21088 21090
= 20842 193
refl 478
law 21093
subst 21092 69 9387 9418 21094
subst 21069 21072 21070 21091 21095
subst 21069 21070 20846 21071 21096
refl 479
law 21098
subst 21068 478 20846 21097 21099
subst 20845 21029 20848 21066 21100
subst 20845 20848 20841 21028 21101
subst 20844 479 20841 21102 21099
+ 20840 51
+ 11945 2910
+ 20855 21105
+ 21106 51
= 21107 1
+ 51 20839
+ 20838 21109
+ 20855 302
+ 51 20864
= 21111 21112
* 17 19596
+ 21114 8
+ 21114 1
+ 5 21116
= 21115 21117
all 21118
spec 34 20838 2908
spec 21119 51 21120
spec 21113 20839 21121
+ 20839 51
+ 20838 21123
+ 21105 51
+ 20855 21125
= 21126 20864
= 21125 1
+ 12692 20846
+ 11945 302
= 21130 20881
spec 20873 51 20874
spec 21131 9387 21132
+ 12692 21070
+ 11945 21073
= 21135 20866
refl 21134
law 21137
subst 21136 21070 20846 21071 21138
+ 21105 1
+ 11945 20898
= 21140 21141
+ 4751 5
+ 21143 1
= 21144 20869
all 21145
spec 23 12692 2908
spec 21146 9387 21147
spec 21142 51 21148
subst 21128 21134 21129 21139 21149
subst 21128 21129 21109 21133 21150
refl 21124
law 21152
subst 21127 21123 21109 21151 21153
+ 21106 1
+ 20855 21140
= 21155 21156
+ 21114 5
+ 21158 1
= 21159 21115
all 21160
spec 23 20838 2908
spec 21161 20839 21162
spec 21157 51 21163
subst 21108 21124 21110 21154 21164
subst 21108 21110 20841 21122 21165
s 20840
= 1 21107
+ 20840 0
s 21169
+ 21106 0
s 21171
= 21172 193
add0 20840
law 21174
refl 21170
law 21176
subst 21173 21169 20840 21175 21177
addS 20840 0
law 21179
subst 21108 21170 21167 21178 21180
refl 21104
law 21182
subst 21168 21104 21167 21181 21183
= 20834 193
= 20833 1
* 1 9387
+ 21187 5
+ 1 21188
* 17 21189
* 5 2910
+ 21191 17
+ 5 21192
* 112 21193
= 21194 1
* 17 21188
+ 70 21196
* 112 21192
+ 148 21198
= 21199 1
+ 12692 21196
+ 11945 21198
= 21202 20866
= 21198 1
* 17 21187
+ 21205 69
* 112 21191
+ 21207 419
= 21208 1
+ 20838 69
+ 20855 419
= 21211 20864
refl 21210
law 21213
subst 21212 69 9387 9418 21214
+ 1 419
= 21208 21216
= 21207 1
* 17 9387
* 1 21219
* 5 20229
= 21221 59
= 20229 1
* 9387 17
spec 9427 17 9428
* 69 17
= 20235 4789
refl 21226
law 21228
subst 21227 69 9387 9418 21229
= 1 20235
* 419 1
* 112 70
= 21232 21233
spec 3164 5 3165
spec 21234 17 21235
subst 21231 21226 21219 21236 21229
subst 21223 21226 21224 21230 21237
subst 21223 21224 20837 21225 21238
refl 21220
law 21240
subst 21222 21219 20837 21239 21241
* 12692 9387
spec 20941 9387 20942
* 70 9387
* 148 2910
= 21246 19573
refl 21245
law 21248
subst 21247 70 12692 20947 21249
= 1 21246
spec 4870 9387 20952
subst 21251 21245 21205 21252 21249
subst 21218 21245 21243 21250 21253
subst 21218 21243 21220 21244 21254
subst 21218 21220 20838 21242 21255
refl 21206
law 21257
subst 21217 21205 20838 21256 21258
subst 21209 21210 20853 21215 21259
+ 21191 1
* 112 21261
+ 21207 324
= 21262 21263
spec 19773 21187 19774
spec 21264 5 21265
subst 21204 21206 20853 21260 21266
refl 21201
law 21268
subst 21203 21196 20853 21267 21269
+ 1 21198
= 21199 21271
refl 21197
law 21273
subst 21272 70 12692 20947 21274
subst 21200 21201 20859 21270 21275
spec 19773 1 19774
spec 13022 21188 21277
subst 21195 21197 20859 21276 21278
subst 21195 20859 20840 20876 21279
= 20833 324
= 20832 1
+ 21188 1
+ 21192 5
= 21284 1
+ 21187 13
+ 21191 8
+ 5 21261
= 21287 21288
+ 4730 8
+ 4730 1
+ 5 21291
= 21290 21292
all 21293
spec 34 21187 2908
spec 21294 1 21295
spec 21289 5 21296
+ 21187 8
+ 21191 18
= 21299 21261
refl 21298
law 21301
subst 21300 8 13 19180 21302
+ 21192 1
+ 21191 25
= 21304 21305
+ 4730 5
+ 21307 1
= 21308 21290
all 21309
spec 23 21187 2908
spec 21310 5 21311
spec 21306 1 21312
subst 21285 21298 21286 21303 21313
subst 21285 21286 21189 21297 21314
= 20832 13
= 20831 1
* 5 20847
* 17 20850
= 21319 1
+ 5 21187
spec 18351 21187 18352
* 5 12692
+ 9223 21323
* 17 11945
+ 18994 21325
= 21326 1
+ 5 21323
+ 17 21325
= 21329 25
= 21325 1
* 64 17
spec 12649 17 12650
* 59 17
* 69 112
= 21335 4789
refl 21334
law 21337
subst 21336 59 64 12695 21338
= 1 21335
spec 84 17 12700
subst 21340 21334 21323 21341 21338
subst 21331 21334 21332 21339 21342
subst 21331 21332 21187 21333 21343
refl 21328
law 21345
subst 21330 21323 21187 21344 21346
+ 1 21325
= 21326 21348
refl 21324
law 21350
subst 21349 9223 5 19012 21351
subst 21327 21328 21321 21347 21352
spec 19019 12692 19020
subst 21320 21324 21321 21353 21354
subst 21320 21321 21188 21322 21355
= 20831 70
refl 474
law 21358
subst 21357 473 20847 21063 21359
subst 21317 21318 21188 21356 21360
refl 475
law 21362
subst 21316 474 21188 21361 21363
subst 21282 21283 21189 21315 21364
refl 476
law 21366
subst 21281 475 21189 21365 21367
subst 21186 21190 20840 21280 21368
refl 477
law 21370
subst 21185 476 20840 21369 21371
subst 20835 21167 21104 21184 21372
subst 20835 21104 20841 21166 21373
subst 20835 20841 479 21103 21374
gen 21375
gen 21376
gen 21377
mp 483 20829 21378
intro 21379
* 15749 5
* 16359 1
s 21382
= 21381 21383
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
= 58 435
imp 21391 89
all 21392
spec 17131 193 2908
spec 306 1 2908
mp 306 21394 21395
imp 706 186
imp 16995 21397
spec 20495 17 20496
spec 21398 112 21399
+ 193 5
= 21401 17
spec 492 5 2908
+ 6 17
= 21404 1
+ 51 13
+ 168 5
= 1 21407
= 21407 1
+ 51 17
+ 21410 5
= 21411 1
+ 51 18
= 21413 302
refl 11028
law 21415
subst 21414 8 13 19180 21416
+ 21410 1
+ 51 25
= 21418 21419
spec 11030 5 11031
spec 21420 1 21421
subst 21412 11028 21406 21417 21422
= 21407 13
= 168 1
+ 5 51
spec 18351 51 18352
+ 17 51
= 1 21428
= 21428 1
s 8959
s 8961
= 21432 193
refl 21431
law 21434
subst 21433 8959 5 9218 21435
addS 5 0
law 21437
subst 21430 21431 6 21436 21438
refl 21426
law 21440
subst 21429 21426 6 21439 21441
subst 21425 21426 11026 21427 21442
refl 7
law 21444
subst 21424 6 11026 21443 21445
subst 21409 11027 21406 21423 21446
subst 21408 7 21406 21447 21445
+ 302 5
spec 11030 1 11031
spec 11029 5 21450
= 21404 42
= 6 1
+ 1 51
spec 15 1 2908
spec 14 51 21455
= 1 21426
= 21426 1
+ 1 0
s 21459
= 21431 193
add0 1
law 21462
refl 21460
law 21464
subst 21461 21459 1 21463 21465
addS 1 0
law 21467
subst 21458 21460 193 21466 21468
refl 21454
law 21470
subst 21457 21454 193 21469 21471
subst 21453 21454 302 21456 21472
refl 21401
law 21474
subst 21452 193 302 21473 21475
subst 21405 21449 21406 21451 21476
subst 21405 21406 7 21448 21477
subst 21405 7 17 2908 21478
mp 21402 21403 21479
intro 21480
mp 494 21400 21481
mp 1770 21482 2908
mp 2578 21396 21483
* 17277 5
s 20752
= 21485 21486
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
all 21491
imp 21492 89
* 15749 1
* 15748 15748
* 15748 21495
s 21496
= 21494 21497
imp 21498 89
all 21499
= 302 15748
imp 21501 89
all 21502
imp 21503 89
spec 417 451 2908
spec 10288 435 10289
mp 10278 21506 10291
mp 17178 21507 2908
mp 21504 21505 21508
* 634 761
s 21510
* 21511 5
s 20737
= 21512 21513
imp 21514 89
all 21515
imp 21516 89
imp 21517 89
all 21518
imp 21519 89
* 632 17
* 632 17276
* 21521 21522
+ 21523 5
* 17277 21524
= 21525 21486
imp 21526 89
all 21527
imp 21528 89
* 369 15748
* 13943 21530
+ 21531 1
spec 21518 21532 2908
* 15749 21532
* 16359 21531
s 21535
= 21534 21536
spec 21527 21531 2908
= 21525 1
* 15749 21531
+ 21540 21494
* 17277 21523
+ 21542 21485
= 21543 1
+ 21540 21497
* 17276 17276
* 17276 21546
s 21547
+ 21542 21548
= 21549 1
* 584 21531
s 21551
+ 21540 21552
* 16297 21523
s 21554
+ 21542 21555
= 21556 1
+ 15749 584
* 21558 21531
s 21559
+ 17277 16297
* 21561 21523
s 21562
* 1 21523
s 21564
= 21563 21565
= 1 16388
= 16388 1
+ 369 168
* 21569 583
s 21570
+ 632 369
* 21572 590
s 21573
= 21574 1
+ 15748 584
s 21576
= 1 21561
+ 17277 1
+ 17276 1
s 21580
= 21579 21581
spec 11 15748 2908
spec 21582 584 21583
refl 21558
law 21585
subst 21578 21558 21577 21584 21586
= 21574 193
* 21572 1
+ 642 374
= 21589 21590
+ 634 5
* 21592 1
+ 10420 59
= 21593 21594
all 21595
spec 80 369 2908
spec 21596 168 21597
spec 21591 583 21598
refl 21571
law 21600
subst 21588 21570 21576 21599 21601
subst 21575 21577 21558 21587 21602
s 3173
= 16388 21604
s 1455
= 1 21572
addS 369 17
law 21608
refl 21569
law 21610
subst 21607 21569 21606 21609 21611
= 634 193
+ 632 112
= 1 21614
refl 1455
law 21616
subst 21615 1455 127 2908 21617
refl 632
law 21619
subst 21613 127 1455 21618 21620
subst 19148 21606 21569 21612 21621
refl 16359
law 21623
subst 21605 632 21569 21622 21624
subst 21568 21571 21558 21603 21625
subst 21567 16359 21558 21626 21624
refl 21560
law 21628
subst 21566 21558 16359 21627 21629
+ 21540 21551
s 21631
+ 21542 21554
s 21633
= 21634 193
= 1 21562
* 21561 1
* 17277 1
* 16297 1
+ 21638 21639
= 21637 21640
+ 21511 5
* 21642 1
* 21511 1
+ 21644 59
= 21643 21645
all 21646
spec 80 15749 2908
spec 21647 584 21648
spec 21641 21531 21649
refl 21559
law 21651
subst 21636 21559 21631 21650 21652
refl 21632
law 21654
subst 21635 21631 21559 21653 21655
addS 21540 21551
law 21657
subst 21557 21632 21560 21656 21658
subst 21557 21560 21536 21630 21659
+ 21542 193
= 21549 21661
= 1 21554
= 21554 1
* 168 13943
* 583 21530
* 21665 21666
* 590 21522
* 1 21668
= 21669 21547
* 369 21521
= 1 21671
= 21671 1
* 369 267
* 632 15513
= 21675 642
refl 21674
law 21677
subst 21676 267 583 2908 21678
+ 21191 11945
+ 9387 21680
+ 5 21681
= 1 21675
= 21675 1
+ 5 9387
* 19715 21685
* 19127 19577
= 21687 1
+ 21685 21680
+ 19577 1
+ 17 20898
= 21690 21691
spec 18900 9387 18901
spec 21692 21680 21693
* 51 21685
* 112 21685
+ 21695 21696
* 51 19577
* 127 19577
+ 21698 21699
= 21700 1
+ 21685 21696
+ 19577 21699
= 21703 21690
= 21699 1
+ 11945 21191
+ 1 4751
= 20870 21707
spec 15 11945 2908
spec 21708 21191 21709
* 112 9387
+ 148 21711
* 127 2910
+ 146 21713
= 21714 1
+ 11945 21711
+ 4751 21713
= 21717 20870
= 21713 1
* 5 419
* 17 2126
= 21721 70
refl 21720
law 21723
subst 21722 419 2910 4745 21724
* 11945 17
* 4751 1
* 17 4736
= 21727 21728
spec 4871 112 4872
spec 21729 17 21730
* 148 17
* 146 112
= 21733 4789
refl 21732
law 21735
subst 21734 148 11945 20264 21736
= 1 21733
* 146 1
* 127 70
= 21739 21740
spec 4762 5 4763
spec 21741 17 21742
subst 21738 21732 21711 21743 21736
subst 21719 21732 21726 21737 21744
subst 21719 21726 21720 21731 21745
subst 21719 21720 21191 21725 21746
refl 21716
law 21748
subst 21718 21711 21191 21747 21749
+ 1 21713
= 21714 21751
refl 21712
law 21753
subst 21752 148 11945 20264 21754
subst 21715 21716 21706 21750 21755
* 127 25
+ 146 4736
= 21757 21758
* 435 8
+ 3134 4773
= 21760 21761
all 21762
spec 74 112 2908
spec 21763 5 21764
spec 21759 9387 21765
subst 21705 21712 21706 21756 21766
subst 21705 21706 21680 21710 21767
refl 21702
law 21769
subst 21704 21696 21680 21768 21770
+ 1 21699
= 21700 21772
= 21698 1
* 51 9387
+ 233 21775
+ 11325 20309
= 21777 1
+ 5 21775
+ 17 20309
= 21780 25
spec 56 9387 2908
refl 21779
law 21783
subst 21781 21775 9387 21782 21784
+ 1 20309
= 21777 21786
refl 21776
law 21788
subst 21787 233 5 12750 21789
subst 21778 21779 21685 21785 21790
spec 20329 9387 20330
subst 21774 21776 21685 21791 21792
refl 21697
law 21794
subst 21773 21695 21685 21793 21795
subst 21701 21702 21689 21771 21796
spec 20424 21685 20425
subst 21688 21697 21689 21797 21798
subst 21688 21689 21682 21694 21799
* 19715 267
* 19127 15513
= 21802 20422
= 15513 1
* 21410 5
* 19715 17
= 21806 1
+ 233 69
+ 11325 419
= 21809 1
+ 5 69
+ 17 419
= 21812 25
refl 21811
law 21814
subst 21813 69 9387 9418 21815
= 21809 21216
refl 21808
law 21818
subst 21817 233 5 12750 21819
subst 21810 21811 21685 21816 21820
= 20403 20406
spec 11388 17 11389
spec 21822 5 21823
subst 21807 21808 21685 21821 21824
= 15513 12692
= 369 1
spec 16810 51 16811
= 1 19894
= 19894 1
= 19898 193
add0 17
law 21832
refl 21432
law 21834
subst 21831 8961 17 21833 21835
addS 17 0
law 21837
subst 21830 21432 168 21836 21838
refl 21428
law 21840
subst 21829 21428 168 21839 21841
subst 21827 21428 21410 21828 21842
refl 267
law 21844
subst 21826 168 21410 21843 21845
subst 21804 21805 21685 21825 21846
refl 21801
law 21848
subst 21803 267 21685 21847 21849
* 1 15513
= 21675 21851
subst 21852 369 19715 19911 21678
subst 21684 21801 21686 21850 21853
subst 21684 21686 21682 21800 21854
subst 21683 21674 21682 21855 21678
+ 5 11945
* 21410 21857
+ 17 4751
* 19715 21859
= 21860 1
+ 9387 21191
+ 21857 21862
+ 2910 4730
+ 21859 21864
= 21865 1
+ 11945 21862
+ 5 21867
+ 4751 21864
+ 17 21869
= 21870 25
= 21869 1
+ 9387 21706
+ 4751 4730
+ 2910 21874
= 21875 20898
refl 21873
law 21877
subst 21876 21706 21680 21710 21878
+ 4751 20898
+ 2910 20870
= 21880 21881
+ 4753 8
+ 4753 1
+ 5 21884
= 21883 21885
all 21886
spec 34 11945 2908
spec 21887 9387 21888
spec 21882 21191 21889
subst 21872 21873 21681 21879 21890
refl 21868
law 21892
subst 21871 21867 21681 21891 21893
+ 21859 1
+ 17 20870
= 21895 21896
spec 18900 11945 18901
spec 21897 21862 21898
subst 21866 21868 21682 21894 21899
* 51 21857
* 17 21857
+ 21901 21902
* 51 21859
* 112 21859
+ 21904 21905
= 21906 1
+ 21857 21902
+ 21859 21905
= 21909 21895
= 21905 1
+ 69 21325
+ 419 4752
= 21913 1
+ 9387 21325
+ 2910 4752
= 21916 20898
= 4752 1
* 9387 112
spec 9427 112 9428
= 3221 4742
refl 21335
law 21922
subst 21921 69 9387 9418 21923
= 1 3221
spec 21234 112 21235
subst 21925 21335 21325 21926 21923
subst 21918 21335 21919 21924 21927
subst 21918 21919 21191 21920 21928
refl 21915
law 21930
subst 21917 21325 21191 21929 21931
+ 1 4752
= 21913 21933
refl 21912
law 21935
subst 21934 69 9387 9418 21936
subst 21914 21915 21862 21932 21937
* 112 25
+ 419 324
= 21939 21940
spec 19773 5 19774
spec 21941 11945 21942
subst 21911 21912 21862 21938 21943
refl 21908
law 21945
subst 21910 21902 21862 21944 21946
+ 1 21905
= 21906 21948
= 21904 1
+ 233 20995
* 51 4751
+ 11325 21952
= 21953 1
+ 5 20995
+ 17 21952
= 21956 25
spec 56 11945 2908
refl 21955
law 21959
subst 21957 20995 11945 21958 21960
+ 1 21952
= 21953 21962
refl 21951
law 21964
subst 21963 233 5 12750 21965
subst 21954 21955 21857 21961 21966
spec 20329 11945 20330
subst 21950 21951 21857 21967 21968
refl 21903
law 21970
subst 21949 21901 21857 21969 21971
subst 21907 21908 21863 21947 21972
spec 21822 21857 21823
subst 21861 21903 21863 21973 21974
subst 21861 21863 21682 21900 21975
* 21410 13943
* 19715 21521
= 21978 20403
= 21521 1
* 19715 5
* 19127 17
= 21982 1
+ 233 148
+ 11325 146
= 21985 1
+ 5 148
+ 17 146
= 21988 25
refl 21987
law 21990
subst 21989 148 11945 20264 21991
+ 1 146
= 21985 21993
refl 21984
law 21995
subst 21994 233 5 12750 21996
subst 21986 21987 21857 21992 21997
spec 20424 5 20425
subst 21983 21984 21857 21998 21999
= 21521 12692
refl 13943
law 22002
subst 22001 369 19715 19911 22003
subst 21980 21981 21857 22000 22004
refl 21977
law 22006
subst 21979 13943 21857 22005 22007
* 1 21521
= 21671 22009
refl 21665
law 22011
subst 22010 168 21410 21843 22012
subst 21673 21977 21858 22008 22013
subst 21673 21858 21682 21976 22014
subst 21673 21682 21674 21856 22015
subst 21673 21674 15748 21679 22016
subst 21672 21665 15748 22017 22012
* 17276 1
= 22019 21547
= 1 21668
= 21668 1
* 583 369
* 22023 15748
* 590 632
* 22025 17276
* 1 17276
= 22026 22027
spec 3174 369 3175
refl 22024
law 22030
subst 22028 22023 15748 22029 22031
= 1 22026
* 22025 1
* 590 642
= 22034 22035
spec 3188 369 3189
spec 22036 15748 22037
subst 22033 22024 21666 22038 22031
subst 22022 22024 21495 22032 22039
refl 21666
law 22041
subst 22021 21666 21495 22040 22042
refl 21496
law 22044
subst 22020 21495 21666 22043 22045
subst 21670 15748 21665 22018 22046
* 21521 1
* 16297 22048
* 21671 3158
= 22049 22050
* 16343 59
* 639 3196
= 22052 22053
all 22054
* 11303 59
* 1376 70
= 22056 22057
all 22058
all 22059
spec 425 168 2908
spec 22060 583 22061
spec 22055 13943 22062
spec 22051 21530 22063
subst 21664 21667 21496 22047 22064
refl 21551
law 22066
subst 21663 21551 21496 22065 22067
refl 21545
law 22069
subst 21662 21496 21551 22068 22070
subst 21550 21553 21536 21660 22071
+ 21542 1
= 21543 22073
refl 21541
law 22075
subst 22074 21494 21497 2908 22076
subst 21544 21545 21536 22072 22077
+ 21523 1
* 17277 22079
+ 21542 21638
= 22080 22081
* 21511 8
+ 21512 21644
= 22083 22084
all 22085
spec 74 15749 2908
spec 22086 21531 22087
spec 22082 1 22088
subst 21539 21541 21536 22078 22089
mp 21537 21538 22090
intro 22091
mp 21529 21533 22092
intro 22093
mp 21520 2908 22094
intro 22095
gen 22096
mp 21500 21509 22097
intro 22098
dne 22099
mp 21493 2908 22100
intro 22101
gen 22102
mp 21393 21484 22103
intro 22104
dne 22105
mp 21390 2908 22106
intro 22107
gen 22108
mp 449 2908 22109
intro 22110
dne 22111
intro 22112
intro 22113
intro 22114
intro 22115
gen 22116
gen 22117
gen 22118
gen 22119
mp 472 21380 22120
intro 22121
* 2126 69
= 22123 1
* 112 83
* 112 69
* 127 22126
= 22127 1
* 112 12648
* 146 148
= 1 22130
spec 21741 70 21742
refl 421
law 22133
subst 22131 421 22129 22132 22134
= 22127 4736
= 22126 1
* 17 148
= 1 22138
= 22138 1
= 22138 70
refl 12648
law 22142
subst 22141 70 12692 20947 22143
subst 22140 21323 21187 21344 22144
subst 22139 12648 21187 22145 22143
* 17 64
= 21711 1
* 1 69
= 21720 59
refl 22149
law 22151
subst 22150 69 9387 9418 22152
* 12692 5
spec 20941 5 20942
* 70 5
= 21732 12692
refl 22156
law 22158
subst 22157 70 12692 20947 22159
= 1 21732
spec 4870 5 20952
subst 22161 22156 22147 22162 22159
subst 22148 22156 22154 22160 22163
subst 22148 22154 22149 22155 22164
subst 22148 22149 21187 22153 22165
= 22126 324
refl 83
law 22168
subst 22167 59 64 12695 22169
subst 22137 22147 21187 22166 22170
subst 22137 21187 12648 22146 22171
refl 22125
law 22173
subst 22136 83 12648 22172 22174
subst 22128 22129 421 22135 22175
spec 4758 59 4764
subst 22124 22125 421 22176 22177
gen 22178
gen 22179
gen 22180
gen 22181
mp 426 22122 22182
intro 22183
spec 408 1 2908
mp 315 22185 2908
* 17 20836
s 22187
= 1403 22188
imp 22189 89
all 22190
imp 22191 89
s 59
* 6 22193
= 22194 412
spec 22190 22193 2908
s 64
* 193 22197
* 1 1
* 1 22199
s 22200
= 22198 22201
subst 3087 5 193 2908 3089
* 6 5
s 22204
* 15985 22205
= 22206 1
+ 22199 22200
+ 22199 22208
+ 22199 22209
+ 1 22210
+ 1 22211
+ 1 22212
+ 51 22213
+ 51 22214
* 193 193
* 193 22216
s 22217
* 6 6
* 6 22219
s 22220
= 1 22221
= 22221 1
+ 22214 51
+ 410 411
+ 410 22225
+ 410 22226
+ 5 22227
+ 5 22228
+ 5 22229
+ 51 22230
+ 22231 51
= 22232 1
+ 22213 51
+ 51 22234
+ 22230 51
+ 51 22236
= 22237 302
= 22236 1
+ 51 22212
+ 1 22240
spec 20359 22212 20361
+ 22212 51
+ 1 22243
+ 22229 51
+ 5 22245
= 22246 8
= 22245 1
+ 51 22211
+ 1 22249
spec 20359 22211 20361
+ 22211 51
+ 1 22252
+ 22228 51
+ 5 22254
= 22255 8
= 22254 1
+ 51 22210
+ 1 22258
spec 20359 22210 20361
+ 22210 51
+ 1 22261
+ 22227 51
+ 5 22263
= 22264 8
= 22263 1
+ 51 22209
+ 22199 22267
+ 410 302
+ 410 1
+ 51 22270
= 22269 22271
+ 20836 8
+ 20836 1
+ 5 22274
= 22273 22275
all 22276
spec 34 22199 2908
spec 22277 51 22278
spec 22272 22209 22279
+ 22209 51
+ 22199 22281
+ 22226 51
+ 410 22283
= 22284 22270
= 22283 1
+ 51 22208
+ 22199 22287
spec 22272 22208 22279
+ 22208 51
+ 22199 22290
+ 22225 51
+ 410 22292
= 22293 22270
= 22292 1
+ 51 22200
+ 22199 22296
spec 22272 22200 22279
+ 22200 51
+ 22199 22299
+ 411 51
+ 410 22301
= 22302 22270
+ 411 1
+ 1 411
= 22304 22305
spec 15 22200 2908
spec 22306 51 22307
refl 22300
law 22309
subst 22303 22299 22296 22308 22310
+ 22225 1
+ 410 22304
= 22312 22313
+ 20836 5
+ 22315 1
= 22316 22273
all 22317
spec 23 22199 2908
spec 22318 22200 22319
spec 22314 51 22320
subst 22295 22300 22297 22311 22321
subst 22295 22297 22287 22298 22322
refl 22291
law 22324
subst 22294 22290 22287 22323 22325
+ 22226 1
+ 410 22312
= 22327 22328
spec 22318 22208 22319
spec 22329 51 22330
subst 22286 22291 22288 22326 22331
subst 22286 22288 22267 22289 22332
refl 22282
law 22334
subst 22285 22281 22267 22333 22335
+ 22227 1
+ 410 22327
= 22337 22338
spec 22318 22209 22319
spec 22339 51 22340
subst 22266 22282 22268 22336 22341
subst 22266 22268 22258 22280 22342
refl 22262
law 22344
subst 22265 22261 22258 22343 22345
+ 22228 1
+ 5 22337
= 22347 22348
spec 22 22210 18941
spec 22349 51 22350
subst 22257 22262 22259 22346 22351
subst 22257 22259 22249 22260 22352
refl 22253
law 22354
subst 22256 22252 22249 22353 22355
+ 22229 1
+ 5 22347
= 22357 22358
spec 22 22211 18941
spec 22359 51 22360
subst 22248 22253 22250 22356 22361
subst 22248 22250 22240 22251 22362
refl 22244
law 22364
subst 22247 22243 22240 22363 22365
+ 22230 1
+ 5 22357
= 22367 22368
spec 22 22212 18941
spec 22369 51 22370
subst 22239 22244 22241 22366 22371
subst 22239 22241 22214 22242 22372
refl 22235
law 22374
subst 22238 22234 22214 22373 22375
+ 22231 1
+ 51 22367
= 22377 22378
spec 11030 22213 11031
spec 22379 51 22380
subst 22233 22235 22215 22376 22381
s 22214
= 1 22232
+ 22214 0
s 22385
+ 22231 0
s 22387
= 22388 193
add0 22214
law 22390
refl 22386
law 22392
subst 22389 22385 22214 22391 22393
addS 22214 0
law 22395
subst 22233 22386 22383 22394 22396
refl 22224
law 22398
subst 22384 22224 22383 22397 22399
= 22221 193
= 22220 1
+ 1 22199
+ 1 22403
+ 51 22404
* 302 22405
+ 5 410
+ 5 22407
+ 51 22408
* 11026 22409
= 22410 1
+ 1 22209
+ 22405 22412
+ 5 22226
+ 22409 22414
= 22415 1
+ 22404 22412
+ 51 22417
+ 22408 22414
+ 51 22419
= 22420 302
= 22419 1
+ 22403 22412
+ 1 22423
+ 22407 22414
+ 5 22425
= 22426 8
= 22425 1
+ 22199 22412
+ 1 22429
+ 410 22414
+ 5 22431
= 22432 8
+ 410 8
+ 5 22270
= 22434 22435
spec 22277 1 22278
spec 22436 22209 22437
refl 22430
law 22439
subst 22433 22429 22211 22438 22440
+ 22407 1
= 22442 22435
spec 22 22199 18941
spec 22443 22412 22444
subst 22428 22430 22212 22441 22445
refl 22424
law 22447
subst 22427 22423 22212 22446 22448
+ 22408 1
+ 5 22442
= 22450 22451
spec 22 22403 18941
spec 22452 22412 22453
subst 22422 22424 22213 22449 22454
refl 22418
law 22456
subst 22421 22417 22213 22455 22457
+ 22409 1
+ 51 22450
= 22459 22460
spec 11030 22404 11031
spec 22461 22412 22462
subst 22416 22418 22214 22458 22463
* 51 22405
* 1 22405
+ 22465 22466
* 51 22409
* 5 22409
+ 22468 22469
= 22470 1
+ 22405 22466
+ 22409 22469
= 22473 22459
= 22469 1
* 1 22404
+ 52 22476
* 5 22408
+ 9223 22478
= 22479 1
+ 1 22476
+ 5 22478
= 22482 8
= 22478 1
* 1 22403
+ 22199 22485
* 5 22407
+ 410 22487
= 22488 22270
* 5 8
+ 410 59
= 22490 22491
spec 73 1 19040
spec 22492 22199 22493
refl 22486
law 22495
subst 22489 22485 22208 22494 22496
spec 22492 22403 22493
subst 22484 22486 22209 22497 22498
refl 22481
law 22500
subst 22483 22476 22209 22499 22501
+ 1 22478
= 22479 22503
refl 22477
law 22505
subst 22504 52 1 9226 22506
subst 22480 22481 22412 22502 22507
spec 19054 22404 19055
subst 22475 22477 22412 22508 22509
refl 22472
law 22511
subst 22474 22466 22412 22510 22512
+ 1 22469
= 22470 22514
= 22468 1
* 51 22404
+ 20992 22517
* 51 22408
+ 20992 22519
= 22520 1
+ 51 22517
+ 51 22519
= 22523 302
= 22519 1
* 51 22403
+ 55 22526
* 51 22407
+ 233 22528
= 22529 1
+ 1 22526
+ 5 22528
= 22532 8
= 22528 1
* 51 22199
+ 55 22535
* 51 410
+ 233 22537
= 22538 1
+ 1 22535
+ 5 22537
= 22541 8
spec 56 22199 2908
refl 22540
law 22544
subst 22542 22535 22199 22543 22545
+ 1 22537
= 22538 22547
refl 22536
law 22549
subst 22548 55 1 13041 22550
subst 22539 22540 22403 22546 22551
spec 12584 1 12585
spec 12583 22199 22553
subst 22534 22536 22403 22552 22554
refl 22531
law 22556
subst 22533 22526 22403 22555 22557
+ 1 22528
= 22529 22559
refl 22527
law 22561
subst 22560 55 1 13041 22562
subst 22530 22531 22404 22558 22563
spec 12583 22403 22553
subst 22525 22527 22404 22564 22565
refl 22522
law 22567
subst 22524 22517 22404 22566 22568
+ 1 22519
= 22520 22570
refl 22518
law 22572
subst 22571 20992 51 21007 22573
subst 22521 22522 22405 22569 22574
spec 21014 22404 21015
subst 22516 22518 22405 22575 22576
refl 22467
law 22578
subst 22515 22465 22405 22577 22579
subst 22471 22472 22413 22513 22580
spec 11388 1 11389
spec 11387 22405 22582
subst 22411 22467 22413 22581 22583
subst 22411 22413 22214 22464 22584
* 302 22216
* 11026 22219
= 22587 11385
= 22219 1
* 302 302
* 11026 11026
= 22591 1
+ 302 22403
spec 11029 22403 21450
* 1 302
+ 21012 22595
* 51 11026
* 5 11026
+ 22597 22598
= 22599 1
+ 302 22595
+ 11026 22598
= 22602 11027
= 22598 1
+ 52 22199
+ 9223 410
+ 1 410
= 22606 22607
refl 22605
law 22609
subst 22608 52 1 9226 22610
spec 19054 1 19055
subst 22604 22605 22403 22611 22612
refl 22601
law 22614
subst 22603 22595 22403 22613 22615
+ 1 22598
= 22599 22617
= 22597 1
+ 20992 233
= 22620 1
+ 51 55
+ 51 233
= 22623 302
refl 22622
law 22625
subst 22624 55 1 13041 22626
+ 1 233
= 22620 22628
refl 21013
law 22630
subst 22629 20992 51 21007 22631
subst 22621 22622 302 22627 22632
spec 21014 1 21015
subst 22619 21013 302 22633 22634
refl 22596
law 22636
subst 22618 21012 302 22635 22637
subst 22600 22601 22593 22616 22638
spec 11387 302 22582
subst 22592 22596 22593 22639 22640
subst 22592 22593 22405 22594 22641
* 302 193
* 11026 6
= 22644 11385
refl 22643
law 22646
subst 22645 193 302 21473 22647
* 1 6
= 22219 22649
refl 22216
law 22651
subst 22650 193 302 21473 22652
subst 22589 22643 22590 22648 22653
subst 22589 22590 22405 22642 22654
refl 22586
law 22656
subst 22588 22216 22405 22655 22657
* 1 22219
= 22220 22659
refl 22217
law 22661
subst 22660 193 302 21473 22662
subst 22402 22586 22406 22658 22663
subst 22402 22406 22214 22585 22664
refl 22218
law 22666
subst 22401 22217 22214 22665 22667
subst 22223 22383 22224 22400 22668
subst 22223 22224 22215 22382 22669
subst 22222 22218 22215 22670 22667
+ 51 302
+ 51 22403
* 22672 22673
+ 51 11026
+ 51 22407
* 22675 22676
= 22677 1
+ 1 22412
+ 51 22679
+ 22673 22680
+ 5 22414
+ 51 22682
+ 22676 22683
= 22684 1
+ 22403 22680
+ 51 22686
+ 22407 22683
+ 51 22688
= 22689 302
= 22688 1
+ 22199 22680
+ 1 22692
+ 410 22683
+ 5 22694
= 22695 8
= 22694 1
+ 22199 22679
+ 51 22698
+ 410 22682
+ 51 22700
= 22701 302
= 22700 1
spec 22436 22412 22437
subst 22703 22430 22212 22441 22704
refl 22699
law 22706
subst 22702 22698 22212 22705 22707
spec 22272 22679 22279
subst 22697 22699 22240 22708 22709
refl 22693
law 22711
subst 22696 22692 22240 22710 22712
spec 22443 22680 22444
subst 22691 22693 22241 22713 22714
subst 22691 22241 22214 22242 22715
refl 22687
law 22717
subst 22690 22686 22214 22716 22718
+ 22676 1
+ 51 22442
= 22720 22721
spec 11030 22403 11031
spec 22722 22680 22723
subst 22685 22687 22215 22719 22724
* 51 22673
* 302 22673
+ 22726 22727
* 51 22676
* 11026 22676
+ 22729 22730
= 22731 1
+ 22673 22727
+ 22676 22730
= 22734 22720
= 22730 1
+ 1 22208
+ 22673 22737
+ 5 22225
+ 22676 22739
= 22740 1
+ 22403 22737
+ 51 22742
+ 22407 22739
+ 51 22744
= 22745 302
= 22744 1
+ 22199 22737
+ 1 22748
+ 410 22739
+ 5 22750
= 22751 8
spec 22436 22208 22437
refl 22749
law 22754
subst 22752 22748 22412 22753 22755
spec 22443 22737 22444
subst 22747 22749 22679 22756 22757
refl 22743
law 22759
subst 22746 22742 22679 22758 22760
spec 22722 22737 22723
subst 22741 22743 22680 22761 22762
* 1 22673
+ 22726 22764
* 5 22676
+ 22729 22766
= 22767 1
+ 22673 22764
+ 22676 22766
= 22770 22720
= 22766 1
+ 52 22485
+ 9223 22487
= 22774 1
+ 1 22485
+ 5 22487
= 22777 8
refl 22776
law 22779
subst 22778 22485 22208 22494 22780
+ 1 22487
= 22774 22782
refl 22773
law 22784
subst 22783 52 1 9226 22785
subst 22775 22776 22737 22781 22786
spec 19054 22403 19055
subst 22772 22773 22737 22787 22788
refl 22769
law 22790
subst 22771 22764 22737 22789 22791
+ 1 22766
= 22767 22793
= 22729 1
+ 20992 22526
+ 20992 22528
= 22797 1
+ 51 22526
+ 51 22528
= 22800 302
refl 22799
law 22802
subst 22801 22526 22403 22555 22803
= 22797 22559
refl 22796
law 22806
subst 22805 20992 51 21007 22807
subst 22798 22799 22673 22804 22808
spec 21014 22403 21015
subst 22795 22796 22673 22809 22810
refl 22765
law 22812
subst 22794 22726 22673 22811 22813
subst 22768 22769 22738 22792 22814
spec 11387 22673 22582
subst 22736 22765 22738 22815 22816
subst 22736 22738 22680 22763 22817
refl 22733
law 22819
subst 22735 22727 22680 22818 22820
+ 1 22730
= 22731 22822
refl 22728
law 22824
subst 22823 22726 22673 22811 22825
subst 22732 22733 22681 22821 22826
* 22675 1
+ 55 11385
= 22828 22829
spec 11388 302 11389
spec 22830 22673 22831
subst 22678 22728 22681 22827 22832
subst 22678 22681 22215 22725 22833
* 193 1
s 22835
* 22672 22836
* 22675 22205
= 22838 22828
= 22205 1
+ 22403 51
+ 22407 51
= 22842 1
+ 51 22199
+ 1 22844
spec 20359 22199 20361
+ 22199 51
+ 1 22847
+ 410 51
+ 5 22849
= 22850 8
= 22270 22607
spec 15 22199 2908
spec 22852 51 22853
refl 22848
law 22855
subst 22851 22847 22844 22854 22856
spec 22443 51 22444
subst 22843 22848 22845 22857 22858
subst 22843 22845 22673 22846 22859
s 22403
= 1 22842
+ 22403 0
s 22863
+ 22407 0
s 22865
= 22866 193
add0 22403
law 22868
refl 22864
law 22870
subst 22867 22863 22403 22869 22871
addS 22403 0
law 22873
subst 22843 22864 22861 22872 22874
refl 22841
law 22876
subst 22862 22841 22861 22875 22877
= 22205 193
= 22204 1
* 302 1
* 11026 5
= 22882 1
+ 55 22199
+ 233 410
= 22885 22607
refl 22884
law 22887
subst 22886 55 1 13041 22888
spec 11387 1 22582
subst 22883 22884 22403 22889 22890
= 22204 64
refl 22835
law 22893
subst 22892 193 302 21473 22894
subst 22880 22881 22403 22891 22895
refl 22836
law 22897
subst 22879 22835 22403 22896 22898
subst 22840 22861 22841 22878 22899
subst 22840 22841 22673 22860 22900
refl 22837
law 22902
subst 22839 22836 22673 22901 22903
* 1 22205
= 22206 22905
s 193
= 15985 1
+ 302 51
+ 11026 51
= 22910 1
+ 51 21454
+ 51 21426
= 22913 302
refl 22912
law 22915
subst 22914 21454 302 21456 22916
spec 11029 51 21450
subst 22911 22912 22672 22917 22918
s 302
= 1 22910
+ 302 0
s 22922
+ 11026 0
s 22924
= 22925 193
add0 302
law 22927
refl 22923
law 22929
subst 22926 22922 302 22928 22930
addS 302 0
law 22932
subst 22911 22923 22920 22931 22933
refl 22909
law 22935
subst 22921 22909 22920 22934 22936
= 15985 193
refl 22907
law 22939
subst 22938 193 302 21473 22940
subst 22908 22920 22909 22937 22941
subst 22908 22909 22672 22919 22942
* 22907 22836
refl 22944
law 22945
subst 22906 22907 22672 22943 22946
subst 22207 22837 22674 22904 22947
subst 22207 22674 22215 22834 22948
subst 22207 22215 22218 22671 22949
subst 22202 193 5 22203 22950
mp 22195 22196 22951
intro 22952
mp 22192 2908 22953
intro 22954
gen 22955
mp 196 22186 22956
intro 22957
dne 22958
intro 22959
gen 22960
mp 418 22184 22961
intro 22962
spec 3031 1 3032
mp 315 22964 2908
mp 3029 22965 7018
intro 22966
mp 192 7030 22967
intro 22968
gen 22969
mp 409 22963 22970
intro 22971
imp 396 89
all 22973
= 17645 17
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
imp 687 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
* 193 5
spec 386 22985 2908
spec 22984 17 22986
imp 695 89
all 22988
imp 22989 89
spec 22988 1 2908
imp 17652 695
* 452 1
+ 22993 5
= 22994 583
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
imp 15478 22999
imp 23000 89
imp 23001 15487
all 23002
= 389 590
imp 23004 89
all 23005
imp 23006 89
imp 23007 89
imp 257 23008
imp 23009 89
= 590 259
imp 23011 89
all 23012
imp 23013 89
imp 23014 89
imp 257 23015
imp 23016 89
imp 23010 23017
all 23018
all 23019
spec 400 112 2908
spec 23020 17 23021
spec 23003 5 23022
spec 22992 1 23023
mp 396 23024 2908
mp 266 22991 23025
intro 23026
mp 22990 2908 23027
intro 23028
gen 23029
mp 22974 22987 23030
intro 23031
dne 23032
gen 23033
gen 23034
gen 23035
mp 407 22972 23036
intro 23037
mp 395 2908 17791
intro 23039
dne 23040
mp 257 2908 23041
mp 393 2908 2908
intro 23043
intro 23044
mp 395 2908 23045
intro 23046
dne 23047
spec 535 1 2908
= 1 17804
subst 23050 389 127 2908 17812
subst 13906 389 259 17813 23051
mp 260 23049 23052
intro 23053
mp 537 2908 23054
intro 23055
gen 23056
mp 392 23048 23057
intro 23058
dne 23059
mp 263 23042 23060
intro 23061
intro 23062
gen 23063
gen 23064
gen 23065
gen 23066
mp 401 23038 23067
intro 23068
= 375 168
imp 23070 89
all 23071
imp 23072 89
imp 23073 89
imp 373 23074
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
imp 385 23079
all 23080
= 7 168
imp 23082 89
all 23083
imp 23084 89
+ 1403 5
= 23086 0
imp 23087 89
all 23088
imp 23089 89
imp 23090 89
imp 23085 23091
imp 23092 89
imp 23093 89
all 23094
imp 23095 89
ind 385
+ 58 0
= 23098 0
imp 23099 89
all 23100
imp 23101 89
imp 23102 89
imp 306 23103
imp 23104 89
spec 23094 0 2908
mp 306 2908 21395
* 193 0
+ 23108 0
= 23109 0
spec 23100 0 2908
* 6 0
+ 23112 0
= 23113 1
mul0 193
law 23115
add0 23108
law 23117
subst 23114 23108 0 23116 23118
mp 23110 23111 23119
intro 23120
mp 23102 23107 23121
intro 23122
mp 23105 23106 23123
intro 23124
mp 23096 23097 23125
+ 642 5
= 23127 369
imp 23128 89
all 23129
imp 23130 89
imp 23131 89
imp 8753 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
mp 379 2908 2908
intro 23138
intro 23139
mp 381 2908 23140
intro 23141
dne 23142
+ 10420 5
= 23144 632
imp 23145 89
all 23146
imp 23147 89
imp 23148 89
imp 20600 23149
imp 23150 89
imp 23151 89
all 23152
imp 23153 89
= 6 369
imp 23155 89
= 7759 632
imp 23157 89
all 23158
imp 23159 89
+ 642 168
= 23161 369
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
imp 23160 23166
imp 23167 89
spec 23152 6 2908
imp 21425 89
imp 23170 7795
imp 14524 23171
spec 210 6 2908
spec 23172 369 23173
mp 17012 23174 2908
mp 23156 23175 2908
mp 23160 2908 23176
+ 374 6
= 23178 168
spec 23163 1 2908
+ 639 168
= 23181 1
s 375
s 17834
= 23184 193
refl 23183
law 23186
subst 23185 375 17 2908 23187
addS 374 5
law 23189
subst 23182 23183 168 23188 23190
mp 23179 23180 23191
intro 23192
mp 23165 23177 23193
intro 23194
mp 23168 23169 23195
intro 23196
mp 23154 2908 23197
intro 23198
+ 642 0
= 23200 369
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
imp 10282 23205
imp 23206 89
spec 23152 0 2908
spec 306 112 2908
mp 10282 2908 23209
* 369 193
+ 23211 0
= 23212 168
spec 23202 193 2908
+ 18237 0
= 23215 1
+ 374 369
= 18082 1
+ 64 1
+ 64 168
= 23219 23220
= 1 632
= 1 168
refl 6
law 23224
subst 23223 6 369 2908 23225
refl 369
law 23227
subst 23222 369 6 23226 23228
+ 58 6
refl 23230
law 23231
subst 23221 6 369 23229 23232
subst 23218 23178 168 23191 23233
mulS 369 1
law 23235
add0 23211
law 23237
subst 23216 23211 23217 23236 23238
subst 23216 23217 168 23234 23239
mp 23213 23214 23240
intro 23241
mp 23204 23210 23242
intro 23243
mp 23207 23208 23244
intro 23245
mp 23154 2908 23246
intro 23247
mp 23156 23199 23248
intro 23249
dne 23250
mp 23154 2908 23251
intro 23252
gen 23253
mp 378 23143 23254
intro 23255
dne 23256
intro 23257
mp 381 2908 17973
intro 23259
dne 23260
mp 373 23258 23261
mp 23137 2908 23262
intro 23263
gen 23264
mp 384 2908 23265
intro 23266
dne 23267
intro 23268
gen 23269
mp 23081 23126 23270
gen 23271
mp 387 23069 23272
intro 23273
imp 7800 354
imp 315 23275
all 23276
imp 23277 358
imp 23278 89
imp 23279 89
imp 315 23280
imp 23281 89
imp 23282 89
all 23283
imp 23284 89
imp 366 23285
all 23286
imp 6948 354
imp 315 23288
all 23289
imp 23290 200
imp 23291 89
imp 23292 89
imp 315 23293
imp 23294 89
imp 23295 89
all 23296
imp 23297 89
ind 366
= 59 168
imp 23300 89
all 23301
imp 23302 89
imp 6948 23303
imp 315 23304
all 23305
imp 102 89
imp 23306 23307
imp 23308 89
imp 23309 89
imp 306 23310
imp 23311 89
spec 23296 193 2908
= 302 0
imp 23314 89
all 23315
imp 23316 89
spec 181 0 2908
imp 108 315
imp 311 23319
all 23320
spec 125 51 2908
spec 23321 1 23322
spec 23320 0 23323
mp 315 23324 2908
mp 6948 23325 2908
mp 23317 23318 23326
intro 23327
dne 23328
intro 23329
intro 23330
gen 23331
mp 23306 2908 23332
mp 102 23333 17627
intro 23334
mp 23309 23107 23335
intro 23336
mp 23312 23313 23337
intro 23338
mp 23298 23299 23339
= 8 632
imp 23341 89
all 23342
imp 23343 89
imp 23344 354
imp 315 23345
all 23346
imp 706 89
imp 23347 23348
imp 23349 89
imp 23350 89
imp 315 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
* 5 168
= 302 23357
imp 23358 89
all 23359
imp 23360 89
* 17 369
= 59 23362
imp 23363 89
all 23364
imp 23365 89
imp 7800 23366
imp 315 23367
all 23368
= 113 23357
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
imp 23369 23374
imp 23375 89
imp 23376 89
imp 23361 23377
imp 23378 89
spec 23354 22649 2908
= 302 168
imp 23381 89
all 23382
imp 23383 89
spec 322 1 2908
spec 321 6 23385
mp 315 23386 2908
spec 306 5 2908
mp 23384 23387 23388
mp 23361 2908 23389
imp 23223 89
= 70 112
imp 23392 89
all 23393
imp 23394 89
= 70 148
imp 23396 89
all 23397
imp 23398 89
imp 23395 23399
spec 335 1 2908
spec 334 5 23401
spec 23400 168 23402
imp 434 487
imp 315 23404
spec 23405 1 2908
mp 315 23406 2908
spec 337 17 20718
spec 209 168 18325
mp 7800 23409 2908
mp 23391 23410 2908
mp 373 23408 23411
mp 350 23407 23412
mp 354 23403 23413
mp 23366 2908 23414
intro 23415
= 64 23357
spec 23364 5 2908
= 12692 23362
subst 7015 1 168 2908 7017
* 1 369
= 374 23421
spec 66 168 2908
spec 23422 5 23423
subst 23419 168 1 23420 23424
mp 23417 23418 23425
intro 23426
mp 23366 2908 23427
intro 23428
mp 23391 23416 23429
intro 23430
dne 23431
intro 23432
intro 23433
gen 23434
mp 23369 2908 23435
= 8 23357
imp 23437 89
all 23438
imp 23439 89
spec 16802 1 16803
spec 18480 22649 23441
mp 121 23442 2908
spec 345 1 2908
spec 344 6 23444
mp 23384 23445 23388
mp 23440 23443 23446
mp 23373 23436 23447
intro 23448
mp 23376 23390 23449
intro 23450
mp 23379 23380 23451
intro 23452
intro 23453
mp 121 2908 2908
intro 23455
intro 23456
mp 359 2908 23457
intro 23458
dne 23459
mp 121 23454 23460
intro 23461
mp 357 2908 2908
intro 23463
intro 23464
mp 359 2908 23465
intro 23466
dne 23467
mp 357 23462 23468
intro 23469
mp 360 2908 2908
intro 23471
intro 23472
mp 362 2908 23473
intro 23474
dne 23475
mp 360 23470 23476
intro 23477
mp 362 2908 16973
intro 23479
dne 23480
mp 315 23478 23481
intro 23482
mp 363 23483 2908
mp 23356 2908 23484
intro 23485
gen 23486
mp 365 2908 23487
intro 23488
dne 23489
intro 23490
gen 23491
mp 23287 23340 23492
gen 23493
mp 368 23274 23494
intro 23495
+ 18994 1
= 23497 69
imp 23498 89
all 23499
imp 23500 89
= 25 18994
imp 23502 89
all 23503
imp 23504 89
= 113 19760
imp 23506 89
all 23507
imp 23508 89
+ 19760 1
= 23510 5
imp 23511 89
all 23512
imp 23513 89
imp 23514 121
imp 23509 23515
spec 18481 9223 18482
spec 23516 59 23517
= 5 9223
spec 18332 9223 18333
= 1 18994
refl 9223
law 23522
subst 23521 9223 5 19012 23523
mp 23519 23520 23524
mp 23505 23518 23525
= 23510 148
imp 23527 89
all 23528
imp 23529 89
imp 315 23530
imp 8492 23531
= 147 2909
imp 23533 89
all 23534
imp 23535 89
imp 108 23536
imp 8548 23537
all 23538
= 2459 112
imp 23540 89
all 23541
imp 23542 89
+ 2912 1
= 23544 148
imp 23545 89
all 23546
imp 23547 89
imp 108 23548
imp 23543 23549
all 23550
all 23551
spec 157 5 2908
spec 23552 5 23553
spec 23539 51 23554
spec 23532 1 23555
mp 8931 23556 17006
mp 315 23557 2908
mp 23501 23526 23558
intro 23559
gen 23560
gen 23561
mp 346 23496 23562
intro 23563
+ 21428 1
= 23565 21426
imp 23566 89
all 23567
imp 23568 89
= 11459 18
imp 23570 89
all 23571
imp 23572 89
imp 23573 18478
all 23574
spec 166 5 2908
spec 23575 1 23576
spec 164 51 23577
= 169 21426
imp 23579 89
all 23580
imp 23581 89
= 23565 168
imp 23583 89
all 23584
imp 23585 89
+ 19894 1
= 23587 369
imp 23588 89
all 23589
imp 23590 89
= 23587 5
imp 23592 89
all 23593
imp 23594 89
imp 14524 23595
imp 23591 23596
+ 19149 1
= 23598 17
imp 23599 89
all 23600
imp 23601 89
= 23598 5
imp 23603 89
all 23604
imp 23605 89
imp 108 23606
imp 23602 23607
all 23608
spec 125 21426 2908
spec 23609 6 23610
spec 23597 21454 23611
= 21426 6
imp 21430 23595
spec 110 21426 2908
spec 23614 6 23615
subst 23223 6 11026 21443 23225
subst 21430 11026 6 23617 21427
mp 23613 23616 23618
mp 23586 23612 23619
= 7 21426
imp 23621 89
all 23622
imp 23623 89
= 736 168
imp 23625 89
all 23626
imp 23627 89
imp 186 14524
imp 23628 23629
spec 14529 193 14530
spec 23630 21454 23631
mp 173 23632 2908
= 193 21454
imp 21453 186
spec 110 193 2908
spec 23635 21454 23636
subst 21457 21454 302 21456 21471
subst 21453 302 21454 23638 21473
mp 23634 23637 23639
mp 23624 23633 23640
mp 23582 23620 23641
mp 23569 23578 23642
intro 23643
gen 23644
gen 23645
mp 339 23564 23646
intro 23647
= 4736 419
imp 23649 89
all 23650
imp 23651 89
* 112 64
= 23653 69
spec 23650 64 2908
* 127 9387
= 23656 1
* 324 5
* 2909 17
= 23659 12692
refl 23658
law 23661
subst 23660 324 17 2908 23662
= 1 23659
spec 4762 1 4763
spec 3163 5 23665
subst 23664 23658 23653 23666 23662
subst 23657 23658 69 23663 23667
mp 23654 23655 23668
intro 23669
mp 23652 2908 23670
intro 23671
gen 23672
mp 327 2908 23673
intro 23674
dne 23675
intro 23676
gen 23677
gen 23678
gen 23679
mp 336 23648 23680
intro 23681
+ 20992 1
= 23683 69
imp 23684 89
all 23685
imp 23686 89
= 302 20992
imp 23688 89
all 23689
imp 23690 89
= 23683 5
imp 23692 89
all 23693
imp 23694 89
imp 23695 315
imp 23691 23696
spec 23321 20992 23322
spec 23697 59 23698
= 51 20992
= 51 1
imp 23701 315
spec 110 51 2908
spec 23702 20992 23703
= 1 20992
refl 20992
law 23706
subst 23705 20992 51 21007 23707
mp 23700 23704 23708
mp 23691 23699 23709
= 23683 148
imp 23711 89
all 23712
imp 23713 89
imp 315 23714
imp 564 23715
= 18538 2909
imp 23717 89
all 23718
imp 23719 89
imp 108 23720
imp 430 23721
all 23722
spec 18553 5 18554
spec 23723 51 23724
spec 23716 1 23725
mp 311 23726 2908
mp 315 23727 2908
mp 23687 23710 23728
intro 23729
intro 23730
gen 23731
gen 23732
mp 323 23682 23733
intro 23734
imp 97 306
spec 175 0 2908
spec 23736 1 23737
mp 97 23738 6979
gen 23739
mp 307 23735 23740
intro 23741
= 51 240
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
imp 238 23747
imp 23748 89
= 51 259
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
imp 257 23754
imp 23755 89
= 51 278
imp 23757 89
all 23758
imp 23759 89
imp 23760 89
imp 276 23761
imp 23762 89
imp 23756 23763
imp 251 23764
all 23765
all 23766
imp 23749 89
imp 23767 23768
imp 23769 89
imp 23770 89
imp 23749 23771
imp 23772 89
imp 23773 89
all 23774
imp 23775 89
spec 299 51 2908
s 20992
= 232 23778
imp 23779 89
all 23780
imp 23781 89
* 1 23778
+ 23783 51
= 51 23784
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
imp 23782 23789
imp 23790 89
* 168 51
s 23792
= 7 23793
imp 23794 89
all 23795
imp 23796 89
* 1 23793
+ 23798 5
= 51 23799
imp 23800 89
all 23801
imp 23802 89
imp 23803 89
imp 23797 23804
imp 23805 89
* 270 51
s 23807
= 269 23808
imp 23809 89
all 23810
imp 23811 89
* 1 23808
+ 23813 267
= 51 23814
imp 23815 89
all 23816
imp 23817 89
imp 23818 89
imp 23812 23819
imp 23820 89
imp 23806 23821
imp 251 23822
all 23823
all 23824
imp 23791 89
imp 23825 23826
imp 23827 89
imp 23828 89
imp 23791 23829
imp 23830 89
spec 23774 51 2908
+ 231 0
= 23833 23778
spec 23780 0 2908
= 23833 1
+ 51 51
= 1 23778
= 23778 1
= 1 23837
= 23837 1
+ 51 0
s 23842
= 23843 193
refl 23843
law 23845
subst 23844 23842 51 8761 23846
addS 51 0
law 23848
subst 23841 23843 231 23847 23849
refl 23837
law 23851
subst 23840 23837 231 23850 23852
= 23778 193
refl 23778
law 23855
subst 23854 20992 51 21007 23856
subst 23839 231 23837 23853 23857
subst 23838 23778 23837 23858 23856
+ 23837 0
add0 23837
law 23861
= 23833 21459
refl 23833
law 23864
subst 23863 231 23837 23853 23865
subst 23836 23860 23837 23862 23866
subst 23836 23837 23778 23859 23867
mp 23834 23835 23868
intro 23869
mp 23782 2908 23870
* 0 23778
+ 23872 51
= 51 23873
spec 23786 0 2908
= 1 23873
= 23873 1
+ 0 51
spec 3 51 2908
= 23873 21454
= 23872 1
* 0 23837
spec 49 23837 2908
= 23872 48
refl 23872
law 23885
subst 23884 23778 23837 23858 23886
subst 23881 23882 0 23883 23887
refl 23873
law 23889
subst 23880 23872 0 23888 23890
subst 23877 23878 51 23879 23891
subst 23876 23873 51 23892 23890
mp 23874 23875 23893
intro 23894
mp 23788 23871 23895
intro 23896
mp 23791 2908 23897
mp 23825 2908 17055
mp 23791 23899 23897
intro 23900
mp 23828 23898 23901
intro 23902
mp 23831 23832 23903
intro 23904
mp 23776 23777 23905
intro 23906
mp 301 23742 23907
intro 23908
imp 117 89
= 221 220
* 112 193
= 220 23912
imp 23913 7841
imp 1770 23914
= 23912 221
= 112 5
imp 23916 23917
imp 18478 23918
all 23919
spec 226 5 2908
spec 23920 17 23921
spec 23915 1 23922
imp 23348 434
spec 206 17 2908
spec 23924 5 23925
mp 23910 23926 2908
mp 446 23923 23927
* 112 6
= 1 23929
refl 220
law 23931
subst 23930 220 221 2908 23932
mp 23911 23928 23933
subst 3087 5 17 23934 3089
mp 37 2908 23935
intro 23936
= 23912 220
imp 23938 7839
imp 132 23939
* 127 193
= 23941 221
= 127 5
imp 23942 23943
imp 16799 23944
all 23945
spec 226 17 2908
spec 23946 5 23947
spec 23940 1 23948
mp 117 23949 2908
mp 222 23950 2908
mp 37 2908 23951
intro 23952
mp 23910 23937 23953
intro 23954
dne 23955
intro 23956
gen 23957
gen 23958
gen 23959
mp 230 23909 23960
intro 23961
= 22649 0
= 127 128
= 1 9050
refl 8969
law 23966
subst 23965 8969 112 19901 23967
subst 23964 0 1 7018 23968
subst 9379 113 17 2908 23969
intro 23970
= 23219 0
= 12681 0
imp 23973 191
spec 218 64 2908
spec 23974 1 23975
+ 9387 5
= 23977 1
= 1 23357
mulS 1 5
law 23980
refl 22649
law 23982
subst 23979 22649 23219 23981 23983
subst 23978 22649 0 2908 23984
mp 23972 23976 23985
mp 191 23971 23986
intro 23987
+ 23929 22649
+ 23929 0
= 23989 23990
+ 1 23357
= 23992 21459
= 23357 0
imp 23993 23994
+ 1 23362
= 23996 13
= 23362 5
imp 23997 23998
all 23999
spec 46 22649 2908
spec 24000 0 24001
spec 23995 23929 24002
* 127 168
+ 24004 23357
= 24005 1
* 113 6
* 11458 168
= 24008 1
* 17 6
* 112 168
= 24011 1
+ 24004 0
= 1 24013
add0 23929
law 24015
refl 23990
law 24017
subst 24014 23990 23929 24016 24018
= 1 24004
refl 23929
law 24021
subst 24020 23929 24010 2908 24022
subst 24012 23929 23990 24019 24023
* 1 168
= 24008 24025
refl 24007
law 24027
subst 24026 113 17 2908 24028
subst 24009 24010 23990 24024 24029
+ 11945 112
+ 64 24031
+ 1 24032
= 1 24008
* 16809 11026
+ 5 127
* 24036 21410
= 24037 1
+ 1 64
+ 24039 24031
+ 21685 1
+ 5 12681
= 24041 24042
spec 22 64 18941
spec 24043 24031 24044
* 1 11026
* 112 11026
+ 24046 24047
* 5 21410
* 127 21410
+ 24049 24050
= 24051 1
+ 24039 24047
+ 21685 24050
= 24054 24041
= 24050 1
+ 112 11945
spec 19367 11945 19368
+ 19760 148
* 127 51
+ 24060 146
= 24061 1
+ 112 148
+ 127 146
= 24064 128
refl 24063
law 24066
subst 24065 148 11945 20264 24067
= 24061 21993
spec 53 112 2908
refl 24059
law 24071
subst 24069 19760 112 24070 24072
subst 24062 24063 24057 24068 24073
* 127 302
+ 24060 4736
= 24075 24076
spec 21763 51 21764
spec 24077 5 24078
subst 24056 24059 24057 24074 24079
subst 24056 24057 24031 24058 24080
refl 24053
law 24082
subst 24055 24047 24031 24081 24083
+ 1 24050
= 24051 24085
= 24049 1
+ 52 64
+ 9223 9387
+ 1 9387
= 24089 24090
refl 24088
law 24092
subst 24091 52 1 9226 24093
spec 19054 5 19055
subst 24087 24088 24039 24094 24095
refl 24048
law 24097
subst 24086 24046 24039 24096 24098
subst 24052 24053 24040 24084 24099
* 24036 1
+ 59 4736
= 24101 24102
spec 79 112 19065
spec 24103 11026 24104
subst 24038 24048 24040 24100 24105
subst 24038 24040 24033 24045 24106
* 16809 6
* 24036 168
= 24109 24101
refl 24108
law 24111
subst 24110 6 11026 21443 24112
spec 19367 1 19368
subst 24026 113 16809 24114 24028
subst 24009 24108 24035 24113 24115
subst 24009 24035 24033 24107 24116
subst 24034 24007 24033 24117 24028
+ 24031 24039
+ 4751 127
+ 24120 21685
= 24121 1
+ 64 112
+ 1 24123
+ 11945 24124
+ 9387 127
+ 5 24126
+ 4751 24127
= 24128 1
+ 11945 24123
+ 1 24130
+ 4751 24126
+ 5 24132
= 24133 8
+ 4751 12681
+ 9387 20870
= 24135 24136
spec 21887 64 21888
spec 24137 112 24138
refl 24131
law 24140
subst 24134 24130 24032 24139 24141
spec 21887 1 21888
spec 20872 24123 24143
subst 24129 24131 24033 24142 24144
+ 112 24039
+ 11945 24146
+ 127 21685
+ 4751 24148
= 24149 20870
= 24148 1
+ 112 64
+ 1 24152
+ 127 9387
+ 5 24154
= 24155 8
spec 19367 64 19368
refl 24153
law 24158
subst 24156 24152 24123 24157 24159
spec 19388 64 19389
subst 24151 24153 24124 24160 24161
refl 24147
law 24163
subst 24150 24146 24124 24162 24164
+ 24120 1
+ 4751 128
= 24166 24167
+ 4753 5
+ 24169 1
= 24170 21883
all 24171
spec 23 11945 2908
spec 24172 112 24173
spec 24168 24039 24174
subst 24122 24147 24125 24165 24175
subst 24122 24125 24033 24145 24176
+ 24031 22649
+ 24120 23357
= 24179 24166
= 23357 1
= 23357 59
subst 24182 6 11026 21443 23983
subst 24181 24046 24039 24096 24183
refl 24178
law 24185
subst 24180 22649 24039 24184 24186
= 24005 23992
= 24004 1
= 24004 4736
subst 24190 6 11026 21443 24022
subst 24189 24047 24031 24081 24191
refl 23989
law 24193
subst 24188 23929 24031 24192 24194
subst 24006 24178 24119 24187 24195
subst 24006 24119 24033 24177 24196
subst 24006 24033 24007 24118 24197
subst 24006 24007 23990 24030 24198
mp 23991 24003 24199
mp 23963 23988 24200
mp 7839 2908 24201
intro 24202
gen 24203
mp 116 2908 24204
intro 24205
dne 24206
intro 24207
intro 24208
gen 24209
gen 24210
gen 24211
mp 227 23962 24212
intro 24213
+ 5 193
= 24215 0
= 193 0
imp 24216 24217
imp 217 24218
all 24219
= 21459 0
imp 24221 890
ind 217
mp 24222 24223 15340
= 9 0
nz 8
law 24226
s 18
= 24228 1
+ 17 6
= 1 24230
addS 5 1
law 24232
refl 24215
law 24234
subst 24231 24215 9 24233 24235
subst 24229 24215 0 2908 24236
mp 24225 24227 24237
intro 24238
dne 24239
intro 24240
intro 24241
gen 24242
mp 24220 24224 24243
gen 24244
mp 219 24214 24245
intro 24246
spec 15966 1 15967
mp 108 24248 2908
mp 187 24249 2908
mp 186 15346 24250
mp 204 24251 2908
mp 8926 15342 24252
intro 24253
dne 24254
intro 24255
intro 24256
gen 24257
gen 24258
mp 215 24247 24259
intro 24260
spec 1763 1 2908
= 7946 1
= 1 133
refl 135
law 24265
subst 24264 135 17 2908 24266
subst 7867 17 135 24267 7869
= 7946 128
+ 51 16809
+ 112 193
+ 127 6
= 1 24272
= 24272 1
+ 112 302
+ 127 11026
= 24276 1
+ 51 113
+ 51 11458
= 24279 302
refl 24278
law 24281
subst 24280 113 16809 24114 24282
+ 127 302
+ 51 128
= 24284 24285
spec 19379 51 19380
spec 24286 1 24287
subst 24277 24278 24270 24283 24288
= 24272 128
refl 24271
law 24291
subst 24290 193 302 21473 24292
subst 24274 24275 24270 24289 24293
subst 24273 24271 24270 24294 24292
+ 19715 1
+ 19127 5
= 24297 1
+ 19127 1
= 24299 24285
spec 11030 112 11031
spec 24300 1 24301
subst 24298 24278 24270 24283 24302
= 7946 13
refl 736
law 24305
subst 24304 369 19715 19911 24306
subst 24263 24296 24270 24303 24307
subst 24263 24270 24271 24295 24308
subst 24269 193 5 22203 24309
subst 24263 135 17 24268 24310
mp 1728 24262 24311
intro 24312
mp 1765 2908 24313
intro 24314
gen 24315
mp 196 7031 24316
intro 24317
dne 24318
mp 1731 2908 24319
intro 24320
= 112 113
= 1 8969
refl 8961
law 24324
subst 24323 8961 17 21833 24325
subst 24322 0 1 7018 24326
subst 7843 25 5 2908 24327
mp 37 2908 24328
intro 24329
dne 24330
mp 1731 2908 24331
intro 24332
mp 192 24321 24333
intro 24334
dne 24335
mp 1731 2908 24336
intro 24337
gen 24338
mp 107 2908 24339
intro 24340
dne 24341
intro 24342
intro 24343
gen 24344
gen 24345
mp 211 24261 24346
intro 24347
imp 1314 7768
all 24349
imp 206 24350
all 24351
imp 97 89
imp 24353 6948
all 24354
ind 206
mp 97 2908 6979
intro 24357
dne 24358
intro 24359
gen 24360
mp 24355 24356 24361
spec 175 1 2908
spec 174 17 24363
spec 23924 1 2908
= 633 6
imp 24366 89
all 24367
imp 24368 89
imp 706 24369
spec 175 17 2908
spec 24370 1 24371
mp 121 24372 2908
subst 7848 193 5 22203 24373
mp 1731 2908 24374
intro 24375
mp 358 24365 24376
mp 350 24364 24377
subst 23344 193 5 22203 24378
mp 6836 2908 24379
intro 24380
gen 24381
mp 196 7031 24382
intro 24383
dne 24384
mp 7768 2908 24385
intro 24386
spec 97 6 2908
subst 7800 0 1 7018 24388
mp 7768 2908 24389
intro 24390
mp 192 24387 24391
intro 24392
dne 24393
intro 24394
gen 24395
intro 24396
gen 24397
mp 24352 24362 24398
mp 207 24348 24399
intro 24400
imp 24217 89
= 6 193
imp 24403 89
all 24404
imp 24405 89
imp 24402 24406
imp 198 24407
all 24408
imp 890 89
= 0 193
imp 24411 89
all 24412
imp 24413 89
imp 24410 24414
ind 198
mp 890 2908 6982
intro 24417
dne 24418
intro 24419
mp 24415 24416 24420
= 193 193
spec 24404 1 2908
refl 193
law 24424
mp 24422 24423 24425
intro 24426
intro 24427
intro 24428
gen 24429
mp 24409 24421 24430
mp 199 24401 24431
intro 24432
spec 110 1 2908
spec 109 5 24434
subst 3087 5 1 2908 3089
mp 7015 24435 24436
mp 204 15347 24437
mp 8926 15342 24438
intro 24439
intro 24440
gen 24441
gen 24442
mp 190 24433 24443
intro 24444
nz 1
law 24446
= 24215 8959
+ 1 6
= 24449 21459
= 6 0
imp 24450 24451
+ 1 168
= 24453 13
= 168 5
imp 24454 24455
all 24456
spec 46 193 2908
spec 24457 0 24458
spec 24452 5 24459
= 24230 1
= 1 8961
refl 8959
law 24463
subst 24462 8959 5 9218 24464
subst 21409 5 8959 24465 2908
+ 17 11026
= 24467 1
+ 17 302
= 24469 21419
spec 19222 51 19223
spec 24470 1 24471
subst 24468 11028 21406 21417 24472
= 24230 25
subst 24474 193 302 21473 24235
subst 24461 20358 21406 24473 24475
subst 24461 21406 7 21448 24476
subst 24461 7 8959 24466 24477
mp 24448 24460 24478
mp 24217 24447 24479
mp 89 2908 24480
intro 24481
gen 24482
mp 179 2908 24483
intro 24484
dne 24485
intro 24486
gen 24487
mp 182 24445 24488
intro 24489
spec 23626 1 2908
+ 369 5
= 24492 193
= 1 135
refl 25
law 24495
subst 24494 25 5 2908 24496
subst 3087 5 25 24497 3089
= 24492 1
+ 51 42
s 25
s 135
= 1 24502
= 24502 1
+ 42 51
+ 5 112
+ 24506 51
= 24507 1
+ 1 21410
spec 20359 17 20361
+ 1 21428
+ 5 19894
= 24512 8
refl 24511
law 24514
subst 24513 21428 21410 21828 24515
+ 24506 1
= 24517 19220
spec 22 17 18941
spec 24518 51 24519
subst 24508 24511 24509 24516 24520
subst 24508 24509 24500 24510 24521
s 42
= 1 24507
+ 42 0
s 24525
+ 24506 0
s 24527
= 24528 193
add0 42
law 24530
refl 24526
law 24532
subst 24529 24525 42 24531 24533
addS 42 0
law 24535
subst 24508 24526 24523 24534 24536
refl 24505
law 24538
subst 24524 24505 24523 24537 24539
= 24502 193
spec 16810 1 16811
refl 24501
law 24543
subst 24541 25 42 24542 24544
subst 24504 24523 24505 24540 24545
subst 24504 24505 24500 24522 24546
subst 24503 24501 24500 24547 24544
+ 19715 5
= 24549 1
+ 51 135
= 24551 302
refl 21419
law 24553
subst 24552 25 42 24542 24554
= 24296 24278
spec 11030 17 11031
spec 24556 1 24557
subst 24550 21419 24500 24555 24558
= 24492 13
refl 169
law 24561
subst 24560 168 21410 21843 24562
subst 24499 21418 24500 24559 24563
subst 24499 24500 24501 24548 24564
subst 24493 25 5 24498 24565
mp 170 24491 24566
intro 24567
mp 23628 2908 24568
intro 24569
gen 24570
mp 107 2908 24571
intro 24572
dne 24573
intro 24574
gen 24575
gen 24576
mp 176 24490 24577
intro 24578
spec 130 1 2908
+ 113 5
= 24581 18
= 11459 113
= 11458 112
imp 24583 24584
= 16505 8
= 16504 5
imp 24586 24587
all 24588
spec 40 113 2908
spec 24589 17 24590
spec 24585 5 24591
+ 11458 17
= 24593 1
+ 1 24506
+ 133 5
= 1 24596
= 24596 1
+ 17 127
+ 24599 5
= 24600 1
+ 5 16809
spec 32 112 19238
+ 17 11458
= 24604 25
refl 19220
law 24606
subst 24605 113 16809 24114 24607
+ 24599 1
+ 17 128
= 24609 24610
spec 18900 112 18901
spec 24611 1 24612
subst 24601 19220 24602 24608 24613
subst 24601 24602 24595 24603 24614
= 24596 13
spec 19367 5 19368
refl 159
law 24618
subst 24616 135 24506 24617 24619
subst 24598 24517 24595 24615 24620
subst 24597 159 24595 24621 24619
+ 16809 5
+ 24036 17
= 24624 1
+ 1 135
+ 5 133
= 24627 8
refl 24626
law 24629
subst 24628 135 24506 24617 24630
+ 24036 1
= 24632 19387
spec 22 112 18941
spec 24633 5 24634
subst 24625 24626 24595 24631 24635
= 24593 42
refl 24581
law 24638
subst 24637 113 16809 24114 24639
subst 24594 24623 24595 24636 24640
subst 24594 24595 159 24622 24641
subst 24594 159 18 2908 24642
mp 24582 24592 24643
mp 114 24580 24644
intro 24645
mp 132 2908 24646
intro 24647
gen 24648
mp 162 2908 24649
intro 24650
dne 24651
intro 24652
gen 24653
gen 24654
gen 24655
mp 167 24579 24656
intro 24657
+ 4770 1
= 24659 146
imp 24660 89
all 24661
imp 24662 89
+ 4841 1
= 24664 4770
imp 24665 89
all 24666
imp 24667 89
+ 11945 4736
+ 4770 24669
= 24670 146
spec 24666 24669 2908
+ 4751 64
+ 4841 24673
= 24674 4789
= 1 18798
refl 546
law 24677
subst 24676 546 127 2908 24678
subst 13857 127 546 24679 13996
* 18798 5
+ 4751 24681
+ 4841 24682
* 18798 1
= 24683 24684
= 1 11458
refl 113
law 24687
subst 24686 113 17 2908 24688
subst 7867 17 113 24689 7869
= 24683 1
+ 11945 4753
+ 3222 24692
+ 64 24693
* 546 113
* 18798 11458
= 1 24696
= 24696 1
+ 5 435
* 24699 16809
+ 17 583
* 24701 24036
= 24702 1
+ 64 11945
+ 3222 4753
+ 24704 24705
+ 9387 4751
+ 4864 4828
+ 24707 24708
= 24709 1
+ 11945 24705
+ 64 24711
+ 4751 24708
+ 9387 24713
= 24714 12681
+ 4751 18872
+ 4864 20870
= 24716 24717
spec 21887 3222 21888
spec 24718 4753 24719
refl 24712
law 24721
subst 24715 24711 24693 24720 24722
+ 24707 1
= 24724 24136
spec 13499 11945 13500
spec 24725 24705 24726
subst 24710 24712 24694 24723 24727
* 5 16809
* 435 16809
+ 24729 24730
* 17 24036
* 583 24036
+ 24732 24733
= 24734 1
+ 24704 24730
+ 24707 24733
= 24737 24724
= 24733 1
+ 4773 4770
+ 3127 4841
= 24741 1
+ 3222 4770
+ 4864 4841
= 24744 18872
refl 24743
law 24746
subst 24745 4770 4753 12430 24747
+ 1 4841
= 24741 24749
refl 24740
law 24751
subst 24750 4773 3222 12475 24752
subst 24742 24743 24705 24748 24753
* 583 8
+ 3127 3672
= 24755 24756
spec 12546 1 12547
spec 24757 112 24758
subst 24739 24740 24705 24754 24759
refl 24736
law 24761
subst 24738 24730 24705 24760 24762
+ 1 24733
= 24734 24764
= 24732 1
+ 59 11945
+ 69 4751
= 24768 21707
refl 24767
law 24770
subst 24769 59 64 12695 24771
spec 72 112 13025
subst 24766 24767 24704 24772 24773
refl 24731
law 24775
subst 24765 24729 24704 24774 24776
subst 24735 24736 24706 24763 24777
* 24701 1
+ 70 3672
= 24779 24780
spec 12729 435 12730
spec 24781 16809 24782
subst 24703 24731 24706 24778 24783
subst 24703 24706 24694 24728 24784
* 24699 113
* 24701 11458
= 24787 24779
refl 24786
law 24789
subst 24788 113 16809 24114 24790
* 1 11458
= 24696 24792
spec 11131 5 11132
refl 24695
law 24795
subst 24793 546 24699 24794 24796
subst 24698 24786 24700 24791 24797
subst 24698 24700 24694 24785 24798
subst 24697 24695 24694 24799 24796
+ 3222 11945
+ 64 24801
+ 4753 24802
+ 4864 4751
+ 9387 24804
+ 4828 24805
= 24806 1
+ 4753 24801
+ 64 24808
+ 4828 24804
+ 9387 24810
= 24811 12681
= 24810 1
+ 4753 11945
+ 3222 24814
+ 4828 4751
+ 4864 24816
= 24817 18872
+ 4828 1
+ 1 4828
= 24819 24820
spec 15 4753 2908
spec 24821 11945 24822
refl 24815
law 24824
subst 24818 24814 24692 24823 24825
+ 4828 18872
+ 4864 24819
= 24827 24828
+ 4830 8
+ 4830 1
+ 5 24831
= 24830 24832
all 24833
spec 34 4753 2908
spec 24834 3222 24835
spec 24829 11945 24836
subst 24813 24815 24693 24826 24837
refl 24809
law 24839
subst 24812 24808 24693 24838 24840
+ 4828 12681
+ 9387 24819
= 24842 24843
spec 24834 64 24835
spec 24844 24801 24845
subst 24807 24809 24694 24841 24846
* 546 1
+ 11945 24848
+ 4753 24849
+ 4828 24682
= 24851 24819
= 24682 1
+ 64 3222
+ 11945 24854
+ 9387 4864
+ 4751 24856
= 24857 1
+ 11945 3222
+ 64 24859
+ 4751 4864
+ 9387 24861
= 24862 12681
spec 21708 3222 21709
refl 24860
law 24865
subst 24863 24859 24801 24864 24866
spec 24137 3222 24138
subst 24858 24860 24802 24867 24868
= 24682 20870
= 24681 1
* 24699 1
* 24701 5
= 24873 1
+ 59 4773
+ 69 3127
= 24876 1
+ 64 4773
+ 9387 3127
= 24879 12681
refl 24878
law 24881
subst 24880 4773 3222 12475 24882
= 24876 13039
refl 24875
law 24885
subst 24884 59 64 12695 24886
subst 24877 24878 24854 24883 24887
spec 24781 1 24782
subst 24874 24875 24854 24888 24889
= 24681 64
refl 24848
law 24892
subst 24891 546 24699 24794 24893
subst 24871 24872 24854 24890 24894
refl 24849
law 24896
subst 24870 24848 24854 24895 24897
subst 24853 24855 24802 24869 24898
refl 24850
law 24900
subst 24852 24849 24802 24899 24901
+ 1 24682
= 24683 24903
+ 4770 24849
refl 24905
law 24906
subst 24904 4770 4753 12430 24907
subst 24691 24850 24803 24902 24908
subst 24691 24803 24694 24847 24909
subst 24691 24694 24695 24800 24910
subst 24685 113 17 24690 24911
subst 24675 546 127 24680 24912
mp 24671 24672 24913
intro 24914
mp 24668 2908 24915
intro 24916
gen 24917
mp 116 2908 24918
intro 24919
dne 24920
mp 24663 2908 24921
intro 24922
gen 24923
mp 131 2908 24924
intro 24925
dne 24926
intro 24927
intro 24928
gen 24929
gen 24930
gen 24931
gen 24932
mp 158 24658 24933
intro 24934
+ 1033 1
= 24936 133
imp 24937 89
all 24938
imp 24939 89
+ 7444 1
= 24941 1033
imp 24942 89
all 24943
imp 24944 89
+ 1033 8
= 24946 133
spec 24943 8 2908
+ 7444 18
= 24949 16809
+ 18798 1
= 24949 24951
= 24949 1
+ 112 435
+ 5 24954
+ 1 24955
+ 546 113
+ 18798 11458
= 1 24958
= 24958 1
+ 24699 16809
+ 24701 24036
= 24962 1
+ 1 24954
+ 5 24964
spec 32 24954 19238
+ 435 16809
+ 5 24967
+ 583 24036
+ 17 24969
= 24970 25
= 24969 1
+ 1 1033
+ 5 7444
= 24974 8
spec 11131 112 11132
refl 24973
law 24977
subst 24975 1033 24954 24976 24978
+ 583 8
+ 5 1104
= 24980 24981
spec 10992 1 10993
spec 24982 112 24983
subst 24972 24973 24964 24979 24984
refl 24968
law 24986
subst 24971 24967 24964 24985 24987
+ 24701 1
+ 17 1104
= 24989 24990
spec 18900 435 18901
spec 24991 16809 24992
subst 24963 24968 24965 24988 24993
subst 24963 24965 24956 24966 24994
+ 24699 113
+ 24701 11458
= 24997 24989
refl 24996
law 24999
subst 24998 113 16809 24114 25000
+ 1 11458
= 24958 25002
refl 24957
law 25004
subst 25003 546 24699 24794 25005
subst 24960 24996 24961 25001 25006
subst 24960 24961 24956 24995 25007
subst 24959 24957 24956 25008 25005
+ 24954 13
+ 127 583
+ 25011 18950
= 25012 1
+ 1 24699
+ 112 25014
+ 5 24701
+ 127 25016
= 25017 1
+ 112 24699
+ 1 25019
+ 127 24701
+ 5 25021
= 25022 8
+ 127 25
= 25024 24610
spec 19379 5 19380
spec 25025 435 25026
refl 25020
law 25028
subst 25023 25019 24955 25027 25029
spec 19388 24699 19389
subst 25018 25020 24956 25030 25031
+ 435 13
+ 112 25033
+ 583 18950
+ 127 25035
= 25036 128
= 25035 1
+ 1 546
+ 5 18798
= 25040 8
refl 25039
law 25042
subst 25041 546 24699 24794 25043
spec 24982 5 24983
subst 25038 25039 25014 25044 25045
refl 25034
law 25047
subst 25037 25033 25014 25046 25048
+ 25011 1
+ 127 1104
= 25050 25051
+ 546 1
= 25053 19376
all 25054
spec 23 112 2908
spec 25055 435 25056
spec 25052 13 25057
subst 25013 25034 25015 25049 25058
subst 25013 25015 24956 25032 25059
+ 24954 8
+ 25011 18
= 25062 25050
refl 25061
law 25064
subst 25063 8 13 19180 25065
+ 1 18
= 24949 25067
refl 24946
law 25069
subst 25068 1033 24954 24976 25070
subst 24953 25061 25010 25066 25071
subst 24953 25010 24956 25060 25072
subst 24953 24956 24957 25009 25073
subst 24952 113 17 24690 25074
subst 24950 546 127 24680 25075
mp 24947 24948 25076
intro 25077
mp 24945 2908 25078
intro 25079
gen 25080
mp 116 2908 25081
intro 25082
dne 25083
mp 24940 2908 25084
intro 25085
gen 25086
mp 131 2908 25087
intro 25088
dne 25089
intro 25090
intro 25091
gen 25092
gen 25093
gen 25094
gen 25095
mp 145 24935 25096
intro 25097
= 11460 17
spec 23541 8 2908
+ 435 18
= 25101 1
= 25101 13
= 1 16504
subst 25104 11458 112 2908 16633
subst 7334 112 11458 25105 7336
+ 1 24036
+ 16504 5
= 1 25108
= 25108 1
+ 16806 5
= 25111 1
+ 5 13972
spec 32 127 19238
+ 17 546
= 25115 25
spec 13479 1 13480
refl 19387
law 25118
subst 25116 128 13972 25117 25119
+ 16806 1
+ 17 2459
= 25121 25122
spec 18900 127 18901
spec 25123 1 25124
subst 25112 19387 25113 25120 25125
subst 25112 25113 25107 25114 25126
= 25108 13
spec 13479 5 13480
refl 11459
law 25130
subst 25128 11458 24036 25129 25131
subst 25110 24632 25107 25127 25132
subst 25109 11459 25107 25133 25131
+ 127 13
+ 435 18950
= 25136 1
+ 5 16504
= 25138 8
refl 25002
law 25140
subst 25139 11458 24036 25129 25141
all 24982
spec 34 127 2908
spec 25143 1 25144
spec 19378 5 25145
subst 25137 25002 25107 25142 25146
= 25101 2459
refl 11460
law 25149
subst 25148 8 13 19180 25150
subst 25102 25135 25107 25147 25151
subst 25102 25107 11459 25134 25152
subst 25103 11458 112 25106 25153
subst 25102 113 17 24690 25154
mp 25099 25100 25155
intro 25156
mp 23543 2908 25157
intro 25158
gen 25159
mp 116 2908 25160
intro 25161
dne 25162
mp 18478 2908 25163
intro 25164
gen 25165
mp 116 2908 25166
intro 25167
dne 25168
intro 25169
intro 25170
gen 25171
gen 25172
gen 25173
mp 126 25098 25174
intro 25175
= 8959 1
spec 106 0 2908
= 8961 1
subst 25179 5 1 2908 9218
mp 25177 25178 25180
intro 25181
intro 25182
gen 25183
gen 25184
mp 111 25176 25185
intro 25186
= 21454 193
spec 100 51 2908
= 1 6
subst 25190 193 302 21473 24425
subst 21458 302 193 25191 21456
mp 25188 25189 25192
intro 25193
gen 25194
mp 103 25187 25195
intro 25196
spec 95 1 2908
spec 3 1 2908
mp 3 25198 25199
intro 25200
gen 25201
mp 98 25197 25202
intro 25203
= 21459 1
spec 90 0 2908
mp 25205 25206 21463
intro 25207
gen 25208
mp 93 25204 25209
intro 25210
* 69 193
* 17 221
= 25212 25213
imp 84 25214
all 25215
* 1 0
* 5 25217
= 1000 25218
ind 84
* 69 0
= 25221 1
* 5 0
* 17 0
= 25224 70
= 1 25223
mul0 1
law 25227
refl 25217
law 25229
subst 25226 25217 0 25228 25230
refl 25223
law 25232
subst 25225 0 25217 25231 25233
= 1 25224
mul0 5
law 25236
subst 25235 25223 0 25237 25233
subst 3029 25223 25218 25234 25238
mul0 59
law 25240
subst 25222 0 25218 25239 25241
mp 25219 25220 25242
* 419 6
= 25244 1
+ 82 69
* 419 5
+ 25247 419
= 25248 1
+ 83 69
+ 22126 419
= 25251 1
+ 59 5
* 17 25253
+ 69 17
* 112 25255
= 25256 324
= 1 24010
mulS 5 1
law 25259
refl 221
law 25261
subst 25258 221 25253 25260 25262
refl 25254
law 25264
subst 25257 25253 221 25263 25265
= 1 25256
+ 69 1
* 112 25268
+ 22126 324
= 25269 25270
spec 19773 59 19774
spec 25271 5 25272
subst 25267 25254 25250 25273 25265
subst 25252 25254 25213 25266 25274
= 25248 21216
refl 25246
law 25277
subst 25276 82 83 2908 25278
subst 25249 25250 25213 25275 25279
mulS 69 1
law 25281
subst 25245 25246 25213 25280 25282
intro 25283
gen 25284
mp 25216 25243 25285
gen 25286
gen 25287
mp 87 25211 25288
intro 25289
* 10354 5
= 25291 1
* 1 18
* 5 10354
= 25294 1
+ 12692 64
+ 11945 9387
= 25297 1
+ 70 64
+ 148 9387
+ 148 1
= 25300 25301
spec 66 1 2908
spec 65 5 25303
refl 25299
law 25305
subst 25302 64 59 25304 25306
= 25297 24090
spec 65 17 25303
refl 25296
law 25310
subst 25308 12692 70 25309 25311
subst 25298 25299 77 25307 25312
* 5 113
+ 11945 59
= 25314 25315
spec 73 17 19040
spec 25316 5 25317
subst 25295 25296 77 25313 25318
* 10354 1
* 1 10354
= 25320 25321
spec 66 18 2908
spec 25322 1 25323
subst 25292 25293 77 25319 25324
gen 25325
gen 25326
gen 25327
mp 81 25290 25328
intro 25329
* 17 24215
+ 69 220
= 25331 25332
imp 72 25333
all 25334
* 5 21459
+ 59 25223
= 25336 25337
ind 72
* 17 8959
= 25340 1
= 69 1
+ 59 0
+ 69 0
= 25344 25268
refl 25343
law 25346
subst 25345 0 25223 25238 25347
= 1 25344
add0 59
law 25350
subst 25349 25343 59 25351 25347
subst 25342 25343 25337 25348 25352
= 25340 70
refl 25336
law 25355
subst 25354 21459 1 21463 25356
subst 25341 59 25337 25353 25357
mp 25338 25339 25358
* 112 24230
= 25360 1
* 17 9
* 112 24228
= 25363 1
+ 68 17
* 112 18
+ 25366 112
= 25367 1
+ 71 17
+ 419 148
+ 25370 112
= 25371 1
+ 70 17
+ 69 25373
+ 148 112
+ 419 25375
= 25376 2579
mulS 17 1
law 25378
subst 23930 220 25373 25379 23932
refl 25374
law 25381
subst 25377 25373 220 25380 25382
+ 25370 1
+ 419 25301
= 25384 25385
+ 2126 5
+ 25387 1
+ 2126 8
= 25388 25389
all 25390
spec 23 69 2908
spec 25391 70 25392
spec 25386 17 25393
subst 25372 25374 25332 25383 25394
= 25367 16809
refl 25365
law 25397
subst 25396 68 71 2908 25398
subst 25368 25369 25332 25395 25399
mulS 17 8
law 25401
subst 25364 25365 25332 25400 25402
= 25360 324
refl 25331
law 25405
subst 25404 24215 9 24233 25406
subst 25361 25362 25332 25403 25407
intro 25408
gen 25409
mp 25335 25359 25410
gen 25411
gen 25412
mp 75 25330 25413
intro 25414
= 221 22985
imp 65 25416
all 25417
= 25217 48
ind 65
= 25223 1
* 0 5
= 1 25422
spec 49 1 2908
refl 48
law 25425
subst 25423 48 0 25424 25426
subst 25421 0 48 25427 25228
mp 25419 25420 25428
= 24010 1
= 25255 1
+ 64 5
= 1 15982
spec 62 1 2908
spec 61 5 25434
refl 22985
law 25436
subst 25433 22985 25432 25435 25437
= 25255 42
refl 25253
law 25440
subst 25439 59 64 2908 25441
subst 25431 25432 22985 25438 25442
subst 25430 25253 22985 25443 25260
intro 25444
gen 25445
mp 25418 25429 25446
gen 25447
mp 67 25415 25448
intro 25449
* 6 193
+ 221 193
= 25451 25452
imp 61 25453
all 25454
+ 25217 0
= 23108 25456
ind 61
= 23112 1
+ 25223 0
= 1 25460
add0 25217
law 25462
refl 25456
law 25464
subst 25461 25456 25217 25463 25465
subst 3029 25217 25456 25466 25231
subst 25459 0 25456 25467 23116
mp 25457 25458 25468
* 168 6
= 25470 1
+ 267 168
= 25472 1
+ 60 6
+ 69 5
+ 25475 168
= 25476 1
+ 60 5
s 25478
+ 25475 17
s 25480
= 25481 1
+ 25253 1
s 25483
+ 25255 5
s 25485
= 25486 1
+ 25253 193
+ 25255 6
= 25489 24449
refl 25488
law 25491
subst 25490 25253 221 25263 25492
= 1 25489
addS 25253 1
law 25495
subst 25494 25488 25484 25496 25492
subst 25487 25488 25452 25493 25497
= 25481 193
+ 25475 1
+ 25268 5
= 25500 25501
+ 516 1
+ 2579 5
= 25503 25504
all 25505
spec 29 59 2908
spec 25506 1 25507
spec 25502 5 25508
refl 25479
law 25510
subst 25499 25478 25483 25509 25511
subst 25482 25484 25452 25498 25512
addS 60 5
law 25514
subst 25477 25479 25452 25513 25515
= 25472 24453
subst 25517 58 60 2908 23232
subst 25473 25474 25452 25516 25518
mulS 6 1
law 25520
subst 25471 23230 25452 25519 25521
intro 25522
gen 25523
mp 25455 25469 25524
gen 25525
mp 63 25450 25526
intro 25527
* 51 193
= 25529 193
imp 56 25530
all 25531
* 51 0
= 25533 0
ind 56
mul0 51
law 25536
mp 25534 25535 25537
* 51 6
= 25539 1
+ 55 51
+ 233 51
= 25542 1
+ 55 0
s 25544
+ 233 0
s 25546
= 25547 1
s 55
= 234 193
refl 25549
law 25551
subst 25550 55 1 2908 25552
= 25547 193
add0 55
law 25555
refl 25545
law 25557
subst 25554 25544 55 25556 25558
subst 25548 25549 193 25553 25559
addS 55 0
law 25561
subst 25543 25545 193 25560 25562
mulS 51 1
law 25564
subst 25540 25541 193 25563 25565
intro 25566
gen 25567
mp 25532 25538 25568
mp 57 25528 25569
intro 25570
= 9223 1
+ 25217 1
+ 25223 5
= 25574 1
= 25574 13
refl 25573
law 25577
subst 25576 25217 0 25228 25578
subst 25575 2 1 25199 25579
mulS 1 0
law 25581
subst 25572 25573 1 25580 25582
gen 25583
mp 54 25571 25584
intro 25585
* 0 193
= 25587 0
imp 49 25588
all 25589
* 0 0
= 25591 0
ind 49
mul0 0
law 25594
mp 25592 25593 25595
* 0 6
= 25597 1
+ 48 0
+ 25422 0
= 25600 1
add0 48
law 25602
subst 25601 48 0 2908 25603
mulS 0 1
law 25605
subst 25598 25599 0 25604 25606
intro 25607
gen 25608
mp 25590 25596 25609
mp 50 25586 25610
intro 25611
= 113 25
imp 25613 7839
= 128 8
imp 25615 23943
all 25616
spec 40 17 2908
spec 25617 5 25618
spec 25614 1 25619
= 135 1
= 24506 1
spec 14 5 21455
subst 25622 13 8 25623 2908
subst 25621 42 8 25624 24542
mp 36 25620 25625
intro 25626
gen 25627
gen 25628
gen 25629
mp 47 25612 25630
intro 25631
+ 17 193
= 25633 24215
imp 25634 37
imp 38 25635
all 25636
= 8959 21459
imp 25638 104
ind 38
subst 25179 21459 1 21463 2908
subst 8593 8959 1 25641 24465
intro 25642
mp 25639 25640 25643
= 24501 9
inj 25 8
law 25646
+ 112 6
= 25648 1
subst 25649 24215 9 24233 2908
= 1 25648
addS 17 1
law 25652
refl 25633
law 25654
subst 25651 25633 24501 25653 25655
subst 24504 25633 9 25650 25656
mp 25645 25647 25657
mp 36 2908 25658
intro 25659
intro 25660
gen 25661
mp 25637 25644 25662
gen 25663
gen 25664
mp 41 25632 25665
intro 25666
+ 112 18
= 25668 1
+ 10354 5
= 25670 1
+ 18950 1
+ 17 112
+ 25673 1
= 25674 19634
spec 18900 17 18901
spec 25675 1 25676
= 25670 13
spec 16810 5 16811
refl 19
law 25680
subst 25678 18 18950 25679 25681
subst 25671 25672 31 25677 25682
= 1 25670
+ 10354 1
= 25685 19633
spec 11462 5 11463
spec 25686 1 25687
subst 25684 19 20 25688 25681
subst 25669 19 31 25683 25689
gen 25690
gen 25691
gen 25692
mp 35 25667 25693
intro 25694
+ 17 13
+ 135 17
= 1 25697
spec 11462 1 11463
spec 18899 5 25699
refl 26
law 25701
subst 25698 26 25696 25700 25702
= 25668 113
refl 20
law 25705
subst 25704 8 13 19180 25706
subst 25669 25696 26 25703 25707
subst 25671 20 26 25708 25688
gen 25709
gen 25710
gen 25711
mp 30 25695 25712
intro 25713
+ 18 193
+ 17 24215
= 25715 25716
imp 21 25717
all 25718
+ 8 0
+ 5 21459
= 25720 25721
ind 21
+ 18 0
= 25724 1
= 18 25
= 1 8959
refl 21459
law 25728
subst 25727 21459 1 21463 25729
subst 25726 1 21459 25730 8765
add0 8
law 25732
subst 25725 8 25721 25731 25733
mp 25722 25723 25734
+ 10354 6
= 25736 1
s 19
s 25670
= 25739 1
s 20
s 25668
= 25742 1
+ 17 9
+ 112 24228
= 25745 113
refl 25744
law 25747
subst 25746 9 24215 24236 25748
= 1 25745
addS 17 8
law 25751
subst 25750 25744 25741 25752 25748
subst 25743 25744 25716 25749 25753
= 25739 193
refl 25738
law 25756
subst 25755 19 20 2908 25757
subst 25740 25741 25716 25754 25758
addS 18 1
law 25760
subst 25737 25738 25716 25759 25761
intro 25762
gen 25763
mp 25719 25735 25764
gen 25765
gen 25766
mp 24 25714 25767
intro 25768
= 24215 21401
imp 14 25770
all 25771
= 21459 2
ind 14
= 1 14957
refl 2
law 25776
subst 25775 2 1 25199 25777
subst 25177 1 2 25778 21463
mp 25773 25774 25779
s 13
= 1 21404
spec 11 1 2908
spec 10 5 25783
subst 25782 21401 25781 25784 21475
= 24228 193
refl 9
law 25787
subst 25786 8 13 2908 25788
subst 24229 25781 21401 25785 25789
subst 24461 9 21401 25790 24233
intro 25791
gen 25792
mp 25772 25780 25793
gen 25794
mp 16 25769 25795
intro 25796
+ 6 193
s 24215
= 25798 25799
imp 10 25800
all 25801
+ 193 0
= 25803 21460
ind 10
+ 6 0
= 25806 1
subst 24403 1 21459 25730 24425
add0 193
law 25809
subst 25807 193 21460 25808 25810
mp 25804 25805 25811
+ 168 6
= 25813 1
s 7
s 21407
= 25816 1
s 9
s 24228
= 25819 193
refl 25818
law 25821
subst 25820 9 24215 24236 25822
= 25816 193
refl 25815
law 25825
subst 25824 7 9 2908 25826
subst 25817 25818 25799 25823 25827
addS 6 1
law 25829
subst 25814 25815 25799 25828 25830
intro 25831
gen 25832
mp 25802 25812 25833
gen 25834
mp 12 25797 25835
intro 25836
+ 0 193
= 25838 193
imp 3 25839
all 25840
+ 0 0
= 25842 0
ind 3
mp 25843 25844 8861
+ 0 6
= 25846 1
s 2
s 14957
= 25849 193
refl 25848
law 25851
subst 25850 2 1 2908 25852
addS 0 1
law 25854
subst 25847 25848 193 25853 25855
intro 25856
gen 25857
mp 25841 25845 25858
mp 4 25837 25859"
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
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n4) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n4)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n11) → False)) → False) → ((((n11 * n12) + n15) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ n3) + n15) = n4) → False)) → False) → (n13 = 0)) → ((((∀ n15 : Nat, (((n4 + n15) = n3) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n4 + n15) = n3) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n3) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n3) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n13) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)) → False)) → False) → False)) → False) → ((n5 = ((n12 * n13) * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n4) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n3) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n9)) → False)) → False) → False)) → False) → ((n5 * n7) = ((n6 * n8) * n9)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n0)) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ n0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (Nat.succ n0)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n7 = 0) → (n8 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n7) → False)) → False) → ((((n7 * n8) + n10) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n0)) + n10) = n1) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n1 + n10) = (Nat.succ n0)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n1 + n10) = (Nat.succ n0)) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n0)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 * n4) = (n3 * n5))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n4) + n9) = n3) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n3) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n9) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n4)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n10 = 0) → (n11 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n10) → False)) → False) → ((((n10 * n11) + n14) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ n3)) + n14) = n4) → False)) → False) → (n12 = 0)) → ((((∀ n14 : Nat, (((n4 + n14) = (Nat.succ n3)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n4 + n14) = (Nat.succ n3)) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ n3)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n4) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n4) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n12) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n4) * n1))) + n13)) → False)) → False) → False)) → False) → ((n5 = ((n11 * n12) * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n4) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n3) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n3) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n4)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n12 = 0) → (n13 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n12) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n12) → False)) → False) → ((((n12 * n13) + n15) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ n3)) + n15) = n4) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n4 + n15) = (Nat.succ n3)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n4 + n15) = (Nat.succ n3)) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n3)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n6 = (n10 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 * n8) = (n7 * n6))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n4) + n10) = n2)) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n4))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n11)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n11)) ∧ (((n11 * n12) + n15) = n10))))) ∧ ((((∃ n15 : Nat, (((Nat.succ n3) + n15) = n4)) → (n13 = 0)) ∧ ((∃ n15 : Nat, ((n4 + n15) = n3)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n4 + n15) = n3) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n3)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n3) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n13) = n16))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)))) ∧ (n5 = ((n12 * n13) * n14)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n4))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)))))))) → ((((∃ n10 : Nat, (((Nat.succ n3) + n10) = n4)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n3) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n9)))) → ((n5 * n7) = ((n6 * n8) * n9)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)))))))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ n0)) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ n0))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (Nat.succ n0)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n6)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n7)))))))) ∧ ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n7)) ∧ (((n7 * n8) + n10) = n6))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ n0)) + n10) = n1)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n1 + n10) = (Nat.succ n0))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n1 + n10) = (Nat.succ n0)) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n0))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (n2 = (n8 * n9)))))))))) → ((n2 * n4) = (n3 * n5))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n4) + n9) = n3)) → ((∃ n9 : Nat, (((Nat.succ n3) + n9) = n2)) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n9) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n9)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n4))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n15))) + n10)))))))) ∧ ((((n10 = 0) → (n11 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n10)) ∧ (((n10 * n11) + n14) = n9))))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ n3)) + n14) = n4)) → (n12 = 0)) ∧ ((∃ n14 : Nat, ((n4 + n14) = (Nat.succ n3))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n4 + n14) = (Nat.succ n3)) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ n3))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n4)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n4) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n12) = n15))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n4) * n1))) + n13)))) ∧ (n5 = ((n11 * n12) * n13)))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n4) * n1))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n3)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n3) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n11)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n4))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n12)))))))) ∧ ((((n12 = 0) → (n13 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n12)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n12)) ∧ (((n12 * n13) + n15) = n11))))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ n3)) + n15) = n4)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n4 + n15) = (Nat.succ n3))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n4 + n15) = (Nat.succ n3)) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n3))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ (n10 = (n13 * n14)))))))))) ∧ (n6 = (n10 * n9)))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)))))))) → ((n5 * n8) = (n7 * n6))))))))))))))))))) :=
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
