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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n13
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n7
s 72
+ 73 3
v n11
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
= 24 76
imp 104 9
all 105
imp 106 9
imp 107 68
all 108
all 109
v n6
s 111
+ 112 3
v n9
s 114
s 115
* 116 5
s 117
= 113 118
imp 119 9
all 120
imp 121 9
* 3 118
+ 123 111
= 13 124
imp 125 9
all 126
imp 127 9
imp 128 9
imp 122 129
imp 130 9
imp 131 9
imp 110 132
imp 133 9
imp 134 9
imp 22 135
imp 136 9
imp 137 9
all 138
imp 139 9
imp 140 9
all 141
imp 142 9
= 32 0
= 13 0
imp 144 145
+ 1 3
= 147 39
imp 148 9
all 149
imp 150 9
v n5
= 31 152
imp 153 9
all 154
imp 155 9
* 39 32
+ 157 3
= 158 152
imp 159 9
imp 156 160
imp 161 9
imp 162 9
all 163
imp 164 9
imp 151 165
imp 166 9
imp 146 167
imp 168 9
v n8
s 170
+ 171 3
= 172 72
imp 173 9
all 174
imp 175 9
= 5 0
imp 176 177
+ 72 3
= 179 170
imp 180 9
all 181
imp 182 9
v n10
+ 184 32
= 185 75
v n16
= 24 187
imp 188 9
all 189
imp 190 9
imp 191 68
all 192
all 193
s 152
+ 195 3
v n14
s 197
* 198 5
s 199
= 196 200
imp 201 9
all 202
imp 203 9
* 3 200
+ 205 152
= 13 206
imp 207 9
all 208
imp 209 9
imp 210 9
imp 204 211
imp 212 9
imp 213 9
imp 194 214
imp 215 9
imp 216 9
imp 22 217
imp 218 9
imp 219 9
all 220
imp 221 9
imp 222 9
all 223
imp 224 9
v n15
= 24 226
imp 227 9
all 228
imp 229 9
imp 230 68
all 231
all 232
s 39
+ 234 3
s 25
* 236 5
s 237
= 235 238
imp 239 9
all 240
imp 241 9
* 3 238
+ 243 39
= 13 244
imp 245 9
all 246
imp 247 9
imp 248 9
imp 242 249
imp 250 9
imp 251 9
imp 233 252
imp 253 9
imp 254 9
imp 22 255
imp 256 9
imp 257 9
all 258
imp 259 9
imp 260 9
all 261
imp 262 9
= 24 170
imp 264 9
all 265
imp 266 9
imp 267 68
all 268
all 269
s 32
+ 271 3
* 112 5
s 273
= 272 274
imp 275 9
all 276
imp 277 9
* 3 274
+ 279 32
= 13 280
imp 281 9
all 282
imp 283 9
imp 284 9
imp 278 285
imp 286 9
imp 287 9
imp 270 288
imp 289 9
imp 290 9
imp 22 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 296 9
all 297
imp 298 9
* 5 3
* 300 152
= 301 13
imp 302 9
imp 299 303
imp 304 9
imp 305 9
imp 263 306
imp 307 9
imp 308 9
imp 225 309
imp 310 9
imp 311 9
imp 186 312
imp 313 9
imp 314 9
all 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
imp 323 9
all 324
imp 325 9
imp 183 326
imp 327 9
imp 178 328
imp 329 9
* 73 184
s 331
= 31 332
imp 333 9
all 334
imp 335 9
* 3 332
+ 337 5
= 75 338
imp 339 9
all 340
imp 341 9
imp 342 9
imp 336 343
imp 344 9
* 13 5
* 346 3
= 152 347
imp 348 9
imp 345 349
imp 350 9
imp 351 9
imp 330 352
imp 353 9
imp 354 9
imp 169 355
imp 356 9
imp 357 9
imp 143 358
imp 359 9
imp 360 9
imp 103 361
imp 362 9
imp 363 9
all 364
imp 365 9
imp 366 9
all 367
imp 368 9
imp 369 9
all 370
imp 371 9
imp 372 9
all 373
imp 374 9
imp 375 9
all 376
imp 377 9
imp 378 9
all 379
imp 380 9
all 381
all 382
all 383
all 384
all 385"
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
+ 69 1
= 890 112
imp 891 89
imp 494 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 315 900
all 901
all 902
= 17 0
= 5 0
imp 904 905
= 7 127
imp 907 89
all 908
imp 909 89
+ 419 1
= 911 127
imp 912 89
imp 910 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 564 918
imp 919 89
imp 906 920
imp 921 89
imp 894 922
all 923
all 924
all 925
all 926
imp 905 191
imp 311 897
imp 929 89
imp 928 930
imp 931 89
imp 932 89
all 933
imp 934 89
all 935
all 936
= 0 0
imp 186 938
+ 127 112
= 940 435
v n10
= 169 942
imp 943 89
all 944
imp 945 89
imp 946 286
all 947
all 948
+ 634 1
s 761
* 951 5
s 952
= 950 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 435
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 949 967
imp 968 89
imp 969 89
imp 247 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
= 169 794
imp 979 89
all 980
imp 981 89
imp 982 286
all 983
all 984
s 590
* 986 5
s 987
= 633 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 127
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
imp 1001 89
imp 985 1002
imp 1003 89
imp 1004 89
imp 247 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 169 761
imp 1014 89
all 1015
imp 1016 89
imp 1017 286
all 1018
all 1019
* 844 5
s 1021
= 736 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 112
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 247 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 59 0
= 1048 17
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
imp 1013 1053
imp 1054 89
imp 1055 89
imp 978 1056
imp 1057 89
imp 1058 89
imp 941 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 204 1073
imp 1074 89
imp 939 1075
imp 1076 89
imp 186 1077
all 1078
all 1079
+ 435 112
= 1081 583
v n11
= 169 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 286
all 1088
all 1089
s 794
* 1091 5
s 1092
= 950 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 435
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
imp 1106 89
imp 1090 1107
imp 1108 89
imp 1109 89
imp 247 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
= 633 953
imp 1119 89
all 1120
imp 1121 89
+ 958 127
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1122 1128
imp 1129 89
imp 1130 89
imp 949 1131
imp 1132 89
imp 1133 89
imp 247 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
* 59 127
= 1143 17
+ 986 1
= 1145 583
imp 1146 89
all 1147
imp 1148 89
= 127 0
imp 1149 1150
+ 583 1
= 1152 590
imp 1153 89
all 1154
imp 1155 89
+ 794 112
= 1157 942
v n15
= 169 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 286
all 1164
all 1165
v n13
s 1167
* 1168 5
s 1169
= 950 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 435
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1166 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
v n14
= 169 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 286
all 1201
all 1202
v n12
s 1204
* 1205 5
s 1206
= 633 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1203 1221
imp 1222 89
imp 1223 89
imp 247 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
* 59 761
= 1233 17
imp 1234 89
imp 1047 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
imp 1240 89
imp 1195 1241
imp 1242 89
imp 1243 89
imp 1158 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1156 1258
imp 1259 89
imp 1151 1260
imp 1261 89
imp 1144 1262
imp 1047 1263
imp 1142 1264
imp 1118 1265
imp 1082 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
all 1273
= 7 0
imp 1275 89
all 1276
imp 1277 89
= 51 0
imp 1278 1279
+ 0 112
= 1281 127
= 950 988
imp 1283 89
all 1284
imp 1285 89
+ 993 435
= 17 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1286 1292
imp 1293 89
imp 1294 89
imp 985 1295
imp 1296 89
imp 1297 89
imp 247 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
= 633 234
imp 1307 89
all 1308
imp 1309 89
+ 239 127
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1310 1316
imp 1317 89
imp 1318 89
imp 289 1319
imp 1320 89
imp 1321 89
imp 247 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
* 59 51
= 1331 17
imp 1332 89
imp 1047 1333
imp 1334 89
imp 1335 89
imp 1330 1336
imp 1337 89
imp 1338 89
imp 1306 1339
imp 1340 89
imp 1341 89
imp 1282 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 97 1356
imp 1357 89
imp 1280 1358
imp 1359 89
all 1360
imp 186 89
imp 1362 204
all 1363
all 1364
= 736 234
imp 1366 89
all 1367
imp 1368 89
+ 239 112
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 1377 89
imp 289 1378
imp 1379 89
imp 1380 89
imp 247 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
= 1 51
imp 1389 1390
all 1391
= 736 857
imp 1393 89
all 1394
imp 1395 89
+ 862 112
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 1404 89
imp 851 1405
imp 1406 89
imp 1407 89
imp 247 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
= 169 590
imp 1417 89
all 1418
imp 1419 89
imp 1420 286
all 1421
all 1422
* 634 5
s 1424
= 736 1425
imp 1426 89
all 1427
imp 1428 89
* 1 1425
+ 1430 112
= 17 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
imp 1438 89
imp 1423 1439
imp 1440 89
imp 1441 89
imp 247 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
* 168 1
= 5 1451
imp 1452 89
imp 1450 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1416 1458
all 1459
all 1460
= 633 1425
imp 1462 89
all 1463
imp 1464 89
+ 1430 127
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1465 1471
imp 1472 89
imp 1473 89
imp 1423 1474
imp 1475 89
imp 1476 89
imp 247 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1450 104
imp 1485 1486
all 1487
all 1488
all 1489
imp 1047 1144
imp 1142 1491
imp 1118 1492
imp 1082 1493
imp 1262 1494
all 1495
all 1496
all 1497
all 1498
all 1499
all 1500
all 1501
+ 369 17
= 1503 127
= 950 127
imp 1505 89
all 1506
imp 1507 89
imp 1508 905
= 128 435
imp 1510 89
all 1511
imp 1512 89
+ 590 112
= 1514 761
= 169 1167
imp 1516 89
all 1517
imp 1518 89
imp 1519 286
all 1520
all 1521
s 1083
* 1523 5
s 1524
= 950 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 435
= 17 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1538 89
imp 1522 1539
imp 1540 89
imp 1541 89
imp 247 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
= 169 1204
imp 1551 89
all 1552
imp 1553 89
imp 1554 286
all 1555
all 1556
s 942
* 1558 5
s 1559
= 633 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 127
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
imp 1573 89
imp 1557 1574
imp 1575 89
imp 1576 89
imp 247 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
* 59 435
= 1586 17
imp 1587 89
imp 1047 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1592 89
imp 1593 89
imp 1550 1594
imp 1595 89
imp 1596 89
imp 1515 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1513 1611
imp 1612 89
imp 1509 1613
imp 1614 89
= 950 632
imp 1616 89
all 1617
imp 1618 89
imp 1619 191
= 633 435
imp 1621 89
all 1622
imp 1623 89
+ 986 112
= 1625 761
= 169 1205
imp 1627 89
all 1628
imp 1629 89
imp 1630 286
all 1631
all 1632
s 1558
* 1634 5
s 1635
= 633 1636
imp 1637 89
all 1638
imp 1639 89
* 1 1636
+ 1641 127
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1640 1647
imp 1648 89
imp 1649 89
imp 1633 1650
imp 1651 89
imp 1652 89
imp 247 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1144 89
imp 1047 1662
imp 1663 89
imp 1664 89
imp 1661 1665
imp 1666 89
imp 1667 89
imp 1550 1668
imp 1669 89
imp 1670 89
imp 1626 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1624 1685
imp 1686 89
imp 1620 1687
imp 1688 89
s 634
+ 1690 1
= 1691 632
imp 1692 89
all 1693
imp 1694 89
imp 1695 216
= 1625 951
= 169 1168
imp 1698 89
all 1699
imp 1700 89
imp 1701 286
all 1702
all 1703
s 1523
* 1705 5
s 1706
= 950 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 435
= 17 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
imp 1720 89
imp 1704 1721
imp 1722 89
imp 1723 89
imp 247 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
+ 435 127
* 59 1733
= 1734 17
imp 1735 89
imp 1047 1736
imp 1737 89
imp 1738 89
imp 1661 1739
imp 1740 89
imp 1741 89
imp 1732 1742
imp 1743 89
imp 1744 89
imp 1697 1745
imp 1746 89
imp 1747 89
all 1748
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
imp 638 1759
imp 1760 89
imp 1696 1761
imp 1762 89
imp 1689 1763
imp 1615 1764
imp 1504 1765
all 1766
all 1767
all 1768
all 1769
all 1770
imp 843 315
all 1772
all 1773
= 736 17
imp 1775 89
all 1776
imp 1777 89
imp 1778 191
imp 1142 1665
imp 1780 89
imp 1781 89
imp 1118 1782
imp 1783 89
imp 1784 89
imp 1082 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 446 1799
imp 1800 89
imp 1779 1801
imp 1802 89
imp 1803 191
imp 1778 1804
all 1805
all 1806
all 1807
= 633 112
imp 1809 89
all 1810
imp 1811 89
imp 1812 905
= 113 127
imp 1814 89
all 1815
imp 1816 89
+ 583 112
= 1818 590
= 950 1560
imp 1820 89
all 1821
imp 1822 89
+ 1565 435
= 17 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1823 1829
imp 1830 89
imp 1831 89
imp 1557 1832
imp 1833 89
imp 1834 89
imp 247 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
= 633 1093
imp 1844 89
all 1845
imp 1846 89
+ 1098 127
= 17 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1847 1853
imp 1854 89
imp 1855 89
imp 1090 1856
imp 1857 89
imp 1858 89
imp 247 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 1591
imp 1868 89
imp 1869 89
imp 1843 1870
imp 1871 89
imp 1872 89
imp 1819 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1817 1887
imp 1888 89
imp 1813 1889
imp 1890 89
imp 1812 191
imp 1867 1665
imp 1893 89
imp 1894 89
imp 1843 1895
imp 1896 89
imp 1897 89
imp 1819 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1817 1912
imp 1913 89
imp 1892 1914
imp 1915 89
imp 1916 104
imp 1891 1917
all 1918
all 1919
all 1920
all 1921
imp 180 1279
= 940 127
imp 1013 1336
imp 1925 89
imp 1926 89
imp 1306 1927
imp 1928 89
imp 1929 89
imp 1924 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 92 1944
imp 1945 89
imp 1923 1946
imp 1947 89
all 1948
= 633 369
imp 1950 89
all 1951
imp 1952 89
imp 1953 191
= 736 127
imp 1955 89
all 1956
imp 1957 89
+ 844 112
= 1959 590
= 169 1523
imp 1961 89
all 1962
imp 1963 89
imp 1964 286
all 1965
all 1966
s 1091
* 1968 5
s 1969
= 633 1970
imp 1971 89
all 1972
imp 1973 89
* 1 1970
+ 1975 127
= 17 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1974 1981
imp 1982 89
imp 1983 89
imp 1967 1984
imp 1985 89
imp 1986 89
imp 247 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 1665
imp 1996 89
imp 1997 89
imp 1843 1998
imp 1999 89
imp 2000 89
imp 1960 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 1958 2015
imp 2016 89
imp 1954 2017
imp 2018 89
+ 855 1
= 2020 369
imp 2021 89
all 2022
imp 2023 89
imp 2024 216
= 736 632
imp 2026 89
all 2027
imp 2028 89
= 1959 986
= 950 1636
imp 2031 89
all 2032
imp 2033 89
+ 1641 435
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2041 89
imp 2042 89
imp 1633 2043
imp 2044 89
imp 2045 89
imp 247 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 1995 1739
imp 2055 89
imp 2056 89
imp 2054 2057
imp 2058 89
imp 2059 89
imp 2030 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2029 2074
imp 2075 89
imp 2025 2076
imp 2077 89
imp 2019 2078
imp 1891 2079
all 2080
all 2081
all 2082
all 2083
imp 1803 89
all 2085
imp 2086 89
all 2087
all 2088
imp 1047 89
all 2090
hyp
spec 888 17 2092
= 1145 1207
imp 2094 89
all 2095
imp 2096 89
+ 1212 590
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 2105 89
imp 1203 2106
imp 2107 89
imp 2108 89
imp 247 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
+ 844 1
= 2118 1636
imp 2119 89
all 2120
imp 2121 89
+ 1641 583
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 2130 89
imp 1633 2131
imp 2132 89
imp 2133 89
imp 247 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
= 112 0
imp 2143 904
= 7 435
imp 2145 89
all 2146
imp 2147 89
* 127 112
+ 2149 1
= 2150 435
imp 2151 89
imp 2148 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 430 2157
imp 2158 89
imp 2144 2159
imp 2160 89
+ 1091 1
= 2162 761
imp 2163 89
all 2164
imp 2165 89
imp 2166 905
+ 761 1
= 2168 794
imp 2169 89
all 2170
imp 2171 89
+ 1083 112
= 2173 1204
v n17
= 169 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 286
all 2180
all 2181
s 1159
* 2183 5
s 2184
= 950 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 435
= 17 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 89
imp 2182 2199
imp 2200 89
imp 2201 89
imp 247 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
v n16
= 169 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 286
all 2216
all 2217
s 1196
* 2219 5
s 2220
= 633 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 127
= 17 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
imp 2234 89
imp 2218 2235
imp 2236 89
imp 2237 89
imp 247 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 1591
imp 2247 89
imp 2248 89
imp 2210 2249
imp 2250 89
imp 2251 89
imp 2174 2252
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
imp 2172 2266
imp 2267 89
imp 2167 2268
imp 2269 89
* 951 1083
s 2271
= 7 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 5
= 1204 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
= 435 82
imp 2286 89
imp 2285 2287
imp 2288 89
imp 2289 89
imp 2270 2290
imp 2291 89
imp 2292 89
imp 2161 2293
imp 2294 89
imp 2295 89
imp 2142 2296
imp 2297 89
imp 2298 89
imp 2117 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
= 169 986
imp 2320 89
all 2321
imp 2322 89
imp 2323 286
all 2324
all 2325
* 1690 5
s 2327
= 736 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 112
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
imp 2326 2342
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
imp 2353 89
all 2354
spec 888 6 2092
= 1145 1170
imp 2357 89
all 2358
imp 2359 89
+ 1175 590
= 17 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2360 2366
imp 2367 89
imp 2368 89
imp 1166 2369
imp 2370 89
imp 2371 89
imp 247 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
= 2118 1707
imp 2381 89
all 2382
imp 2383 89
+ 1712 583
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2391 89
imp 2392 89
imp 1704 2393
imp 2394 89
imp 2395 89
imp 247 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
+ 1558 1
= 2405 794
imp 2406 89
all 2407
imp 2408 89
imp 2409 905
+ 794 1
= 2411 942
imp 2412 89
all 2413
imp 2414 89
+ 1204 112
= 2416 1167
v n18
= 169 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 286
all 2423
all 2424
s 2211
* 2426 5
s 2427
= 950 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 435
= 17 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2425 2442
imp 2443 89
imp 2444 89
imp 247 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
= 633 2185
imp 2454 89
all 2455
imp 2456 89
+ 2190 127
= 17 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
imp 2465 89
imp 2182 2466
imp 2467 89
imp 2468 89
imp 247 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 1591
imp 2478 89
imp 2479 89
imp 2453 2480
imp 2481 89
imp 2482 89
imp 2417 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2415 2497
imp 2498 89
imp 2410 2499
imp 2500 89
* 1091 1204
s 2502
= 7 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 5
= 1167 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 2287
imp 2517 89
imp 2518 89
imp 2501 2519
imp 2520 89
imp 2521 89
imp 2161 2522
imp 2523 89
imp 2524 89
imp 2404 2525
imp 2526 89
imp 2527 89
imp 2380 2528
imp 2529 89
imp 2530 89
all 2531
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
imp 2545 89
all 2546
imp 2547 89
= 890 127
imp 2549 89
imp 494 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 311 2555
imp 2556 89
imp 928 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
spec 936 5 2092
spec 2562 1 2563
= 1145 2221
imp 2565 89
all 2566
imp 2567 89
+ 2226 590
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2568 2574
imp 2575 89
imp 2576 89
imp 2218 2577
imp 2578 89
imp 2579 89
imp 247 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
= 169 2219
imp 2589 89
all 2590
imp 2591 89
imp 2592 286
all 2593
all 2594
s 1205
* 2596 5
s 2597
= 2118 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 583
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2611 89
imp 2595 2612
imp 2613 89
imp 2614 89
imp 247 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
+ 1523 1
= 2624 942
imp 2625 89
all 2626
imp 2627 89
imp 2628 905
+ 942 1
= 2630 1083
imp 2631 89
all 2632
imp 2633 89
+ 1167 112
= 2635 1196
v n19
= 169 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 286
all 2642
all 2643
s 2175
* 2645 5
s 2646
= 950 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 435
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 89
imp 2644 2661
imp 2662 89
imp 2663 89
imp 247 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
= 633 2428
imp 2673 89
all 2674
imp 2675 89
+ 2433 127
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2676 2682
imp 2683 89
imp 2684 89
imp 2425 2685
imp 2686 89
imp 2687 89
imp 247 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 1591
imp 2697 89
imp 2698 89
imp 2672 2699
imp 2700 89
imp 2701 89
imp 2636 2702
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
imp 2713 89
all 2714
imp 2715 89
imp 2634 2716
imp 2717 89
imp 2629 2718
imp 2719 89
* 1558 1167
s 2721
= 7 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 5
= 1196 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 2287
imp 2736 89
imp 2737 89
imp 2720 2738
imp 2739 89
imp 2740 89
imp 2161 2741
imp 2742 89
imp 2743 89
imp 2623 2744
imp 2745 89
imp 2746 89
imp 2588 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
= 2118 435
imp 2768 89
all 2769
imp 2770 89
imp 2771 191
+ 435 1
= 2773 583
imp 2774 89
all 2775
imp 2776 89
+ 761 112
= 2778 794
= 950 1207
imp 2780 89
all 2781
imp 2782 89
+ 1212 435
= 17 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 2791 89
imp 1203 2792
imp 2793 89
imp 2794 89
imp 247 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
= 633 1525
imp 2804 89
all 2805
imp 2806 89
+ 1530 127
= 17 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2807 2813
imp 2814 89
imp 2815 89
imp 1522 2816
imp 2817 89
imp 2818 89
imp 247 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 1665
imp 2828 89
imp 2829 89
imp 2803 2830
imp 2831 89
imp 2832 89
imp 2779 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2777 2847
imp 2848 89
imp 2772 2849
imp 2850 89
imp 2851 89
all 2852
= 1145 17
imp 2854 89
all 2855
imp 2856 89
imp 2857 191
= 25 590
imp 2859 89
all 2860
imp 2861 89
= 1081 942
imp 1195 1782
imp 2864 89
imp 2865 89
imp 2863 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2862 2880
imp 2881 89
imp 2858 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
spec 2088 127 2092
spec 2887 112 2888
= 1145 2185
imp 2890 89
all 2891
imp 2892 89
+ 2190 590
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
imp 2182 2902
imp 2903 89
imp 2904 89
imp 247 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
= 169 2183
imp 2914 89
all 2915
imp 2916 89
imp 2917 286
all 2918
all 2919
s 1168
* 2921 5
s 2922
= 2118 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 583
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 2920 2937
imp 2938 89
imp 2939 89
imp 247 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
+ 1205 1
= 2949 1083
imp 2950 89
all 2951
imp 2952 89
imp 2953 905
+ 1083 1
= 2955 1204
imp 2956 89
all 2957
imp 2958 89
+ 1196 112
= 2960 1159
v n20
= 169 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 286
all 2967
all 2968
s 2418
* 2970 5
s 2971
= 950 2972
imp 2973 89
all 2974
imp 2975 89
* 1 2972
+ 2977 435
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2976 2983
imp 2984 89
imp 2985 89
imp 2969 2986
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
= 633 2647
imp 2998 89
all 2999
imp 3000 89
+ 2652 127
= 17 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3001 3007
imp 3008 89
imp 3009 89
imp 2644 3010
imp 3011 89
imp 3012 89
imp 247 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 1591
imp 3022 89
imp 3023 89
imp 2997 3024
imp 3025 89
imp 3026 89
imp 2961 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 2959 3041
imp 3042 89
imp 2954 3043
imp 3044 89
* 1523 1196
s 3046
= 7 3047
imp 3048 89
all 3049
imp 3050 89
* 1 3047
+ 3052 5
= 1159 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3051 3058
imp 3059 89
imp 3060 2287
imp 3061 89
imp 3062 89
imp 3045 3063
imp 3064 89
imp 3065 89
imp 2161 3066
imp 3067 89
imp 3068 89
imp 2948 3069
imp 3070 89
imp 3071 89
imp 2913 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
* 844 794
s 3093
= 7 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 5
= 942 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
imp 3107 89
all 3108
* 168 942
s 3110
= 7 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 5
= 1083 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
= 1204 259
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 257 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
all 3137
spec 406 761 2092
spec 3138 590 3139
spec 3127 127 3140
= 1145 2428
imp 3142 89
all 3143
imp 3144 89
+ 2433 590
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 2425 3154
imp 3155 89
imp 3156 89
imp 247 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
= 169 2426
imp 3166 89
all 3167
imp 3168 89
imp 3169 286
all 3170
all 3171
s 2219
* 3173 5
s 3174
= 2118 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 583
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3188 89
imp 3172 3189
imp 3190 89
imp 3191 89
imp 247 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
+ 1168 1
= 3201 1204
imp 3202 89
all 3203
imp 3204 89
imp 3205 905
+ 1204 1
= 3207 1167
imp 3208 89
all 3209
imp 3210 89
+ 1159 112
= 3212 2211
v n21
= 169 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 286
all 3219
all 3220
s 2637
* 3222 5
s 3223
= 950 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 435
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 89
imp 3221 3238
imp 3239 89
imp 3240 89
imp 247 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
= 633 2972
imp 3250 89
all 3251
imp 3252 89
+ 2977 127
= 17 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3253 3259
imp 3260 89
imp 3261 89
imp 2969 3262
imp 3263 89
imp 3264 89
imp 247 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 1591
imp 3274 89
imp 3275 89
imp 3249 3276
imp 3277 89
imp 3278 89
imp 3213 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3211 3293
imp 3294 89
imp 3206 3295
imp 3296 89
* 1205 1159
s 3298
= 7 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 5
= 2211 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
imp 3312 2287
imp 3313 89
imp 3314 89
imp 3297 3315
imp 3316 89
imp 3317 89
imp 2161 3318
imp 3319 89
imp 3320 89
imp 3200 3321
imp 3322 89
imp 3323 89
imp 3165 3324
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
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
* 590 583
* 3345 435
= 3346 82
imp 3347 89
imp 3060 3348
imp 3349 89
imp 3350 89
imp 3045 3351
imp 3352 89
imp 3353 89
imp 2161 3354
imp 3355 89
imp 3356 89
imp 2948 3357
imp 3358 89
imp 3359 89
imp 2913 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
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
spec 3342 82 2092
= 2624 2221
imp 3379 89
all 3380
imp 3381 89
+ 2226 1083
= 17 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3382 3388
imp 3389 89
imp 3390 89
imp 2218 3391
imp 3392 89
imp 3393 89
imp 247 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
= 2150 794
imp 3403 89
imp 2148 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 430 3409
imp 3410 89
imp 2144 3411
imp 3412 89
* 583 435
* 3414 127
= 3415 82
imp 3416 89
imp 2735 3417
imp 3418 89
imp 3419 89
imp 2720 3420
imp 3421 89
imp 3422 89
imp 3413 3423
imp 3424 89
imp 3425 89
imp 2623 3426
imp 3427 89
imp 3428 89
imp 3402 3429
imp 3430 89
imp 3431 89
all 3432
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
spec 3375 127 2092
= 2405 1170
imp 3445 89
all 3446
imp 3447 89
+ 1175 942
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3456 89
imp 1166 3457
imp 3458 89
imp 3459 89
imp 247 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
= 2162 1707
imp 3469 89
all 3470
imp 3471 89
+ 1712 794
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3472 3478
imp 3479 89
imp 3480 89
imp 1704 3481
imp 3482 89
imp 3483 89
imp 247 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
= 583 0
imp 3493 904
= 302 590
imp 3495 89
all 3496
imp 3497 89
= 7 761
imp 3499 89
all 3500
imp 3501 89
* 590 112
+ 3503 1
= 3504 761
imp 3505 89
imp 3502 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3498 3511
imp 3512 89
imp 3494 3513
imp 3514 89
* 435 127
* 3516 112
= 3517 82
imp 3518 89
imp 2516 3519
imp 3520 89
imp 3521 89
imp 2501 3522
imp 3523 89
imp 3524 89
imp 3515 3525
imp 3526 89
imp 3527 89
imp 3492 3528
imp 3529 89
imp 3530 89
imp 3468 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
spec 3441 112 2092
= 2162 1207
imp 3544 89
all 3545
imp 3546 89
+ 1212 794
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3547 3553
imp 3554 89
imp 3555 89
imp 1203 3556
imp 3557 89
imp 3558 89
imp 247 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
+ 951 1
= 3568 1636
imp 3569 89
all 3570
imp 3571 89
+ 1641 761
= 17 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
imp 3580 89
imp 1633 3581
imp 3582 89
imp 3583 89
imp 247 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
= 435 0
imp 3593 1150
= 302 583
imp 3595 89
all 3596
imp 3597 89
= 7 590
imp 3599 89
all 3600
imp 3601 89
+ 3414 1
= 3603 590
imp 3604 89
imp 3602 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3598 3610
imp 3611 89
imp 3594 3612
imp 3613 89
* 2149 17
* 127 5
* 3616 1
= 3615 3617
imp 3618 89
imp 2285 3619
imp 3620 89
imp 3621 89
imp 2270 3622
imp 3623 89
imp 3624 89
imp 3614 3625
imp 3626 89
imp 3627 89
imp 3592 3628
imp 3629 89
imp 3630 89
imp 3567 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
spec 3540 17 2092
= 3568 1525
imp 3641 89
all 3642
imp 3643 89
+ 1530 761
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3644 3650
imp 3651 89
imp 3652 89
imp 1522 3653
imp 3654 89
imp 3655 89
imp 247 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
= 1145 1970
imp 3665 89
all 3666
imp 3667 89
+ 1975 590
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3668 3674
imp 3675 89
imp 3676 89
imp 1967 3677
imp 3678 89
imp 3679 89
imp 247 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 1150 2143
= 302 435
imp 3690 89
all 3691
imp 3692 89
= 7 583
imp 3694 89
all 3695
imp 3696 89
+ 3516 1
= 3698 583
imp 3699 89
imp 3697 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3693 3705
imp 3706 89
imp 3689 3707
imp 3708 89
= 3568 590
imp 3710 89
all 3711
imp 3712 89
imp 3713 904
+ 590 1
= 3715 761
imp 3716 89
all 3717
imp 3718 89
+ 942 112
= 3720 1083
= 950 2221
imp 3722 89
all 3723
imp 3724 89
+ 2226 435
= 17 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
imp 3733 89
imp 2218 3734
imp 3735 89
imp 3736 89
imp 247 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
= 633 1170
imp 3746 89
all 3747
imp 3748 89
+ 1175 127
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3749 3755
imp 3756 89
imp 3757 89
imp 1166 3758
imp 3759 89
imp 3760 89
imp 247 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
* 59 583
= 3770 17
imp 3771 89
imp 1047 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 3777 89
imp 3745 3778
imp 3779 89
imp 3780 89
imp 3721 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3719 3795
imp 3796 89
imp 3714 3797
imp 3798 89
* 986 942
s 3800
= 7 3801
imp 3802 89
all 3803
imp 3804 89
* 1 3801
+ 3806 5
= 1083 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3805 3812
imp 3813 89
* 419 5
* 419 1
= 3815 3816
imp 3817 89
imp 3814 3818
imp 3819 89
imp 3820 89
imp 3799 3821
imp 3822 89
imp 3823 89
imp 3709 3824
imp 3825 89
imp 3826 89
imp 3688 3827
imp 3828 89
imp 3829 89
imp 3664 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
spec 3637 5 2092
= 1145 1560
imp 3837 89
all 3838
imp 3839 89
+ 1565 590
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3840 3846
imp 3847 89
imp 3848 89
imp 1557 3849
imp 3850 89
imp 3851 89
imp 247 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 169 1558
imp 3861 89
all 3862
imp 3863 89
imp 3864 286
all 3865
all 3866
s 951
* 3868 5
s 3869
= 2118 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 583
= 17 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
imp 3883 89
imp 3867 3884
imp 3885 89
imp 3886 89
imp 247 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 1149 905
imp 1232 1591
imp 3897 89
imp 3898 89
imp 1195 3899
imp 3900 89
imp 3901 89
imp 1158 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 1156 3916
imp 3917 89
imp 3896 3918
imp 3919 89
= 82 82
imp 3921 89
imp 3107 3922
imp 3923 89
imp 3924 89
imp 3920 3925
imp 3926 89
imp 3927 89
imp 2161 3928
imp 3929 89
imp 3930 89
imp 3895 3931
imp 3932 89
imp 3933 89
imp 3860 3934
imp 3935 89
spec 3833 1 2092
mp 3860 2092 2092
mp 3895 2092 2092
mp 2161 2092 2092
mp 3920 2092 2092
mp 3107 2092 2092
refl 82
law 3943
mp 3921 3942 3944
intro 3945
mp 3924 3941 3946
intro 3947
mp 3927 3940 3948
intro 3949
mp 3930 3939 3950
intro 3951
mp 3933 3938 3952
intro 3953
mp 3936 3937 3954
intro 3955
mp 3835 3836 3956
intro 3957
mp 3639 3640 3958
intro 3959
mp 3542 3543 3960
intro 3961
mp 3443 3444 3962
intro 3963
mp 3377 3378 3964
intro 3965
mp 3344 2092 3966
intro 3967
gen 3968
mp 3109 3141 3969
intro 3970
dne 3971
mp 3092 2092 3972
intro 3973
gen 3974
mp 2853 2889 3975
intro 3976
dne 3977
mp 2767 2092 3978
intro 3979
gen 3980
mp 934 2564 3981
intro 3982
dne 3983
mp 2548 2092 3984
intro 3985
gen 3986
mp 2355 2356 3987
intro 3988
dne 3989
mp 2319 2092 3990
intro 3991
gen 3992
mp 2091 2093 3993
intro 3994
dne 3995
gen 3996
gen 3997
gen 3998
gen 3999
gen 4000
intro 4001
s 369
+ 4003 1
= 4004 17
imp 4005 89
all 4006
imp 4007 89
imp 4008 191
= 25 369
imp 4010 89
all 4011
imp 4012 89
= 1081 844
= 950 1970
imp 4015 89
all 4016
imp 4017 89
+ 1975 435
= 17 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4018 4024
imp 4025 89
imp 4026 89
imp 1967 4027
imp 4028 89
imp 4029 89
imp 247 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 1782
imp 4039 89
imp 4040 89
imp 4014 4041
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
imp 4052 89
all 4053
imp 4054 89
imp 4013 4055
imp 4056 89
imp 4009 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
all 4062
imp 2088 4063
all 4064
imp 311 191
= 25 0
imp 4067 89
all 4068
imp 4069 89
= 1081 0
= 950 234
imp 4072 89
all 4073
imp 4074 89
+ 239 435
= 17 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 89
imp 289 4084
imp 4085 89
imp 4086 89
imp 247 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 1782
imp 4096 89
imp 4097 89
imp 4071 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4070 4112
imp 4113 89
imp 4066 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
all 4119
ind 2088
imp 315 938
imp 216 89
all 4123
imp 4124 89
= 940 0
imp 4095 1056
imp 4127 89
imp 4128 89
imp 4126 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4125 4143
imp 4144 89
imp 4122 4145
imp 4146 89
spec 4117 0 2092
imp 315 4147
spec 1079 0 2092
spec 4149 1 4150
= 0 1
imp 4152 89
imp 4153 315
imp 97 4154
spec 210 0 2092
spec 4155 1 4156
spec 97 1 2092
mp 97 4157 4158
refl 0
law 4160
subst 191 0 1 2092 4161
mp 191 2092 4162
intro 4163
mp 4153 4159 4164
mp 315 4151 4165
mp 4147 4148 4166
intro 4167
mp 4119 2092 4168
intro 4169
imp 315 1279
imp 4095 1927
imp 4172 89
imp 4173 89
imp 4126 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4125 4188
imp 4189 89
imp 4171 4190
imp 4191 89
spec 4117 51 2092
= 1 5
refl 1
law 4195
subst 4194 1 0 2092 4196
spec 1360 0 2092
subst 4192 0 1 4197 4198
mp 4192 4193 4199
intro 4200
mp 4119 2092 4201
intro 4202
mp 192 4170 4203
intro 4204
dne 4205
gen 4206
mp 4120 4121 4207
spec 198 1 2092
mp 192 4209 2092
= 2020 112
imp 4211 89
all 4212
imp 4213 89
imp 4214 191
= 113 632
imp 4216 89
all 4217
imp 4218 89
= 1818 986
imp 2054 1895
imp 4221 89
imp 4222 89
imp 4220 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4219 4237
imp 4238 89
imp 4215 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
= 633 17
imp 4245 89
all 4246
imp 4247 89
imp 4248 191
= 25 127
imp 4250 89
all 4251
imp 4252 89
= 1081 590
imp 1843 1782
imp 4255 89
imp 4256 89
imp 4254 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4253 4271
imp 4272 89
imp 4249 4273
imp 4274 89
imp 4275 89
all 4276
= 950 17
imp 4278 89
all 4279
imp 4280 89
imp 4281 191
= 25 435
imp 4283 89
all 4284
imp 4285 89
= 1081 761
imp 1550 1782
imp 4288 89
imp 4289 89
imp 4287 4290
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
imp 4301 89
all 4302
imp 4303 89
imp 4286 4304
imp 4305 89
imp 4282 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
spec 4311 1 2092
= 1691 127
imp 4313 89
all 4314
imp 4315 89
imp 4316 191
= 128 634
imp 4318 89
all 4319
imp 4320 89
= 1514 951
imp 1585 1665
imp 4323 89
imp 4324 89
imp 1732 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4321 4342
imp 4343 89
imp 4317 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
= 950 369
imp 4350 89
all 4351
imp 4352 89
imp 4353 191
= 736 435
imp 4355 89
all 4356
imp 4357 89
= 1959 761
imp 1550 1998
imp 4360 89
imp 4361 89
imp 4359 4362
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
imp 4373 89
all 4374
imp 4375 89
imp 4358 4376
imp 4377 89
imp 4354 4378
imp 4379 89
imp 4380 89
all 4381
= 2118 17
imp 4383 89
all 4384
imp 4385 89
imp 4386 191
= 25 583
imp 4388 89
all 4389
imp 4390 89
= 1081 794
imp 2803 1782
imp 4393 89
imp 4394 89
imp 4392 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4391 4409
imp 4410 89
imp 4387 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
spec 4416 6 2092
s 844
+ 4418 1
= 4419 435
imp 4420 89
all 4421
imp 4422 89
imp 4423 191
= 2773 844
imp 4425 89
all 4426
imp 4427 89
= 2778 1091
= 950 2598
imp 4430 89
all 4431
imp 4432 89
+ 2603 435
= 17 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4433 4439
imp 4440 89
imp 4441 89
imp 2595 4442
imp 4443 89
imp 4444 89
imp 247 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 2830
imp 4454 89
imp 4455 89
imp 4429 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4428 4470
imp 4471 89
imp 4424 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4316 216
imp 1585 1739
imp 4479 89
imp 4480 89
imp 1732 4481
imp 4482 89
imp 4483 89
imp 4322 4484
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
imp 4495 89
all 4496
imp 4497 89
imp 4321 4498
imp 4499 89
imp 4478 4500
imp 4501 89
spec 4475 8 2092
= 4419 5
imp 4504 89
all 4505
imp 4506 89
= 18 0
imp 4507 4508
= 8 844
imp 4510 89
all 4511
imp 4512 89
= 940 1091
+ 583 435
* 59 4515
= 4516 17
imp 4517 89
imp 1047 4518
imp 4519 89
imp 4520 89
imp 1013 4521
imp 4522 89
imp 4523 89
imp 4453 4524
imp 4525 89
imp 4526 89
imp 4514 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4513 4541
imp 4542 89
imp 4509 4543
imp 4544 89
= 1 127
refl 112
law 4547
subst 4546 112 168 2092 4548
= 950 112
imp 4550 89
all 4551
imp 4552 89
imp 4553 905
= 113 435
imp 4555 89
all 4556
imp 4557 89
= 1818 761
imp 1550 1870
imp 4560 89
imp 4561 89
imp 4559 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4558 4576
imp 4577 89
imp 4554 4578
imp 4579 89
= 2118 127
imp 4581 89
all 4582
imp 4583 89
imp 4584 904
= 128 583
imp 4586 89
all 4587
imp 4588 89
= 1514 794
imp 1585 3775
imp 4591 89
imp 4592 89
imp 2803 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4589 4610
imp 4611 89
imp 4585 4612
imp 4613 89
= 2118 632
imp 4615 89
all 4616
imp 4617 89
imp 4618 191
= 633 583
imp 4620 89
all 4621
imp 4622 89
= 1625 794
imp 2803 1668
imp 4625 89
imp 4626 89
imp 4624 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4623 4641
imp 4642 89
imp 4619 4643
imp 4644 89
= 4419 632
imp 4646 89
all 4647
imp 4648 89
imp 4649 4067
= 633 844
imp 4651 89
all 4652
imp 4653 89
= 1625 1091
+ 583 127
* 59 4656
= 4657 17
imp 4658 89
imp 1047 4659
imp 4660 89
imp 4661 89
imp 1661 4662
imp 4663 89
imp 4664 89
imp 4453 4665
imp 4666 89
imp 4667 89
imp 4655 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4654 4682
imp 4683 89
imp 4650 4684
imp 4685 89
imp 4645 4686
imp 4614 4687
= 1145 435
imp 4689 89
all 4690
imp 4691 89
imp 4692 905
= 2773 590
imp 4694 89
all 4695
imp 4696 89
= 2778 942
imp 2827 1591
imp 4699 89
imp 4700 89
imp 1195 4701
imp 4702 89
imp 4703 89
imp 4698 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4697 4718
imp 4719 89
imp 4693 4720
imp 4721 89
= 1145 634
imp 4723 89
all 4724
imp 4725 89
imp 4726 191
= 950 590
imp 4728 89
all 4729
imp 4730 89
+ 951 112
= 4732 942
= 633 1707
imp 4734 89
all 4735
imp 4736 89
+ 1712 127
= 17 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4744 89
imp 4745 89
imp 1704 4746
imp 4747 89
imp 4748 89
imp 247 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 1665
imp 4758 89
imp 4759 89
imp 1195 4760
imp 4761 89
imp 4762 89
imp 4733 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4731 4777
imp 4778 89
imp 4727 4779
imp 4780 89
s 986
+ 4782 1
= 4783 634
imp 4784 89
all 4785
imp 4786 89
imp 4787 216
= 950 986
imp 4789 89
all 4790
imp 4791 89
= 4732 1558
= 950 2923
imp 4794 89
all 4795
imp 4796 89
+ 2928 435
= 17 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4797 4803
imp 4804 89
imp 4805 89
imp 2920 4806
imp 4807 89
imp 4808 89
imp 247 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4757 1739
imp 4818 89
imp 4819 89
imp 4817 4820
imp 4821 89
imp 4822 89
imp 4793 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4792 4837
imp 4838 89
imp 4788 4839
imp 4840 89
imp 4781 4841
imp 4722 4842
all 4843
= 3568 112
imp 4845 89
all 4846
imp 4847 89
imp 4848 905
= 113 761
imp 4850 89
all 4851
imp 4852 89
= 1818 1083
imp 3745 1870
imp 4855 89
imp 4856 89
imp 4854 4857
imp 4858 89
imp 4859 89
all 4860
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
imp 4853 4871
imp 4872 89
imp 4849 4873
imp 4874 89
= 3568 369
imp 4876 89
all 4877
imp 4878 89
imp 4879 191
= 736 761
imp 4881 89
all 4882
imp 4883 89
= 1959 1083
imp 3745 1998
imp 4886 89
imp 4887 89
imp 4885 4888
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
imp 4899 89
all 4900
imp 4901 89
imp 4884 4902
imp 4903 89
imp 4880 4904
imp 4905 89
+ 3868 1
= 4907 369
imp 4908 89
all 4909
imp 4910 89
imp 4911 216
= 736 951
imp 4913 89
all 4914
imp 4915 89
= 1959 1523
= 950 3175
imp 4918 89
all 4919
imp 4920 89
+ 3180 435
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 4929 89
imp 3172 4930
imp 4931 89
imp 4932 89
imp 247 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 2057
imp 4942 89
imp 4943 89
imp 4917 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4916 4958
imp 4959 89
imp 4912 4960
imp 4961 89
imp 4906 4962
imp 4875 4963
all 4964
all 4965
spec 2083 127 2092
spec 4966 17 4967
spec 4844 5 4968
spec 4688 1 4969
mp 4580 4970 2092
mp 4380 4971 2092
subst 4545 168 112 4549 4972
mp 4502 4503 4973
intro 4974
mp 4477 2092 4975
intro 4976
gen 4977
mp 4382 4417 4978
intro 4979
dne 4980
mp 4349 2092 4981
intro 4982
gen 4983
mp 4277 4312 4984
intro 4985
dne 4986
mp 4244 2092 4987
intro 4988
gen 4989
mp 196 4210 4990
intro 4991
dne 4992
mp 4062 2092 4993
intro 4994
+ 270 1
= 4996 5
imp 4997 89
all 4998
imp 4999 89
imp 5000 1279
= 8 168
imp 5002 89
all 5003
imp 5004 89
= 940 634
= 950 3870
imp 5007 89
all 5008
imp 5009 89
+ 3875 435
= 17 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5010 5016
imp 5017 89
imp 5018 89
imp 3867 5019
imp 5020 89
imp 5021 89
imp 247 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 1927
imp 5031 89
imp 5032 89
imp 5006 5033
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
imp 5044 89
all 5045
imp 5046 89
imp 5005 5047
imp 5048 89
imp 5001 5049
imp 5050 89
spec 4060 51 2092
= 4004 5
imp 5053 89
all 5054
imp 5055 89
imp 5056 1279
= 8 369
imp 5058 89
all 5059
imp 5060 89
= 940 844
imp 4038 1927
imp 5063 89
imp 5064 89
imp 5062 5065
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
imp 5076 89
all 5077
imp 5078 89
imp 5061 5079
imp 5080 89
imp 5057 5081
imp 5082 89
spec 1360 6 2092
subst 5083 0 1 4197 5084
mp 5051 5052 5085
intro 5086
mp 4062 2092 5087
intro 5088
mp 192 4995 5089
intro 5090
dne 5091
gen 5092
intro 5093
gen 5094
mp 4065 4208 5095
mp 2089 4002 5096
intro 5097
imp 1812 89
= 112 17
imp 5100 89
= 17 112
imp 5102 89
= 112 1
imp 5104 89
= 633 5
imp 5106 89
all 5107
imp 5108 89
imp 5105 5109
imp 706 5110
spec 210 17 2092
spec 5111 112 5112
= 950 5
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
= 8 435
imp 5119 89
all 5120
imp 5121 89
imp 5118 5122
spec 1364 112 2092
spec 5123 17 5124
mp 5099 5125 2092
mp 1817 5113 5126
= 1 112
refl 17
law 5129
subst 5128 17 112 2092 5130
mp 5100 2092 5131
intro 5132
mp 5103 5127 5133
imp 1695 4508
imp 1661 4521
imp 5136 89
imp 5137 89
imp 1732 5138
imp 5139 89
imp 5140 89
imp 1697 5141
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
imp 5152 89
all 5153
imp 5154 89
imp 638 5155
imp 5156 89
imp 5135 5157
imp 5158 89
imp 1619 905
imp 1661 1591
imp 5161 89
imp 5162 89
imp 1550 5163
imp 5164 89
imp 5165 89
imp 1626 5166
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
imp 1624 5180
imp 5181 89
imp 5160 5182
imp 5183 89
imp 1508 904
imp 1550 4593
imp 5186 89
imp 5187 89
imp 1515 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 1513 5202
imp 5203 89
imp 5185 5204
imp 5205 89
+ 632 5
= 5207 435
imp 2771 2143
* 59 590
= 5210 17
imp 5211 89
imp 1047 5212
imp 5213 89
imp 5214 89
imp 2827 5215
imp 5216 89
imp 5217 89
imp 2803 5218
imp 5219 89
imp 5220 89
imp 2779 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 2777 5235
imp 5236 89
imp 5209 5237
imp 5238 89
= 2118 634
imp 5240 89
all 5241
imp 5242 89
imp 5243 191
= 950 583
imp 5245 89
all 5246
imp 5247 89
= 4732 794
imp 2803 4760
imp 5250 89
imp 5251 89
imp 5249 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5248 5266
imp 5267 89
imp 5244 5268
imp 5269 89
= 4419 634
imp 5271 89
all 5272
imp 5273 89
= 113 0
imp 5274 5275
= 950 844
imp 5277 89
all 5278
imp 5279 89
= 4732 1091
+ 590 127
* 59 5282
= 5283 17
imp 5284 89
imp 1047 5285
imp 5286 89
imp 5287 89
imp 4757 5288
imp 5289 89
imp 5290 89
imp 4453 5291
imp 5292 89
imp 5293 89
imp 5281 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5280 5308
imp 5309 89
imp 5276 5310
imp 5311 89
imp 5270 5312
imp 5239 5313
imp 5208 5314
+ 634 17
= 5316 583
= 1145 844
imp 5318 89
all 5319
imp 5320 89
imp 5321 191
= 2118 590
imp 5323 89
all 5324
imp 5325 89
+ 1091 112
= 5327 942
= 633 2598
imp 5329 89
all 5330
imp 5331 89
+ 2603 127
= 17 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
imp 5340 89
imp 2595 5341
imp 5342 89
imp 5343 89
imp 247 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 1665
imp 5353 89
imp 5354 89
imp 1195 5355
imp 5356 89
imp 5357 89
imp 5328 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5326 5372
imp 5373 89
imp 5322 5374
imp 5375 89
= 4783 844
imp 5377 89
all 5378
imp 5379 89
imp 5380 216
= 2118 986
imp 5382 89
all 5383
imp 5384 89
= 5327 1558
imp 5352 1739
imp 5387 89
imp 5388 89
imp 4817 5389
imp 5390 89
imp 5391 89
imp 5386 5392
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
imp 5385 5406
imp 5407 89
imp 5381 5408
imp 5409 89
imp 5376 5410
imp 3920 5411
imp 5317 5412
all 5413
+ 844 17
= 5415 590
imp 3713 905
imp 3769 1591
imp 5418 89
imp 5419 89
imp 3745 5420
imp 5421 89
imp 5422 89
imp 3721 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 3719 5437
imp 5438 89
imp 5417 5439
imp 5440 89
= 3568 986
imp 5442 89
all 5443
imp 5444 89
imp 5445 191
= 1145 761
imp 5447 89
all 5448
imp 5449 89
+ 1558 112
= 5451 1083
= 633 2923
imp 5453 89
all 5454
imp 5455 89
+ 2928 127
= 17 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5456 5462
imp 5463 89
imp 5464 89
imp 2920 5465
imp 5466 89
imp 5467 89
imp 247 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 1665
imp 5477 89
imp 5478 89
imp 3745 5479
imp 5480 89
imp 5481 89
imp 5452 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5450 5496
imp 5497 89
imp 5446 5498
imp 5499 89
= 4907 986
imp 5501 89
all 5502
imp 5503 89
imp 5504 216
= 1145 951
imp 5506 89
all 5507
imp 5508 89
= 5451 1523
imp 5476 1739
imp 5511 89
imp 5512 89
imp 4941 5513
imp 5514 89
imp 5515 89
imp 5510 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5509 5530
imp 5531 89
imp 5505 5532
imp 5533 89
imp 5500 5534
imp 5441 5535
imp 5416 5536
all 5537
all 5538
= 1503 761
= 2162 127
imp 5541 89
all 5542
imp 5543 89
imp 5544 905
= 128 794
imp 5546 89
all 5547
imp 5548 89
= 1514 1204
imp 2210 1594
imp 5551 89
imp 5552 89
imp 5550 5553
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
imp 5549 5567
imp 5568 89
imp 5545 5569
imp 5570 89
= 2162 632
imp 5572 89
all 5573
imp 5574 89
imp 5575 191
= 633 794
imp 5577 89
all 5578
imp 5579 89
= 1625 1204
imp 2210 1668
imp 5582 89
imp 5583 89
imp 5581 5584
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
imp 5595 89
all 5596
imp 5597 89
imp 5580 5598
imp 5599 89
imp 5576 5600
imp 5601 89
+ 1968 1
= 5603 632
imp 5604 89
all 5605
imp 5606 89
imp 5607 216
= 633 1091
imp 5609 89
all 5610
imp 5611 89
= 1625 1205
= 169 2645
imp 5614 89
all 5615
imp 5616 89
imp 5617 286
all 5618
all 5619
s 2183
* 5621 5
s 5622
= 950 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 435
= 17 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
imp 5636 89
imp 5620 5637
imp 5638 89
imp 5639 89
imp 247 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 1742
imp 5649 89
imp 5650 89
imp 5613 5651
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
imp 5662 89
all 5663
imp 5664 89
imp 5612 5665
imp 5666 89
imp 5608 5667
imp 5668 89
imp 5602 5669
imp 5571 5670
imp 5540 5671
all 5672
all 5673
all 5674
spec 1770 127 2092
spec 5675 112 5676
spec 5539 1 5677
spec 5414 17 5678
spec 5315 5 5679
mp 1955 5680 2092
mp 5206 5681 2092
mp 5184 5682 2092
mp 5159 2092 5683
intro 5684
gen 5685
mp 1957 5134 5686
intro 5687
dne 5688
mp 2078 2092 5689
intro 5690
imp 1695 191
imp 1732 1668
imp 5693 89
imp 5694 89
imp 1697 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 638 5709
imp 5710 89
imp 5692 5711
imp 5712 89
= 1 18
= 13 51
= 1 17
= 736 112
imp 5717 89
all 5718
imp 5719 89
imp 5720 1279
= 113 112
imp 5722 89
all 5723
imp 5724 89
= 1818 583
imp 1867 1336
imp 5727 89
imp 5728 89
imp 1118 5729
imp 5730 89
imp 5731 89
imp 5726 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5725 5746
imp 5747 89
imp 5721 5748
imp 5749 89
imp 5720 905
imp 1118 1870
imp 5752 89
imp 5753 89
imp 5726 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5725 5768
imp 5769 89
imp 5751 5770
imp 5771 89
= 633 127
imp 5773 89
all 5774
imp 5775 89
imp 5776 904
= 128 127
imp 5778 89
all 5779
imp 5780 89
= 1514 590
imp 1843 4593
imp 5783 89
imp 5784 89
imp 5782 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5781 5799
imp 5800 89
imp 5777 5801
imp 5802 89
imp 5776 191
imp 1843 4325
imp 5805 89
imp 5806 89
imp 5782 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5781 5821
imp 5822 89
imp 5804 5823
imp 5824 89
= 17 1
imp 5825 5826
imp 5803 5827
= 950 435
imp 5829 89
all 5830
imp 5831 89
imp 5832 905
= 2773 435
imp 5834 89
all 5835
imp 5836 89
= 2778 761
imp 1550 4701
imp 5839 89
imp 5840 89
imp 5838 5841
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
imp 5852 89
all 5853
imp 5854 89
imp 5837 5855
imp 5856 89
imp 5833 5857
imp 5858 89
imp 5832 191
imp 1550 2830
imp 5861 89
imp 5862 89
imp 5838 5863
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
imp 5874 89
all 5875
imp 5876 89
imp 5837 5877
imp 5878 89
imp 5860 5879
imp 5880 89
imp 5881 104
imp 5859 5882
all 5883
= 2118 112
imp 5885 89
all 5886
imp 5887 89
imp 5888 905
= 113 583
imp 5890 89
all 5891
imp 5892 89
= 1818 794
imp 2803 1870
imp 5895 89
imp 5896 89
imp 5894 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5893 5911
imp 5912 89
imp 5889 5913
imp 5914 89
imp 5888 191
imp 2803 1895
imp 5917 89
imp 5918 89
imp 5894 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5893 5933
imp 5934 89
imp 5916 5935
imp 5936 89
imp 5937 104
imp 5915 5938
all 5939
all 5940
spec 1921 17 2092
spec 5941 17 5942
spec 5884 5 5943
spec 5828 51 5944
imp 910 904
= 1514 127
imp 1306 4593
imp 5948 89
imp 5949 89
imp 5947 5950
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
imp 5961 89
all 5962
imp 5963 89
imp 706 5964
imp 5965 89
imp 5946 5966
imp 5967 89
subst 5968 112 17 2092 2092
mp 5772 5945 5969
spec 1948 17 2092
mp 5750 5970 5971
refl 5
law 5973
subst 5716 5 51 5972 5974
= 302 51
imp 1689 191
imp 1619 5977
imp 4413 191
imp 4386 5979
all 5980
spec 1807 112 2092
spec 5981 168 5982
spec 5978 1 5983
= 7 632
imp 5985 89
all 5986
imp 5987 89
subst 4546 112 17 2092 4548
spec 92 168 2092
subst 5988 17 112 5989 5990
mp 1953 5984 5991
mp 2019 5992 2092
subst 4194 1 0 5993 4196
add0 51
law 5995
subst 5976 0 1 5994 5996
subst 5715 51 5 5975 5997
refl 8
law 5999
subst 5714 8 51 5998 6000
imp 5988 1279
= 1625 127
imp 1661 1336
imp 6004 89
imp 6005 89
imp 1306 6006
imp 6007 89
imp 6008 89
imp 6003 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 5109 6023
imp 6024 89
imp 6002 6025
imp 6026 89
= 369 193
refl 168
law 6029
subst 6028 17 112 5989 6030
spec 1948 168 2092
subst 6027 168 369 6031 6032
subst 5713 51 8 6001 6033
mp 2078 2092 6034
intro 6035
mp 5101 5691 6036
intro 6037
dne 6038
mp 2078 2092 6039
intro 6040
= 13 0
imp 1508 191
imp 1550 4325
imp 6044 89
imp 6045 89
imp 1515 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 1513 6060
imp 6061 89
imp 6043 6062
imp 6063 89
imp 6064 191
imp 1508 6065
spec 5981 17 5982
spec 6066 5 6067
mp 1812 6068 2092
mp 1891 6069 2092
subst 5716 5 0 6070 5974
= 2 0
= 113 369
imp 6073 89
all 6074
imp 6075 89
imp 706 5117
imp 1508 6077
= 2118 5
imp 6079 89
all 6080
imp 6081 89
imp 108 6082
imp 4386 6083
all 6084
spec 125 369 2092
spec 6085 17 6086
spec 6078 168 6087
mp 1812 6088 2092
spec 102 17 2092
mp 6076 6089 6090
mp 1953 5984 6091
mp 2019 6092 2092
subst 4194 1 0 6093 4196
add0 0
law 6095
subst 6072 0 1 6094 6096
subst 6042 0 5 6071 6097
subst 5714 8 0 6098 6000
= 1691 5
imp 6100 89
all 6101
imp 6102 89
imp 6103 938
= 8 634
imp 6105 89
all 6106
imp 6107 89
= 940 951
imp 1732 1056
imp 6110 89
imp 6111 89
imp 6109 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6108 6126
imp 6127 89
imp 6104 6128
imp 6129 89
imp 6103 6130
spec 1079 369 2092
spec 6131 168 6132
= 1691 6
imp 6134 89
all 6135
imp 6136 89
imp 5117 6137
spec 175 369 2092
spec 6138 17 6139
mp 1812 6140 2092
mp 2024 6133 6141
subst 5713 0 8 6099 6142
mp 2078 2092 6143
intro 6144
mp 5099 6041 6145
intro 6146
dne 6147
intro 6148
intro 6149
gen 6150
gen 6151
gen 6152
gen 6153
mp 2084 5098 6154
intro 6155
spec 888 1 2092
= 169 17
imp 6158 89
all 6159
imp 6160 89
imp 6161 1279
= 25 17
imp 6163 89
all 6164
imp 6165 89
= 1081 435
imp 1142 1336
imp 6168 89
imp 6169 89
imp 978 6170
imp 6171 89
imp 6172 89
imp 6167 6173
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
imp 6184 89
all 6185
imp 6186 89
imp 6166 6187
imp 6188 89
imp 6162 6189
imp 6190 89
* 52 51
= 6192 1
+ 5 0
= 6194 5
+ 17 0
= 6196 17
= 1331 5
imp 6198 5750
imp 1389 6199
imp 1485 6200
imp 1485 6201
imp 6197 6202
+ 112 0
= 6204 112
= 950 1022
imp 6206 89
all 6207
imp 6208 89
+ 1027 435
= 17 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
imp 6217 89
imp 1020 6218
imp 6219 89
imp 6220 89
imp 247 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
= 633 1022
imp 6230 89
all 6231
imp 6232 89
+ 1027 127
= 17 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6233 6239
imp 6240 89
imp 6241 89
imp 1020 6242
imp 6243 89
imp 6244 89
imp 247 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 5776 1279
imp 1585 1336
imp 6255 89
imp 6256 89
imp 1843 6257
imp 6258 89
imp 6259 89
imp 5782 6260
imp 6261 89
imp 6262 89
all 6263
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
imp 5781 6274
imp 6275 89
imp 6254 6276
imp 6277 89
imp 1332 6278
imp 1389 6279
imp 6253 6280
imp 6229 6281
imp 6205 6282
all 6283
+ 127 0
= 6285 127
imp 5832 1279
imp 2827 1336
imp 6288 89
imp 6289 89
imp 1550 6290
imp 6291 89
imp 6292 89
imp 5838 6293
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
imp 6304 89
all 6305
imp 6306 89
imp 5837 6307
imp 6308 89
imp 6287 6309
imp 6310 89
imp 1332 6311
imp 1389 6312
imp 1013 6313
imp 1306 6314
imp 6286 6315
all 6316
all 6317
= 2118 583
imp 6319 89
all 6320
imp 6321 89
imp 6322 1279
= 1152 583
imp 6324 89
all 6325
imp 6326 89
= 1157 794
imp 1232 1336
imp 6329 89
imp 6330 89
imp 2803 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6327 6348
imp 6349 89
imp 6323 6350
imp 6351 89
imp 1332 6352
imp 1047 6353
imp 1142 6354
imp 978 6355
imp 6167 6356
all 6357
all 6358
all 6359
= 1145 590
imp 6361 89
all 6362
imp 6363 89
imp 6364 1150
= 3715 590
imp 6366 89
all 6367
imp 6368 89
= 3720 942
imp 3769 1238
imp 6371 89
imp 6372 89
imp 1195 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6369 6390
imp 6391 89
imp 6365 6392
imp 6393 89
imp 1144 6394
imp 1047 6395
imp 1867 6396
imp 1118 6397
imp 5726 6398
all 6399
all 6400
all 6401
all 6402
= 3568 583
imp 6404 89
all 6405
imp 6406 89
imp 6407 1150
= 1152 761
imp 6409 89
all 6410
imp 6411 89
= 1157 1083
imp 3745 1241
imp 6414 89
imp 6415 89
imp 6413 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6412 6430
imp 6431 89
imp 6408 6432
imp 6433 89
imp 1144 6434
imp 1047 6435
imp 1142 6436
imp 1843 6437
imp 4254 6438
all 6439
all 6440
all 6441
all 6442
all 6443
spec 1273 5 2092
spec 6444 5 6445
spec 6403 51 6446
spec 6360 0 6447
spec 6318 1 6448
spec 6284 1 6449
spec 6203 51 6450
add0 5
law 6452
mp 6195 6451 6453
mp 843 6454 2092
mp 843 6455 2092
mp 301 6456 2092
* 5 51
* 6458 51
= 6459 1
spec 53 1 2092
= 6459 52
refl 6192
law 6463
subst 6462 52 1 6461 6464
subst 6460 52 1 6461 6465
mp 6193 6457 6466
mp 6191 2092 6467
intro 6468
gen 6469
mp 887 6157 6470
intro 6471
dne 6472
gen 6473
mp 1949 6156 6474
intro 6475
= 736 953
imp 6477 89
all 6478
imp 6479 89
+ 958 112
= 17 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6480 6486
imp 6487 89
imp 6488 89
imp 949 6489
imp 6490 89
imp 6491 89
imp 247 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
spec 888 127 2092
= 127 112
= 435 127
= 69 193
imp 6506 89
all 6507
= 59 0
imp 6509 89
spec 198 59 2092
= 0 59
imp 315 4153
spec 189 0 2092
spec 6513 59 6514
= 302 148
imp 6516 89
all 6517
imp 6518 89
imp 315 6519
imp 564 6520
spec 322 5 2092
spec 6521 1 6522
= 736 1560
imp 6524 89
all 6525
imp 6526 89
+ 1565 112
= 17 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
imp 6535 89
imp 1557 6536
imp 6537 89
imp 6538 89
imp 247 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 315
spec 1773 583 2092
spec 6548 5 6549
mp 1867 6550 2092
mp 311 6523 6551
= 736 988
imp 6553 89
all 6554
imp 6555 89
+ 993 112
= 17 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
imp 6564 89
imp 985 6565
imp 6566 89
imp 6567 89
imp 247 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 315
spec 1773 112 2092
spec 6577 1 6578
mp 1047 6579 2092
mp 315 6552 6580
mp 319 6515 6581
= 1 69
refl 59
law 6584
subst 6583 59 0 2092 6585
mp 6512 6582 6586
intro 6587
mp 6510 6511 6588
= 583 435
* 583 193
* 435 193
= 6591 6592
* 590 193
= 6594 6591
= 590 583
imp 6595 6596
* 761 193
= 6598 221
= 761 5
imp 6599 6600
all 6601
spec 229 583 2092
spec 6602 435 6603
spec 6597 1 6604
* 590 1
* 583 1
= 6606 6607
* 590 419
= 6609 1
* 69 583
* 435 69
* 419 590
= 6613 1
= 127 1
* 69 435
* 419 583
= 6617 1
* 17 435
* 5 6619
* 583 419
= 1 6621
= 6621 1
* 5 17
* 435 6624
* 17 112
* 583 6626
= 6627 1
* 435 17
* 5 6629
* 583 112
* 17 6631
= 6632 70
* 1 583
= 6607 6634
spec 66 435 2092
spec 6635 17 6636
refl 6630
law 6638
subst 6633 6629 6619 6637 6639
* 5 435
* 6641 17
* 17 583
* 6643 1
* 17 6607
= 6644 6645
* 148 1
* 112 59
= 6647 6648
all 6649
spec 86 5 2092
spec 6650 435 6651
spec 6646 17 6652
* 435 5
* 6654 17
* 583 17
* 6656 112
* 1 112
= 6657 6658
spec 6635 5 6636
refl 6655
law 6661
subst 6659 6654 6641 6660 6662
= 1 6657
* 6656 1
* 583 70
= 6665 6666
* 590 5
* 6668 1
* 590 59
= 6669 6670
all 6671
spec 86 435 2092
spec 6672 5 6673
spec 6667 17 6674
subst 6664 6655 6625 6675 6662
subst 6628 6655 6642 6663 6676
subst 6628 6642 6630 6653 6677
subst 6628 6630 6620 6640 6678
= 6621 6607
= 324 6658
spec 66 17 2092
spec 6681 5 6682
refl 6612
law 6684
subst 6680 69 6624 6683 6685
subst 6623 6625 6620 6679 6686
subst 6622 6612 6620 6687 6685
* 6624 435
* 6626 1
* 17 324
= 6690 6691
spec 6650 17 6651
spec 6692 435 6693
= 6617 6634
refl 6616
law 6696
subst 6695 69 6624 6683 6697
subst 6618 6689 6620 6694 6698
subst 6618 6620 6612 6688 6699
= 1 6617
= 2118 1525
imp 6702 89
all 6703
imp 6704 89
+ 1530 583
= 17 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6705 6711
imp 6712 89
imp 6713 89
imp 1522 6714
imp 6715 89
imp 6716 89
imp 247 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
= 5282 761
imp 2166 3593
* 59 794
= 6728 17
imp 6729 89
imp 1047 6730
imp 6731 89
imp 6732 89
imp 2246 6733
imp 6734 89
imp 6735 89
imp 2210 6736
imp 6737 89
imp 6738 89
imp 2174 6739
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
imp 6750 89
all 6751
imp 6752 89
imp 2172 6753
imp 6754 89
imp 6727 6755
imp 6756 89
imp 2409 3493
* 59 942
= 6759 17
imp 6760 89
imp 1047 6761
imp 6762 89
imp 6763 89
imp 2477 6764
imp 6765 89
imp 6766 89
imp 2453 6767
imp 6768 89
imp 6769 89
imp 2417 6770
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
imp 6781 89
all 6782
imp 6783 89
imp 2415 6784
imp 6785 89
imp 6758 6786
imp 6787 89
+ 761 435
= 6789 794
* 324 583
= 6791 127
imp 6500 6792
imp 6725 6793
imp 2117 6794
imp 6790 6795
imp 6788 6796
= 590 0
imp 2628 6798
* 59 1083
= 6800 17
imp 6801 89
imp 1047 6802
imp 6803 89
imp 6804 89
imp 2696 6805
imp 6806 89
imp 6807 89
imp 2672 6808
imp 6809 89
imp 6810 89
imp 2636 6811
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
imp 2634 6825
imp 6826 89
imp 6799 6827
imp 6828 89
+ 794 583
= 6830 942
= 3568 1170
imp 6832 89
all 6833
imp 6834 89
+ 1175 761
= 17 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6835 6841
imp 6842 89
imp 6843 89
imp 1166 6844
imp 6845 89
imp 6846 89
imp 247 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
= 736 1093
imp 6856 89
all 6857
imp 6858 89
+ 1098 112
= 17 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6859 6865
imp 6866 89
imp 6867 89
imp 1090 6868
imp 6869 89
imp 6870 89
imp 247 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
= 5210 435
imp 6879 6880
imp 1232 6881
imp 6855 6882
imp 6831 6883
imp 6829 6884
all 6885
= 761 0
imp 2953 6887
* 59 1204
= 6889 17
imp 6890 89
imp 1047 6891
imp 6892 89
imp 6893 89
imp 3021 6894
imp 6895 89
imp 6896 89
imp 2997 6897
imp 6898 89
imp 6899 89
imp 2961 6900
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
imp 2959 6914
imp 6915 89
imp 6888 6916
imp 6917 89
+ 942 590
= 6919 1083
imp 6547 1234
imp 3769 6921
imp 3745 6922
imp 6920 6923
imp 6918 6924
all 6925
all 6926
= 794 0
imp 3205 6928
* 59 1167
= 6930 17
imp 6931 89
imp 1047 6932
imp 6933 89
imp 6934 89
imp 3273 6935
imp 6936 89
imp 6937 89
imp 3249 6938
imp 6939 89
imp 6940 89
imp 3213 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 3211 6955
imp 6956 89
imp 6929 6957
imp 6958 89
imp 1047 6729
imp 2246 6960
imp 2210 6961
imp 2174 6962
imp 6959 6963
all 6964
all 6965
all 6966
+ 2219 1
= 6968 1167
imp 6969 89
all 6970
imp 6971 89
imp 6972 1150
+ 1167 1
= 6974 1196
imp 6975 89
all 6976
imp 6977 89
+ 2211 112
= 6979 2175
v n22
= 169 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 286
all 6986
all 6987
s 2962
* 6989 5
s 6990
= 950 6991
imp 6992 89
all 6993
imp 6994 89
* 1 6991
+ 6996 435
= 17 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6995 7002
imp 7003 89
imp 7004 89
imp 6988 7005
imp 7006 89
imp 7007 89
imp 247 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
= 633 3224
imp 7017 89
all 7018
imp 7019 89
+ 3229 127
= 17 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7020 7026
imp 7027 89
imp 7028 89
imp 3221 7029
imp 7030 89
imp 7031 89
imp 247 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 1238
imp 7041 89
imp 7042 89
imp 7016 7043
imp 7044 89
imp 7045 89
imp 6980 7046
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
imp 6978 7060
imp 7061 89
imp 6973 7062
imp 7063 89
imp 2477 1491
imp 2453 7065
imp 2417 7066
imp 7064 7067
all 7068
all 7069
all 7070
all 7071
+ 2183 1
= 7073 583
imp 7074 89
all 7075
imp 7076 89
imp 7077 1150
= 1152 1159
imp 7079 89
all 7080
imp 7081 89
= 1157 2418
v n23
= 169 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 286
all 7089
all 7090
s 3214
* 7092 5
s 7093
= 950 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 435
= 17 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
imp 7107 89
imp 7091 7108
imp 7109 89
imp 7110 89
imp 247 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 1241
imp 7120 89
imp 7121 89
imp 7083 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7082 7136
imp 7137 89
imp 7078 7138
imp 7139 89
= 1081 1196
imp 2672 1492
imp 7141 7142
imp 7140 7143
all 7144
all 7145
all 7146
all 7147
all 7148
spec 1501 761 2092
spec 7149 590 7150
spec 7072 435 7151
spec 6967 127 7152
spec 6927 112 7153
spec 6886 17 7154
spec 6797 5 7155
mp 6757 7156 2092
mp 6726 7157 2092
mp 6725 7158 2092
mp 1843 7159 2092
mp 1013 7160 2092
subst 6701 6616 112 7161 6697
subst 6615 6616 6612 6700 7162
imp 2166 3493
imp 2246 6764
imp 7165 89
imp 7166 89
imp 2210 7167
imp 7168 89
imp 7169 89
imp 2174 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 2172 7184
imp 7185 89
imp 7164 7186
imp 7187 89
imp 2409 6798
imp 2477 6805
imp 7190 89
imp 7191 89
imp 2453 7192
imp 7193 89
imp 7194 89
imp 2417 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 2415 7209
imp 7210 89
imp 7189 7211
imp 7212 89
* 324 590
= 7214 127
imp 6500 7215
imp 6725 7216
imp 2117 7217
imp 6790 7218
imp 7213 7219
imp 2628 6887
imp 2696 6894
imp 7222 89
imp 7223 89
imp 2672 7224
imp 7225 89
imp 7226 89
imp 2636 7227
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
imp 7238 89
all 7239
imp 7240 89
imp 2634 7241
imp 7242 89
imp 7221 7243
imp 7244 89
= 1233 435
imp 6879 7246
imp 1232 7247
imp 6855 7248
imp 6831 7249
imp 7245 7250
all 7251
imp 2953 6928
imp 3021 6935
imp 7254 89
imp 7255 89
imp 2997 7256
imp 7257 89
imp 7258 89
imp 2961 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 2959 7273
imp 7274 89
imp 7253 7275
imp 7276 89
imp 6547 6729
imp 3769 7278
imp 3745 7279
imp 6920 7280
imp 7277 7281
all 7282
all 7283
= 942 0
imp 3205 7285
* 59 1196
= 7287 17
imp 7288 89
imp 1047 7289
imp 7290 89
imp 7291 89
imp 3273 7292
imp 7293 89
imp 7294 89
imp 3249 7295
imp 7296 89
imp 7297 89
imp 3213 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 3211 7312
imp 7313 89
imp 7286 7314
imp 7315 89
imp 1047 6760
imp 2246 7317
imp 2210 7318
imp 2174 7319
imp 7316 7320
all 7321
all 7322
all 7323
spec 7072 583 7151
spec 7324 127 7325
spec 7284 112 7326
spec 7252 17 7327
spec 7220 5 7328
mp 7188 7329 2092
mp 6726 7330 2092
mp 6725 7331 2092
mp 1843 7332 2092
mp 1013 7333 2092
subst 6614 112 6612 7163 7334
* 5 6643
= 1 6613
* 6624 583
spec 6692 583 6693
* 1 590
= 6613 7340
refl 6611
law 7342
subst 7341 69 6624 6683 7343
subst 6614 7338 7336 7339 7344
subst 7337 6611 7336 7345 7343
* 583 6624
* 590 6626
= 7348 1
* 5 6656
* 17 3503
= 7351 70
= 6606 7340
spec 66 583 2092
spec 7353 17 7354
refl 7350
law 7356
subst 7352 6656 6643 7355 7357
* 5 583
* 7359 17
* 17 590
* 7361 1
* 17 6606
= 7362 7363
spec 6650 583 6651
spec 7364 17 7365
* 583 5
* 7367 17
* 590 17
* 7369 112
= 7370 6658
spec 7353 5 7354
refl 7368
law 7373
subst 7371 7367 7359 7372 7374
= 1 7370
* 7369 1
* 590 70
= 7377 7378
* 761 5
* 7380 1
* 761 59
= 7381 7382
all 7383
spec 86 583 2092
spec 7384 5 7385
spec 7379 17 7386
subst 7376 7368 7347 7387 7374
subst 7349 7368 7360 7375 7388
subst 7349 7360 7350 7366 7389
subst 7349 7350 7336 7358 7390
= 6609 6606
* 583 69
refl 7393
law 7394
subst 7392 69 6624 6683 7395
subst 6610 7347 7336 7391 7396
subst 6610 7336 6611 7346 7397
subst 6610 6611 6612 7335 7398
subst 6608 69 193 2092 7399
mp 6593 6605 7400
mp 6590 2092 7401
intro 7402
gen 7403
mp 6508 6589 7404
intro 7405
dne 7406
mp 6505 2092 7407
intro 7408
gen 7409
mp 2091 2093 7410
intro 7411
dne 7412
mp 6504 2092 7413
intro 7414
gen 7415
mp 6502 6503 7416
intro 7417
dne 7418
mp 5100 2092 7419
intro 7420
gen 7421
mp 6502 6503 7422
intro 7423
dne 7424
mp 37 2092 7425
intro 7426
gen 7427
mp 1816 5126 7428
intro 7429
dne 7430
mp 104 2092 7431
intro 7432
spec 6066 1 6067
mp 1812 7434 2092
mp 1916 7435 2092
subst 4194 1 0 7436 4196
subst 5826 0 1 7437 6070
mp 104 2092 7438
intro 7439
mp 5099 7433 7440
intro 7441
dne 7442
intro 7443
intro 7444
gen 7445
gen 7446
gen 7447
gen 7448
mp 1922 6476 7449
intro 7450
mp 1779 2092 2092
intro 7452
intro 7453
mp 1802 2092 7454
intro 7455
dne 7456
mp 1778 7457 2092
intro 7458
intro 7459
gen 7460
gen 7461
gen 7462
mp 1808 7451 7463
intro 7464
imp 1416 315
all 7466
imp 1773 7467
all 7468
imp 1389 315
all 7470
ind 1773
spec 1391 1 2092
mp 1389 7473 2092
subst 4194 1 51 7474 4196
spec 306 0 2092
subst 315 51 1 7475 7476
intro 7477
gen 7478
mp 7471 7472 7479
= 5 374
imp 7481 89
imp 1047 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 2353 7487
spec 1460 5 2092
spec 7488 1 7489
mp 1416 7490 2092
subst 5716 5 1451 2092 5974
= 302 369
imp 7493 89
all 7494
imp 7495 89
= 302 632
imp 7497 89
all 7498
imp 7499 89
= 302 639
imp 7501 89
all 7502
imp 7503 89
imp 315 7504
imp 7500 7505
spec 322 168 2092
spec 7506 1 7507
spec 306 17 2092
mp 7496 7508 7509
imp 1047 315
spec 7511 1 2092
mp 1450 7512 2092
mp 315 7510 7513
subst 315 1451 5 7492 7514
intro 7515
mp 1452 2092 2092
intro 7517
intro 7518
mp 1454 2092 7519
intro 7520
dne 7521
mp 1452 7516 7522
intro 7523
mp 1450 2092 2092
intro 7525
intro 7526
mp 1454 2092 7527
intro 7528
dne 7529
mp 1450 7524 7530
intro 7531
mp 1455 7532 2092
mp 311 2092 7533
intro 7534
gen 7535
mp 1457 7491 7536
intro 7537
dne 7538
intro 7539
gen 7540
intro 7541
gen 7542
mp 7469 7480 7543
mp 1774 7465 7544
intro 7545
imp 5274 4508
imp 4757 4521
imp 7548 89
imp 7549 89
imp 4453 7550
imp 7551 89
imp 7552 89
imp 5281 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 5280 7567
imp 7568 89
imp 7547 7569
imp 7570 89
+ 112 17
= 7572 0
imp 5380 7573
+ 590 583
* 59 7575
= 7576 17
imp 7577 89
imp 1047 7578
imp 7579 89
imp 7580 89
imp 5352 7581
imp 7582 89
imp 7583 89
imp 4817 7584
imp 7585 89
imp 7586 89
imp 5386 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 5385 7601
imp 7602 89
imp 7574 7603
imp 7604 89
imp 5504 4126
+ 761 590
* 59 7607
= 7608 17
imp 7609 89
imp 1047 7610
imp 7611 89
imp 7612 89
imp 5476 7613
imp 7614 89
imp 7615 89
imp 4941 7616
imp 7617 89
imp 7618 89
imp 5510 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 5509 7633
imp 7634 89
imp 7606 7635
imp 7636 89
* 634 1
* 1021 7638
* 7639 940
* 986 17
= 7640 7641
* 951 112
s 7643
+ 7644 1
= 7645 3870
imp 7646 89
all 7647
imp 7648 89
+ 3875 7643
= 17 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7649 7655
imp 7656 89
imp 7657 89
imp 3867 7658
imp 7659 89
imp 7660 89
imp 247 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
* 1091 127
s 7670
+ 7671 1
= 7672 1970
imp 7673 89
all 7674
imp 7675 89
+ 1975 7670
= 17 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7676 7682
imp 7683 89
imp 7684 89
imp 1967 7685
imp 7686 89
imp 7687 89
imp 247 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
* 1558 435
s 7697
+ 7698 1
= 7699 1636
imp 7700 89
all 7701
imp 7702 89
+ 1641 7697
= 17 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7703 7709
imp 7710 89
imp 7711 89
imp 1633 7712
imp 7713 89
imp 7714 89
imp 247 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
+ 844 634
= 7724 986
+ 986 844
= 7726 951
* 1523 583
s 7728
+ 7729 1
= 7730 1707
imp 7731 89
all 7732
imp 7733 89
+ 1712 7728
= 17 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7734 7740
imp 7741 89
imp 7742 89
imp 1704 7743
imp 7744 89
imp 7745 89
imp 247 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
= 736 1970
imp 7755 89
all 7756
imp 7757 89
+ 1975 112
= 17 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7758 7764
imp 7765 89
imp 7766 89
imp 1967 7767
imp 7768 89
imp 7769 89
imp 247 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
* 7641 1
* 7779 1733
= 7780 7643
= 5603 951
imp 7782 89
all 7783
imp 7784 89
= 1733 0
imp 7785 7786
= 3568 1091
imp 7788 89
all 7789
imp 7790 89
+ 1523 112
= 7792 1205
= 633 3175
imp 7794 89
all 7795
imp 7796 89
+ 3180 127
= 17 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7797 7803
imp 7804 89
imp 7805 89
imp 3172 7806
imp 7807 89
imp 7808 89
imp 247 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
+ 794 761
* 59 7818
= 7819 17
imp 7820 89
imp 1047 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
imp 7826 89
imp 5648 7827
imp 7828 89
imp 7829 89
imp 7793 7830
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
imp 7841 89
all 7842
imp 7843 89
imp 7791 7844
imp 7845 89
imp 7787 7846
imp 7847 89
imp 7781 7848
imp 7778 7849
imp 7723 7850
imp 7754 7851
imp 7727 7852
+ 951 986
= 7854 1091
* 1205 590
s 7856
+ 7857 1
= 7858 2598
imp 7859 89
all 7860
imp 7861 89
+ 2603 7856
= 17 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7862 7868
imp 7869 89
imp 7870 89
imp 2595 7871
imp 7872 89
imp 7873 89
imp 247 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
= 736 1636
imp 7883 89
all 7884
imp 7885 89
+ 1641 112
= 17 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
imp 7894 89
imp 1633 7895
imp 7896 89
imp 7897 89
imp 247 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
= 4516 7670
+ 1634 1
= 7908 1091
imp 7909 89
all 7910
imp 7911 89
= 4515 0
imp 7912 7913
= 2162 1558
imp 7915 89
all 7916
imp 7917 89
+ 1205 112
= 7919 1168
= 169 2970
imp 7921 89
all 7922
imp 7923 89
imp 7924 286
all 7925
all 7926
s 2426
* 7928 5
s 7929
= 950 7930
imp 7931 89
all 7932
imp 7933 89
* 1 7930
+ 7935 435
= 17 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7934 7941
imp 7942 89
imp 7943 89
imp 7927 7944
imp 7945 89
imp 7946 89
imp 247 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
= 633 5623
imp 7956 89
all 7957
imp 7958 89
+ 5628 127
= 17 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7959 7965
imp 7966 89
imp 7967 89
imp 5620 7968
imp 7969 89
imp 7970 89
imp 247 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
+ 942 794
* 59 7980
= 7981 17
imp 7982 89
imp 1047 7983
imp 7984 89
imp 7985 89
imp 7979 7986
imp 7987 89
imp 7988 89
imp 7955 7989
imp 7990 89
imp 7991 89
imp 7920 7992
imp 7993 89
imp 7994 89
all 7995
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
imp 7918 8006
imp 8007 89
imp 7914 8008
imp 8009 89
imp 7907 8010
imp 7906 8011
imp 4757 8012
imp 7882 8013
imp 7855 8014
all 8015
+ 1091 951
= 8017 1558
= 736 1707
imp 8019 89
all 8020
imp 8021 89
+ 1712 112
= 17 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8022 8028
imp 8029 89
imp 8030 89
imp 1704 8031
imp 8032 89
imp 8033 89
imp 247 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
+ 1705 1
= 8043 1558
imp 8044 89
all 8045
imp 8046 89
= 7575 0
imp 8047 8048
= 2405 1523
imp 8050 89
all 8051
imp 8052 89
+ 1168 112
= 8054 2219
= 169 3222
imp 8056 89
all 8057
imp 8058 89
imp 8059 286
all 8060
all 8061
s 2645
* 8063 5
s 8064
= 950 8065
imp 8066 89
all 8067
imp 8068 89
* 1 8065
+ 8070 435
= 17 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8069 8076
imp 8077 89
imp 8078 89
imp 8062 8079
imp 8080 89
imp 8081 89
imp 247 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
= 633 7930
imp 8091 89
all 8092
imp 8093 89
+ 7935 127
= 17 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8094 8100
imp 8101 89
imp 8102 89
imp 7927 8103
imp 8104 89
imp 8105 89
imp 247 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
+ 1083 942
* 59 8115
= 8116 17
imp 8117 89
imp 1047 8118
imp 8119 89
imp 8120 89
imp 8114 8121
imp 8122 89
imp 8123 89
imp 8090 8124
imp 8125 89
imp 8126 89
imp 8055 8127
imp 8128 89
imp 8129 89
all 8130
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
imp 8053 8141
imp 8142 89
imp 8049 8143
imp 8144 89
imp 7577 8145
imp 8042 8146
imp 5352 8147
imp 4817 8148
imp 8018 8149
all 8150
all 8151
+ 2596 1
= 8153 1523
imp 8154 89
all 8155
imp 8156 89
= 7607 0
imp 8157 8158
= 2624 1205
imp 8160 89
all 8161
imp 8162 89
+ 2219 112
= 8164 2183
= 169 6989
imp 8166 89
all 8167
imp 8168 89
imp 8169 286
all 8170
all 8171
s 2970
* 8173 5
s 8174
= 950 8175
imp 8176 89
all 8177
imp 8178 89
* 1 8175
+ 8180 435
= 17 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8179 8186
imp 8187 89
imp 8188 89
imp 8172 8189
imp 8190 89
imp 8191 89
imp 247 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
= 633 8065
imp 8201 89
all 8202
imp 8203 89
+ 8070 127
= 17 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
imp 8212 89
imp 8062 8213
imp 8214 89
imp 8215 89
imp 247 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
+ 1204 1083
* 59 8225
= 8226 17
imp 8227 89
imp 1047 8228
imp 8229 89
imp 8230 89
imp 8224 8231
imp 8232 89
imp 8233 89
imp 8200 8234
imp 8235 89
imp 8236 89
imp 8165 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8163 8251
imp 8252 89
imp 8159 8253
imp 8254 89
imp 7609 8255
imp 1047 8256
imp 5476 8257
imp 4941 8258
imp 5510 8259
all 8260
all 8261
all 8262
+ 2921 1
= 8264 1205
imp 8265 89
all 8266
imp 8267 89
imp 8268 1150
= 2949 1168
imp 8270 89
all 8271
imp 8272 89
+ 2183 112
= 8274 2426
= 169 7092
imp 8276 89
all 8277
imp 8278 89
imp 8279 286
all 8280
all 8281
s 3222
* 8283 5
s 8284
= 950 8285
imp 8286 89
all 8287
imp 8288 89
* 1 8285
+ 8290 435
= 17 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
imp 8298 89
imp 8282 8299
imp 8300 89
imp 8301 89
imp 247 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
= 633 8175
imp 8311 89
all 8312
imp 8313 89
+ 8180 127
= 17 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8314 8320
imp 8321 89
imp 8322 89
imp 8172 8323
imp 8324 89
imp 8325 89
imp 247 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 1238
imp 8335 89
imp 8336 89
imp 8310 8337
imp 8338 89
imp 8339 89
imp 8275 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8273 8354
imp 8355 89
imp 8269 8356
imp 8357 89
imp 1144 8358
imp 1047 8359
imp 7817 8360
imp 5648 8361
imp 7793 8362
all 8363
all 8364
all 8365
all 8366
= 1081 1168
+ 3173 1
= 8369 583
imp 8370 89
all 8371
imp 8372 89
imp 8373 1150
= 1152 2219
imp 8375 89
all 8376
imp 8377 89
= 1157 2645
s 6981
= 169 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 286
all 8385
all 8386
s 6989
* 8388 5
s 8389
= 950 8390
imp 8391 89
all 8392
imp 8393 89
* 1 8390
+ 8395 435
= 17 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8394 8401
imp 8402 89
imp 8403 89
imp 8387 8404
imp 8405 89
imp 8406 89
imp 247 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 1241
imp 8416 89
imp 8417 89
imp 8379 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8378 8432
imp 8433 89
imp 8374 8434
imp 8435 89
imp 1144 8436
imp 1047 8437
imp 1142 8438
imp 7955 8439
imp 8368 8440
all 8441
all 8442
all 8443
all 8444
all 8445
spec 1273 986 2092
spec 8446 844 8447
spec 8367 940 8448
spec 8263 634 8449
spec 8152 7641 8450
spec 8016 1021 8451
spec 7853 7638 8452
= 7726 1
+ 844 435
s 8455
+ 986 583
s 8457
= 8458 193
refl 8456
law 8460
subst 8459 8455 590 2092 8461
+ 435 583
+ 51 8463
+ 51 8464
= 1 8458
= 8458 1
+ 8464 51
+ 583 590
+ 51 8469
+ 8470 51
= 8471 1
+ 8463 51
+ 51 8473
+ 8469 51
+ 51 8475
= 8476 302
= 8475 1
+ 51 583
+ 435 8479
+ 583 302
+ 51 1152
= 8481 8482
+ 590 8
+ 5 3715
= 8484 8485
all 8486
spec 34 435 2092
spec 8487 51 8488
spec 8483 583 8489
+ 583 51
+ 435 8491
+ 590 51
+ 583 8493
= 8494 1152
+ 1 590
= 3715 8496
spec 15 583 2092
spec 8497 51 8498
refl 8492
law 8500
subst 8495 8491 8479 8499 8501
+ 8469 1
+ 583 3715
= 8503 8504
+ 590 5
+ 8506 1
= 8507 8484
all 8508
spec 23 435 2092
spec 8509 583 8510
spec 8505 51 8511
subst 8478 8492 8480 8502 8512
subst 8478 8480 8464 8490 8513
refl 8474
law 8515
subst 8477 8473 8464 8514 8516
+ 8470 1
+ 51 8503
= 8518 8519
+ 51 5
+ 8521 1
+ 51 8
= 8522 8523
all 8524
spec 23 51 2092
spec 8525 8463 8526
spec 8520 51 8527
subst 8472 8474 8465 8517 8528
s 8464
= 1 8471
+ 8464 0
s 8532
+ 8470 0
s 8534
= 8535 193
add0 8464
law 8537
refl 8533
law 8539
subst 8536 8532 8464 8538 8540
addS 8464 0
law 8542
subst 8472 8533 8530 8541 8543
refl 8468
law 8545
subst 8531 8468 8530 8544 8546
= 8457 1
+ 8479 435
+ 51 590
+ 8550 583
= 8551 1
+ 51 4515
+ 51 7575
= 8554 302
spec 8497 435 8498
refl 8553
law 8557
subst 8555 4515 8463 8556 8558
+ 8550 1
+ 51 3715
= 8560 8561
spec 8525 583 8526
spec 8562 435 8563
subst 8552 8553 8464 8559 8564
+ 1 583
= 8457 8566
= 986 1
= 1 8493
= 8493 1
+ 583 0
s 8571
+ 590 0
s 8573
= 8574 193
add0 583
law 8576
refl 8572
law 8578
subst 8575 8571 583 8577 8579
addS 583 0
law 8581
subst 8570 8572 844 8580 8582
refl 8491
law 8584
subst 8569 8491 844 8583 8585
subst 8568 8491 8479 8499 8586
refl 8455
law 8588
subst 8567 844 8479 8587 8589
subst 8548 8549 8464 8565 8590
subst 8459 8455 8464 8591 8461
subst 8467 8530 8468 8547 8592
subst 8467 8468 8465 8529 8593
subst 8466 8456 8465 8594 8461
+ 51 435
+ 8479 8596
+ 8550 8479
= 8598 1
+ 583 8596
+ 51 8600
+ 590 8479
+ 51 8602
= 8603 302
= 8602 1
+ 590 302
= 8606 8561
+ 761 8
+ 5 2168
= 8608 8609
all 8610
spec 34 583 2092
spec 8611 51 8612
spec 8607 435 8613
subst 8605 8553 8464 8559 8614
refl 8601
law 8616
subst 8604 8600 8464 8615 8617
spec 8562 8596 8563
subst 8599 8601 8465 8618 8619
+ 8479 634
+ 8550 844
= 8622 8560
= 844 1
+ 435 51
= 1152 8566
spec 15 435 2092
spec 8626 51 8627
= 1 8491
= 8491 1
+ 435 0
s 8631
= 8572 193
add0 435
law 8634
refl 8632
law 8636
subst 8633 8631 435 8635 8637
addS 435 0
law 8639
subst 8630 8632 634 8638 8640
refl 8625
law 8642
subst 8629 8625 634 8641 8643
subst 8624 8625 8596 8628 8644
refl 8621
law 8646
subst 8623 634 8596 8645 8647
+ 1 844
= 7726 8649
refl 7724
law 8651
subst 8650 844 8479 8587 8652
subst 8454 8621 8597 8648 8653
subst 8454 8597 8465 8620 8654
subst 8454 8465 8456 8595 8655
subst 8454 8456 986 8462 8656
mp 7725 8453 8657
= 736 1525
imp 8659 89
all 8660
imp 8661 89
+ 1530 112
= 17 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8662 8668
imp 8669 89
imp 8670 89
imp 1522 8671
imp 8672 89
imp 8673 89
imp 247 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
* 1523 112
s 8683
+ 8684 1
= 8685 1707
imp 8686 89
all 8687
imp 8688 89
+ 1712 8683
= 17 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 8697 89
imp 1704 8698
imp 8699 89
imp 8700 89
imp 247 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8682 8709
spec 884 590 2092
spec 8710 17 8711
mp 1843 8712 2092
mp 7723 8658 8713
* 1558 112
s 8715
+ 8716 1
= 8717 1636
imp 8718 89
all 8719
imp 8720 89
+ 1641 8715
= 17 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8721 8727
imp 8728 89
imp 8729 89
imp 1633 8730
imp 8731 89
imp 8732 89
imp 247 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 6547 8741
spec 884 583 2092
spec 8742 5 8743
mp 1867 8744 2092
mp 7696 8714 8745
* 1091 112
s 8747
+ 8748 1
= 8749 1970
imp 8750 89
all 8751
imp 8752 89
+ 1975 8747
= 17 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8753 8759
imp 8760 89
imp 8761 89
imp 1967 8762
imp 8763 89
imp 8764 89
imp 247 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 6879 8773
spec 884 435 2092
spec 8774 1 8775
mp 6500 8776 2092
mp 7669 8746 8777
* 7641 1021
* 8779 1733
= 8780 1
* 5 7638
* 8782 127
* 844 8783
* 1021 1
* 8785 112
* 634 8786
+ 8784 8787
* 17 1021
* 8789 435
* 986 8790
* 7641 5
* 8792 127
* 844 8793
+ 8791 8794
= 8795 1
* 844 17
* 634 17
+ 8797 8798
* 986 112
* 844 112
+ 8800 8801
* 193 112
= 8802 8803
= 1 761
= 1 8457
subst 8806 8455 590 2092 8589
refl 590
law 8808
subst 8805 590 8455 8807 8809
= 8802 1
+ 6619 6643
+ 17 8812
+ 17 8813
* 8456 17
* 8458 112
= 1 8816
= 8816 1
* 8465 17
+ 51 8470
* 8820 112
= 8821 1
* 51 17
* 8464 17
+ 8823 8824
* 51 112
* 8470 112
+ 8826 8827
= 8828 1
+ 17 8824
+ 112 8827
= 8831 113
= 8827 1
* 8463 17
+ 8823 8834
* 8469 112
+ 8826 8836
= 8837 1
+ 17 8834
+ 112 8836
= 8840 113
= 8836 1
+ 6629 6656
+ 6631 3503
= 8844 1
+ 6619 6656
* 112 583
+ 8847 3503
+ 8847 1
= 8848 8849
refl 8846
law 8851
subst 8850 6656 6643 7355 8852
+ 1 3503
= 8844 8854
refl 8843
law 8856
subst 8855 6629 6619 6637 8857
subst 8845 8846 8812 8853 8858
* 8469 1
+ 6607 6606
= 8860 8861
* 8506 1
+ 6606 59
= 8863 8864
all 8865
spec 80 435 2092
spec 8866 583 8867
spec 8862 17 8868
subst 8842 8843 8812 8859 8869
refl 8839
law 8871
subst 8841 8834 8812 8870 8872
+ 1 8836
= 8837 8874
spec 56 17 2092
refl 8835
law 8877
subst 8875 8823 17 8876 8878
subst 8838 8839 8813 8873 8879
* 8470 1
+ 55 8860
= 8881 8882
* 8521 1
+ 55 59
= 8884 8885
all 8886
spec 80 51 2092
spec 8887 8463 8888
spec 8883 17 8889
subst 8833 8835 8813 8880 8890
refl 8830
law 8892
subst 8832 8824 8813 8891 8893
+ 1 8827
= 8828 8895
refl 8825
law 8897
subst 8896 8823 17 8876 8898
subst 8829 8830 8814 8894 8899
* 8820 1
+ 55 8881
= 8901 8902
spec 8887 8464 8888
spec 8903 17 8904
subst 8822 8825 8814 8900 8905
= 8816 6658
refl 8815
law 8908
subst 8907 8456 8465 8594 8909
subst 8818 8819 8814 8906 8910
subst 8817 8815 8814 8911 8909
+ 17 6643
+ 17 6619
+ 8913 8914
* 112 590
+ 112 8916
+ 112 8847
+ 8917 8918
= 8919 1
+ 6643 8914
+ 17 8921
+ 8916 8918
+ 112 8923
= 8924 113
= 8923 1
+ 6643 6619
+ 17 8927
+ 8916 8847
+ 112 8929
= 8930 113
+ 8916 1
+ 1 8916
= 8932 8933
spec 15 6643 2092
spec 8934 6619 8935
refl 8928
law 8937
subst 8931 8927 8812 8936 8938
+ 8916 113
+ 112 8932
= 8940 8941
* 127 761
+ 8943 8
+ 8943 1
+ 5 8945
= 8944 8946
all 8947
spec 34 6643 2092
spec 8948 17 8949
spec 8942 6619 8950
subst 8926 8928 8813 8939 8951
refl 8922
law 8953
subst 8925 8921 8813 8952 8954
+ 8917 1
= 8956 8941
+ 127 5
+ 8958 1
+ 127 8
= 8959 8960
all 8961
spec 23 17 2092
spec 8962 6643 8963
spec 8957 8914 8964
subst 8920 8922 8814 8955 8965
+ 8913 8798
+ 8917 8801
= 8968 8956
= 8801 1
* 8596 17
* 8479 112
= 8972 1
+ 8823 6629
+ 8826 6631
= 8975 1
+ 17 6629
+ 112 6631
= 8978 113
refl 8977
law 8980
subst 8979 6629 6619 6637 8981
+ 1 6631
= 8975 8983
refl 8974
law 8985
subst 8984 8823 17 8876 8986
subst 8976 8977 8914 8982 8987
* 8479 1
+ 55 6607
= 8989 8990
spec 8887 435 8888
spec 8991 17 8992
subst 8973 8974 8914 8988 8993
= 8801 6658
refl 8798
law 8996
subst 8995 634 8596 8645 8997
subst 8970 8971 8914 8994 8998
refl 8967
law 9000
subst 8969 8798 8914 8999 9001
+ 1 8801
= 8802 9003
= 8800 1
* 8479 17
* 8550 112
= 9007 1
+ 8823 6656
+ 8826 3503
= 9010 1
+ 17 6656
+ 112 3503
= 9013 113
refl 9012
law 9015
subst 9014 6656 6643 7355 9016
= 9010 8854
refl 9009
law 9019
subst 9018 8823 17 8876 9020
subst 9011 9012 8913 9017 9021
* 8550 1
+ 55 6606
= 9023 9024
spec 8887 583 8888
spec 9025 17 9026
subst 9008 9009 8913 9022 9027
= 8800 6658
refl 8797
law 9030
subst 9029 844 8479 8587 9031
subst 9005 9006 8913 9028 9032
refl 8799
law 9034
subst 9004 8797 8913 9033 9035
subst 8811 8967 8915 9002 9036
subst 8811 8915 8814 8966 9037
subst 8811 8814 8815 8912 9038
subst 8804 8455 590 8810 9039
* 986 1
+ 9041 8794
= 9042 8802
= 1 8790
+ 583 634
= 9045 590
imp 3713 1150
imp 3745 6373
imp 9048 89
imp 9049 89
imp 3721 9050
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
imp 9061 89
all 9062
imp 9063 89
imp 3719 9064
imp 9065 89
imp 9047 9066
imp 9067 89
+ 590 844
= 9069 761
* 70 435
= 9071 112
imp 7778 9072
imp 1843 9073
imp 6725 9074
imp 9070 9075
imp 6757 9076
+ 761 986
= 9078 794
= 3770 127
imp 7906 9080
imp 2827 9081
imp 2117 9082
imp 9079 9083
imp 6788 9084
all 9085
+ 794 951
= 9087 942
imp 8042 5211
imp 1232 9089
imp 1195 9090
imp 9088 9091
imp 6829 9092
all 9093
all 9094
imp 1047 1234
imp 3769 9096
imp 3745 9097
imp 3721 9098
imp 6918 9099
all 9100
all 9101
all 9102
imp 3205 1150
imp 3273 1238
imp 9105 89
imp 9106 89
imp 3249 9107
imp 9108 89
imp 9109 89
imp 3213 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 3211 9124
imp 9125 89
imp 9104 9126
imp 9127 89
imp 2246 1491
imp 2210 9129
imp 2174 9130
imp 9128 9131
all 9132
all 9133
all 9134
all 9135
= 6968 583
imp 9137 89
all 9138
imp 9139 89
imp 9140 1150
= 1152 1196
imp 9142 89
all 9143
imp 9144 89
= 1157 2175
imp 7016 1241
imp 9147 89
imp 9148 89
imp 9146 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9145 9163
imp 9164 89
imp 9141 9165
imp 9166 89
= 1081 1167
imp 2453 1492
imp 9168 9169
imp 9167 9170
all 9171
all 9172
all 9173
all 9174
all 9175
spec 1501 590 2092
spec 9176 583 9177
spec 9136 127 9178
spec 9103 634 9179
spec 9095 17 9180
spec 9086 5 9181
spec 9077 7638 9182
mp 9068 9183 2092
= 9069 1
subst 8806 8455 8464 8591 8589
= 9069 3715
refl 9045
law 9188
subst 9187 634 8596 8645 9189
subst 9185 8600 8464 8615 9190
subst 9185 8464 8455 9186 9191
subst 9185 8455 590 2092 9192
mp 9046 9184 9193
mp 1843 9194 2092
mp 1867 9195 2092
mp 7669 9196 8777
refl 8783
law 9198
subst 9044 8783 17 9197 9199
* 844 1
+ 8800 9201
= 9202 8802
= 1 8793
= 8455 590
imp 5445 2143
imp 5476 5215
imp 9207 89
imp 9208 89
imp 3745 9209
imp 9210 89
imp 9211 89
imp 5452 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 5450 9226
imp 9227 89
imp 9206 9228
imp 9229 89
= 2162 951
imp 9231 89
all 9232
imp 9233 89
imp 9234 1150
= 3568 794
imp 9236 89
all 9237
imp 9238 89
= 7792 1204
imp 7817 1238
imp 9241 89
imp 9242 89
imp 2210 9243
imp 9244 89
imp 9245 89
imp 9240 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9239 9260
imp 9261 89
imp 9235 9262
imp 9263 89
= 8457 761
* 7779 127
= 9266 112
imp 6879 9267
imp 7723 9268
imp 6725 9269
imp 9265 9270
imp 9264 9271
= 2405 1091
imp 9273 89
all 9274
imp 9275 89
imp 9276 3593
= 2162 942
imp 9278 89
all 9279
imp 9280 89
= 7919 1167
imp 7979 6733
imp 9283 89
imp 9284 89
imp 2453 9285
imp 9286 89
imp 9287 89
imp 9282 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9281 9302
imp 9303 89
imp 9277 9304
imp 9305 89
+ 951 590
= 9307 794
= 1586 127
imp 6547 9309
imp 4757 9310
imp 2117 9311
imp 9308 9312
imp 9306 9313
all 9314
= 2624 1558
imp 9316 89
all 9317
imp 9318 89
imp 9319 3493
= 2405 1083
imp 9321 89
all 9322
imp 9323 89
= 8054 1196
imp 8114 6764
imp 9326 89
imp 9327 89
imp 2672 9328
imp 9329 89
imp 9330 89
imp 9325 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9324 9345
imp 9346 89
imp 9320 9347
imp 9348 89
+ 1091 761
= 9350 942
imp 8682 3771
imp 5352 9352
imp 1195 9353
imp 9351 9354
imp 9349 9355
all 9356
all 9357
= 2949 1523
imp 9359 89
all 9360
imp 9361 89
imp 9362 6798
= 2624 1204
imp 9364 89
all 9365
imp 9366 89
= 8164 1159
imp 8224 6805
imp 9369 89
imp 9370 89
imp 2997 9371
imp 9372 89
imp 9373 89
imp 9368 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9367 9388
imp 9389 89
imp 9363 9390
imp 9391 89
imp 1047 5211
imp 5476 9393
imp 3745 9394
imp 5452 9395
imp 9392 9396
all 9397
all 9398
all 9399
= 3201 1205
imp 9401 89
all 9402
imp 9403 89
imp 9404 1150
= 2949 1167
imp 9406 89
all 9407
imp 9408 89
= 8274 2211
imp 3249 8337
imp 9411 89
imp 9412 89
imp 9410 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9409 9427
imp 9428 89
imp 9405 9429
imp 9430 89
imp 7817 1491
imp 2210 9432
imp 9240 9433
imp 9431 9434
all 9435
all 9436
all 9437
all 9438
spec 9176 844 9177
spec 9439 112 9440
spec 9400 435 9441
spec 9358 17 9442
spec 9315 1021 9443
spec 9272 1 9444
mp 9230 9445 2092
mp 9205 9446 2092
mp 1843 9447 2092
mp 7696 9448 8745
mp 6500 9449 2092
refl 8786
law 9451
subst 9204 8786 17 9450 9452
subst 9203 17 8786 9453 9035
subst 9043 17 8783 9200 9454
subst 8796 8799 7641 9040 9455
* 5 112
* 1 9457
* 112 435
* 5 9459
* 1 9460
* 435 583
* 112 9462
* 5 9463
* 1 9464
* 5 8847
* 1 9466
* 5 127
* 1 9468
* 127 435
* 5 9470
* 1 9471
* 127 9462
* 5 9473
* 1 9474
* 127 583
* 5 9476
* 1 9477
+ 9475 9478
+ 9472 9479
+ 9469 9480
+ 9467 9481
+ 9465 9482
+ 9461 9483
+ 9458 9484
= 1 8795
+ 9465 9467
+ 9461 9487
+ 9458 9488
+ 9481 9489
* 17 9462
* 5 9491
* 583 590
* 435 9493
* 17 9494
* 5 9495
* 435 590
* 17 9497
* 5 9498
+ 9496 9499
+ 9492 9500
+ 6620 9501
* 17 127
* 5 9503
* 17 9476
* 5 9505
* 127 9493
* 17 9507
* 5 9508
* 127 590
* 17 9510
* 5 9511
+ 9509 9512
+ 9506 9513
+ 9504 9514
+ 9502 9515
= 9516 1
+ 9467 9480
+ 9465 9518
+ 9461 9519
+ 9458 9520
+ 9469 9521
+ 9512 9501
+ 9509 9523
+ 9506 9524
+ 9504 9525
+ 6620 9526
= 9527 1
+ 9469 9520
+ 9458 9529
+ 6620 9525
+ 9504 9531
+ 9504 1
= 9532 9533
= 9531 1
+ 9469 9519
+ 9461 9536
+ 6620 9524
+ 9506 9538
+ 9506 1
= 9539 9540
= 9538 1
+ 9469 9518
+ 9465 9543
+ 6620 9523
+ 9509 9545
+ 9509 1
= 9546 9547
+ 9512 1
+ 6620 9549
+ 6620 1
+ 9512 9551
= 9550 9552
* 17 8847
+ 9554 8
+ 9554 1
+ 5 9556
= 9555 9557
all 9558
spec 34 9469 2092
spec 9559 9467 9560
spec 9553 9480 9561
refl 9544
law 9563
subst 9548 9543 9482 9562 9564
+ 6620 9547
+ 9509 9551
= 9566 9567
spec 9559 9465 9560
spec 9568 9518 9569
subst 9542 9544 9483 9565 9570
refl 9537
law 9572
subst 9541 9536 9483 9571 9573
+ 6620 9540
+ 9506 9551
= 9575 9576
spec 9559 9461 9560
spec 9577 9519 9578
subst 9535 9537 9484 9574 9579
refl 9530
law 9581
subst 9534 9529 9484 9580 9582
+ 6620 9533
+ 9504 9551
= 9584 9585
spec 9559 9458 9560
spec 9586 9520 9587
subst 9528 9530 9485 9583 9588
+ 9480 9489
+ 9469 9590
+ 9501 9515
+ 6620 9592
= 9593 9551
= 9592 1
+ 9467 9479
+ 9465 9596
+ 9461 9597
+ 9458 9598
+ 9472 9599
+ 9512 9500
+ 9509 9601
+ 9506 9602
+ 9504 9603
+ 9492 9604
= 9605 1
+ 9472 9598
+ 9458 9607
+ 9492 9603
+ 9504 9609
= 9610 9533
= 9609 1
+ 9472 9597
+ 9461 9613
+ 9492 9602
+ 9506 9615
= 9616 9540
= 9615 1
+ 9472 9596
+ 9465 9619
+ 9492 9601
+ 9509 9621
= 9622 9547
+ 9492 9549
+ 9492 1
+ 9512 9625
= 9624 9626
* 112 9493
* 17 9628
+ 9629 8
+ 9629 1
+ 5 9631
= 9630 9632
all 9633
spec 34 9472 2092
spec 9634 9467 9635
spec 9627 9479 9636
refl 9620
law 9638
subst 9623 9619 9518 9637 9639
+ 9492 9547
+ 9509 9625
= 9641 9642
spec 9634 9465 9635
spec 9643 9596 9644
subst 9618 9620 9519 9640 9645
refl 9614
law 9647
subst 9617 9613 9519 9646 9648
+ 9492 9540
+ 9506 9625
= 9650 9651
spec 9634 9461 9635
spec 9652 9597 9653
subst 9612 9614 9520 9649 9654
refl 9608
law 9656
subst 9611 9607 9520 9655 9657
+ 9492 9533
+ 9504 9625
= 9659 9660
spec 9634 9458 9635
spec 9661 9598 9662
subst 9606 9608 9521 9658 9663
+ 9479 9489
+ 9472 9665
+ 9500 9515
+ 9492 9667
= 9668 9625
= 9667 1
+ 9467 9478
+ 9465 9671
+ 9461 9672
+ 9458 9673
+ 9475 9674
+ 9512 9499
+ 9509 9676
+ 9506 9677
+ 9504 9678
+ 9496 9679
= 9680 1
+ 9475 9673
+ 9458 9682
+ 9496 9678
+ 9504 9684
= 9685 9533
= 9684 1
+ 9475 9672
+ 9461 9688
+ 9496 9677
+ 9506 9690
= 9691 9540
= 9690 1
+ 9475 9671
+ 9465 9694
+ 9496 9676
+ 9509 9696
= 9697 9547
+ 9496 9549
+ 9496 1
+ 9512 9700
= 9699 9701
* 590 761
* 583 9703
* 112 9704
* 17 9705
+ 9706 8
+ 9706 1
+ 5 9708
= 9707 9709
all 9710
spec 34 9475 2092
spec 9711 9467 9712
spec 9702 9478 9713
refl 9695
law 9715
subst 9698 9694 9596 9714 9716
+ 9496 9547
+ 9509 9700
= 9718 9719
spec 9711 9465 9712
spec 9720 9671 9721
subst 9693 9695 9597 9717 9722
refl 9689
law 9724
subst 9692 9688 9597 9723 9725
+ 9496 9540
+ 9506 9700
= 9727 9728
spec 9711 9461 9712
spec 9729 9672 9730
subst 9687 9689 9598 9726 9731
refl 9683
law 9733
subst 9686 9682 9598 9732 9734
+ 9496 9533
+ 9504 9700
= 9736 9737
spec 9711 9458 9712
spec 9738 9673 9739
subst 9681 9683 9599 9735 9740
+ 9478 9489
+ 9475 9742
+ 9499 9515
+ 9496 9744
= 9745 9700
= 9744 1
+ 9478 9488
+ 9458 9748
+ 9499 9514
+ 9504 9750
= 9751 9533
= 9750 1
+ 9478 9487
+ 9461 9754
+ 9499 9513
+ 9506 9756
= 9757 9540
= 9756 1
+ 9478 9467
+ 9465 9760
+ 9499 9512
+ 9509 9762
= 9763 9547
+ 9499 1
+ 1 9499
= 9765 9766
spec 15 9478 2092
spec 9767 9467 9768
refl 9761
law 9770
subst 9764 9760 9671 9769 9771
+ 9499 9547
+ 9509 9765
= 9773 9774
* 583 761
* 112 9776
* 17 9777
+ 9778 8
+ 9778 1
+ 5 9780
= 9779 9781
all 9782
spec 34 9478 2092
spec 9783 9465 9784
spec 9775 9467 9785
subst 9759 9761 9672 9772 9786
refl 9755
law 9788
subst 9758 9754 9672 9787 9789
+ 9499 9540
+ 9506 9765
= 9791 9792
spec 9783 9461 9784
spec 9793 9487 9794
subst 9753 9755 9673 9790 9795
refl 9749
law 9797
subst 9752 9748 9673 9796 9798
+ 9499 9533
+ 9504 9765
= 9800 9801
spec 9783 9458 9784
spec 9802 9488 9803
subst 9747 9749 9674 9799 9804
refl 9743
law 9806
subst 9746 9742 9674 9805 9807
+ 9500 1
+ 9496 9765
= 9809 9810
+ 9706 5
+ 9812 1
= 9813 9707
all 9814
spec 23 9475 2092
spec 9815 9478 9816
spec 9811 9489 9817
subst 9670 9743 9675 9808 9818
subst 9670 9675 9599 9741 9819
refl 9666
law 9821
subst 9669 9665 9599 9820 9822
+ 9501 1
+ 9492 9809
= 9824 9825
+ 9629 5
+ 9827 1
= 9828 9630
all 9829
spec 23 9472 2092
spec 9830 9479 9831
spec 9826 9489 9832
subst 9595 9666 9600 9823 9833
subst 9595 9600 9521 9664 9834
refl 9591
law 9836
subst 9594 9590 9521 9835 9837
+ 9502 1
+ 6620 9824
= 9839 9840
+ 9554 5
+ 9842 1
= 9843 9555
all 9844
spec 23 9469 2092
spec 9845 9480 9846
spec 9841 9489 9847
subst 9517 9591 9522 9838 9848
subst 9517 9522 9485 9589 9849
+ 9481 8787
+ 9502 8794
= 9852 9839
= 8794 1
+ 9458 9467
* 8596 9855
+ 9504 9512
* 8479 9857
= 9858 1
+ 9461 9465
+ 9855 9860
+ 9506 9509
+ 9857 9862
= 9863 1
+ 9467 9860
+ 9458 9865
+ 9512 9862
+ 9504 9867
= 9868 9533
= 9867 1
+ 9467 9465
+ 9461 9871
+ 9512 9509
+ 9506 9873
= 9874 9540
+ 1 9512
= 9549 9876
spec 15 9467 2092
spec 9877 9465 9878
refl 9872
law 9880
subst 9875 9871 9487 9879 9881
+ 9512 9540
+ 9506 9549
= 9883 9884
* 435 761
* 112 9886
* 17 9887
+ 9888 8
+ 9888 1
+ 5 9890
= 9889 9891
all 9892
spec 34 9467 2092
spec 9893 9461 9894
spec 9885 9465 9895
subst 9870 9872 9488 9882 9896
refl 9866
law 9898
subst 9869 9865 9488 9897 9899
+ 9857 1
+ 9504 9549
= 9901 9902
* 17 9459
+ 9904 5
+ 9905 1
+ 9904 8
= 9906 9907
all 9908
spec 23 9458 2092
spec 9909 9467 9910
spec 9903 9860 9911
subst 9864 9866 9489 9900 9912
* 51 9855
* 435 9855
+ 9914 9915
* 51 9857
* 583 9857
+ 9917 9918
= 9919 1
+ 9855 9915
+ 9857 9918
= 9922 9901
= 9918 1
* 435 9458
* 435 9467
+ 9925 9926
* 583 9504
* 583 9512
+ 9928 9929
= 9930 1
+ 9461 9926
+ 9506 9929
= 9933 9540
= 9929 1
* 435 9466
* 1 9936
* 583 9511
* 5 9938
= 9939 59
= 9938 1
* 435 8847
* 5 9942
* 583 9510
* 17 9944
= 9945 70
= 9944 1
* 9459 583
* 9476 1
* 127 6607
= 9949 9950
* 6654 1
* 435 59
= 9952 9953
all 9954
spec 86 112 2092
spec 9955 435 9956
spec 9951 583 9957
* 435 112
* 9959 583
* 583 127
* 9961 590
= 9962 7340
spec 6635 112 6636
refl 9960
law 9965
subst 9963 9959 9459 9964 9966
= 1 9962
* 9961 1
* 127 1
* 583 9970
= 9969 9971
spec 6672 112 6673
spec 9972 583 9973
subst 9968 9960 9942 9974 9966
subst 9947 9960 9948 9967 9975
subst 9947 9948 9463 9958 9976
refl 9943
law 9978
subst 9946 9942 9463 9977 9979
* 6641 8847
spec 6646 8847 6652
* 6654 8847
* 6656 9510
* 1 9510
= 9984 9985
refl 9983
law 9987
subst 9986 6654 6641 6660 9988
= 1 9984
spec 6667 8847 6674
subst 9990 9983 9936 9991 9988
subst 9941 9983 9981 9989 9992
subst 9941 9981 9943 9982 9993
subst 9941 9943 9464 9980 9994
refl 9937
law 9996
subst 9940 9936 9464 9995 9997
* 1 435
* 9999 9466
* 7359 1
* 5 6607
= 10001 10002
spec 86 1 2092
spec 85 435 10004
spec 10003 9466 10005
* 435 1
* 10007 9466
* 7367 9511
* 1 9511
= 10009 10010
spec 6635 1 6636
refl 10008
law 10013
subst 10011 10007 9999 10012 10014
= 1 10009
* 7367 1
* 583 59
= 10017 10018
spec 6672 1 6673
spec 10019 9466 10020
subst 10016 10008 9926 10021 10014
subst 9935 10008 10000 10015 10022
subst 9935 10000 9937 10006 10023
subst 9935 9937 9465 9998 10024
refl 9932
law 10026
subst 9934 9926 9465 10025 10027
+ 1 9929
= 9930 10029
= 9928 1
* 435 9457
* 1 10032
* 583 9503
* 5 10034
= 10035 59
= 10034 1
* 5 9959
* 17 9961
= 10039 70
refl 10038
law 10041
subst 10040 9959 9459 9964 10042
* 6641 112
spec 6646 112 6652
* 6654 112
* 6656 127
* 1 127
= 10047 10048
refl 10046
law 10050
subst 10049 6654 6641 6660 10051
= 1 10047
spec 6667 112 6674
subst 10053 10046 10032 10054 10051
subst 10037 10046 10044 10052 10055
subst 10037 10044 10038 10045 10056
subst 10037 10038 9460 10043 10057
refl 10033
law 10059
subst 10036 10032 9460 10058 10060
* 9999 9457
spec 10003 9457 10005
* 10007 9457
* 7367 9503
* 1 9503
= 10065 10066
refl 10064
law 10068
subst 10067 10007 9999 10012 10069
= 1 10065
spec 10019 9457 10020
subst 10071 10064 9925 10072 10069
subst 10031 10064 10062 10070 10073
subst 10031 10062 10033 10063 10074
subst 10031 10033 9461 10061 10075
refl 9927
law 10077
subst 10030 9925 9461 10076 10078
subst 9931 9932 9860 10028 10079
* 583 9533
+ 9928 6607
= 10081 10082
* 590 8
+ 6668 6606
= 10084 10085
all 10086
spec 74 435 2092
spec 10087 9458 10088
spec 10083 9467 10089
subst 9924 9927 9860 10080 10090
refl 9921
law 10092
subst 9923 9915 9860 10091 10093
+ 1 9918
= 9919 10095
= 9917 1
* 51 9458
* 51 9467
+ 10098 10099
* 51 9504
* 51 9512
+ 10101 10102
= 10103 1
+ 9458 10099
+ 9504 10102
= 10106 9533
spec 56 9467 2092
refl 10105
law 10109
subst 10107 10099 9467 10108 10110
+ 1 10102
= 10103 10112
spec 56 9458 2092
refl 10100
law 10115
subst 10113 10098 9458 10114 10116
subst 10104 10105 9855 10111 10117
* 51 9533
+ 10101 55
= 10119 10120
* 51 8
+ 233 55
= 10122 10123
all 10124
spec 74 51 2092
spec 10125 9458 10126
spec 10121 9467 10127
subst 10097 10100 9855 10118 10128
refl 9916
law 10130
subst 10096 9914 9855 10129 10131
subst 9920 9921 9861 10094 10132
spec 8991 9855 8992
subst 9859 9916 9861 10133 10134
subst 9859 9861 9489 9913 10135
* 8596 8786
* 8479 8793
= 10138 8989
= 8793 1
* 1 7359
+ 64 10141
* 10142 112
* 5 7361
+ 6624 10144
* 10145 127
= 10146 1
* 64 112
* 10141 112
+ 10148 10149
* 6624 127
* 10144 127
+ 10151 10152
= 10153 1
+ 9458 10149
+ 9504 10152
= 10156 9533
= 10152 1
* 7359 112
* 1 10159
* 7361 127
* 5 10161
= 10162 59
= 10161 1
* 5 6631
* 590 127
* 17 10166
= 10167 70
spec 7353 112 7354
refl 10165
law 10170
subst 10168 6631 8847 10169 10171
spec 7364 112 7365
subst 10164 10165 9466 10172 10173
refl 10160
law 10175
subst 10163 10159 9466 10174 10176
* 10144 1
* 5 7362
= 10178 10179
spec 85 7359 10004
spec 10180 112 10181
subst 10158 10160 9467 10177 10182
refl 10155
law 10184
subst 10157 10149 9467 10183 10185
+ 1 10152
= 10153 10187
* 6624 1
* 5 70
= 10189 10190
spec 85 5 10004
spec 10191 112 10192
refl 10150
law 10194
subst 10188 10148 9458 10193 10195
subst 10154 10155 9855 10186 10196
* 10145 1
+ 10189 10178
= 10198 10199
+ 6626 5
* 10201 1
+ 6690 59
= 10202 10203
all 10204
spec 80 64 2092
spec 10205 10141 10206
spec 10200 112 10207
subst 10147 10150 9855 10197 10208
= 8793 10048
= 8792 1
+ 5 7359
* 10212 1
+ 17 7361
* 10214 5
= 10215 1
+ 59 10001
* 7361 5
+ 69 10218
= 10219 1
+ 64 10001
+ 6624 10218
+ 6624 1
= 10222 10223
= 10218 1
* 5 6634
* 5 590
* 17 10227
= 10228 1
* 64 583
spec 10191 583 10192
* 69 590
= 10232 7340
* 1 17
= 70 10234
spec 66 5 2092
spec 10235 1 10236
refl 3770
law 10238
subst 10233 59 64 10237 10239
= 1 10232
spec 6650 1 6651
spec 84 583 10242
subst 10241 3770 10226 10243 10239
subst 10229 3770 10230 10240 10244
subst 10229 10230 10141 10231 10245
* 17 6668
= 10247 70
spec 7353 1 7354
refl 10002
law 10250
subst 10248 6607 6634 10249 10251
spec 7364 1 7365
subst 10225 10002 10226 10252 10253
subst 10225 10226 10141 10246 10254
refl 10221
law 10256
subst 10224 10001 10141 10255 10257
+ 1 10218
= 10219 10259
refl 10217
law 10261
subst 10260 59 64 10237 10262
subst 10220 10221 10142 10258 10263
* 10214 1
+ 70 7362
= 10265 10266
* 135 1
+ 324 59
= 10268 10269
all 10270
spec 80 5 2092
spec 10271 7359 10272
spec 10267 1 10273
subst 10216 10217 10142 10264 10274
= 8792 64
= 7641 1
* 8479 5
* 8550 17
= 10279 1
+ 233 7367
+ 8823 7369
= 10282 1
+ 5 7367
+ 17 7369
= 10285 25
refl 10284
law 10287
subst 10286 7367 7359 7372 10288
+ 1 7369
= 10282 10290
spec 56 5 2092
refl 10281
law 10293
subst 10291 233 5 10292 10294
subst 10283 10284 10212 10289 10295
spec 9025 5 9026
subst 10280 10281 10212 10296 10297
= 7641 10234
refl 1021
law 10300
subst 10299 844 8479 8587 10301
subst 10277 10278 10212 10298 10302
refl 8785
law 10304
subst 10276 1021 10212 10303 10305
subst 10211 10213 10142 10275 10306
subst 10210 8785 10142 10307 9452
subst 10140 10143 9855 10209 10308
refl 10137
law 10310
subst 10139 8786 9855 10309 10311
* 1 8793
= 8794 10313
refl 8787
law 10315
subst 10314 634 8596 8645 10316
subst 9854 10137 9856 10312 10317
subst 9854 9856 9489 10136 10318
refl 9851
law 10320
subst 9853 8787 9489 10319 10321
+ 1 8794
= 8795 10323
= 8791 1
+ 9469 9472
* 8479 10326
+ 6620 9492
* 8550 10328
= 10329 1
+ 10326 9479
+ 10328 1
+ 6620 9625
= 10332 10333
spec 9845 9472 9846
spec 10334 9479 10335
* 51 10326
* 583 10326
+ 10337 10338
* 51 10328
* 590 10328
+ 10340 10341
= 10342 1
+ 10326 10338
+ 10328 10341
= 10345 10332
= 10341 1
+ 9478 9475
spec 9767 9475 9768
* 583 9469
* 583 9472
+ 10350 10351
* 590 6620
* 590 9492
+ 10353 10354
= 10355 1
+ 9478 10351
+ 9499 10354
= 10358 9765
= 10354 1
* 583 9471
* 1 10361
* 590 9491
* 5 10363
= 10364 59
= 10363 1
* 583 9470
* 5 10367
* 590 9462
* 17 10369
= 10370 70
= 10369 1
* 127 3414
* 435 3345
= 10374 10007
spec 7353 435 7354
refl 10373
law 10377
subst 10375 3414 9462 10376 10378
* 9476 435
* 9497 1
* 435 6606
= 10381 10382
all 10019
spec 86 127 2092
spec 10384 583 10385
spec 10383 435 10386
* 9961 435
* 590 435
* 10389 583
= 10390 6634
spec 7353 127 7354
refl 10388
law 10393
subst 10391 9961 9476 10392 10394
= 1 10390
* 10389 1
* 590 10007
= 10397 10398
spec 7384 127 7385
spec 10399 435 10400
subst 10396 10388 10367 10401 10394
subst 10372 10388 10380 10395 10402
subst 10372 10380 10373 10387 10403
subst 10372 10373 9473 10379 10404
refl 10368
law 10406
subst 10371 10367 9473 10405 10407
* 7359 9470
spec 7364 9470 7365
* 7367 9470
* 7369 9462
* 1 9462
= 10412 10413
refl 10411
law 10415
subst 10414 7367 7359 7372 10416
= 1 10412
spec 7379 9470 7386
subst 10418 10411 10361 10419 10416
subst 10366 10411 10409 10417 10420
subst 10366 10409 10368 10410 10421
subst 10366 10368 9474 10408 10422
refl 10362
law 10424
subst 10365 10361 9474 10423 10425
* 6634 9471
* 10227 1
* 5 6606
= 10428 10429
spec 85 583 10004
spec 10430 9471 10431
* 6607 9471
* 6668 9491
* 1 9491
= 10434 10435
refl 10433
law 10437
subst 10436 6607 6634 10249 10438
= 1 10434
spec 7384 1 7385
spec 6671 9471 10441
subst 10440 10433 10351 10442 10438
subst 10360 10433 10427 10439 10443
subst 10360 10427 10362 10432 10444
subst 10360 10362 9475 10426 10445
refl 10357
law 10447
subst 10359 10351 9475 10446 10448
+ 1 10354
= 10355 10450
= 10353 1
* 583 9468
* 1 10453
* 590 6619
* 5 10455
= 10456 59
= 10455 1
* 5 9961
* 17 10389
= 10460 70
refl 10459
law 10462
subst 10461 9961 9476 10392 10463
* 7359 127
spec 7364 127 7365
* 7367 127
* 7369 435
= 10468 9999
refl 10467
law 10470
subst 10469 7367 7359 7372 10471
= 1 10468
spec 7379 127 7386
subst 10473 10467 10453 10474 10471
subst 10458 10467 10465 10472 10475
subst 10458 10465 10459 10466 10476
subst 10458 10459 9477 10464 10477
refl 10454
law 10479
subst 10457 10453 9477 10478 10480
* 6634 9468
spec 10430 9468 10431
* 6607 9468
* 6668 6619
* 1 6619
= 10485 10486
refl 10484
law 10488
subst 10487 6607 6634 10249 10489
= 1 10485
spec 6671 9468 10441
subst 10491 10484 10350 10492 10489
subst 10452 10484 10482 10490 10493
subst 10452 10482 10454 10483 10494
subst 10452 10454 9478 10481 10495
refl 10352
law 10497
subst 10451 10350 9478 10496 10498
subst 10356 10357 10348 10449 10499
* 590 9551
+ 10353 6606
= 10501 10502
* 761 8
* 761 1
+ 7380 10505
= 10504 10506
all 10507
spec 74 583 2092
spec 10508 9469 10509
spec 10503 9472 10510
subst 10347 10352 10348 10500 10511
subst 10347 10348 9479 10349 10512
refl 10344
law 10514
subst 10346 10338 9479 10513 10515
+ 1 10341
= 10342 10517
= 10340 1
* 51 9469
* 51 9472
+ 10520 10521
* 51 6620
* 51 9492
+ 10523 10524
= 10525 1
+ 9469 10521
+ 6620 10524
= 10528 9551
spec 56 9472 2092
refl 10527
law 10531
subst 10529 10521 9472 10530 10532
+ 1 10524
= 10525 10534
spec 56 9469 2092
refl 10522
law 10537
subst 10535 10520 9469 10536 10538
subst 10526 10527 10326 10533 10539
* 51 9551
+ 10523 55
= 10541 10542
spec 10125 9469 10126
spec 10543 9472 10544
subst 10519 10522 10326 10540 10545
refl 10339
law 10547
subst 10518 10337 10326 10546 10548
subst 10343 10344 10331 10516 10549
spec 9025 10326 9026
subst 10330 10339 10331 10550 10551
subst 10330 10331 9481 10336 10552
* 8479 8783
* 8550 8790
= 10555 9023
= 8790 1
* 1 6641
+ 64 10558
* 10559 127
+ 6624 7336
* 10561 435
= 10562 1
* 64 127
* 10558 127
+ 10564 10565
* 7336 435
+ 6689 10567
= 10568 1
+ 9469 10565
+ 6620 10567
= 10571 9551
= 10567 1
* 6641 127
* 1 10574
* 6643 435
* 5 10576
= 10577 59
= 10576 1
* 5 3516
* 17 3414
= 10581 70
spec 6635 127 6636
refl 10580
law 10584
subst 10582 3516 9470 10583 10585
spec 6646 127 6652
subst 10579 10580 9471 10586 10587
refl 10575
law 10589
subst 10578 10574 9471 10588 10590
* 7336 1
* 5 6644
= 10592 10593
spec 85 6641 10004
spec 10594 127 10595
subst 10573 10575 9472 10591 10596
refl 10570
law 10598
subst 10572 10565 9472 10597 10599
+ 1 10567
= 10568 10601
spec 10191 127 10192
refl 10566
law 10604
subst 10602 10564 9469 10603 10605
subst 10569 10570 10326 10600 10606
* 10561 1
+ 10189 10592
= 10608 10609
spec 10205 10558 10206
spec 10610 127 10611
subst 10563 10566 10326 10607 10612
= 8790 9999
= 8789 1
+ 1 9999
* 5 10616
* 17 10212
= 10618 1
* 5 9999
+ 59 10620
* 17 7359
+ 69 10622
= 10623 1
+ 64 10620
+ 6624 10622
= 10626 10223
= 10622 1
* 64 435
spec 10191 435 10192
= 6611 6634
refl 1586
law 10632
subst 10631 59 64 10237 10633
= 1 6611
spec 84 435 10242
subst 10635 1586 10620 10636 10633
subst 10628 1586 10629 10634 10637
subst 10628 10629 10558 10630 10638
refl 10625
law 10640
subst 10627 10620 10558 10639 10641
+ 1 10622
= 10623 10643
refl 10621
law 10645
subst 10644 59 64 10237 10646
subst 10624 10625 10559 10642 10647
* 112 8
+ 148 324
= 10649 10650
all 10651
spec 74 5 2092
spec 10652 1 10653
spec 72 9999 10654
subst 10619 10621 10559 10648 10655
= 8789 70
= 1021 1
* 8596 1
= 10278 1
+ 55 10007
= 10281 1
+ 1 10007
= 10284 8
refl 10663
law 10665
subst 10664 10007 9999 10012 10666
+ 1 7367
= 10281 10668
spec 56 1 2092
refl 10661
law 10671
subst 10669 55 1 10670 10672
subst 10662 10663 10616 10667 10673
spec 8991 1 8992
subst 10660 10661 10616 10674 10675
= 1021 64
refl 7638
law 10678
subst 10677 634 8596 8645 10679
subst 10658 10659 10616 10676 10680
refl 8782
law 10682
subst 10657 7638 10616 10681 10683
subst 10615 10617 10559 10656 10684
subst 10614 8782 10559 10685 9199
subst 10557 10560 10326 10613 10686
refl 10554
law 10688
subst 10556 8783 10326 10687 10689
* 1 8790
= 8791 10691
refl 8784
law 10693
subst 10692 844 8479 8587 10694
subst 10325 10554 10327 10690 10695
subst 10325 10327 9481 10553 10696
refl 8788
law 10698
subst 10324 8784 9481 10697 10699
subst 8796 9851 9490 10322 10700
subst 8796 9490 9485 9850 10701
subst 9486 8788 9485 10702 10699
* 5 9462
* 1 10704
+ 10705 10141
+ 10558 10706
+ 64 10707
+ 112 127
* 10708 10709
* 17 9493
* 5 10711
+ 10712 10144
+ 7336 10713
+ 6624 10714
+ 127 435
* 10715 10716
= 10717 1
+ 9458 9469
+ 10719 9520
+ 9504 6620
+ 10721 9525
= 10722 1
+ 10721 1
= 10724 9585
spec 9909 9469 9910
spec 10725 9520 10726
subst 10723 9530 9485 9583 10727
* 64 10709
* 10707 10709
+ 10729 10730
* 6624 10716
* 10714 10716
+ 10732 10733
= 10734 1
+ 10719 10730
+ 10721 10733
= 10737 10724
= 10733 1
+ 9461 9472
+ 10740 9597
+ 9506 9492
+ 10742 9602
= 10743 1
+ 10742 1
= 10745 9651
* 112 9497
* 17 10747
+ 10748 5
+ 10749 1
+ 10748 8
= 10750 10751
all 10752
spec 23 9461 2092
spec 10753 9472 10754
spec 10746 9597 10755
subst 10744 9614 9520 9649 10756
* 10558 10709
* 10706 10709
+ 10758 10759
* 7336 10716
* 10713 10716
+ 10761 10762
= 10763 1
+ 10740 10759
+ 10742 10762
= 10766 10745
= 10762 1
+ 9465 9475
+ 10769 9671
+ 9509 9496
+ 10771 9676
= 10772 1
+ 10771 1
= 10774 9719
* 435 9703
* 112 10776
* 17 10777
+ 10778 5
+ 10779 1
+ 10778 8
= 10780 10781
all 10782
spec 23 9465 2092
spec 10783 9475 10784
spec 10775 9671 10785
subst 10773 9695 9597 9717 10786
* 10705 10709
* 10141 10709
+ 10788 10789
* 10712 10716
* 10144 10716
+ 10791 10792
= 10793 1
+ 10769 10789
+ 10771 10792
= 10796 10774
= 10792 1
* 10141 127
+ 10149 10799
* 10144 435
+ 10152 10801
= 10802 1
+ 9467 10799
+ 9512 10801
= 10805 9549
= 10801 1
* 1 10465
* 7361 435
* 5 10809
= 10810 59
= 10809 1
subst 10812 10459 9477 10464 10466
refl 10808
law 10814
subst 10811 10465 9477 10813 10815
spec 10180 127 10181
subst 10807 10808 9478 10816 10817
refl 10804
law 10819
subst 10806 10799 9478 10818 10820
+ 1 10801
= 10802 10822
refl 10800
law 10824
subst 10823 10149 9467 10183 10825
subst 10803 10804 9671 10821 10826
* 10144 128
+ 10152 10178
= 10828 10829
* 112 761
* 17 10831
* 10832 8
* 10832 5
* 10832 1
+ 10834 10835
= 10833 10836
all 10837
spec 74 10141 2092
spec 10838 112 10839
spec 10830 127 10840
subst 10798 10800 9671 10827 10841
refl 10795
law 10843
subst 10797 10789 9671 10842 10844
+ 1 10792
= 10793 10846
= 10791 1
* 10705 112
* 10705 127
+ 10849 10850
* 10712 127
* 10712 435
+ 10852 10853
= 10854 1
+ 9465 10850
+ 9509 10853
= 10857 9547
= 10853 1
* 10704 127
* 1 10860
* 10711 435
* 5 10862
= 10863 59
= 10862 1
* 9462 127
* 5 10866
* 9493 435
* 17 10868
= 10869 70
= 10868 1
* 435 9476
* 583 9497
= 10873 1
* 9470 583
* 9462 1
* 435 6607
= 10876 10877
spec 10384 435 10385
spec 10878 583 10879
* 3516 583
* 3414 590
= 10882 7340
refl 10881
law 10884
subst 10883 3516 9470 10583 10885
= 1 10882
* 3414 1
* 583 10007
= 10888 10889
spec 6672 127 6673
spec 10890 583 10891
subst 10887 10881 10872 10892 10885
subst 10874 10881 10875 10886 10893
subst 10874 10875 9473 10880 10894
* 435 9961
* 583 10389
= 10897 6607
refl 10896
law 10899
subst 10898 9961 9476 10392 10900
* 9493 1
* 583 6606
= 10902 10903
spec 6672 583 6673
spec 10904 127 10905
subst 10871 10896 10872 10901 10906
subst 10871 10872 9473 10895 10907
refl 10867
law 10909
subst 10870 10866 9473 10908 10910
* 10711 1
* 17 10902
= 10912 10913
spec 6650 9462 6651
spec 10914 127 10915
subst 10865 10867 9474 10911 10916
refl 10861
law 10918
subst 10864 10860 9474 10917 10919
* 10712 1
* 5 10912
= 10921 10922
spec 85 10704 10004
spec 10923 127 10924
subst 10859 10861 9475 10920 10925
refl 10856
law 10927
subst 10858 10850 9475 10926 10928
+ 1 10853
= 10854 10930
= 10852 1
* 10704 112
* 1 10933
* 10711 127
* 5 10935
= 10936 59
= 10935 1
* 9462 112
* 5 10939
* 9493 127
* 17 10941
= 10942 70
= 10941 1
* 435 6631
* 583 10166
= 10946 6607
refl 10945
law 10948
subst 10947 6631 8847 10169 10949
spec 10904 112 10905
subst 10944 10945 9942 10950 10951
subst 10944 9942 9463 9977 10952
refl 10940
law 10954
subst 10943 10939 9463 10953 10955
spec 10914 112 10915
subst 10938 10940 9464 10956 10957
refl 10934
law 10959
subst 10937 10933 9464 10958 10960
spec 10923 112 10924
subst 10932 10934 9465 10961 10962
refl 10851
law 10964
subst 10931 10849 9465 10963 10965
subst 10855 10856 10769 10929 10966
* 10712 128
+ 10852 10921
= 10968 10969
* 112 9703
* 17 10971
* 10972 8
* 10972 5
* 10972 1
+ 10974 10975
= 10973 10976
all 10977
spec 74 10705 2092
spec 10978 112 10979
spec 10970 127 10980
subst 10848 10851 10769 10967 10981
refl 10790
law 10983
subst 10847 10788 10769 10982 10984
subst 10794 10795 10770 10845 10985
* 10713 1
+ 10921 10178
= 10987 10988
+ 10972 5
* 10990 1
+ 10975 59
= 10991 10992
all 10993
spec 80 10705 2092
spec 10994 10141 10995
spec 10989 10709 10996
subst 10768 10790 10770 10986 10997
subst 10768 10770 9597 10787 10998
refl 10765
law 11000
subst 10767 10759 9597 10999 11001
+ 1 10762
= 10763 11003
= 10761 1
* 10558 112
+ 11006 10565
* 7336 127
+ 11008 10567
= 11009 1
+ 9461 10565
+ 9506 10567
= 11012 9540
refl 11011
law 11014
subst 11013 10565 9472 10597 11015
= 11009 10601
= 11008 1
* 1 10044
* 6643 127
* 5 11020
= 11021 59
= 11020 1
subst 11023 10038 9460 10043 10045
refl 11019
law 11025
subst 11022 10044 9460 11024 11026
spec 10594 112 10595
subst 11018 11019 9461 11027 11028
refl 11007
law 11030
subst 11017 11006 9461 11029 11031
subst 11010 11011 10740 11016 11032
* 7336 128
+ 11008 10592
= 11034 11035
* 17 8916
* 11037 8
* 11037 5
* 11037 1
+ 11039 11040
= 11038 11041
all 11042
spec 74 10558 2092
spec 11043 112 11044
spec 11036 127 11045
subst 11005 11007 10740 11033 11046
refl 10760
law 11048
subst 11004 10758 10740 11047 11049
subst 10764 10765 10741 11002 11050
* 10714 1
+ 10592 10987
= 11052 11053
+ 11037 5
* 11055 1
+ 11040 59
= 11056 11057
all 11058
spec 80 10558 2092
spec 11059 10706 11060
spec 11054 10709 11061
subst 10739 10760 10741 11051 11062
subst 10739 10741 9520 10757 11063
refl 10736
law 11065
subst 10738 10730 9520 11064 11066
+ 1 10733
= 10734 11068
= 10732 1
+ 10148 10564
+ 10151 6689
= 11072 1
+ 9458 10564
+ 9504 6689
= 11075 9533
refl 11074
law 11077
subst 11076 10564 9469 10603 11078
+ 1 6689
= 11072 11080
refl 11071
law 11082
subst 11081 10148 9458 10193 11083
subst 11073 11074 10719 11079 11084
* 6624 128
+ 10151 10189
= 11086 11087
* 6626 8
* 6626 5
+ 11090 6690
= 11089 11091
all 11092
spec 74 64 2092
spec 11093 112 11094
spec 11088 127 11095
subst 11070 11071 10719 11085 11096
refl 10731
law 11098
subst 11069 10729 10719 11097 11099
subst 10735 10736 10720 11067 11100
* 10715 1
+ 10189 11052
= 11102 11103
spec 10205 10707 10206
spec 11104 10709 11105
subst 10718 10731 10720 11101 11106
subst 10718 10720 9485 10728 11107
* 10708 940
* 10715 1733
= 11110 11102
+ 1 435
= 2773 11112
spec 15 127 2092
spec 11113 112 11114
refl 11109
law 11116
subst 11111 940 10709 11115 11117
* 1 1733
= 8780 11119
= 8779 1
* 10212 10616
* 10214 10212
= 11123 1
+ 10559 10706
+ 10561 1
+ 7336 1
+ 6624 11127
= 11126 11128
+ 10201 1
+ 6626 8
= 11130 11131
all 11132
spec 23 64 2092
spec 11133 10558 11134
spec 11129 10706 11135
* 7359 10616
+ 10617 11137
* 7361 10212
+ 10618 11139
= 11140 1
+ 10559 11137
+ 10561 11139
= 11143 11126
= 11139 1
+ 10141 10705
+ 10144 1
+ 1 10144
= 11147 11148
spec 15 10141 2092
spec 11149 10705 11150
* 7359 9999
+ 10001 11152
* 7361 7359
+ 10218 11154
= 11155 1
+ 10141 11152
+ 10144 11154
= 11158 11147
= 11154 1
* 5 10413
* 5 9493
* 17 11162
= 11163 1
* 64 9462
spec 10191 9462 10192
* 59 9462
* 69 9493
* 1 9493
= 11168 11169
refl 11167
law 11171
subst 11170 59 64 10237 11172
= 1 11168
spec 84 9462 10242
subst 11174 11167 11161 11175 11172
subst 11164 11167 11165 11173 11176
subst 11164 11165 10705 11166 11177
* 583 9999
* 5 11179
* 590 7359
* 17 11181
= 11182 70
= 11181 1
* 1 3414
* 5 3345
= 11186 59
refl 11185
law 11188
subst 11187 3414 9462 10376 11189
* 6634 435
spec 10430 435 10431
* 6607 435
* 6668 583
= 11194 6634
refl 11193
law 11196
subst 11195 6607 6634 10249 11197
= 1 11194
spec 6671 435 10441
subst 11199 11193 11179 11200 11197
subst 11184 11193 11191 11198 11201
subst 11184 11191 11185 11192 11202
subst 11184 11185 10413 11190 11203
refl 11180
law 11205
subst 11183 11179 10413 11204 11206
spec 7364 9999 7365
subst 11160 11180 11161 11207 11208
subst 11160 11161 10705 11178 11209
refl 11157
law 11211
subst 11159 11152 10705 11210 11212
+ 1 11154
= 11155 11214
refl 11153
law 11216
subst 11215 10001 10141 10255 11217
subst 11156 11157 11146 11213 11218
* 7361 8
+ 10218 7362
= 11220 11221
* 10831 8
* 10831 5
* 10831 1
+ 11224 11225
= 11223 11226
all 11227
spec 74 7359 2092
spec 11228 1 11229
spec 11222 9999 11230
subst 11145 11153 11146 11219 11231
subst 11145 11146 10706 11151 11232
refl 11142
law 11234
subst 11144 11137 10706 11233 11235
+ 1 11139
= 11140 11237
refl 11138
law 11239
subst 11238 10617 10559 10656 11240
subst 11141 11142 11125 11236 11241
spec 10267 10616 10273
subst 11124 11138 11125 11242 11243
subst 11124 11125 10708 11136 11244
* 10212 7638
* 10214 1021
= 11247 10265
refl 11246
law 11249
subst 11248 7638 10616 10681 11250
* 1 1021
= 8779 11252
refl 7639
law 11254
subst 11253 1021 10212 10303 11255
subst 11121 11246 11122 11251 11256
subst 11121 11122 10708 11245 11257
refl 7640
law 11259
subst 11120 7639 10708 11258 11260
subst 8781 11109 10710 11118 11261
subst 8781 10710 9485 11108 11262
subst 8781 9485 8788 10703 11263
subst 8781 8788 7641 9456 11264
mp 7642 8778 11265
mp 7637 2092 11266
intro 11267
gen 11268
mp 6502 6503 11269
intro 11270
dne 11271
mp 7605 2092 11272
intro 11273
gen 11274
mp 6502 6503 11275
intro 11276
dne 11277
mp 7571 2092 11278
intro 11279
gen 11280
mp 6502 6503 11281
intro 11282
dne 11283
intro 11284
intro 11285
intro 11286
gen 11287
gen 11288
gen 11289
gen 11290
gen 11291
mp 1771 7546 11292
intro 11293
mp 1259 2092 2092
intro 11295
intro 11296
mp 1261 2092 11297
intro 11298
dne 11299
spec 1154 112 2092
mp 1082 11301 2092
intro 11302
mp 1156 11300 11303
= 6616 112
= 6617 127
* 2149 590
= 11307 435
* 3516 761
= 11309 583
* 3414 794
= 11311 1
= 1 590
= 2162 1170
imp 11314 89
all 11315
imp 11316 89
+ 1175 794
= 17 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11317 11323
imp 11324 89
imp 11325 89
imp 1166 11326
imp 11327 89
imp 11328 89
imp 247 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
= 2405 2221
imp 11338 89
all 11339
imp 11340 89
+ 2226 942
= 17 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11349 89
imp 2218 11350
imp 11351 89
imp 11352 89
imp 247 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
= 736 2221
imp 11362 89
all 11363
imp 11364 89
+ 2226 112
= 17 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11365 11371
imp 11372 89
imp 11373 89
imp 2218 11374
imp 11375 89
imp 11376 89
imp 247 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
= 590 1
imp 11385 11386
imp 11361 11387
= 736 2185
imp 11389 89
all 11390
imp 11391 89
+ 2190 112
= 17 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11392 11398
imp 11399 89
imp 11400 89
imp 2182 11401
imp 11402 89
imp 11403 89
imp 247 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 104
imp 2477 11413
all 11414
spec 1489 942 2092
spec 11415 583 11416
spec 11388 17 11417
mp 11337 11418 2092
mp 1195 11419 2092
refl 583
law 11421
subst 11313 583 17 11420 11422
* 9999 794
= 11424 112
= 1 583
= 3568 1207
imp 11427 89
all 11428
imp 11429 89
+ 1212 761
= 17 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11430 11436
imp 11437 89
imp 11438 89
imp 1203 11439
imp 11440 89
imp 11441 89
imp 247 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
= 736 1170
imp 11451 89
all 11452
imp 11453 89
+ 1175 112
= 17 11455
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11454 11460
imp 11461 89
imp 11462 89
imp 1166 11463
imp 11464 89
imp 11465 89
imp 247 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
= 583 1
imp 11474 11475
imp 11337 11476
imp 11385 104
imp 2246 11478
all 11479
spec 1489 794 2092
spec 11480 435 11481
spec 11477 5 11482
mp 11450 11483 2092
mp 1232 11484 2092
refl 435
law 11486
subst 11426 435 5 11485 11487
* 70 794
= 11489 112
= 1 435
= 435 1
imp 8682 11492
imp 3664 11493
= 736 1207
imp 11495 89
all 11496
imp 11497 89
+ 1212 112
= 17 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
imp 11498 11504
imp 11505 89
imp 11506 89
imp 1203 11507
imp 11508 89
imp 11509 89
imp 247 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 104
imp 1232 11519
all 11520
spec 1489 590 2092
spec 11521 127 11522
spec 11494 1 11523
mp 3860 11524 2092
imp 582 286
all 11526
all 11527
* 369 5
s 11529
= 633 11530
imp 11531 89
all 11532
imp 11533 89
* 1 11530
+ 11535 127
= 17 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 11534 11541
imp 11542 89
imp 11543 89
imp 11528 11544
imp 11545 89
imp 11546 89
imp 247 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
+ 794 590
= 1157 11556
+ 1 127
+ 1 761
= 11558 11559
= 127 761
imp 11560 11561
= 11112 13
= 435 5
imp 11563 11564
all 11565
spec 46 112 2092
spec 11566 590 11567
spec 11562 794 11568
+ 942 127
= 11570 1
+ 942 761
= 1 11572
refl 11556
law 11574
subst 11573 11556 942 2092 11575
subst 11571 942 11556 11576 2092
mp 11557 11569 11577
subst 11555 112 590 11578 2092
mp 6547 11525 11579
refl 127
law 11581
subst 11491 127 1 11580 11582
subst 11490 1 127 11583 2092
subst 11425 5 435 11488 11584
subst 11312 17 583 11423 11585
intro 11586
mp 1234 2092 2092
intro 11588
intro 11589
mp 1236 2092 11590
intro 11591
dne 11592
mp 1234 11587 11593
intro 11594
mp 1047 2092 2092
intro 11596
intro 11597
mp 1236 2092 11598
intro 11599
dne 11600
mp 1047 11595 11601
intro 11602
mp 1237 2092 2092
intro 11604
intro 11605
mp 1239 2092 11606
intro 11607
dne 11608
mp 1237 11603 11609
intro 11610
mp 1232 2092 2092
intro 11612
intro 11613
mp 1239 2092 11614
intro 11615
dne 11616
mp 1232 11611 11617
intro 11618
mp 1240 2092 2092
intro 11620
intro 11621
mp 1242 2092 11622
intro 11623
dne 11624
mp 1240 11619 11625
intro 11626
mp 1195 2092 2092
intro 11628
intro 11629
mp 1242 2092 11630
intro 11631
dne 11632
mp 1195 11627 11633
intro 11634
mp 1243 2092 2092
intro 11636
intro 11637
mp 1245 2092 11638
intro 11639
dne 11640
mp 1243 11635 11641
intro 11642
mp 1158 2092 2092
intro 11644
intro 11645
mp 1245 2092 11646
intro 11647
dne 11648
mp 1158 11643 11649
intro 11650
mp 1246 11651 2092
mp 11310 2092 11652
intro 11653
gen 11654
mp 1248 2092 11655
intro 11656
dne 11657
mp 11308 2092 11658
intro 11659
gen 11660
mp 1251 2092 11661
intro 11662
dne 11663
mp 11306 2092 11664
intro 11665
gen 11666
mp 1254 2092 11667
intro 11668
dne 11669
mp 11305 2092 11670
intro 11671
gen 11672
mp 1257 11304 11673
intro 11674
dne 11675
intro 11676
intro 11677
intro 11678
intro 11679
intro 11680
gen 11681
gen 11682
gen 11683
gen 11684
gen 11685
gen 11686
gen 11687
mp 1502 11294 11688
intro 11689
= 633 2328
imp 11691 89
all 11692
imp 11693 89
+ 2333 127
= 17 11695
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 11694 11700
imp 11701 89
imp 11702 89
imp 2326 11703
imp 11704 89
imp 11705 89
imp 247 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 2353 104
imp 11714 11715
all 11716
all 11717
imp 1489 11718
all 11719
imp 1389 104
imp 1330 11721
all 11722
all 11723
ind 1489
spec 1391 5 2092
mp 1330 11726 2092
subst 5826 51 1 7475 11727
intro 11728
intro 11729
gen 11730
gen 11731
mp 11724 11725 11732
= 17 374
imp 11734 89
imp 1047 11735
imp 11736 89
imp 11737 89
all 11738
= 169 951
imp 11740 89
all 11741
imp 11742 89
imp 11743 286
all 11744
all 11745
* 4418 5
s 11747
= 736 11748
imp 11749 89
all 11750
imp 11751 89
* 1 11748
+ 11753 112
= 17 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11752 11759
imp 11760 89
imp 11761 89
imp 11746 11762
imp 11763 89
imp 11764 89
imp 247 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
= 5 642
imp 11774 89
imp 6576 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11773 11780
spec 1460 17 2092
spec 11781 5 11782
mp 11714 11783 2092
= 17 642
imp 11785 89
imp 6576 11786
imp 11787 89
imp 11788 89
all 11789
= 633 11748
imp 11791 89
all 11792
imp 11793 89
+ 11753 127
= 17 11795
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
imp 11794 11800
imp 11801 89
imp 11802 89
imp 11746 11803
imp 11804 89
imp 11805 89
imp 247 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
= 169 1091
imp 11815 89
all 11816
imp 11817 89
imp 11818 286
all 11819
all 11820
* 4782 5
s 11822
= 736 11823
imp 11824 89
all 11825
imp 11826 89
* 1 11823
+ 11828 112
= 17 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11827 11834
imp 11835 89
imp 11836 89
imp 11821 11837
imp 11838 89
imp 11839 89
imp 247 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
= 5 7638
imp 11849 89
imp 6500 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11848 11855
spec 1460 112 2092
spec 11856 5 11857
mp 11814 11858 2092
= 8798 1
mp 11785 2092 2092
intro 11861
intro 11862
mp 11787 2092 11863
intro 11864
dne 11865
subst 5128 17 642 11866 5130
= 8798 7638
imp 6500 5826
imp 978 11869
imp 6879 104
imp 1867 11871
all 11872
spec 11873 5 2092
spec 11870 1 11874
= 112 639
imp 11876 89
imp 1013 11877
mp 1013 2092 2092
intro 11879
intro 11880
mp 11878 2092 11881
intro 11882
dne 11883
mp 1013 11875 11884
mp 6576 2092 2092
intro 11886
intro 11887
mp 11787 2092 11888
intro 11889
dne 11890
mp 6576 11885 11891
refl 639
law 11893
subst 11868 5 1 11892 11894
subst 11860 642 17 11867 11895
mp 11876 2092 2092
intro 11897
intro 11898
mp 11878 2092 11899
intro 11900
dne 11901
subst 6615 639 17 11896 11902
mp 5100 2092 11903
intro 11904
gen 11905
mp 11790 11859 11906
intro 11907
dne 11908
mp 37 2092 11909
intro 11910
gen 11911
mp 11739 11784 11912
intro 11913
dne 11914
intro 11915
intro 11916
gen 11917
gen 11918
intro 11919
gen 11920
mp 11720 11733 11921
mp 1490 11690 11922
intro 11923
imp 11739 89
= 112 642
imp 11926 89
imp 6576 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
s 8798
= 7 11933
imp 11934 89
all 11935
imp 11936 89
* 1 11933
+ 11938 5
= 112 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 11937 11944
imp 11945 89
imp 11946 89
all 11947
= 435 259
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
imp 257 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
all 11958
spec 406 5 2092
spec 11959 1 11960
spec 404 112 11961
= 127 7638
imp 11963 89
imp 6500 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
spec 11967 1 2092
= 127 240
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 238 11975
imp 11976 89
= 583 259
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 257 11982
imp 11983 89
= 583 278
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 276 11989
imp 11990 89
imp 11984 11991
imp 1017 11992
all 11993
all 11994
= 169 1022
imp 11996 89
all 11997
imp 11998 89
+ 1027 17
= 127 12000
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 11999 12005
imp 12006 89
imp 12007 89
imp 11995 12008
imp 12009 89
imp 12010 89
imp 11977 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
spec 6574 17 2092
s 8823
= 232 12018
imp 12019 89
all 12020
imp 12021 89
* 1 12018
+ 12023 51
= 112 12024
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 12022 12029
imp 12030 89
* 270 127
s 12032
= 269 12033
imp 12034 89
all 12035
imp 12036 89
* 1 12033
+ 12038 267
= 435 12039
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 12037 12044
imp 12045 89
imp 818 12046
imp 1420 12047
all 12048
all 12049
imp 12050 11947
imp 12051 89
imp 12052 89
imp 12031 12053
imp 12054 89
spec 12014 5 2092
mp 12031 2092 2092
= 7 455
imp 12058 89
all 12059
imp 12060 89
* 1 455
+ 12062 5
= 583 12063
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
imp 12061 12068
imp 12069 89
+ 11530 1
* 4003 435
s 12072
= 12071 12073
imp 12074 89
all 12075
imp 12076 89
* 1 12073
+ 12078 11529
= 583 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12077 12084
imp 12085 89
imp 12070 12086
imp 4916 12087
* 270 583
s 12089
= 269 12090
imp 12091 89
all 12092
imp 12093 89
* 1 12090
+ 12095 267
= 590 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12094 12101
imp 12102 89
imp 599 12103
imp 11818 12104
all 12105
spec 12106 5 2092
spec 12088 1 12107
= 3715 986
imp 12109 89
all 12110
imp 12111 89
= 2168 5
imp 12113 89
all 12114
imp 12115 89
= 736 5
imp 12117 89
all 12118
imp 12119 89
imp 12116 12120
imp 4884 12121
imp 108 5109
imp 4248 12123
all 12124
spec 125 6 2092
spec 12125 583 12126
spec 12122 844 12127
mp 1420 12128 2092
spec 102 583 2092
mp 12112 12129 12130
mp 2323 12108 12131
mp 818 12132 2092
intro 12133
intro 12134
gen 12135
gen 12136
mp 12050 2092 12137
mp 11946 12138 2092
intro 12139
mp 12052 12057 12140
intro 12141
mp 12055 12056 12142
intro 12143
mp 12016 12017 12144
intro 12145
mp 6576 2092 12146
+ 1425 1
* 1690 17
s 12149
= 12148 12150
imp 12151 89
all 12152
imp 12153 89
* 1 12150
+ 12155 1424
= 112 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12154 12161
imp 12162 89
= 633 12150
imp 12164 89
all 12165
imp 12166 89
+ 12155 127
= 112 12168
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12167 12173
imp 12174 89
* 4418 112
s 12176
= 950 12177
imp 12178 89
all 12179
imp 12180 89
* 1 12177
+ 12182 435
= 127 12183
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 12181 12188
imp 12189 89
= 7 12177
imp 12191 89
all 12192
imp 12193 89
+ 12182 5
= 127 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 12194 12200
imp 12201 89
imp 12202 6615
imp 12190 12203
* 4782 127
s 12205
= 169 12206
imp 12207 89
all 12208
imp 12209 89
* 1 12206
+ 12211 17
= 435 12212
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 12210 12217
imp 12218 89
= 7 12206
imp 12220 89
all 12221
imp 12222 89
+ 12211 5
= 435 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12223 12229
imp 12230 89
imp 12231 104
imp 12219 12232
all 12233
= 169 455
imp 12235 89
all 12236
imp 12237 89
+ 12062 17
= 583 12239
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 12238 12244
imp 12245 89
imp 12070 104
imp 12246 12247
all 12248
all 12249
= 590 533
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 531 12255
imp 12256 89
= 590 688
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 687 12262
imp 12263 89
imp 12264 104
imp 12257 12265
all 12266
all 12267
all 12268
spec 701 17 2092
spec 12269 5 12270
spec 12250 632 12271
spec 12234 112 12272
spec 12204 642 12273
mp 12175 12274 2092
= 950 634
imp 12276 89
all 12277
imp 12278 89
= 2118 844
imp 12280 89
all 12281
imp 12282 89
s 8801
= 7 12284
imp 12285 89
all 12286
imp 12287 89
* 1 12284
+ 12289 5
= 127 12290
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 12288 12295
imp 12296 89
+ 1022 1
= 12298 12177
imp 12299 89
all 12300
imp 12301 89
+ 12182 1021
= 127 12303
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 12302 12308
imp 12309 89
imp 12297 12310
imp 12283 12311
imp 2323 12047
all 12313
spec 12314 127 2092
spec 12312 1 12315
spec 92 632 2092
mp 12279 12316 12317
mp 11946 12318 2092
mp 12163 12275 12319
mp 11926 12147 12320
intro 12321
mp 11929 11970 12322
intro 12323
mp 11969 2092 12324
intro 12325
gen 12326
mp 11948 11962 12327
intro 12328
dne 12329
intro 12330
mp 1404 2092 2092
intro 12332
intro 12333
mp 1406 2092 12334
intro 12335
dne 12336
mp 1404 12331 12337
intro 12338
mp 851 2092 2092
intro 12340
intro 12341
mp 1406 2092 12342
intro 12343
dne 12344
mp 851 12339 12345
intro 12346
mp 1407 2092 2092
intro 12348
intro 12349
mp 1409 2092 12350
intro 12351
dne 12352
mp 1407 12347 12353
intro 12354
mp 247 2092 2092
intro 12356
intro 12357
mp 1409 2092 12358
intro 12359
dne 12360
mp 247 12355 12361
intro 12362
mp 1410 12363 2092
mp 11932 2092 12364
intro 12365
gen 12366
mp 1412 2092 12367
intro 12368
dne 12369
mp 11925 2092 12370
intro 12371
gen 12372
mp 1415 2092 12373
intro 12374
dne 12375
intro 12376
gen 12377
gen 12378
mp 1461 11924 12379
intro 12380
= 5 51
= 17 51
= 633 12018
imp 12384 89
all 12385
imp 12386 89
+ 12023 127
= 112 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12387 12393
imp 12394 89
= 7 12018
imp 12396 89
all 12397
imp 12398 89
+ 12023 5
= 112 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12399 12405
imp 12406 89
imp 12407 5104
imp 12395 12408
s 8826
= 169 12410
imp 12411 89
all 12412
imp 12413 89
* 1 12410
+ 12415 17
= 127 12416
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 12414 12421
imp 12422 89
= 7 12410
imp 12424 89
all 12425
imp 12426 89
+ 12415 5
= 127 12428
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 12427 12433
imp 12434 89
imp 12435 104
imp 12423 12436
all 12437
= 583 533
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 531 12443
imp 12444 89
= 583 688
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 687 12450
imp 12451 89
imp 12452 104
imp 12445 12453
all 12454
all 12455
all 12456
spec 701 5 2092
spec 12457 1 12458
spec 699 0 12459
spec 12438 17 12460
spec 12409 51 12461
mp 1377 12462 2092
mp 247 12463 2092
intro 12464
mp 1377 2092 2092
intro 12466
intro 12467
mp 1379 2092 12468
intro 12469
dne 12470
mp 1377 12465 12471
intro 12472
mp 289 2092 2092
intro 12474
intro 12475
mp 1379 2092 12476
intro 12477
dne 12478
mp 289 12473 12479
intro 12480
mp 1380 2092 2092
intro 12482
intro 12483
mp 1382 2092 12484
intro 12485
dne 12486
mp 1380 12481 12487
intro 12488
mp 1382 2092 12358
intro 12490
dne 12491
mp 247 12489 12492
intro 12493
mp 1383 12494 2092
mp 12383 2092 12495
intro 12496
gen 12497
mp 1385 2092 12498
intro 12499
dne 12500
mp 12382 2092 12501
intro 12502
gen 12503
mp 1388 2092 12504
intro 12505
dne 12506
intro 12507
gen 12508
mp 1392 12381 12509
intro 12510
imp 204 89
spec 630 1 2092
spec 629 5 12513
mp 12512 12514 2092
mp 186 2092 12515
intro 12516
dne 12517
intro 12518
gen 12519
gen 12520
mp 1365 12511 12521
intro 12522
imp 251 1279
= 2 17
imp 12525 89
all 12526
imp 12527 89
= 1281 435
imp 978 1339
imp 12530 89
imp 12531 89
imp 12529 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12528 12546
imp 12547 89
imp 12524 12548
imp 12549 89
* 55 51
= 12551 1
+ 0 5
= 12553 5
+ 0 17
= 12555 17
= 12551 5
= 736 0
imp 12558 89
all 12559
imp 12560 89
imp 12561 1279
= 2 112
imp 12563 89
all 12564
imp 12565 89
= 1281 583
imp 1118 1339
imp 12568 89
imp 12569 89
imp 12567 12570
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
imp 12566 12584
imp 12585 89
imp 12562 12586
imp 12587 89
imp 12557 12588
imp 1450 12589
imp 301 12590
imp 1485 12591
imp 12556 12592
= 1281 112
= 633 0
imp 12595 89
all 12596
imp 12597 89
imp 12598 1279
= 2 127
imp 12600 89
all 12601
imp 12602 89
= 1281 590
imp 1843 1339
imp 12605 89
imp 12606 89
imp 12604 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12603 12621
imp 12622 89
imp 12599 12623
imp 12624 89
imp 1332 12625
imp 1047 12626
imp 1330 12627
imp 6229 12628
imp 12594 12629
all 12630
+ 0 127
= 12632 127
= 950 0
imp 12634 89
all 12635
imp 12636 89
imp 12637 1279
= 2 435
imp 12639 89
all 12640
imp 12641 89
= 1281 761
imp 1550 1339
imp 12644 89
imp 12645 89
imp 12643 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 12642 12660
imp 12661 89
imp 12638 12662
imp 12663 89
imp 1332 12664
imp 6576 12665
imp 1330 12666
imp 1306 12667
imp 12633 12668
all 12669
all 12670
= 2118 0
imp 12672 89
all 12673
imp 12674 89
imp 12675 1279
= 2 583
imp 12677 89
all 12678
imp 12679 89
= 1281 794
imp 2803 1339
imp 12682 89
imp 12683 89
imp 12681 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12680 12698
imp 12699 89
imp 12676 12700
imp 12701 89
imp 1332 12702
imp 1047 12703
imp 1330 12704
imp 978 12705
imp 12529 12706
all 12707
all 12708
all 12709
= 1145 0
imp 12711 89
all 12712
imp 12713 89
imp 12714 1150
= 2 590
imp 12716 89
all 12717
imp 12718 89
= 1281 942
imp 1330 1238
imp 12721 89
imp 12722 89
imp 1195 12723
imp 12724 89
imp 12725 89
imp 12720 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12719 12740
imp 12741 89
imp 12715 12742
imp 12743 89
imp 1144 12744
imp 1047 12745
imp 1330 12746
imp 1118 12747
imp 12567 12748
all 12749
all 12750
all 12751
all 12752
spec 6444 0 6445
spec 12753 51 12754
spec 12710 5 12755
spec 12671 1 12756
spec 12631 51 12757
spec 12593 1 12758
spec 3 5 2092
mp 12554 12759 12760
mp 843 12761 2092
mp 301 12762 2092
mp 843 12763 2092
* 233 51
= 12765 1
= 12765 52
refl 12551
law 12768
subst 12767 55 1 10670 12769
subst 12766 52 1 6461 12770
mp 12552 12764 12771
mp 12550 2092 12772
intro 12773
gen 12774
mp 887 6157 12775
intro 12776
dne 12777
gen 12778
mp 1361 12523 12779
intro 12780
spec 181 583 2092
= 3715 5
imp 12783 89
all 12784
imp 12785 89
= 3568 5
imp 12787 89
all 12788
imp 12789 89
imp 12786 12790
imp 3713 12791
= 2162 17
imp 12793 89
all 12794
imp 12795 89
= 2162 5
imp 12797 89
all 12798
imp 12799 89
imp 108 12800
imp 12796 12801
all 12802
spec 125 844 2092
spec 12803 435 12804
spec 12792 583 12805
mp 1149 12806 2092
mp 1156 12807 11303
mp 6364 12782 12808
intro 12809
dne 12810
intro 12811
mp 1151 2092 12812
+ 761 583
= 12814 794
imp 6879 5212
imp 12816 89
imp 12817 89
imp 2827 12818
imp 12819 89
imp 12820 89
imp 2803 12821
imp 12822 89
imp 12823 89
imp 12815 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
spec 1256 112 2092
+ 590 435
= 12837 761
= 1145 1525
imp 12839 89
all 12840
imp 12841 89
+ 1530 590
= 17 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 12842 12848
imp 12849 89
imp 12850 89
imp 1522 12851
imp 12852 89
imp 12853 89
imp 247 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 9080 89
imp 6500 12863
imp 12864 89
imp 12865 89
imp 1585 12866
imp 12867 89
imp 12868 89
imp 12862 12869
imp 12870 89
imp 12871 89
imp 12838 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
spec 12833 17 2092
= 4656 590
= 2118 1560
imp 12883 89
all 12884
imp 12885 89
+ 1565 583
= 17 12887
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12886 12892
imp 12893 89
imp 12894 89
imp 1557 12895
imp 12896 89
imp 12897 89
imp 247 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 9072 89
imp 6576 12907
imp 12908 89
imp 12909 89
imp 1118 12910
imp 12911 89
imp 12912 89
imp 12906 12913
imp 12914 89
imp 12915 89
imp 12882 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
spec 12878 5 2092
spec 12919 1 2092
mp 1082 2092 2092
mp 1118 2092 2092
mp 1142 2092 2092
mp 1144 11596 2092
intro 12927
mp 1664 12926 12928
intro 12929
mp 1781 12925 12930
intro 12931
mp 1784 12924 12932
intro 12933
mp 1787 12923 12934
intro 12935
mp 12921 12922 12936
intro 12937
mp 12880 12881 12938
intro 12939
mp 12835 12836 12940
intro 12941
intro 12942
mp 1259 12813 12943
intro 12944
intro 12945
intro 12946
intro 12947
intro 12948
intro 12949
gen 12950
gen 12951
gen 12952
gen 12953
gen 12954
gen 12955
gen 12956
mp 1274 12781 12957
intro 12958
intro 4161
mp 939 2092 12960
spec 181 5 2092
imp 108 12120
imp 1778 12963
spec 12125 1 12126
spec 12964 5 12965
mp 186 12966 2092
mp 204 12967 2092
mp 6161 12962 12968
intro 12969
dne 12970
intro 12971
mp 1074 12961 12972
intro 12973
intro 12974
gen 12975
gen 12976
mp 1080 12959 12977
intro 12978
imp 2555 89
all 12980
imp 12981 89
imp 315 12982
spec 902 5 2092
spec 12983 1 12984
mp 315 12985 4165
imp 904 191
+ 148 1
= 12988 127
imp 12989 89
imp 910 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 564 12995
imp 12996 89
imp 12987 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 2143 191
+ 3616 1
= 13004 435
imp 13005 89
imp 2148 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 430 13011
imp 13012 89
imp 13003 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
spec 13016 5 2092
imp 915 2161
imp 1150 905
+ 6629 1
= 13022 583
imp 13023 89
imp 3697 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 3693 13029
imp 13030 89
imp 13021 13031
imp 13032 89
imp 13008 13033
all 13034
= 890 583
imp 13036 89
imp 494 13037
imp 13038 89
= 911 590
imp 13040 89
imp 910 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 564 13046
imp 13047 89
imp 906 13048
imp 13049 89
imp 13039 13050
all 13051
all 13052
spec 926 112 2092
spec 13053 17 13054
spec 13035 5 13055
spec 13020 1 13056
mp 894 13057 2092
mp 922 13019 13058
intro 13059
mp 13018 2092 13060
intro 13061
gen 13062
mp 896 2092 13063
intro 13064
dne 13065
mp 13002 2092 13066
intro 13067
gen 13068
mp 899 12986 13069
intro 13070
dne 13071
mp 935 2092 13072
intro 13073
imp 191 938
* 5 0
+ 13076 1
= 13077 17
imp 13078 89
imp 450 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 315 13084
imp 13085 89
imp 13075 13086
imp 13087 89
spec 933 0 2092
mp 13075 2092 12960
spec 6513 1 6514
mp 315 13091 2092
mp 4152 13092 4197
intro 13093
dne 13094
intro 13095
mp 13085 13090 13096
intro 13097
mp 13088 13089 13098
intro 13099
mp 935 2092 13100
intro 13101
mp 192 13074 13102
intro 13103
dne 13104
gen 13105
gen 13106
mp 937 12979 13107
intro 13108
= 0 17
spec 6513 17 6514
= 302 168
imp 13112 89
all 13113
imp 13114 89
imp 186 315
imp 13115 13116
imp 108 315
imp 311 13118
all 13119
spec 125 51 2092
spec 13120 193 13121
spec 13117 17 13122
imp 97 306
spec 175 0 2092
spec 13124 1 13125
mp 97 13126 4158
mp 306 13123 13127
mp 494 2092 2092
intro 13129
intro 13130
mp 893 2092 13131
intro 13132
dne 13133
mp 494 13128 13134
mp 564 13111 13135
subst 5128 17 0 2092 5130
mp 13110 13136 13137
intro 13138
dne 13139
intro 13140
mp 906 2092 13141
spec 916 1 2092
mp 894 13143 2092
intro 13144
intro 13145
mp 919 13142 13146
intro 13147
intro 13148
gen 13149
gen 13150
gen 13151
gen 13152
mp 927 13109 13153
intro 13154
spec 408 1 2092
mp 315 13156 2092
imp 12995 89
all 13158
imp 13159 89
= 890 435
imp 13161 89
imp 494 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
subst 5716 5 193 2092 5974
= 7 168
imp 13172 89
all 13173
imp 13174 89
+ 1451 5
= 13176 127
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 13175 13181
imp 13182 89
imp 13183 89
all 13184
spec 386 1 2092
spec 385 17 13186
+ 11529 1
= 13188 435
imp 13189 89
imp 5988 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
= 7 634
imp 13199 89
all 13200
imp 13201 89
+ 639 1
= 13203 583
imp 13204 89
imp 13202 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
spec 13211 1 2092
imp 657 13178
imp 13215 89
spec 13193 5 2092
mp 657 2092 2092
mp 13177 13218 2092
intro 13219
mp 13216 13217 13220
intro 13221
mp 13195 13214 13222
intro 13223
mp 13213 2092 13224
intro 13225
gen 13226
mp 13179 2092 13227
intro 13228
dne 13229
intro 13230
mp 13180 2092 2092
intro 13232
intro 13233
mp 13182 2092 13234
intro 13235
dne 13236
mp 13180 13231 13237
intro 13238
mp 13175 2092 2092
intro 13240
intro 13241
mp 13182 2092 13242
intro 13243
dne 13244
mp 13175 13239 13245
intro 13246
mp 13183 13247 2092
mp 13198 2092 13248
intro 13249
gen 13250
mp 13185 13187 13251
intro 13252
dne 13253
subst 13170 193 5 13171 13254
mp 13160 2092 13255
intro 13256
gen 13257
mp 196 13157 13258
intro 13259
dne 13260
intro 13261
gen 13262
gen 13263
mp 903 13155 13264
intro 13265
imp 1416 89
all 13267
imp 13268 89
imp 888 13269
all 13270
imp 1389 89
all 13272
imp 13273 89
ind 888
spec 13272 51 2092
mp 301 13276 2092
intro 13277
mp 13274 13275 13278
imp 2355 89
spec 2354 58 2092
* 634 112
s 13282
+ 13283 1
= 13284 2328
imp 13285 89
all 13286
imp 13287 89
+ 2333 13282
= 17 13289
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 13288 13294
imp 13295 89
imp 13296 89
imp 2326 13297
imp 13298 89
imp 13299 89
imp 247 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 1450 13308
spec 884 5 2092
spec 13309 1 13310
mp 843 13311 2092
mp 882 13281 13312
intro 13313
mp 13280 2092 13314
intro 13315
gen 13316
mp 887 2092 13317
intro 13318
dne 13319
intro 13320
gen 13321
mp 13271 13279 13322
mp 889 13266 13323
intro 13324
* 634 127
s 13326
+ 13327 1
= 13328 2328
imp 13329 89
all 13330
imp 13331 89
+ 2333 13326
= 17 13333
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
imp 13332 13338
imp 13339 89
imp 13340 89
imp 2326 13341
imp 13342 89
imp 13343 89
imp 247 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
* 844 435
s 13353
+ 13354 1
= 13355 11748
imp 13356 89
all 13357
imp 13358 89
+ 11753 13353
= 17 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13359 13365
imp 13366 89
imp 13367 89
imp 11746 13368
imp 13369 89
imp 13370 89
imp 247 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
= 7 452
imp 13380 89
all 13381
imp 13382 89
* 1 452
+ 13384 5
= 583 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13383 13390
imp 13391 89
imp 13392 266
imp 11743 13393
all 13394
all 13395
imp 13396 89
imp 13367 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
all 13403
imp 599 266
imp 11818 13405
all 13406
all 13407
imp 13408 89
imp 11836 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
* 369 17
= 794 763
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 760 13423
imp 13424 89
imp 13425 266
imp 754 13426
all 13427
all 13428
imp 13429 89
imp 750 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
all 13438
all 13439
spec 786 5 2092
spec 13440 1 13441
spec 784 369 13442
spec 13417 13418 13443
* 986 583
s 13445
+ 13446 1
= 13447 11823
imp 13448 89
all 13449
imp 13450 89
+ 11828 13445
= 17 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13451 13457
imp 13458 89
imp 13459 89
imp 11821 13460
imp 13461 89
imp 13462 89
imp 247 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
* 951 590
s 13472
+ 13473 1
= 13474 3870
imp 13475 89
all 13476
imp 13477 89
+ 3875 13472
= 17 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13478 13484
imp 13485 89
imp 13486 89
imp 3867 13487
imp 13488 89
imp 13489 89
imp 247 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
= 112 240
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 238 13503
imp 13504 89
= 435 278
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 276 13510
imp 13511 89
imp 11955 13512
imp 11818 13513
all 13514
all 13515
= 112 13452
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 13451 13521
imp 13522 89
imp 13523 89
imp 13516 13524
imp 13525 89
imp 13526 89
imp 13505 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
spec 13496 5 2092
spec 13530 1 2092
= 232 12410
imp 13535 89
all 13536
imp 13537 89
+ 12415 51
= 127 13539
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 13538 13544
imp 13545 89
= 302 844
imp 13547 89
all 13548
imp 13549 89
= 302 986
imp 13551 89
all 13552
imp 13553 89
* 51 127
s 13555
= 7 13556
imp 13557 89
all 13558
imp 13559 89
* 1 13556
+ 13561 5
= 435 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 13560 13567
imp 13568 89
imp 13569 12407
imp 13554 13570
spec 13395 0 2092
spec 13571 51 13572
spec 306 435 2092
mp 13550 13573 13574
mp 13546 13575 2092
mp 247 2092 13576
= 5 590
imp 13578 89
* 270 435
s 13580
= 269 13581
imp 13582 89
all 13583
imp 13584 89
* 1 13581
+ 13586 267
= 583 13587
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
imp 13585 13592
imp 13593 89
= 4996 951
imp 13595 89
all 13596
imp 13597 89
= 4004 1091
imp 13599 89
all 13600
imp 13601 89
* 4003 583
s 13603
= 7 13604
imp 13605 89
all 13606
imp 13607 89
* 1 13604
+ 13609 5
= 590 13610
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 13608 13615
imp 13616 89
* 4003 127
s 13618
= 7 13619
imp 13620 89
all 13621
imp 13622 89
* 1 13619
+ 13624 5
= 435 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 13623 13630
imp 13631 89
imp 13617 13632
imp 13602 13633
imp 770 13392
imp 3864 13635
all 13636
spec 13637 6 2092
spec 13634 58 13638
= 4004 6
imp 13640 89
all 13641
imp 13642 89
imp 12120 13643
spec 175 6 2092
spec 13644 590 13645
mp 1017 13646 2092
mp 13598 13639 13647
= 736 794
imp 13649 89
all 13650
imp 13651 89
* 369 583
s 13653
= 7 13654
imp 13655 89
all 13656
imp 13657 89
* 1 13654
+ 13659 5
= 590 13660
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 13658 13665
imp 13666 89
= 12071 13604
imp 13668 89
all 13669
imp 13670 89
+ 13609 11529
= 590 13672
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 13671 13677
imp 13678 89
imp 13667 13679
imp 13652 13680
* 270 590
s 13682
= 269 13683
imp 13684 89
all 13685
imp 13686 89
* 1 13683
+ 13688 267
= 761 13689
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 13687 13694
imp 13695 89
imp 770 13696
imp 946 13697
all 13698
spec 13699 5 2092
spec 13681 1 13700
mp 1017 13701 2092
all 13637
imp 1964 804
all 13704
all 13705
= 736 1091
imp 13707 89
all 13708
imp 13709 89
imp 695 13667
imp 13710 13711
imp 13706 13712
* 168 794
s 13714
= 7 13715
imp 13716 89
all 13717
imp 13718 89
* 1 13715
+ 13720 5
= 942 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 13719 13726
imp 13727 89
imp 13728 770
imp 1630 13729
all 13730
all 13731
imp 13392 770
imp 3864 13733
imp 13732 13734
all 13735
imp 3124 803
imp 582 13737
all 13738
all 13739
imp 599 803
imp 811 13741
imp 13740 13742
all 13743
all 13744
* 168 1083
s 13746
= 7 13747
imp 13748 89
all 13749
imp 13750 89
* 1 13747
+ 13752 5
= 1204 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13751 13758
imp 13759 89
= 942 592
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 589 13765
imp 13766 89
imp 13760 13767
imp 582 13768
all 13769
all 13770
= 761 714
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 712 13776
imp 13777 89
imp 13778 13728
imp 811 13779
imp 13771 13780
all 13781
all 13782
all 13783
* 168 1204
s 13785
= 7 13786
imp 13787 89
all 13788
imp 13789 89
* 1 13786
+ 13791 5
= 1167 13792
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 13790 13797
imp 13798 89
imp 13799 599
imp 582 13800
all 13801
all 13802
imp 818 3124
imp 811 13804
imp 13803 13805
all 13806
all 13807
all 13808
all 13809
= 1196 796
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 793 13815
imp 13816 89
imp 13817 599
imp 582 13818
all 13819
all 13820
= 1204 592
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 589 13826
imp 13827 89
imp 818 13828
imp 811 13829
imp 13821 13830
all 13831
all 13832
all 13833
all 13834
all 13835
spec 827 435 2092
spec 13836 127 13837
spec 13810 112 13838
spec 13784 17 13839
spec 13745 986 13840
spec 13736 5 13841
spec 13713 1 13842
mp 13703 13843 2092
mp 11743 13844 2092
mp 266 13845 2092
mp 13392 13702 13846
mp 13594 13648 13847
intro 13848
= 25 761
imp 13850 89
all 13851
imp 13852 89
imp 5826 89
imp 13854 12120
imp 121 13855
spec 210 5 2092
spec 13856 590 13857
= 736 6
imp 13859 89
all 13860
imp 13861 89
imp 13862 121
spec 338 5 2092
spec 13863 590 13864
mp 11743 13865 2092
mp 13853 13858 13866
mp 13579 13867 2092
mp 1017 13849 13868
mp 285 2092 13869
intro 13870
* 6 17
s 13872
+ 13873 1
s 6
* 13875 127
s 13876
= 13874 13877
imp 13878 89
all 13879
imp 13880 89
* 1 13877
+ 13882 13872
= 435 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13881 13888
imp 13889 89
subst 5716 5 590 2092 5974
+ 1093 1
* 1968 127
s 13893
= 13892 13894
imp 13895 89
all 13896
imp 13897 89
* 1 13894
+ 13899 1092
= 435 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 13898 13905
imp 13906 89
= 7 7644
imp 13908 89
all 13909
imp 13910 89
* 1 7644
+ 13912 5
= 127 13913
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 13911 13918
imp 13919 89
= 1145 7644
imp 13921 89
all 13922
imp 13923 89
+ 13912 590
= 127 13925
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
imp 13924 13930
imp 13931 89
= 3568 7671
imp 13933 89
all 13934
imp 13935 89
* 1 7671
+ 13937 761
= 435 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 13936 13943
imp 13944 89
= 7 7671
imp 13946 89
all 13947
imp 13948 89
+ 13937 5
= 435 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13949 13955
imp 13956 89
imp 13957 11386
imp 13945 13958
= 169 7698
imp 13960 89
all 13961
imp 13962 89
* 1 7698
+ 13964 17
= 583 13965
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 13963 13970
imp 13971 89
= 7 7698
imp 13973 89
all 13974
imp 13975 89
+ 13964 5
= 583 13977
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 13976 13982
imp 13983 89
imp 13984 104
imp 13972 13985
all 13986
= 169 13654
imp 13988 89
all 13989
imp 13990 89
+ 13659 17
= 590 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
imp 13991 13997
imp 13998 89
imp 13667 104
imp 13999 14000
all 14001
all 14002
= 761 533
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 531 14008
imp 14009 89
= 761 688
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 687 14015
imp 14016 89
imp 14017 104
imp 14010 14018
all 14019
all 14020
all 14021
spec 701 112 2092
spec 14022 17 14023
spec 14003 590 14024
spec 13987 583 14025
spec 13959 1 14026
* 951 435
s 14028
= 1145 14029
imp 14030 89
all 14031
imp 14032 89
* 1 14029
+ 14034 590
= 583 14035
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 14033 14040
imp 14041 89
= 3568 951
imp 14043 89
all 14044
imp 14045 89
= 2162 1091
imp 14047 89
all 14048
imp 14049 89
* 1091 583
s 14051
= 7 14052
imp 14053 89
all 14054
imp 14055 89
* 1 14052
+ 14057 5
= 590 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14056 14063
imp 14064 89
imp 14065 13957
imp 14050 14066
spec 13637 590 2092
spec 14067 583 14068
spec 92 986 2092
mp 14046 14069 14070
mp 14042 14071 2092
mp 13932 14027 14072
= 169 496
imp 14074 89
all 14075
imp 14076 89
* 1 496
+ 14078 17
= 435 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 14077 14084
imp 14085 89
subst 14086 5 590 2092 2092
mp 13920 14073 14087
subst 13907 583 1 14088 2092
subst 13890 590 5 13891 14089
mp 285 2092 14090
intro 14091
mp 13579 13871 14092
intro 14093
dne 14094
intro 14095
intro 14096
gen 14097
gen 14098
mp 11746 2092 14099
mp 13367 14100 2092
intro 14101
mp 13370 13577 14102
intro 14103
mp 13373 13534 14104
intro 14105
mp 13532 13533 14106
intro 14107
intro 14108
mp 13396 2092 2092
intro 14110
intro 14111
mp 13398 2092 14112
intro 14113
dne 14114
mp 13396 14109 14115
intro 14116
mp 13367 2092 2092
intro 14118
intro 14119
mp 13398 2092 14120
intro 14121
dne 14122
mp 13367 14117 14123
intro 14124
mp 13399 14125 2092
mp 13498 2092 14126
intro 14127
gen 14128
mp 13401 2092 14129
intro 14130
dne 14131
mp 13471 2092 14132
intro 14133
gen 14134
mp 13404 13444 14135
intro 14136
dne 14137
intro 14138
mp 750 2092 2092
intro 14140
intro 14141
mp 833 2092 14142
intro 14143
dne 14144
mp 750 14139 14145
intro 14146
mp 831 2092 2092
intro 14148
intro 14149
mp 833 2092 14150
intro 14151
dne 14152
mp 831 14147 14153
intro 14154
mp 834 2092 2092
intro 14156
intro 14157
mp 836 2092 14158
intro 14159
dne 14160
mp 834 14155 14161
intro 14162
mp 836 2092 12358
intro 14164
dne 14165
mp 247 14163 14166
intro 14167
mp 837 14168 2092
mp 13379 2092 14169
intro 14170
gen 14171
mp 839 2092 14172
intro 14173
dne 14174
mp 13352 2092 14175
intro 14176
gen 14177
mp 842 2092 14178
intro 14179
dne 14180
intro 14181
gen 14182
gen 14183
mp 885 13325 14184
intro 14185
* 369 590
s 14187
= 7 14188
imp 14189 89
all 14190
imp 14191 89
* 1 14188
+ 14193 5
= 761 14194
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 14192 14199
imp 14200 89
imp 14201 89
all 14202
imp 803 89
all 14204
imp 14205 89
= 942 259
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 257 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
all 14216
spec 406 583 2092
spec 14217 435 14218
spec 14206 5 14219
= 169 14188
imp 14221 89
all 14222
imp 14223 89
+ 14193 17
= 761 14225
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 14224 14230
imp 14231 89
* 632 761
s 14233
= 7 14234
imp 14235 89
all 14236
imp 14237 89
* 1 14234
+ 14239 5
= 794 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 14238 14245
imp 14246 89
* 632 583
s 14248
= 169 14249
imp 14250 89
all 14251
imp 14252 89
* 1 14249
+ 14254 17
= 590 14255
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 14253 14260
imp 14261 89
= 7 14249
imp 14263 89
all 14264
imp 14265 89
+ 14254 5
= 590 14267
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 14266 14272
imp 14273 89
imp 14274 104
imp 14262 14275
* 634 590
s 14277
= 169 14278
imp 14279 89
all 14280
imp 14281 89
* 1 14278
+ 14283 17
= 761 14284
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
imp 14282 14289
imp 14290 89
= 7 14278
imp 14292 89
all 14293
imp 14294 89
+ 14283 5
= 761 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14295 14301
imp 14302 89
imp 14303 104
imp 14291 14304
all 14305
* 369 761
s 14307
= 169 14308
imp 14309 89
all 14310
imp 14311 89
* 1 14308
+ 14313 17
= 794 14314
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 14312 14319
imp 14320 89
= 7 14308
imp 14322 89
all 14323
imp 14324 89
+ 14313 5
= 794 14326
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 14325 14331
imp 14332 89
imp 14333 104
imp 14321 14334
all 14335
all 14336
= 942 533
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 531 14342
imp 14343 89
= 942 688
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 687 14349
imp 14350 89
imp 14351 104
imp 14344 14352
all 14353
all 14354
all 14355
spec 701 435 2092
spec 14356 127 14357
spec 14337 17 14358
spec 14306 1 14359
spec 14276 5 14360
imp 14247 14274
imp 1624 14362
imp 754 13729
all 14364
spec 14365 17 2092
spec 14363 1 14366
mp 1958 14367 2092
mp 14201 14368 2092
mp 12070 14361 14369
mp 12246 14370 2092
subst 14247 1 5 14371 2092
mp 14232 2092 14372
intro 14373
gen 14374
mp 14203 14220 14375
intro 14376
dne 14377
intro 14378
intro 14379
intro 14380
gen 14381
gen 14382
gen 14383
gen 14384
gen 14385
gen 14386
gen 14387
mp 828 14186 14388
intro 14389
imp 434 354
imp 315 14391
all 14392
+ 435 17
+ 14394 1
= 14395 5
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 14393 14400
imp 14401 89
imp 14402 89
imp 315 14403
imp 14404 89
imp 14405 89
all 14406
+ 1818 1
= 14408 5
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 357 14413
imp 14414 89
imp 14415 89
imp 315 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
spec 367 113 2092
spec 14421 5 14422
imp 803 266
imp 1420 14424
all 14425
all 14426
imp 14427 89
imp 1473 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 770 721
imp 754 14437
all 14438
all 14439
imp 14440 89
all 14441
= 2773 5
imp 14443 89
all 14444
imp 14445 89
imp 5122 354
imp 315 14447
all 14448
= 1152 5
imp 14450 89
all 14451
imp 14452 89
imp 803 721
imp 1420 14454
all 14455
all 14456
imp 14457 89
all 14458
imp 14459 89
imp 14453 14460
imp 14449 14461
imp 315 14462
imp 13728 721
imp 582 14464
all 14465
all 14466
imp 14467 89
all 14468
imp 14469 89
imp 12786 14470
imp 357 14471
imp 315 14472
all 14473
= 1083 592
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 589 14479
imp 14480 89
imp 14481 721
imp 582 14482
all 14483
all 14484
imp 14485 89
all 14486
imp 14487 89
imp 12116 14488
imp 357 14489
imp 315 14490
all 14491
all 14492
spec 734 127 2092
spec 14493 112 14494
spec 14474 17 14495
spec 14463 1 14496
mp 315 14497 2092
mp 14393 14498 2092
= 2773 14394
imp 14500 89
all 14501
imp 14502 89
= 1152 1818
imp 14504 89
all 14505
imp 14506 89
imp 14412 14453
imp 14507 14508
= 3715 17
imp 14510 89
all 14511
imp 14512 89
imp 108 12786
imp 14513 14514
all 14515
spec 125 127 2092
spec 14516 8958 14517
spec 14509 1 14518
= 8958 8958
spec 14501 5 2092
refl 8958
law 14522
mp 14520 14521 14523
intro 14524
mp 14503 14519 14525
mp 14399 14526 2092
mp 14446 14499 14527
imp 13728 266
imp 1017 14529
all 14530
all 14531
imp 14532 89
imp 6217 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
= 633 13283
imp 14542 89
all 14543
imp 14544 89
* 1 13283
+ 14546 127
= 5 14547
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 14545 14552
imp 14553 89
= 127 13385
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 13383 14559
imp 14560 89
= 112 13385
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 13383 14566
imp 14567 89
imp 14561 14568
imp 1420 14569
all 14570
all 14571
imp 14572 89
imp 14554 14573
imp 14574 89
imp 14575 89
all 14576
imp 5122 487
imp 315 14578
all 14579
= 8 583
imp 14581 89
all 14582
imp 14583 89
imp 14584 568
imp 315 14585
all 14586
* 844 127
s 14588
= 169 14589
imp 14590 89
all 14591
imp 14592 89
* 1 14589
+ 14594 17
= 5 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 14593 14600
imp 14601 89
= 435 592
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 589 14607
imp 14608 89
imp 14609 606
imp 1017 14610
all 14611
all 14612
imp 14613 89
imp 14602 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
imp 350 14619
imp 14587 14620
imp 564 14621
imp 350 439
imp 315 14623
all 14624
= 5 12239
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 12238 14630
imp 14631 89
= 583 763
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
imp 760 14637
imp 14638 89
= 112 763
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 760 14644
imp 14645 89
imp 14639 14646
imp 582 14647
all 14648
all 14649
imp 14650 89
imp 14632 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 434 14656
imp 14625 14657
imp 430 14658
all 14659
spec 622 1 2092
spec 621 5 14661
spec 14660 112 14662
spec 14622 17 14663
mp 311 14664 2092
mp 14580 14665 2092
= 14408 17
imp 14667 89
all 14668
imp 14669 89
= 113 1818
imp 14671 89
all 14672
imp 14673 89
= 128 5282
imp 14675 89
all 14676
imp 14677 89
+ 5282 1
= 14679 5
imp 14680 89
all 14681
imp 14682 89
imp 14683 706
imp 14678 14684
= 2773 17
imp 14686 89
all 14687
imp 14688 89
imp 108 14446
imp 14689 14690
all 14691
spec 125 17 2092
spec 14692 14394 14693
spec 14685 5 14694
+ 17 435
= 14696 14394
spec 14672 435 2092
+ 1 112
= 113 14699
spec 15 17 2092
spec 14700 435 14701
mp 14697 14698 14702
intro 14703
mp 14674 14695 14704
mp 14670 14705 2092
mp 117 14666 14706
= 2118 988
imp 14708 89
all 14709
imp 14710 89
+ 993 583
= 17 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14711 14717
imp 14718 89
imp 3124 266
imp 982 14720
all 14721
all 14722
imp 14723 89
imp 14719 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
spec 14730 1 2092
imp 803 14568
imp 1420 14734
all 14735
all 14736
imp 14737 89
imp 14554 14738
imp 14739 89
spec 14536 17 2092
mp 14554 2092 2092
= 435 13660
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 13658 14747
imp 14748 89
= 127 13660
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 13658 14754
imp 14755 89
imp 14749 14756
imp 4884 14757
= 435 763
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 760 14763
imp 14764 89
imp 14639 14765
imp 982 14766
all 14767
spec 14768 5 2092
spec 14758 1 14769
mp 1420 14770 2092
* 369 794
s 14772
= 7 14773
imp 14774 89
all 14775
imp 14776 89
* 1 14773
+ 14778 5
= 942 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 14777 14784
imp 14785 89
imp 14786 14749
imp 4884 14787
imp 3124 14639
imp 982 14789
all 14790
spec 14791 5 2092
spec 14788 1 14792
mp 1420 14793 2092
mp 803 14794 2092
mp 14561 14771 14795
intro 14796
intro 14797
gen 14798
gen 14799
mp 14737 14742 14800
intro 14801
mp 14740 14741 14802
intro 14803
mp 14538 14733 14804
intro 14805
intro 14806
mp 14572 2092 2092
intro 14808
intro 14809
mp 14574 2092 14810
intro 14811
dne 14812
mp 14572 14807 14813
intro 14814
intro 14742
intro 14816
mp 14574 2092 14817
intro 14818
dne 14819
mp 14554 14815 14820
intro 14821
mp 14575 14822 2092
mp 14732 2092 14823
intro 14824
gen 14825
mp 14577 14707 14826
intro 14827
dne 14828
mp 14541 2092 14829
intro 14830
gen 14831
mp 14442 14528 14832
intro 14833
dne 14834
intro 14835
mp 14399 2092 2092
intro 14837
intro 14838
mp 14401 2092 14839
intro 14840
dne 14841
mp 14399 14836 14842
intro 14843
mp 14393 2092 2092
intro 14845
intro 14846
mp 14401 2092 14847
intro 14848
dne 14849
mp 14393 14844 14850
intro 14851
mp 14402 2092 2092
intro 14853
intro 14854
mp 14404 2092 14855
intro 14856
dne 14857
mp 14402 14852 14858
intro 14859
mp 315 2092 2092
intro 14861
intro 14862
mp 14404 2092 14863
intro 14864
dne 14865
mp 315 14860 14866
intro 14867
mp 14405 14868 2092
mp 14436 2092 14869
intro 14870
gen 14871
mp 14407 14423 14872
intro 14873
dne 14874
gen 14875
gen 14876
gen 14877
gen 14878
mp 787 14390 14879
intro 14880
= 169 127
imp 14882 89
all 14883
imp 14884 89
imp 770 14568
imp 14885 14886
all 14887
all 14888
imp 14889 89
all 14890
imp 14891 89
imp 350 14892
all 14893
spec 14893 5 2092
spec 92 5 2092
mp 6166 14895 14896
intro 14897
= 169 632
imp 14899 89
all 14900
imp 14901 89
imp 14902 14886
all 14903
all 14904
imp 14905 89
all 14906
imp 14907 89
imp 494 14908
imp 14893 14909
all 14910
imp 251 722
all 14912
all 14913
imp 14914 89
all 14915
imp 14916 89
imp 12528 14917
ind 14893
= 0 259
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 257 14924
imp 14925 89
imp 13392 14926
imp 251 14927
all 14928
all 14929
spec 14915 0 2092
imp 97 12120
imp 12561 14932
spec 12125 0 12126
spec 14933 5 14934
mp 251 14935 2092
spec 97 5 2092
mp 12528 14936 14937
mp 6161 12962 14938
intro 14939
dne 14940
intro 14941
intro 14942
gen 14943
gen 14944
mp 14930 14931 14945
intro 14946
intro 14947
mp 14918 14919 14948
mp 350 2092 2092
= 169 634
imp 14951 89
all 14952
imp 14953 89
imp 803 606
imp 14954 14955
all 14956
all 14957
imp 14958 89
all 14959
imp 14960 89
imp 13667 89
all 14962
imp 770 89
all 14964
imp 14965 89
= 794 259
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 257 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
all 14976
spec 406 435 2092
spec 14977 127 14978
spec 14966 5 14979
imp 13728 14646
imp 848 14981
all 14982
all 14983
imp 14984 89
all 14985
imp 14986 89
* 632 435
s 14988
= 169 14989
imp 14990 89
all 14991
imp 14992 89
* 1 14989
+ 14994 17
= 5 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14993 15000
imp 15001 89
imp 14765 14646
imp 754 15003
all 15004
all 15005
imp 15006 89
imp 15002 15007
imp 15008 89
imp 15009 89
all 15010
= 59 583
imp 15012 89
all 15013
imp 15014 89
imp 5122 15015
imp 315 15016
all 15017
* 634 583
s 15019
= 169 15020
imp 15021 89
all 15022
imp 15023 89
* 1 15020
+ 15025 17
= 5 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15024 15031
imp 15032 89
= 583 796
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 793 15038
imp 15039 89
= 112 796
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 793 15045
imp 15046 89
imp 15040 15047
imp 1420 15048
all 15049
all 15050
imp 15051 89
imp 15033 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 5122 15057
imp 15018 15058
imp 3693 15059
= 59 590
imp 15061 89
all 15062
imp 15063 89
imp 350 15064
imp 315 15065
all 15066
= 5 14225
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 14224 15072
imp 15073 89
= 590 13721
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 13719 15079
imp 15080 89
= 112 13721
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 13719 15086
imp 15087 89
imp 15081 15088
imp 582 15089
all 15090
all 15091
imp 15092 89
imp 15074 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 14584 15098
imp 15067 15099
imp 3598 15100
all 15101
= 761 592
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 589 15107
imp 15108 89
imp 15109 606
imp 582 15110
all 15111
all 15112
imp 15113 89
imp 578 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 350 15119
imp 571 15120
imp 564 15121
all 15122
all 15123
spec 622 5 2092
spec 15124 112 15125
spec 15102 17 15126
spec 15060 1 15127
mp 430 15128 2092
= 8 590
imp 15130 89
all 15131
imp 15132 89
imp 15133 15015
imp 315 15134
spec 15135 1 2092
mp 315 15136 2092
imp 14446 108
imp 4286 15138
spec 125 1 2092
spec 124 112 15140
spec 15139 435 15141
mp 434 15142 2092
mp 4589 15143 2092
mp 14584 15137 15144
intro 15145
intro 15146
gen 15147
mp 442 15129 15148
= 3715 127
imp 15150 89
all 15151
imp 15152 89
imp 12116 108
imp 13853 15154
spec 124 583 15140
spec 15155 112 15156
* 632 590
s 15158
= 7 15159
imp 15160 89
all 15161
imp 15162 89
* 1 15159
+ 15164 5
= 761 15165
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
imp 15163 15170
imp 15171 89
= 8 761
imp 15173 89
all 15174
imp 15175 89
imp 15172 15176
= 8 794
imp 15178 89
all 15179
imp 15180 89
imp 803 15181
all 15182
= 8 942
imp 15184 89
all 15185
imp 15186 89
imp 14213 15187
all 15188
all 15189
spec 627 583 2092
spec 15190 435 15191
spec 15183 17 15192
spec 15177 1 15193
mp 13667 15194 2092
mp 15133 15157 15195
mp 15153 15196 2092
mp 434 15149 15197
imp 3124 15047
imp 2323 15199
all 15200
all 15201
imp 15202 89
all 15203
imp 15204 89
spec 15203 1 2092
= 5 435
imp 15207 89
= 736 590
imp 15209 89
all 15210
imp 15211 89
= 583 14326
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
imp 14325 15217
imp 15218 89
= 127 14326
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 14325 15224
imp 15225 89
imp 15219 15226
imp 15212 15227
= 435 13721
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 13719 15233
imp 15234 89
imp 15081 15235
imp 1017 15236
all 15237
spec 15238 5 2092
spec 15228 1 15239
mp 754 15240 2092
* 369 942
s 15242
= 7 15243
imp 15244 89
all 15245
imp 15246 89
* 1 15243
+ 15248 5
= 1083 15249
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 15247 15254
imp 15255 89
imp 15256 15219
imp 15212 15257
imp 13760 15081
imp 1017 15259
all 15260
spec 15261 5 2092
spec 15258 1 15262
mp 754 15263 2092
mp 13728 15264 2092
mp 14765 15241 15265
intro 15266
spec 13856 435 13857
spec 13863 435 13864
mp 848 15269 2092
mp 4391 15268 15270
mp 15208 15271 2092
mp 754 15267 15272
mp 14646 2092 15273
intro 15274
* 6 761
s 15276
= 169 15277
imp 15278 89
all 15279
imp 15280 89
* 1 15277
+ 15282 17
= 127 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 15281 15288
imp 15289 89
subst 5716 5 435 2092 5974
* 986 761
s 15292
= 7 15293
imp 15294 89
all 15295
imp 15296 89
* 1 15293
+ 15298 5
= 127 15299
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 15297 15304
imp 15305 89
= 633 3094
imp 15307 89
all 15308
imp 15309 89
+ 3099 127
= 942 15311
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
imp 15310 15316
imp 15317 89
= 950 3801
imp 15319 89
all 15320
imp 15321 89
+ 3806 435
= 1083 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 15322 15328
imp 15329 89
imp 3814 6615
imp 15330 15331
= 169 2272
imp 15333 89
all 15334
imp 15335 89
+ 2277 17
= 1204 15337
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 15336 15342
imp 15343 89
imp 2285 104
imp 15344 15345
all 15346
* 369 1204
s 15348
= 169 15349
imp 15350 89
all 15351
imp 15352 89
* 1 15349
+ 15354 17
= 1167 15355
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 15353 15360
imp 15361 89
= 7 15349
imp 15363 89
all 15364
imp 15365 89
+ 15354 5
= 1167 15367
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
imp 15366 15372
imp 15373 89
imp 15374 104
imp 15362 15375
all 15376
all 15377
= 1196 533
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
imp 531 15383
imp 15384 89
= 1196 688
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
imp 687 15390
imp 15391 89
imp 15392 104
imp 15385 15393
all 15394
all 15395
all 15396
spec 701 794 2092
spec 15397 761 15398
spec 15378 435 15399
spec 15347 112 15400
spec 15332 1 15401
mp 15318 15402 2092
mp 3107 15403 2092
subst 15306 112 1 15404 2092
intro 15405
* 6 942
s 15407
= 169 15408
imp 15409 89
all 15410
imp 15411 89
* 1 15408
+ 15413 17
= 1083 15414
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 15412 15419
imp 15420 89
subst 11426 435 5 15291 11487
subst 15421 5 435 15422 2092
mp 3107 15406 15423
subst 15290 435 5 15291 15424
mp 14646 2092 15425
intro 15426
mp 15208 15275 15427
intro 15428
dne 15429
intro 15430
intro 15431
gen 15432
gen 15433
mp 14984 15206 15434
intro 15435
intro 15436
mp 15006 2092 2092
intro 15438
intro 15439
mp 15008 2092 15440
intro 15441
dne 15442
mp 15006 15437 15443
intro 15444
mp 15002 2092 2092
intro 15446
intro 15447
mp 15008 2092 15448
intro 15449
dne 15450
mp 15002 15445 15451
intro 15452
mp 15009 15453 2092
mp 15205 2092 15454
intro 15455
gen 15456
mp 15011 15198 15457
intro 15458
dne 15459
mp 14987 2092 15460
intro 15461
gen 15462
mp 14963 14980 15463
intro 15464
dne 15465
mp 14961 2092 15466
intro 15467
gen 15468
mp 14891 14950 15469
intro 15470
dne 15471
intro 15472
= 25 168
imp 15474 89
all 15475
imp 15476 89
imp 186 108
imp 15477 15478
spec 124 193 15140
spec 15479 17 15480
spec 102 1 2092
mp 102 15481 15482
mp 494 15483 2092
mp 350 15473 15484
intro 15485
intro 15486
gen 15487
mp 14911 14949 15488
mp 14894 14898 15489
intro 15490
intro 15491
intro 15492
gen 15493
gen 15494
gen 15495
gen 15496
mp 735 14881 15497
intro 15498
+ 541 5
= 15500 435
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 687 15505
imp 15506 89
+ 541 17
= 15508 435
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
imp 531 15513
imp 15514 89
= 736 14989
imp 15516 89
all 15517
imp 15518 89
* 14989 1
+ 15520 112
= 15521 583
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 15519 15526
imp 15527 89
= 7 14989
imp 15529 89
all 15530
imp 15531 89
+ 15520 5
= 15533 583
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 15532 15538
imp 15539 89
imp 15540 5826
imp 15528 15541
* 15020 1
+ 15543 17
= 15544 590
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 15024 15549
imp 15550 89
= 7 15020
imp 15552 89
all 15553
imp 15554 89
+ 15543 5
= 15556 590
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 15555 15561
imp 15562 89
imp 15563 104
imp 15551 15564
all 15565
= 658 761
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 657 15571
imp 15572 89
= 375 761
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 373 15578
imp 15579 89
imp 15580 104
imp 15573 15581
all 15582
all 15583
spec 677 127 2092
spec 15584 252 15585
spec 15566 5 15586
spec 15542 1 15587
+ 14994 5
= 583 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15532 15594
imp 15595 89
imp 15596 15540
* 585 1
+ 15598 5
= 15599 590
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
imp 589 15604
imp 15605 89
imp 599 15606
all 15607
= 761 259
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 257 15613
imp 15614 89
= 389 761
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 257 15620
imp 15621 89
imp 15615 15622
all 15623
all 15624
spec 682 127 2092
spec 15625 112 15626
spec 15608 17 15627
spec 15597 5 15628
mp 540 15629 2092
mp 15515 15588 15630
spec 15597 1 15628
mp 695 15632 2092
mp 15507 15631 15633
intro 15634
intro 15635
gen 15636
gen 15637
gen 15638
gen 15639
gen 15640
mp 702 15499 15641
intro 15642
mp 257 2092 2092
intro 15644
intro 15645
mp 265 2092 15646
intro 15647
dne 15648
mp 257 2092 15649
mp 263 2092 2092
intro 15651
intro 15652
mp 265 2092 15653
intro 15654
dne 15655
spec 15510 1 2092
* 499 5
+ 15658 17
= 15659 1
subst 11491 127 259 2092 11582
= 15659 42
= 541 532
spec 66 253 2092
spec 15663 1 15664
refl 389
law 15666
subst 15662 388 258 15665 15667
subst 15660 259 127 15661 15668
mp 390 15657 15669
intro 15670
mp 15512 2092 15671
intro 15672
gen 15673
mp 262 15656 15674
intro 15675
dne 15676
mp 393 15650 15677
intro 15678
intro 15679
gen 15680
gen 15681
gen 15682
gen 15683
mp 683 15643 15684
intro 15685
imp 644 89
all 15687
+ 639 17
= 640 15689
= 11558 14699
imp 15691 6504
spec 11566 17 11567
spec 15692 639 15693
+ 8798 127
= 15695 1
+ 7638 112
+ 8798 112
= 15697 15698
imp 350 5826
imp 121 15700
spec 214 5 2092
spec 15701 1 15702
= 736 634
imp 15704 89
all 15705
imp 15706 89
+ 1424 112
= 15708 583
+ 7638 127
= 15710 583
imp 15711 204
imp 15709 15712
imp 4654 15713
+ 1021 127
= 15715 590
+ 9201 435
= 15717 590
imp 15718 204
imp 15716 15719
imp 4792 15720
all 15721
= 2118 951
imp 15723 89
all 15724
imp 15725 89
+ 987 435
= 15727 761
+ 9041 17
= 15729 761
imp 15730 204
imp 15728 15731
imp 15726 15732
all 15733
all 15734
+ 952 112
= 15736 794
* 951 1
+ 15738 17
= 15739 794
imp 15740 204
imp 15737 15741
imp 5612 15742
all 15743
all 15744
all 15745
= 640 942
= 643 942
imp 15748 204
imp 15747 15749
imp 638 15750
all 15751
all 15752
all 15753
all 15754
spec 652 435 2092
spec 15755 127 15756
spec 15746 17 15757
spec 15735 112 15758
spec 15722 1 15759
spec 15714 5 15760
mp 15707 15761 2092
mp 644 15762 2092
mp 641 15763 2092
mp 108 15703 15764
= 15695 583
= 15697 583
imp 15767 350
imp 15766 15768
imp 5280 15769
+ 1021 435
= 15771 590
+ 9201 127
= 15773 590
imp 15774 204
imp 15772 15775
imp 5385 15776
all 15777
+ 987 583
= 15779 761
imp 15780 15731
imp 5509 15781
all 15782
all 15783
spec 15746 112 15757
spec 15784 17 15785
spec 15778 5 15786
spec 15770 1 15787
mp 638 15788 2092
mp 641 15789 2092
mp 644 15790 2092
mp 204 15765 15791
subst 5716 5 1 15792 5974
subst 4194 1 5 15793 4196
refl 15689
law 15795
subst 15699 5 1 15794 15796
= 1 15708
refl 643
law 15799
subst 15798 643 435 2092 15800
subst 11475 643 15689 15797 15801
subst 15696 435 15689 15802 2092
mp 15690 15694 15803
mp 5100 2092 15804
intro 15805
gen 15806
mp 15688 2092 15807
intro 15808
dne 15809
mp 37 2092 15810
intro 15811
gen 15812
mp 661 2092 15813
intro 15814
dne 15815
intro 15816
mp 669 2092 2092
intro 15818
intro 15819
mp 671 2092 15820
intro 15821
dne 15822
mp 669 15817 15823
intro 15824
mp 373 2092 2092
intro 15826
intro 15827
mp 671 2092 15828
intro 15829
dne 15830
mp 373 15825 15831
intro 15832
mp 672 15833 2092
intro 15834
mp 662 2092 2092
intro 15836
intro 15837
mp 664 2092 15838
intro 15839
dne 15840
mp 662 15835 15841
intro 15842
intro 13218
intro 15844
mp 664 2092 15845
intro 15846
dne 15847
mp 657 15843 15848
intro 15849
mp 665 15850 2092
intro 15851
intro 15852
gen 15853
gen 15854
gen 15855
gen 15856
mp 678 15686 15857
intro 15858
s 15695
+ 15860 1
= 15861 15695
imp 15862 89
all 15863
imp 15864 89
spec 181 640 2092
+ 15708 1
= 15867 15695
imp 15868 89
all 15869
imp 15870 89
= 15861 15708
imp 15872 89
all 15873
imp 15874 89
+ 8801 435
s 15876
+ 15877 1
+ 8797 127
= 15878 15879
imp 15880 89
all 15881
imp 15882 89
+ 15879 1
= 15884 5
imp 15885 89
all 15886
imp 15887 89
= 15878 5
imp 15889 89
all 15890
imp 15891 89
imp 15888 15892
imp 15883 15893
* 986 127
+ 15895 583
s 15896
+ 15897 1
= 15898 17
imp 15899 89
all 15900
imp 15901 89
= 15898 5
imp 15903 89
all 15904
imp 15905 89
imp 108 15906
imp 15902 15907
all 15908
s 640
spec 125 15910 2092
spec 15909 643 15911
spec 15894 640 15912
+ 8798 634
+ 15914 1
= 15915 15708
imp 15916 89
all 15917
imp 15918 89
= 15861 15914
imp 15920 89
all 15921
imp 15922 89
+ 8801 844
= 15878 15924
imp 15925 89
all 15926
imp 15927 89
+ 15924 1
= 15929 5
imp 15930 89
all 15931
imp 15932 89
imp 15933 15892
imp 15928 15934
+ 639 632
spec 15909 15936 15911
spec 15935 643 15937
+ 8798 632
+ 15939 1
= 15940 15914
imp 15941 89
all 15942
imp 15943 89
= 15861 15939
imp 15945 89
all 15946
imp 15947 89
+ 8801 634
= 15878 15949
imp 15950 89
all 15951
imp 15952 89
+ 15949 1
= 15954 5
imp 15955 89
all 15956
imp 15957 89
imp 15958 15892
imp 15953 15959
+ 639 369
spec 15909 15961 15911
spec 15960 15936 15962
= 15910 15961
= 15860 1
imp 15965 15892
spec 110 15910 2092
spec 15966 15961 15967
= 1 15939
addS 639 112
law 15970
refl 15961
law 15972
subst 15969 15961 15910 15971 15973
mp 15964 15968 15974
mp 15948 15963 15975
+ 8798 1
= 15977 8798
imp 15978 89
all 15979
imp 15980 89
+ 8801 1
= 15982 8801
imp 15983 89
all 15984
imp 15985 89
+ 8801 5
= 15954 15987
imp 15988 89
all 15989
imp 15990 89
imp 5117 15991
imp 15986 15992
+ 15895 1
= 15994 15895
imp 15995 89
all 15996
imp 15997 89
+ 15895 17
+ 15999 1
+ 15895 5
= 16000 16001
imp 16002 89
all 16003
imp 16004 89
imp 108 16005
imp 15998 16006
all 16007
+ 14028 1
= 16009 112
imp 16010 89
all 16011
imp 16012 89
+ 14028 17
+ 16014 1
= 16015 135
imp 16016 89
all 16017
imp 16018 89
imp 108 16019
imp 16013 16020
all 16021
all 16022
spec 144 639 2092
spec 16023 639 16024
spec 16008 369 16025
spec 15993 632 16026
spec 92 639 2092
mp 15981 16027 16028
mp 638 16029 2092
mp 15944 15976 16030
mp 15923 15938 16031
+ 1424 1
= 16033 15708
imp 16034 89
all 16035
imp 16036 89
= 15915 1424
imp 16038 89
all 16039
imp 16040 89
= 15929 8797
imp 16042 89
all 16043
imp 16044 89
+ 8797 1
= 16046 5
imp 16047 89
all 16048
imp 16049 89
imp 16050 15933
imp 16045 16051
+ 15895 986
+ 16053 1
= 16054 17
imp 16055 89
all 16056
imp 16057 89
= 16054 5
imp 16059 89
all 16060
imp 16061 89
imp 108 16062
imp 16058 16063
all 16064
spec 125 15936 2092
spec 16065 642 16066
spec 16052 643 16067
* 634 168
+ 16069 1
= 16070 1424
imp 16071 89
all 16072
imp 16073 89
= 15915 16069
imp 16075 89
all 16076
imp 16077 89
* 844 369
= 15929 16079
imp 16080 89
all 16081
imp 16082 89
+ 16079 1
= 16084 5
imp 16085 89
all 16086
imp 16087 89
imp 16088 15933
imp 16083 16089
* 632 6
spec 16065 16091 16066
spec 16090 642 16092
= 15936 16091
= 15914 1
imp 16095 15933
spec 110 15936 2092
spec 16096 16091 16097
= 1 16069
mulS 632 5
law 16100
refl 16091
law 16102
subst 16099 16091 15936 16101 16103
mp 16094 16098 16104
mp 16078 16093 16105
= 16084 1021
imp 16107 89
all 16108
imp 16109 89
imp 12120 16110
imp 12283 16111
= 1145 986
imp 16113 89
all 16114
imp 16115 89
+ 7641 1
= 16117 987
imp 16118 89
all 16119
imp 16120 89
imp 108 16121
imp 16116 16122
all 16123
* 951 17
+ 16125 1
= 16126 148
imp 16127 89
all 16128
imp 16129 89
imp 108 16130
imp 4848 16131
all 16132
all 16133
spec 157 632 2092
spec 16134 632 16135
spec 16124 6 16136
spec 16112 1 16137
mp 12279 16138 12317
mp 186 16139 2092
mp 16074 16106 16140
mp 16041 16068 16141
= 643 643
spec 16035 17 2092
mp 16143 16144 15800
intro 16145
mp 16037 16142 16146
mp 15919 16032 16147
mp 15875 15913 16148
= 643 640
= 15708 1
imp 16151 15888
spec 110 643 2092
spec 16152 640 16153
= 1 15695
refl 640
law 16156
subst 16155 640 435 2092 16157
subst 16151 435 640 16158 2092
mp 16150 16154 16159
mp 15871 16149 16160
mp 15865 15866 16161
intro 16162
mp 186 16163 12515
intro 16164
dne 16165
intro 16166
intro 16167
intro 16168
gen 16169
gen 16170
gen 16171
gen 16172
gen 16173
gen 16174
mp 653 15859 16175
intro 16176
imp 4194 89
spec 210 1 2092
spec 209 5 16179
imp 358 350
spec 206 5 2092
spec 16181 1 16182
mp 200 16183 2092
mp 204 16180 16184
imp 5826 121
spec 110 5 2092
spec 16186 1 16187
subst 4194 1 5 2092 4196
mp 104 16188 16189
mp 108 2092 16190
intro 16191
mp 16178 16185 16192
intro 16193
gen 16194
gen 16195
mp 631 16177 16196
intro 16197
+ 5 258
= 16199 127
spec 4284 258 2092
* 5 499
+ 17 16202
= 16203 1
= 25 42
spec 15 5 2092
spec 16205 258 16206
subst 16204 259 127 15661 16207
mp 16200 16201 16208
intro 16209
mp 4286 2092 16210
intro 16211
gen 16212
mp 262 15656 16213
intro 16214
dne 16215
intro 16216
gen 16217
gen 16218
gen 16219
gen 16220
mp 628 16198 16221
intro 16222
* 6 435
s 16224
* 16225 1
* 14989 17
s 16227
= 16226 16228
imp 16229 89
all 16230
imp 16231 89
imp 910 16232
all 16233
imp 16234 89
all 16235
imp 204 439
imp 315 16237
all 16238
* 6 583
s 16240
* 16241 1
* 13654 17
s 16243
= 16242 16244
imp 16245 89
all 16246
imp 16247 89
imp 494 16248
all 16249
imp 16250 89
all 16251
imp 16252 89
imp 16239 16253
imp 430 16254
spec 513 17 2092
spec 16255 5 16256
mp 564 16257 2092
mp 571 16258 2092
+ 14994 112
= 5 16260
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 15519 16265
imp 16266 89
imp 770 14646
imp 754 16268
all 16269
all 16270
imp 16271 89
imp 16267 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
s 15658
* 498 435
+ 16279 17
* 16278 16280
+ 435 16281
= 16282 533
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
imp 531 16287
imp 16288 89
* 15020 112
s 16290
* 15019 590
+ 16292 127
* 16291 16293
+ 590 16294
= 16295 592
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 589 16300
imp 16301 89
imp 599 16302
imp 582 16303
all 16304
all 16305
imp 16306 89
imp 16289 16307
imp 16308 89
s 388
* 252 127
+ 16311 5
* 16310 16312
+ 127 16313
spec 16275 16314 2092
= 25 498
imp 16316 89
all 16317
imp 16318 89
imp 121 13862
spec 175 5 2092
spec 16320 252 16321
= 128 498
imp 16323 89
all 16324
imp 16325 89
imp 14446 121
imp 4558 16327
= 128 17
imp 16329 89
all 16330
imp 16331 89
imp 108 706
imp 16332 16333
all 16334
spec 125 5 2092
spec 16335 112 16336
spec 16328 252 16337
mp 4253 16338 2092
+ 13555 1
= 16340 498
imp 16341 89
all 16342
imp 16343 89
= 128 13555
imp 16345 89
all 16346
imp 16347 89
* 51 435
= 2773 16349
imp 16350 89
all 16351
imp 16352 89
+ 16349 1
= 16354 5
imp 16355 89
all 16356
imp 16357 89
imp 16358 14446
imp 16353 16359
= 1152 17
imp 16361 89
all 16362
imp 16363 89
imp 108 14453
imp 16364 16365
all 16366
spec 125 112 2092
spec 16367 8826 16368
spec 16360 252 16369
= 112 8826
imp 6615 14446
spec 110 112 2092
spec 16372 8826 16373
= 1 13555
spec 56 112 2092
refl 8826
law 16377
subst 16375 8826 112 16376 16378
mp 16371 16374 16379
mp 16348 16370 16380
= 16354 639
imp 16382 89
all 16383
imp 16384 89
imp 14446 16385
imp 7500 16386
= 302 634
imp 16388 89
all 16389
imp 16390 89
+ 8823 1
= 16392 1424
imp 16393 89
all 16394
imp 16395 89
imp 108 16396
imp 16391 16397
all 16398
= 16392 148
imp 16400 89
all 16401
imp 16402 89
imp 108 16403
imp 564 16404
all 16405
all 16406
spec 157 51 2092
spec 16407 168 16408
spec 16399 112 16409
spec 16387 112 16410
mp 7496 16411 7509
spec 92 112 2092
mp 5781 16412 16413
mp 16344 16381 16414
mp 16326 16339 16415
mp 16319 16322 16416
mp 531 2092 16417
* 1 16312
+ 16419 127
* 16420 253
+ 16421 5
= 16314 16422
spec 16284 16420 2092
s 541
* 16425 16280
+ 435 16426
* 1 16280
+ 16428 435
* 16429 499
+ 16430 17
= 16427 16431
s 15520
* 14988 583
+ 16434 5
* 16433 16435
+ 583 16436
* 1 16435
+ 16438 583
* 16439 14989
+ 16440 5
= 16437 16441
all 16442
s 15543
* 15019 17
+ 16445 5
* 16444 16446
+ 17 16447
* 1 16446
+ 16449 17
* 16450 15020
+ 16451 5
= 16448 16452
all 16453
all 16454
spec 526 252 2092
spec 16455 127 16456
spec 16443 5 16457
spec 16432 1 16458
mp 16423 16424 16459
intro 16460
mp 16286 16418 16461
intro 16462
mp 16289 2092 16463
= 15598 16294
imp 16465 89
all 16466
imp 16467 89
* 14188 1
= 16469 5
imp 16470 89
all 16471
imp 16472 89
+ 761 5
= 16474 14225
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 14224 16479
imp 16480 89
imp 16473 16481
imp 14232 16482
+ 16434 112
* 16228 16484
= 169 14234
imp 16486 89
all 16487
imp 16488 89
+ 14239 17
= 794 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 16489 16495
imp 16496 89
* 14234 1
= 16498 5
imp 16499 89
all 16500
imp 16501 89
+ 794 5
= 16503 16490
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
imp 16489 16508
imp 16509 89
imp 16502 16510
imp 16497 16511
all 16512
= 169 14773
imp 16514 89
all 16515
imp 16516 89
+ 14778 17
= 942 16518
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
imp 16517 16523
imp 16524 89
* 14773 1
= 16526 5
imp 16527 89
all 16528
imp 16529 89
+ 942 5
= 16531 16518
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16517 16536
imp 16537 89
imp 16530 16538
imp 16525 16539
all 16540
all 16541
= 1083 533
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
imp 531 16547
imp 16548 89
+ 1083 5
= 16550 533
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 531 16555
imp 16556 89
imp 545 16557
imp 16549 16558
all 16559
all 16560
all 16561
spec 559 583 2092
spec 16562 435 16563
spec 16542 5 16564
spec 16513 1 16565
spec 16483 16485 16566
mp 599 16567 2092
= 15598 16291
imp 16569 89
all 16570
imp 16571 89
* 844 590
s 16573
* 16574 127
s 16575
= 16469 16576
imp 16577 89
all 16578
imp 16579 89
* 16576 5
= 16469 16581
imp 16582 89
all 16583
imp 16584 89
imp 16580 16585
= 16498 17
imp 16587 89
all 16588
imp 16589 89
= 16498 69
imp 16591 89
all 16592
imp 16593 89
imp 16590 16594
all 16595
spec 335 16225 2092
spec 16596 16228 16597
spec 16586 16484 16598
* 6 590
s 16600
* 16601 1
= 16602 16576
imp 16603 89
all 16604
imp 16605 89
imp 3697 16606
spec 16607 5 2092
mp 582 16608 2092
mp 16572 16599 16609
mp 16468 16568 16610
intro 16611
intro 16612
gen 16613
gen 16614
mp 16306 16464 16615
intro 16616
mp 16309 16315 16617
intro 16618
mp 16277 2092 16619
intro 16620
gen 16621
mp 16236 16259 16622
intro 16623
dne 16624
intro 16625
intro 16626
intro 16627
gen 16628
gen 16629
gen 16630
gen 16631
mp 623 16223 16632
intro 16633
mp 531 2092 2092
intro 16635
intro 16636
mp 539 2092 16637
intro 16638
dne 16639
mp 531 2092 16640
mp 537 2092 2092
intro 16642
intro 16643
mp 539 2092 16644
intro 16645
dne 16646
+ 583 17
= 16648 16260
imp 16649 89
all 16650
imp 16651 89
= 15520 17
imp 16653 89
all 16654
+ 15025 127
= 1514 16656
imp 16657 89
all 16658
imp 16659 89
* 8 14989
+ 16661 112
= 16648 16662
spec 16658 8 2092
* 18 15020
+ 16665 127
= 14699 16666
* 5 14989
+ 16668 112
subst 11313 583 16669 2092 11422
* 17 15020
+ 16671 127
+ 16672 1
= 16673 16666
* 15020 5
= 1 16675
refl 15520
law 16677
subst 16676 15520 17 2092 16678
subst 5128 17 15520 16679 5130
+ 16672 16675
= 16681 1
* 1 9470
+ 6641 112
+ 9471 16684
+ 5 16685
+ 9999 16686
+ 16683 16687
+ 1 16688
= 1 16666
= 16666 1
+ 9471 6641
+ 5 16692
+ 9999 16693
+ 16683 16694
+ 1 16695
+ 16696 112
+ 9491 6643
+ 17 16698
+ 7359 16699
+ 10704 16700
+ 5 16701
+ 16702 127
= 16703 1
+ 16695 112
+ 1 16705
+ 16701 127
+ 5 16707
= 16708 8
= 16707 1
+ 16694 112
+ 16683 16711
+ 16700 127
+ 10704 16713
+ 10704 1
= 16714 16715
= 16713 1
+ 16693 112
+ 9999 16718
+ 16699 127
+ 7359 16720
+ 7359 1
= 16721 16722
= 16720 1
+ 16692 112
+ 5 16725
+ 16698 127
+ 17 16727
= 16728 25
+ 16698 1
+ 6643 1
+ 9491 16731
= 16730 16732
+ 9628 5
+ 16734 1
+ 9628 8
= 16735 16736
all 16737
spec 23 9471 2092
spec 16738 6641 16739
spec 16733 112 16740
refl 16726
law 16742
subst 16729 16725 16685 16741 16743
+ 16699 1
+ 17 16730
= 16745 16746
+ 112 8
= 159 16748
all 16749
spec 23 5 2092
spec 16750 16692 16751
spec 16747 112 16752
subst 16724 16726 16686 16744 16753
refl 16719
law 16755
subst 16723 16718 16686 16754 16756
+ 16700 1
+ 7359 16745
= 16758 16759
+ 7361 5
+ 16761 1
+ 7361 8
= 16762 16763
all 16764
spec 23 9999 2092
spec 16765 16693 16766
spec 16760 112 16767
subst 16717 16719 16687 16757 16768
refl 16712
law 16770
subst 16716 16711 16687 16769 16771
+ 16701 1
+ 10704 16758
= 16773 16774
+ 10711 5
+ 16776 1
+ 10711 8
= 16777 16778
all 16779
spec 23 16683 2092
spec 16780 16694 16781
spec 16775 112 16782
subst 16710 16712 16688 16772 16783
refl 16706
law 16785
subst 16709 16705 16688 16784 16786
+ 16702 1
+ 5 16773
= 16788 16789
spec 23 1 2092
spec 22 16695 16791
spec 16790 112 16792
subst 16704 16706 16689 16787 16793
= 16666 11558
= 16665 1
+ 9470 435
+ 51 16797
* 13 16798
+ 5 17
+ 9462 583
+ 51 16801
* 16800 16802
= 16803 1
+ 16683 9999
+ 1 16805
+ 16806 16693
+ 10704 7359
+ 5 16808
+ 16809 16699
= 16810 1
+ 16805 16693
+ 1 16812
+ 16808 16699
+ 5 16814
= 16815 8
+ 16808 1
+ 10704 16722
= 16817 16818
spec 16780 9999 16781
spec 16819 16693 16820
refl 16813
law 16822
subst 16816 16812 16695 16821 16823
+ 16809 1
+ 5 16817
= 16825 16826
spec 22 16805 16791
spec 16827 16693 16828
subst 16811 16813 16696 16824 16829
* 1 16798
* 5 16798
+ 16831 16832
* 5 16802
* 17 16802
+ 16834 16835
= 16836 1
+ 16806 16832
+ 16809 16835
= 16839 16825
= 16835 1
* 5 16797
+ 6458 16842
* 17 51
* 17 16801
+ 16844 16845
= 16846 1
+ 5 16842
+ 17 16845
= 16849 25
+ 9462 1
* 17 16851
+ 9491 70
= 16852 16853
spec 10652 9470 10653
spec 16854 435 16855
refl 16848
law 16857
subst 16850 16842 16692 16856 16858
+ 1 16845
= 16846 16860
spec 53 5 2092
refl 16843
law 16863
subst 16861 6458 5 16862 16864
subst 16847 16848 16693 16859 16865
* 17 302
+ 16844 70
= 16867 16868
spec 10652 51 10653
spec 16869 16797 16870
subst 16841 16843 16693 16866 16871
refl 16838
law 16873
subst 16840 16832 16693 16872 16874
+ 1 16835
= 16836 16876
= 16834 1
* 1 16797
+ 52 16879
* 5 16801
+ 6458 16881
= 16882 1
+ 1 16879
+ 5 16881
= 16885 8
* 5 16851
+ 10704 59
= 16887 16888
spec 74 1 2092
spec 73 9470 16890
spec 16889 435 16891
refl 16884
law 16893
subst 16886 16879 16805 16892 16894
+ 1 16881
= 16882 16896
refl 16880
law 16898
subst 16897 52 1 6461 16899
subst 16883 16884 16806 16895 16900
* 5 302
+ 6458 59
= 16902 16903
spec 73 51 16890
spec 16904 16797 16905
subst 16878 16880 16806 16901 16906
refl 16833
law 16908
subst 16877 16831 16806 16907 16909
subst 16837 16838 16807 16875 16910
* 16800 1
+ 59 70
= 16912 16913
spec 80 1 2092
spec 79 5 16915
spec 16914 16798 16916
subst 16804 16833 16807 16911 16917
subst 16804 16807 16696 16830 16918
* 13 14989
* 16800 15020
= 16921 16912
= 15020 1
+ 16797 51
+ 16801 51
= 16925 1
+ 9470 8596
+ 9462 302
+ 51 16851
= 16928 16929
+ 9493 8
+ 9493 1
+ 5 16932
= 16931 16933
all 16934
spec 34 9470 2092
spec 16935 51 16936
spec 16930 435 16937
+ 9470 8625
+ 9462 8491
= 16940 16851
refl 16939
law 16942
subst 16941 8625 8596 8628 16943
+ 16801 1
+ 9462 1152
= 16945 16946
+ 9493 5
+ 16948 1
= 16949 16931
all 16950
spec 23 9470 2092
spec 16951 435 16952
spec 16947 51 16953
subst 16926 16939 16927 16944 16954
subst 16926 16927 16798 16938 16955
s 16797
= 1 16925
+ 16797 0
s 16959
+ 16801 0
s 16961
= 16962 193
add0 16797
law 16964
refl 16960
law 16966
subst 16963 16959 16797 16965 16967
addS 16797 0
law 16969
subst 16926 16960 16957 16968 16970
refl 16924
law 16972
subst 16958 16924 16957 16971 16973
= 15020 193
= 15019 1
+ 51 127
* 16977 435
* 8596 583
= 16979 1
+ 435 9470
spec 8626 9470 8627
+ 16349 9470
* 51 583
+ 16984 9462
+ 1 9462
= 16985 16986
spec 56 435 2092
refl 16983
law 16989
subst 16987 16349 435 16988 16990
= 10659 10661
spec 8887 127 8888
spec 16992 435 16993
subst 16980 16983 16981 16991 16994
subst 16980 16981 16797 16982 16995
= 15019 6634
= 634 1
+ 127 51
spec 11113 51 11114
= 1 8625
= 8625 1
s 6285
= 8632 193
add0 127
law 17005
refl 17003
law 17007
subst 17004 6285 127 17006 17008
addS 127 0
law 17010
subst 17002 17003 632 17009 17011
refl 16999
law 17013
subst 17001 16999 632 17012 17014
subst 16998 16999 16977 17000 17015
refl 14988
law 17017
subst 16997 632 16977 17016 17018
subst 16976 16978 16797 16996 17019
refl 14989
law 17021
subst 16975 14988 16797 17020 17022
subst 16923 16957 16924 16974 17023
subst 16923 16924 16798 16956 17024
refl 16920
law 17026
subst 16922 14989 16798 17025 17027
= 16665 15025
spec 16205 1 16206
refl 16661
law 17031
subst 17029 8 13 17030 17032
subst 16796 16920 16799 17028 17033
subst 16796 16799 16696 16919 17034
refl 16662
law 17036
subst 16795 16661 16696 17035 17037
subst 16691 16697 16689 16794 17038
subst 16690 16662 16689 17039 17037
+ 16686 16806
+ 6643 127
+ 9491 17042
+ 17 17043
+ 17044 16809
= 17045 1
+ 9999 16685
+ 16683 17047
+ 1 17048
+ 5 17049
+ 7359 17043
+ 10704 17051
+ 5 17052
+ 17 17053
= 17054 1
+ 5 17048
+ 1 17056
+ 17 17052
+ 5 17058
= 17059 8
= 17058 1
+ 5 17047
+ 16683 17062
+ 17 17051
+ 10704 17064
= 17065 16715
+ 17 16722
+ 7359 25
= 17067 17068
+ 5 113
= 16748 17070
all 17071
spec 34 5 2092
spec 17072 9999 17073
spec 17069 16685 17074
refl 17063
law 17076
subst 17066 17062 16687 17075 17077
+ 17 16715
+ 10704 25
= 17079 17080
spec 17072 16683 17073
spec 17081 17047 17082
subst 17061 17063 16688 17078 17083
refl 17057
law 17085
subst 17060 17056 16688 17084 17086
spec 17072 1 17073
spec 32 17048 17088
subst 17055 17057 16689 17087 17089
+ 16685 16806
+ 5 17091
+ 17043 16809
+ 17 17093
= 17094 25
= 17093 1
+ 9999 16684
+ 16683 17097
+ 1 17098
+ 9471 17099
+ 7359 17042
+ 10704 17101
+ 5 17102
+ 9491 17103
= 17104 1
+ 9471 17098
+ 1 17106
+ 9491 17102
+ 5 17108
= 17109 8
= 17108 1
+ 9471 17097
+ 16683 17112
+ 9491 17101
+ 10704 17114
= 17115 16715
+ 9491 16722
+ 9491 1
+ 7359 17118
= 17117 17119
+ 9628 1
+ 5 17121
= 16736 17122
all 17123
spec 34 9471 2092
spec 17124 9999 17125
spec 17120 16684 17126
refl 17113
law 17128
subst 17116 17112 17047 17127 17129
+ 9491 16715
+ 10704 17118
= 17131 17132
spec 17124 16683 17125
spec 17133 17097 17134
subst 17111 17113 17048 17130 17135
refl 17107
law 17137
subst 17110 17106 17048 17136 17138
+ 9491 8
+ 5 17118
= 17140 17141
spec 17124 1 17125
spec 17142 17098 17143
subst 17105 17107 17049 17139 17144
+ 16684 16806
+ 9471 17146
+ 17042 16809
+ 9491 17148
= 17149 17118
= 17148 1
+ 9999 112
+ 16683 17152
+ 1 17153
+ 6641 17154
+ 7359 127
+ 10704 17156
+ 5 17157
+ 6643 17158
= 17159 1
+ 6641 17153
+ 1 17161
+ 6643 17157
+ 5 17163
= 17164 8
= 17163 1
+ 6641 17152
+ 16683 17167
+ 6643 17156
+ 10704 17169
= 17170 16715
+ 6643 16722
+ 7359 16731
= 17172 17173
+ 8916 8
+ 5 8932
= 17175 17176
all 17177
spec 34 6641 2092
spec 17178 9999 17179
spec 17174 112 17180
refl 17168
law 17182
subst 17171 17167 17097 17181 17183
+ 6643 16715
+ 10704 16731
= 17185 17186
spec 17178 16683 17179
spec 17187 17152 17188
subst 17166 17168 17098 17184 17189
refl 17162
law 17191
subst 17165 17161 17098 17190 17192
+ 6643 8
+ 5 16731
= 17194 17195
spec 17178 1 17179
spec 17196 17153 17197
subst 17160 17162 17099 17193 17198
+ 112 16806
+ 6641 17200
+ 127 16809
+ 6643 17202
= 17203 16731
= 17202 1
+ 112 16805
+ 1 17206
+ 127 16808
+ 5 17208
= 17209 8
= 17208 1
+ 112 9999
+ 16683 17212
+ 127 7359
+ 10704 17214
= 17215 16715
= 128 11558
spec 15 112 2092
spec 17217 9999 17218
refl 17213
law 17220
subst 17216 17212 17152 17219 17221
+ 127 16715
+ 10704 128
= 17223 17224
+ 435 8
+ 5 2773
= 17226 17227
all 17228
spec 34 112 2092
spec 17229 16683 17230
spec 17225 9999 17231
subst 17211 17213 17153 17222 17232
refl 17207
law 17234
subst 17210 17206 17153 17233 17235
+ 5 128
= 8960 17237
spec 17229 1 17230
spec 17238 16805 17239
subst 17205 17207 17154 17236 17240
refl 17201
law 17242
subst 17204 17200 17154 17241 17243
+ 17042 1
+ 6643 128
= 17245 17246
+ 8916 5
+ 17248 1
= 17249 17175
all 17250
spec 23 6641 2092
spec 17251 112 17252
spec 17247 16806 17253
subst 17151 17201 17155 17244 17254
subst 17151 17155 17099 17199 17255
refl 17147
law 17257
subst 17150 17146 17099 17256 17258
+ 17043 1
+ 9491 17245
= 17260 17261
spec 16738 16684 16739
spec 17262 16806 17263
subst 17096 17147 17100 17259 17264
subst 17096 17100 17049 17145 17265
refl 17092
law 17267
subst 17095 17091 17049 17266 17268
+ 17044 1
+ 17 17260
= 17270 17271
spec 16750 16685 16751
spec 17272 16806 17273
subst 17046 17092 17050 17269 17274
subst 17046 17050 16689 17090 17275
+ 16686 15520
+ 17044 16675
= 17278 17270
= 16675 1
* 16798 1
* 16802 5
= 17282 1
* 16797 1
+ 55 17284
* 16801 5
+ 233 17286
= 17287 1
+ 1 17284
+ 5 17286
= 17290 8
= 17286 1
* 9470 1
+ 17293 10007
* 9462 5
+ 17295 7367
= 17296 1
+ 16683 10007
+ 10704 7367
= 17299 16715
refl 17298
law 17301
subst 17300 10007 9999 10012 17302
= 17296 10668
= 17295 1
* 127 9999
* 435 7359
= 17307 1
* 10048 435
* 6641 1
* 5 10007
= 17310 17311
spec 85 127 10004
spec 17312 435 17313
* 9970 435
* 6654 583
= 17316 6634
= 10007 9999
spec 66 127 2092
spec 17318 1 17319
refl 17315
law 17321
subst 17317 9970 10048 17320 17322
= 1 17316
spec 10384 1 10385
spec 9954 435 17325
subst 17324 17315 17306 17326 17322
subst 17308 17315 17309 17323 17327
subst 17308 17309 16683 17314 17328
* 127 10007
* 435 7367
= 17331 10007
refl 17330
law 17333
subst 17332 10007 9999 10012 17334
spec 10878 1 10879
subst 17305 17330 17306 17335 17336
subst 17305 17306 16683 17329 17337
refl 17294
law 17339
subst 17304 17293 16683 17338 17340
subst 17297 17298 16805 17303 17341
* 16801 1
+ 10876 6607
= 17343 17344
* 16948 1
+ 10902 59
= 17346 17347
all 17348
spec 80 9470 2092
spec 17349 435 17350
spec 17345 1 17351
subst 17292 17294 16805 17342 17352
refl 17289
law 17354
subst 17291 17284 16805 17353 17355
+ 1 17286
= 17287 17357
refl 17285
law 17359
subst 17358 55 1 10670 17360
subst 17288 17289 16806 17356 17361
* 16802 1
+ 55 17343
= 17363 17364
spec 8887 16797 8888
spec 17365 1 17366
subst 17283 17285 16806 17362 17367
= 16675 64
subst 17369 14989 16798 17025 16678
subst 17280 17281 16806 17368 17370
refl 17277
law 17372
subst 17279 15520 16806 17371 17373
+ 1 16675
= 16681 17375
= 16672 1
= 16672 11558
= 16671 1
= 16671 70
refl 16668
law 17381
subst 17380 14989 16798 17025 17382
subst 17379 16832 16693 16872 17383
refl 16669
law 17385
subst 17378 16668 16693 17384 17386
subst 17377 16718 16686 16754 17387
+ 16669 15520
refl 17389
law 17390
subst 17376 16669 16686 17388 17391
subst 16682 17277 17041 17374 17392
subst 16682 17041 16689 17276 17393
subst 16682 16689 16662 17040 17394
subst 16674 15520 17 16680 17395
subst 16667 16669 583 16670 17396
mp 16663 16664 17397
intro 17398
mp 16660 2092 17399
intro 17400
gen 17401
mp 16655 2092 17402
intro 17403
dne 17404
mp 16652 2092 17405
intro 17406
gen 17407
mp 536 16647 17408
intro 17409
dne 17410
mp 550 16641 17411
intro 17412
intro 17413
intro 17414
gen 17415
gen 17416
gen 17417
gen 17418
gen 17419
mp 560 16634 17420
intro 17421
+ 2149 17
* 737 17423
+ 112 17424
= 17425 1
* 1 6626
* 112 112
* 17 17428
* 1 17429
+ 17 6626
+ 5 17431
+ 17430 17432
+ 17427 17433
+ 9458 17434
+ 64 17435
* 5 17423
+ 17437 112
* 17438 632
+ 17439 17
= 1 17440
= 17440 1
+ 17430 17431
+ 17427 17443
+ 9458 17444
+ 64 17445
+ 17446 5
* 112 127
* 5 17448
* 127 127
* 112 17450
* 5 17451
+ 112 17448
+ 17452 17453
+ 17449 17454
+ 9504 17455
+ 6624 17456
+ 17457 17
= 17458 1
+ 17445 5
+ 64 17460
+ 17456 17
+ 6624 17462
= 17463 10223
= 17462 1
+ 17444 5
+ 9458 17466
+ 17455 17
+ 9504 17468
= 17469 9533
= 17468 1
+ 17443 5
+ 17427 17472
+ 17454 17
+ 17449 17474
+ 17449 1
= 17475 17476
= 17474 1
+ 17431 5
+ 17430 17479
+ 17453 17
+ 17452 17481
+ 17452 1
= 17482 17483
= 17481 1
+ 5 6626
+ 17 17486
+ 112 25
+ 17 113
= 17488 17489
all 17238
spec 34 17 2092
spec 17491 5 17492
spec 17490 6626 17493
+ 17 10201
+ 17448 17
+ 112 17496
= 17497 113
+ 17448 1
+ 1 17448
= 17499 17500
spec 15 6626 2092
spec 17501 5 17502
refl 17495
law 17504
subst 17498 10201 17486 17503 17505
+ 17453 1
+ 112 17499
= 17507 17508
spec 8962 6626 8963
spec 17509 5 17510
subst 17485 17495 17487 17506 17511
subst 17485 17487 17432 17494 17512
refl 17480
law 17514
subst 17484 17479 17432 17513 17515
+ 17454 1
+ 17452 17507
= 17517 17518
* 435 435
* 127 17520
* 17 17521
+ 17522 5
+ 17523 1
+ 17522 8
= 17524 17525
all 17526
spec 23 17430 2092
spec 17527 17431 17528
spec 17519 5 17529
subst 17478 17480 17433 17516 17530
refl 17473
law 17532
subst 17477 17472 17433 17531 17533
+ 17455 1
+ 17449 17517
= 17535 17536
* 17 9470
+ 17538 5
+ 17539 1
+ 17538 8
= 17540 17541
all 17542
spec 23 17427 2092
spec 17543 17443 17544
spec 17537 5 17545
subst 17471 17473 17434 17534 17546
refl 17467
law 17548
subst 17470 17466 17434 17547 17549
+ 17456 1
+ 9504 17535
= 17551 17552
spec 9909 17444 9910
spec 17553 5 17554
subst 17465 17467 17435 17550 17555
refl 17461
law 17557
subst 17464 17460 17435 17556 17558
+ 17457 1
+ 6624 17551
= 17560 17561
spec 11133 17445 11134
spec 17562 5 17563
subst 17459 17461 17436 17559 17564
= 17440 42
= 17439 1
+ 17427 17
+ 64 17568
+ 51 112
* 17569 17570
+ 17449 112
+ 6624 17572
* 17573 16977
= 17574 1
+ 64 9458
+ 17576 17444
+ 6624 9504
+ 17578 1
+ 6624 9533
= 17579 17580
spec 11133 9458 11134
spec 17581 17444 17582
* 64 17570
* 17568 17570
+ 17584 17585
* 6624 16977
* 17572 16977
+ 17587 17588
= 17589 1
+ 17576 17585
+ 17578 17588
= 17592 17579
= 17588 1
+ 17427 17430
+ 17595 17431
+ 17449 17452
+ 17597 1
+ 17449 17483
= 17598 17599
spec 17543 17430 17544
spec 17600 17431 17601
* 17427 17570
* 17 17570
+ 17603 17604
* 17449 16977
* 112 16977
+ 17606 17607
= 17608 1
+ 17595 17604
+ 17597 17607
= 17611 17598
= 17607 1
+ 16844 6626
* 112 51
+ 17615 17448
= 17616 17500
spec 53 17 2092
refl 17614
law 17619
subst 17617 16844 17 17618 17620
* 112 302
+ 17615 324
= 17622 17623
* 127 8
+ 3616 9970
= 17625 17626
all 17627
spec 74 17 2092
spec 17628 51 17629
spec 17624 112 17630
subst 17613 17614 17431 17621 17631
refl 17610
law 17633
subst 17612 17604 17431 17632 17634
+ 1 17607
= 17608 17636
= 17606 1
* 17427 51
* 17427 112
+ 17639 17640
* 17449 51
* 17449 127
+ 17642 17643
= 17644 1
+ 17427 17640
+ 17449 17643
= 17647 17476
= 17643 1
* 6626 112
* 1 17650
* 17448 127
* 5 17652
= 17653 59
* 17448 1
* 112 9970
= 17655 17656
* 127 59
= 3617 17658
all 17659
spec 86 17 2092
spec 17660 112 17661
spec 17657 112 17662
refl 17651
law 17664
subst 17654 17650 17429 17663 17665
* 17449 1
* 5 17655
= 17667 17668
spec 85 6626 10004
spec 17669 112 17670
subst 17649 17651 17430 17666 17671
refl 17646
law 17673
subst 17648 17640 17430 17672 17674
+ 1 17643
= 17644 17676
spec 53 17427 2092
refl 17641
law 17679
subst 17677 17639 17427 17678 17680
subst 17645 17646 17595 17675 17681
* 17449 302
+ 17642 17667
= 17683 17684
* 17538 8
* 17538 5
* 17538 1
+ 17687 17688
= 17686 17689
all 17690
spec 74 17427 2092
spec 17691 51 17692
spec 17685 112 17693
subst 17638 17641 17595 17682 17694
refl 17605
law 17696
subst 17637 17603 17595 17695 17697
subst 17609 17610 17596 17635 17698
* 17572 1
+ 17667 324
= 17700 17701
* 17539 1
+ 17688 59
= 17703 17704
all 17705
spec 80 17427 2092
spec 17706 17 17707
spec 17702 17570 17708
subst 17594 17605 17596 17699 17709
subst 17594 17596 17444 17602 17710
refl 17591
law 17712
subst 17593 17585 17444 17711 17713
+ 1 17588
= 17589 17715
= 17587 1
* 64 51
+ 17718 10148
* 6624 51
+ 17720 10151
= 17721 1
+ 64 10148
+ 6624 10151
= 17724 10223
refl 17723
law 17726
subst 17725 10148 9458 10193 17727
+ 1 10151
= 17721 17729
spec 53 64 2092
refl 17719
law 17732
subst 17730 17718 64 17731 17733
subst 17722 17723 17576 17728 17734
* 6624 302
+ 17720 10189
= 17736 17737
spec 11093 51 11094
spec 17738 112 17739
subst 17717 17719 17576 17735 17740
refl 17586
law 17742
subst 17716 17584 17576 17741 17743
subst 17590 17591 17577 17714 17744
* 17573 1
+ 10189 17700
= 17746 17747
spec 10205 17568 10206
spec 17748 17570 17749
subst 17575 17586 17577 17745 17750
subst 17575 17577 17446 17583 17751
* 17569 369
* 17573 632
= 17754 17746
= 632 1
+ 112 51
spec 17217 51 17218
= 1 16999
= 16999 1
s 6204
= 17003 193
add0 112
law 17763
refl 17761
law 17765
subst 17762 6204 112 17764 17766
addS 112 0
law 17768
subst 17760 17761 369 17767 17769
refl 17757
law 17771
subst 17759 17757 369 17770 17772
subst 17756 17757 17570 17758 17773
refl 17753
law 17775
subst 17755 369 17570 17774 17776
* 1 632
= 17439 17778
= 17438 1
+ 64 17427
+ 17781 17
+ 6624 17449
+ 17783 1
+ 6624 17476
= 17784 17785
spec 11133 17427 11134
spec 17786 17 17787
= 17438 14699
= 17437 1
* 1 17486
* 5 25
+ 6624 59
= 17792 17793
spec 73 5 16890
spec 17794 6626 17795
= 17437 59
= 17423 1
= 17423 42
= 9970 10048
spec 66 112 2092
spec 17800 17 17801
refl 516
law 17803
subst 17799 419 6626 17802 17804
subst 17798 10201 17486 17503 17805
refl 519
law 17807
subst 17797 516 17486 17806 17808
subst 17790 17791 17781 17796 17809
refl 520
law 17811
subst 17789 519 17781 17810 17812
subst 17780 17782 17569 17788 17813
refl 521
law 17815
subst 17779 520 17569 17814 17816
subst 17567 17753 17571 17777 17817
subst 17567 17571 17446 17752 17818
refl 522
law 17820
subst 17566 521 17446 17819 17821
subst 17442 17447 17436 17565 17822
subst 17441 522 17436 17823 17821
+ 17430 17486
+ 17427 17825
+ 9458 17826
+ 64 17827
+ 17 17828
+ 17 17448
+ 17452 17830
+ 17449 17831
+ 9504 17832
+ 6624 17833
+ 112 17834
= 17835 1
+ 17 17827
+ 64 17837
+ 112 17833
+ 6624 17839
= 17840 10223
= 17839 1
+ 17 17826
+ 9458 17843
+ 112 17832
+ 9504 17845
= 17846 9533
= 17845 1
+ 17 17825
+ 17427 17849
+ 112 17831
+ 17449 17851
= 17852 17476
= 17851 1
+ 17430 17487
+ 112 17830
+ 17452 17856
= 17857 17483
refl 17855
law 17859
subst 17858 17487 17432 17494 17860
+ 112 17483
+ 17452 113
= 17862 17863
spec 17491 17430 17492
spec 17864 17486 17865
subst 17854 17855 17433 17861 17866
refl 17850
law 17868
subst 17853 17849 17433 17867 17869
+ 112 17476
+ 17449 113
= 17871 17872
spec 17491 17427 17492
spec 17873 17825 17874
subst 17848 17850 17434 17870 17875
refl 17844
law 17877
subst 17847 17843 17434 17876 17878
+ 112 9533
+ 9504 113
= 17880 17881
spec 17491 9458 17492
spec 17882 17826 17883
subst 17842 17844 17435 17879 17884
refl 17838
law 17886
subst 17841 17837 17435 17885 17887
+ 112 10223
+ 6624 113
= 17889 17890
spec 17491 64 17492
spec 17891 17827 17892
subst 17836 17838 17436 17888 17893
= 17425 113
= 17424 1
+ 1 6658
+ 51 17897
* 17898 17486
+ 5 9468
+ 51 17900
* 17901 17830
= 17902 1
+ 9458 17595
+ 64 17904
+ 17486 17905
+ 9504 17597
+ 6624 17907
+ 17830 17908
= 17909 1
+ 17430 6626
+ 17427 17911
+ 9458 17912
+ 64 17913
+ 5 17914
+ 17452 17448
+ 17449 17916
+ 9504 17917
+ 6624 17918
+ 17 17919
= 17920 1
+ 5 17913
+ 64 17922
+ 17 17918
+ 6624 17924
= 17925 10223
= 17924 1
+ 5 17912
+ 9458 17928
+ 17 17917
+ 9504 17930
= 17931 9533
= 17930 1
+ 5 17911
+ 17427 17934
+ 17 17916
+ 17449 17936
= 17937 17476
+ 17 17483
+ 17452 25
= 17939 17940
spec 17072 17430 17073
spec 17941 6626 17942
refl 17935
law 17944
subst 17938 17934 17825 17943 17945
+ 17 17476
+ 17449 25
= 17947 17948
spec 17072 17427 17073
spec 17949 17911 17950
subst 17933 17935 17826 17946 17951
refl 17929
law 17953
subst 17932 17928 17826 17952 17954
+ 17 9533
+ 9504 25
= 17956 17957
spec 17072 9458 17073
spec 17958 17912 17959
subst 17927 17929 17827 17955 17960
refl 17923
law 17962
subst 17926 17922 17827 17961 17963
+ 17 10223
+ 6624 25
= 17965 17966
spec 17072 64 17073
spec 17967 17913 17968
subst 17921 17923 17828 17964 17969
+ 6626 17905
+ 5 17971
+ 17448 17908
+ 17 17973
= 17974 25
= 17973 1
+ 6626 17904
+ 64 17977
+ 17448 17907
+ 6624 17979
= 17980 10223
= 17979 1
+ 6626 17595
+ 9458 17983
+ 17448 17597
+ 9504 17985
= 17986 9533
= 17985 1
+ 6626 17430
+ 17427 17989
+ 17448 17452
+ 17449 17991
= 17992 17476
spec 17501 17430 17502
refl 17990
law 17995
subst 17993 17989 17911 17994 17996
+ 17448 17476
+ 17449 17499
= 17998 17999
+ 9470 8
+ 9470 1
+ 5 18002
= 18001 18003
all 18004
spec 34 6626 2092
spec 18005 17427 18006
spec 18000 17430 18007
subst 17988 17990 17912 17997 18008
refl 17984
law 18010
subst 17987 17983 17912 18009 18011
+ 17448 9533
+ 9504 17499
= 18013 18014
spec 18005 9458 18006
spec 18015 17595 18016
subst 17982 17984 17913 18012 18017
refl 17978
law 18019
subst 17981 17977 17913 18018 18020
+ 17448 10223
+ 6624 17499
= 18022 18023
spec 18005 64 18006
spec 18024 17904 18025
subst 17976 17978 17914 18021 18026
refl 17972
law 18028
subst 17975 17971 17914 18027 18029
+ 17830 1
+ 17 17499
= 18031 18032
spec 16750 6626 16751
spec 18033 17905 18034
subst 17910 17972 17915 18030 18035
subst 17910 17915 17828 17970 18036
* 51 17486
* 17897 17486
+ 18038 18039
* 51 17830
* 17900 17830
+ 18041 18042
= 18043 1
+ 17486 18039
+ 17830 18042
= 18046 18031
= 18042 1
+ 9458 17430
+ 17781 18049
+ 9504 17452
+ 17783 18051
= 18052 1
+ 17427 18049
+ 64 18054
+ 17449 18051
+ 6624 18056
= 18057 10223
+ 17449 9533
+ 9504 17476
= 18059 18060
+ 17538 1
+ 5 18062
= 17541 18063
all 18064
spec 34 17427 2092
spec 18065 9458 18066
spec 18061 17430 18067
refl 18055
law 18069
subst 18058 18054 17904 18068 18070
spec 17786 18049 17787
subst 18053 18055 17905 18071 18072
* 6658 17486
+ 17791 18074
* 5 17830
* 9468 17830
+ 18076 18077
= 18078 1
+ 17781 18074
+ 17783 18077
= 18081 17784
= 18077 1
* 6658 5
* 6658 6626
+ 18084 18085
* 9468 17
* 9468 17448
+ 18087 18088
= 18089 1
+ 9458 18085
+ 9504 18088
= 18092 9533
= 18088 1
* 112 6626
* 1 18095
* 127 17448
* 5 18097
= 18098 59
= 18097 1
* 419 112
* 2149 127
= 18102 10048
refl 18101
law 18104
subst 18103 419 6626 17802 18105
= 1 18102
* 2149 1
* 127 324
= 18108 18109
spec 9955 17 9956
spec 18110 112 18111
subst 18107 18101 18095 18112 18105
subst 18100 18101 17650 18106 18113
subst 18100 17650 17429 17663 18114
refl 18096
law 18116
subst 18099 18095 17429 18115 18117
* 9468 1
* 5 9970
= 18119 18120
spec 85 112 10004
spec 18121 6626 18122
subst 18094 18096 17430 18118 18123
refl 18091
law 18125
subst 18093 18085 17430 18124 18126
+ 1 18088
= 18089 18128
= 18087 1
* 1 148
* 5 146
= 18132 59
spec 17800 5 17801
refl 18131
law 18135
subst 18133 148 9457 18134 18136
spec 18121 5 18122
subst 18130 18131 9458 18137 18138
refl 18086
law 18140
subst 18129 18084 9458 18139 18141
subst 18090 18091 18049 18127 18142
* 9468 25
+ 18087 18119
= 18144 18145
* 6619 8
* 6619 5
* 6619 1
+ 18148 18149
= 18147 18150
all 18151
spec 74 6658 2092
spec 18152 5 18153
spec 18146 6626 18154
subst 18083 18086 18049 18143 18155
refl 18080
law 18157
subst 18082 18074 18049 18156 18158
+ 1 18077
= 18078 18160
refl 18075
law 18162
subst 18161 17791 17781 17796 18163
subst 18079 18080 18050 18159 18164
* 17900 1
+ 59 18119
= 18166 18167
spec 79 6658 16915
spec 18168 17486 18169
subst 18048 18075 18050 18165 18170
subst 18048 18050 17905 18073 18171
refl 18045
law 18173
subst 18047 18039 17905 18172 18174
+ 1 18042
= 18043 18176
= 18041 1
* 51 6626
+ 233 18179
* 51 17448
+ 8823 18181
= 18182 1
+ 5 18179
+ 17 18181
= 18185 25
spec 56 6626 2092
refl 18184
law 18188
subst 18186 18179 6626 18187 18189
+ 1 18181
= 18182 18191
refl 18180
law 18193
subst 18192 233 5 10292 18194
subst 18183 18184 17486 18190 18195
* 51 25
+ 8823 55
= 18197 18198
spec 10125 5 10126
spec 18199 6626 18200
subst 18178 18180 17486 18196 18201
refl 18040
law 18203
subst 18177 18038 17486 18202 18204
subst 18044 18045 17906 18175 18205
* 17901 1
+ 55 18166
= 18207 18208
spec 8887 17897 8888
spec 18209 17486 18210
subst 17903 18040 17906 18206 18211
subst 17903 17906 17828 18037 18212
* 17898 516
* 17901 17423
= 18215 18207
refl 18214
law 18217
subst 18216 516 17486 17806 18218
* 1 17423
= 17424 18220
= 737 1
+ 17897 51
+ 17900 51
= 18224 1
+ 51 6658
+ 1 18226
+ 5 302
= 18228 8523
spec 34 1 2092
spec 33 51 18230
spec 18229 6658 18231
+ 6658 51
+ 1 18233
+ 9468 51
+ 5 18235
= 18236 8
+ 9468 1
+ 1 9468
= 18238 18239
spec 15 6658 2092
spec 18240 51 18241
refl 18234
law 18243
subst 18237 18233 18226 18242 18244
+ 17900 1
+ 5 18238
= 18246 18247
spec 22 6658 16791
spec 18248 51 18249
subst 18225 18234 18227 18245 18250
subst 18225 18227 17898 18232 18251
s 17897
= 1 18224
+ 17897 0
s 18255
+ 17900 0
s 18257
= 18258 193
add0 17897
law 18260
refl 18256
law 18262
subst 18259 18255 17897 18261 18263
addS 17897 0
law 18265
subst 18225 18256 18253 18264 18266
refl 18223
law 18268
subst 18254 18223 18253 18267 18269
= 737 193
= 639 1
* 17570 1
* 16977 5
= 18274 1
+ 55 324
+ 233 3616
= 18277 1
+ 1 324
+ 5 3616
= 18280 8
spec 17800 1 17801
refl 18279
law 18283
subst 18281 324 6658 18282 18284
+ 1 3616
= 18277 18286
refl 18276
law 18288
subst 18287 55 1 10670 18289
subst 18278 18279 17897 18285 18290
* 16977 1
+ 55 9970
= 18292 18293
spec 8887 112 8888
spec 18294 1 18295
subst 18275 18276 17897 18291 18296
= 639 64
refl 374
law 18299
subst 18298 369 17570 17774 18300
subst 18272 18273 17897 18297 18301
refl 515
law 18303
subst 18271 374 17897 18302 18304
subst 18222 18253 18223 18270 18305
subst 18222 18223 17898 18252 18306
refl 517
law 18308
subst 18221 515 17898 18307 18309
subst 17896 18214 17899 18219 18310
subst 17896 17899 17828 18213 18311
refl 518
law 18313
subst 17895 517 17828 18312 18314
subst 17426 17829 17436 17894 18315
subst 17426 17436 522 17824 18316
gen 18317
gen 18318
gen 18319
gen 18320
mp 527 17422 18321
intro 18322
imp 494 16232
all 18324
imp 18325 89
all 18326
imp 18327 89
imp 204 18328
all 18329
spec 18329 1 2092
spec 92 1 2092
mp 92 18331 18332
intro 18333
imp 373 16232
all 18335
imp 18336 89
all 18337
imp 18338 89
imp 450 18339
imp 18329 18340
all 18341
imp 1278 505
all 18343
imp 18344 89
all 18345
imp 18346 89
imp 97 18347
ind 18329
* 6 112
s 18350
* 18351 1
* 253 0
s 18353
= 18352 18354
imp 18355 89
all 18356
imp 18357 89
imp 1278 18358
all 18359
spec 18345 0 2092
spec 181 1 2092
imp 97 186
imp 251 18363
all 12964
spec 125 193 2092
spec 18365 0 18366
spec 18364 1 18367
mp 1278 18368 2092
mp 97 18369 4158
mp 180 18362 18370
intro 18371
dne 18372
intro 18373
gen 18374
mp 18360 18361 18375
intro 18376
intro 18377
mp 18348 18349 18378
spec 15479 5 15480
mp 102 18380 15482
mp 450 18381 2092
mp 204 2092 18382
* 15020 17
s 18384
= 16242 18385
imp 18386 89
all 18387
imp 18388 89
imp 5988 18389
all 18390
imp 18391 89
all 18392
imp 18393 89
* 455 5
= 18395 16433
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
all 18400
* 585 5
= 18402 16444
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 910 18409
imp 5781 18410
imp 15018 18411
imp 3693 18412
imp 14584 15064
imp 315 18414
all 18415
* 756 5
s 16469
= 18417 18418
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 450 18425
imp 4286 18426
imp 18416 18427
imp 3598 18428
all 18429
= 59 761
imp 18431 89
all 18432
imp 18433 89
imp 434 18434
imp 315 18435
all 18436
* 789 5
* 14308 1
s 18439
= 18438 18440
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 450 18447
imp 446 18448
imp 18437 18449
imp 3498 18450
all 18451
all 18452
spec 471 112 2092
spec 18453 17 18454
spec 18430 17 18455
spec 18413 5 18456
mp 430 18457 2092
mp 442 18458 2092
spec 92 17 2092
mp 5725 18459 18460
mp 811 18461 2092
* 16574 17
s 18463
= 16602 18464
imp 18465 89
all 18466
imp 18467 89
imp 13202 18468
all 18469
imp 18470 89
all 18471
imp 18472 89
= 7 844
imp 18474 89
all 18475
imp 18476 89
* 15277 1
* 15293 17
s 18479
= 18478 18480
imp 18481 89
all 18482
imp 18483 89
imp 18477 18484
all 18485
imp 18486 89
all 18487
imp 18488 89
* 127 18464
+ 18490 17
* 16574 18491
s 18492
= 16602 18493
imp 18494 89
all 18495
imp 18496 89
imp 13202 18497
all 18498
* 17 16433
+ 18500 1
spec 18487 18501 2092
* 789 1
= 18503 5
imp 18504 89
all 18505
imp 18506 89
s 16675
* 16291 18508
* 112 18508
+ 18510 5
* 15020 18511
s 18512
= 1 18493
* 16574 1
s 18515
* 127 18516
+ 18517 1
* 16574 18518
s 18519
* 16576 18516
= 18520 18521
* 15293 1
s 18523
* 5 18524
+ 18525 1
* 15293 18526
s 18527
* 15293 5
s 18529
* 18530 18524
= 18528 18531
all 18532
spec 482 15020 2092
spec 18533 112 18534
spec 18522 5 18535
refl 18513
law 18537
subst 18514 18513 18509 18536 18538
imp 4546 89
* 16576 18464
= 16602 18541
imp 18542 89
all 18543
imp 18544 89
* 15293 435
s 18546
= 18503 18547
imp 18548 89
all 18549
imp 18550 89
* 18547 5
= 18503 18552
imp 18553 89
all 18554
imp 18555 89
imp 18551 18556
= 16526 17
imp 18558 89
all 18559
imp 18560 89
= 16526 69
imp 18562 89
all 18563
imp 18564 89
imp 18561 18565
all 18566
* 193 583
s 18568
spec 335 18569 2092
spec 18567 16291 18570
spec 18557 18508 18571
= 18478 18547
imp 18573 89
all 18574
imp 18575 89
imp 3697 18576
spec 18577 1 2092
spec 209 127 16179
spec 338 1 2092
spec 337 127 18580
mp 13202 18581 2092
mp 5122 18579 18582
mp 18540 18583 2092
mp 2148 18578 18584
mp 16606 18572 18585
mp 18545 2092 18586
intro 18587
* 15293 112
s 18589
* 18547 18590
= 18478 18591
imp 18592 89
all 18593
imp 18594 89
subst 4194 1 127 2092 4196
* 844 761
s 18597
* 18598 1
= 18599 5
imp 18600 89
all 18601
imp 18602 89
* 18508 16291
= 1 18541
* 16576 1
* 1 16576
= 18606 18607
spec 66 16291 2092
spec 18608 18508 18609
refl 18509
law 18611
subst 18605 18509 18604 18610 18612
* 14278 1
= 18614 18464
imp 18615 89
all 18616
imp 18617 89
= 18599 18590
imp 18619 89
all 18620
imp 18621 89
* 18590 5
= 18599 18623
imp 18624 89
all 18625
imp 18626 89
imp 18622 18627
* 986 794
s 18629
* 18630 1
= 18631 17
imp 18632 89
all 18633
imp 18634 89
= 18631 69
imp 18636 89
all 18637
imp 18638 89
imp 18635 18639
all 18640
spec 335 14249 2092
spec 18641 18508 18642
spec 18628 16291 18643
* 14249 17
= 18645 18508
spec 18616 17 2092
mp 18646 18647 2092
intro 18648
mp 18618 18644 18649
subst 18603 18604 18509 18613 18650
subst 18595 127 1 18596 18651
mp 18545 2092 18652
intro 18653
mp 18540 18588 18654
intro 18655
dne 18656
subst 18507 18509 18513 18539 18657
intro 18658
gen 18659
mp 18499 18502 18660
intro 18661
mp 18489 2092 18662
intro 18663
gen 18664
mp 18398 2092 18665
intro 18666
dne 18667
mp 18473 2092 18668
intro 18669
gen 18670
mp 18401 18462 18671
intro 18672
dne 18673
mp 18394 2092 18674
intro 18675
gen 18676
mp 18327 18383 18677
intro 18678
dne 18679
intro 18680
intro 18681
gen 18682
mp 18342 18379 18683
mp 18330 18334 18684
intro 18685
intro 18686
gen 18687
gen 18688
mp 514 18323 18689
intro 18690
s 148
* 17 18692
+ 18693 5
* 112 18694
s 18695
= 18696 1
* 17 17
* 5 18698
* 1 18699
+ 10234 6624
+ 18700 18701
+ 51 18702
s 419
* 18704 18692
= 1 18705
= 18705 1
+ 51 6624
+ 51 10234
* 18708 18709
+ 51 6626
+ 51 9457
* 18711 18712
= 18713 1
+ 18700 6624
+ 18709 18715
* 5 17429
+ 18717 6626
+ 18712 18718
= 18719 1
+ 10234 18715
+ 51 18721
+ 9457 18718
+ 51 18723
= 18724 302
+ 18717 1
+ 9457 18726
+ 9457 1
+ 18717 18728
= 18727 18729
+ 9503 8
+ 9503 1
+ 5 18732
= 18731 18733
all 18734
spec 34 10234 2092
spec 18735 18700 18736
spec 18730 6624 18737
refl 18722
law 18739
subst 18725 18721 18702 18738 18740
+ 18712 1
+ 51 18728
= 18742 18743
spec 8525 10234 8526
spec 18744 18715 18745
subst 18720 18722 18703 18741 18746
* 51 18709
* 6624 18709
+ 18748 18749
* 51 18712
* 6626 18712
+ 18751 18752
= 18753 1
+ 18709 18749
+ 18712 18752
= 18756 18742
= 18752 1
+ 6624 18700
+ 6626 1
+ 1 6626
= 18760 18761
spec 15 6624 2092
spec 18762 18700 18763
* 6624 10234
+ 17720 18765
* 6626 51
* 6626 9457
+ 18767 18768
= 18769 1
+ 6624 18765
+ 6626 18768
= 18772 18760
= 18768 1
* 1 18698
* 5 18775
* 5 17428
* 17 18777
= 18778 1
* 64 18698
spec 10191 18698 10192
* 59 18698
* 69 17428
* 1 17428
= 18783 18784
refl 18782
law 18786
subst 18785 59 64 10237 18787
= 1 18783
spec 84 18698 10242
subst 18789 18782 18776 18790 18787
subst 18779 18782 18780 18788 18791
subst 18779 18780 18700 18781 18792
* 17 10234
* 5 18794
* 112 9457
* 17 18796
= 18797 70
= 18796 1
* 10234 17
* 9457 1
* 5 324
= 18801 18802
spec 85 17 10004
spec 18803 17 18804
* 70 17
* 148 112
= 18807 6658
spec 6681 1 6682
refl 18806
law 18810
subst 18808 70 10234 18809 18811
= 1 18807
spec 17660 1 17661
spec 6649 17 18814
subst 18813 18806 18794 18815 18811
subst 18799 18806 18800 18812 18816
subst 18799 18800 18775 18805 18817
refl 18795
law 18819
subst 18798 18794 18775 18818 18820
spec 6692 10234 6693
subst 18774 18795 18776 18821 18822
subst 18774 18776 18700 18793 18823
refl 18771
law 18825
subst 18773 18765 18700 18824 18826
+ 1 18768
= 18769 18828
spec 53 6624 2092
refl 18766
law 18831
subst 18829 17720 6624 18830 18832
subst 18770 18771 18759 18827 18833
* 6626 302
+ 18767 6690
= 18835 18836
* 17448 8
* 17448 5
+ 18839 17655
= 18838 18840
all 18841
spec 74 6624 2092
spec 18842 51 18843
spec 18837 10234 18844
subst 18758 18766 18759 18834 18845
subst 18758 18759 18715 18764 18846
refl 18755
law 18848
subst 18757 18749 18715 18847 18849
+ 1 18752
= 18753 18851
= 18751 1
* 51 51
* 51 10234
+ 18854 18855
* 51 9457
+ 18854 18857
= 18858 1
+ 51 18855
+ 51 18857
= 18861 302
spec 56 10234 2092
refl 18860
law 18864
subst 18862 18855 10234 18863 18865
+ 1 18857
= 18858 18867
spec 56 51 2092
refl 18856
law 18870
subst 18868 18854 51 18869 18871
subst 18859 18860 18709 18866 18872
* 51 302
+ 18854 55
= 18874 18875
spec 10125 51 10126
spec 18876 10234 18877
subst 18853 18856 18709 18873 18878
refl 18750
law 18880
subst 18852 18748 18709 18879 18881
subst 18754 18755 18716 18850 18882
* 18711 1
+ 55 6690
= 18884 18885
spec 8887 6624 8888
spec 18886 18709 18887
subst 18714 18750 18716 18883 18888
subst 18714 18716 18703 18747 18889
* 18708 473
* 18711 18692
= 18892 18884
= 18692 1
+ 10234 51
+ 1 9457
= 18728 18896
spec 15 10234 2092
spec 18897 51 18898
s 10234
+ 9457 51
= 1 18901
= 18901 1
+ 10234 0
s 18904
+ 9457 0
s 18906
= 18907 193
add0 10234
law 18909
refl 18905
law 18911
subst 18908 18904 10234 18910 18912
addS 10234 0
law 18914
subst 18903 18905 18900 18913 18915
refl 18895
law 18917
subst 18902 18895 18900 18916 18918
= 18692 193
refl 473
law 18921
subst 18920 70 10234 18809 18922
subst 18894 18900 18895 18919 18923
subst 18894 18895 18709 18899 18924
refl 18891
law 18926
subst 18893 473 18709 18925 18927
* 1 18692
= 18705 18929
= 18704 1
+ 6624 51
spec 18762 51 18763
s 6624
+ 6626 51
= 1 18935
= 18935 1
+ 6624 0
s 18938
+ 6626 0
s 18940
= 18941 193
add0 6624
law 18943
refl 18939
law 18945
subst 18942 18938 6624 18944 18946
addS 6624 0
law 18948
subst 18937 18939 18934 18947 18949
refl 18932
law 18951
subst 18936 18932 18934 18950 18952
= 18704 193
refl 478
law 18955
subst 18954 69 6624 6683 18956
subst 18931 18934 18932 18953 18957
subst 18931 18932 18708 18933 18958
refl 479
law 18960
subst 18930 478 18708 18959 18961
subst 18707 18891 18710 18928 18962
subst 18707 18710 18703 18890 18963
subst 18706 479 18703 18964 18961
+ 18702 51
+ 9457 6626
+ 18717 18967
+ 18968 51
= 18969 1
+ 51 18701
+ 18700 18971
+ 18717 302
+ 51 18726
= 18973 18974
* 17 17451
+ 18976 8
+ 18976 1
+ 5 18978
= 18977 18979
all 18980
spec 34 18700 2092
spec 18981 51 18982
spec 18975 18701 18983
+ 18701 51
+ 18700 18985
+ 18967 51
+ 18717 18987
= 18988 18726
= 18987 1
+ 10234 18708
+ 9457 302
= 18992 18743
spec 18735 51 18736
spec 18993 6624 18994
+ 10234 18932
+ 9457 18935
= 18997 18728
refl 18996
law 18999
subst 18998 18932 18708 18933 19000
+ 18967 1
+ 9457 18760
= 19002 19003
+ 9503 5
+ 19005 1
= 19006 18731
all 19007
spec 23 10234 2092
spec 19008 6624 19009
spec 19004 51 19010
subst 18990 18996 18991 19001 19011
subst 18990 18991 18971 18995 19012
refl 18986
law 19014
subst 18989 18985 18971 19013 19015
+ 18968 1
+ 18717 19002
= 19017 19018
+ 18976 5
+ 19020 1
= 19021 18977
all 19022
spec 23 18700 2092
spec 19023 18701 19024
spec 19019 51 19025
subst 18970 18986 18972 19016 19026
subst 18970 18972 18703 18984 19027
s 18702
= 1 18969
+ 18702 0
s 19031
+ 18968 0
s 19033
= 19034 193
add0 18702
law 19036
refl 19032
law 19038
subst 19035 19031 18702 19037 19039
addS 18702 0
law 19041
subst 18970 19032 19029 19040 19042
refl 18966
law 19044
subst 19030 18966 19029 19043 19045
= 18696 193
= 18695 1
* 1 6624
+ 19049 5
+ 1 19050
* 17 19051
* 5 6626
+ 19053 17
+ 5 19054
* 112 19055
= 19056 1
* 17 19050
+ 70 19058
* 112 19054
+ 148 19060
= 19061 1
+ 10234 19058
+ 9457 19060
= 19064 18728
= 19060 1
* 17 19049
+ 19067 69
* 112 19053
+ 19069 419
= 19070 1
+ 18700 69
+ 18717 419
= 19073 18726
refl 19072
law 19075
subst 19074 69 6624 6683 19076
+ 1 419
= 19070 19078
= 19069 1
* 17 6624
* 1 19081
* 5 18095
= 19083 59
= 18095 1
* 6624 17
spec 6692 17 6693
* 69 17
= 18101 6658
refl 19088
law 19090
subst 19089 69 6624 6683 19091
= 1 18101
* 112 70
= 3816 19094
spec 17660 5 17661
spec 19095 17 19096
subst 19093 19088 19081 19097 19091
subst 19085 19088 19086 19092 19098
subst 19085 19086 18699 19087 19099
refl 19082
law 19101
subst 19084 19081 18699 19100 19102
* 10234 6624
spec 18803 6624 18804
* 70 6624
* 148 6626
= 19107 17427
refl 19106
law 19109
subst 19108 70 10234 18809 19110
= 1 19107
spec 6649 6624 18814
subst 19112 19106 19067 19113 19110
subst 19080 19106 19104 19111 19114
subst 19080 19104 19082 19105 19115
subst 19080 19082 18700 19103 19116
refl 19068
law 19118
subst 19079 19067 18700 19117 19119
subst 19071 19072 18715 19077 19120
+ 19053 1
* 112 19122
+ 19069 324
= 19123 19124
spec 17628 19049 17629
spec 19125 5 19126
subst 19066 19068 18715 19121 19127
refl 19063
law 19129
subst 19065 19058 18715 19128 19130
+ 1 19060
= 19061 19132
refl 19059
law 19134
subst 19133 70 10234 18809 19135
subst 19062 19063 18721 19131 19136
spec 17628 1 17629
spec 10651 19050 19138
subst 19057 19059 18721 19137 19139
subst 19057 18721 18702 18738 19140
= 18695 324
= 18694 1
+ 19050 1
+ 19054 5
= 19145 1
+ 19049 13
+ 19053 8
+ 5 19122
= 19148 19149
* 17 17448
+ 19151 8
+ 19151 1
+ 5 19153
= 19152 19154
all 19155
spec 34 19049 2092
spec 19156 1 19157
spec 19150 5 19158
+ 19049 8
+ 19053 18
= 19161 19122
refl 19160
law 19163
subst 19162 8 13 17030 19164
+ 19054 1
+ 19053 25
= 19166 19167
+ 19151 5
+ 19169 1
= 19170 19152
all 19171
spec 23 19049 2092
spec 19172 5 19173
spec 19168 1 19174
subst 19146 19160 19147 19165 19175
subst 19146 19147 19051 19159 19176
= 18694 13
= 18693 1
* 5 18709
* 17 18712
= 19181 1
+ 5 19049
spec 16205 19049 16206
* 5 10234
+ 6458 19185
* 17 9457
+ 16844 19187
= 19188 1
+ 5 19185
+ 17 19187
= 19191 25
= 19187 1
* 64 17
spec 10191 17 10192
* 59 17
* 69 112
= 19197 6658
refl 19196
law 19199
subst 19198 59 64 10237 19200
= 1 19197
spec 84 17 10242
subst 19202 19196 19185 19203 19200
subst 19193 19196 19194 19201 19204
subst 19193 19194 19049 19195 19205
refl 19190
law 19207
subst 19192 19185 19049 19206 19208
+ 1 19187
= 19188 19210
refl 19186
law 19212
subst 19211 6458 5 16862 19213
subst 19189 19190 19183 19209 19214
spec 16869 10234 16870
subst 19182 19186 19183 19215 19216
subst 19182 19183 19050 19184 19217
= 18693 70
refl 474
law 19220
subst 19219 473 18709 18925 19221
subst 19179 19180 19050 19218 19222
refl 475
law 19224
subst 19178 474 19050 19223 19225
subst 19143 19144 19051 19177 19226
refl 476
law 19228
subst 19142 475 19051 19227 19229
subst 19048 19052 18702 19141 19230
refl 477
law 19232
subst 19047 476 18702 19231 19233
subst 18697 19029 18966 19046 19234
subst 18697 18966 18703 19028 19235
subst 18697 18703 479 18965 19236
gen 19237
gen 19238
gen 19239
mp 483 18691 19240
intro 19241
* 13654 5
* 14249 1
s 19244
= 19243 19245
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
= 58 435
imp 19253 89
all 19254
spec 15017 193 2092
spec 306 1 2092
mp 306 19256 19257
imp 706 186
imp 14885 19259
spec 18365 17 18366
spec 19260 112 19261
+ 193 5
= 19263 17
spec 492 5 2092
+ 6 17
= 19266 1
+ 51 13
+ 168 5
= 1 19269
= 19269 1
+ 51 17
+ 19272 5
= 19273 1
+ 51 18
= 19275 302
refl 8523
law 19277
subst 19276 8 13 17030 19278
+ 19272 1
+ 51 25
= 19280 19281
spec 8525 5 8526
spec 19282 1 19283
subst 19274 8523 19268 19279 19284
= 19269 13
= 168 1
+ 5 51
spec 16205 51 16206
+ 17 51
= 1 19290
= 19290 1
s 6194
s 6196
= 19294 193
refl 19293
law 19296
subst 19295 6194 5 6453 19297
addS 5 0
law 19299
subst 19292 19293 6 19298 19300
refl 19288
law 19302
subst 19291 19288 6 19301 19303
subst 19287 19288 8521 19289 19304
refl 7
law 19306
subst 19286 6 8521 19305 19307
subst 19271 8522 19268 19285 19308
subst 19270 7 19268 19309 19307
+ 302 5
spec 8525 1 8526
spec 8524 5 19312
= 19266 42
= 6 1
+ 1 51
spec 15 1 2092
spec 14 51 19317
= 1 19288
= 19288 1
+ 1 0
s 19321
= 19293 193
add0 1
law 19324
refl 19322
law 19326
subst 19323 19321 1 19325 19327
addS 1 0
law 19329
subst 19320 19322 193 19328 19330
refl 19316
law 19332
subst 19319 19316 193 19331 19333
subst 19315 19316 302 19318 19334
refl 19263
law 19336
subst 19314 193 302 19335 19337
subst 19267 19311 19268 19313 19338
subst 19267 19268 7 19310 19339
subst 19267 7 17 2092 19340
mp 19264 19265 19341
intro 19342
mp 494 19262 19343
mp 1817 19344 2092
mp 910 19258 19345
* 15159 5
s 18614
= 19347 19348
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
* 13654 1
* 13653 13653
* 13653 19357
s 19358
= 19356 19359
imp 19360 89
all 19361
= 302 13653
imp 19363 89
all 19364
imp 19365 89
spec 417 451 2092
spec 7506 435 7507
mp 7496 19368 7509
mp 3598 19369 2092
mp 19366 19367 19370
* 634 761
s 19372
* 19373 5
s 18599
= 19374 19375
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
* 632 17
* 632 15158
* 19383 19384
+ 19385 5
* 15159 19386
= 19387 19348
imp 19388 89
all 19389
imp 19390 89
* 369 13653
* 11529 19392
+ 19393 1
spec 19380 19394 2092
* 13654 19394
* 14249 19393
s 19397
= 19396 19398
spec 19389 19393 2092
= 19387 1
* 13654 19393
+ 19402 19356
* 15159 19385
+ 19404 19347
= 19405 1
+ 19402 19359
* 15158 15158
* 15158 19408
s 19409
+ 19404 19410
= 19411 1
* 584 19393
s 19413
+ 19402 19414
* 14187 19385
s 19416
+ 19404 19417
= 19418 1
+ 13654 584
* 19420 19393
s 19421
+ 15159 14187
* 19423 19385
s 19424
* 1 19385
s 19426
= 19425 19427
= 1 14278
= 14278 1
+ 369 168
* 19431 583
s 19432
+ 632 369
* 19434 590
s 19435
= 19436 1
+ 13653 584
s 19438
= 1 19423
+ 15159 1
+ 15158 1
s 19442
= 19441 19443
spec 11 13653 2092
spec 19444 584 19445
refl 19420
law 19447
subst 19440 19420 19439 19446 19448
= 19436 193
* 19434 1
+ 642 374
= 19451 19452
+ 634 5
* 19454 1
+ 7638 59
= 19455 19456
all 19457
spec 80 369 2092
spec 19458 168 19459
spec 19453 583 19460
refl 19433
law 19462
subst 19450 19432 19438 19461 19463
subst 19437 19439 19420 19449 19464
s 7340
= 14278 19466
s 1503
= 1 19434
addS 369 17
law 19470
refl 19431
law 19472
subst 19469 19431 19468 19471 19473
= 634 193
+ 632 112
= 1 19476
refl 1503
law 19478
subst 19477 1503 127 2092 19479
refl 632
law 19481
subst 19475 127 1503 19480 19482
subst 16998 19468 19431 19474 19483
refl 14249
law 19485
subst 19467 632 19431 19484 19486
subst 19430 19433 19420 19465 19487
subst 19429 14249 19420 19488 19486
refl 19422
law 19490
subst 19428 19420 14249 19489 19491
+ 19402 19413
s 19493
+ 19404 19416
s 19495
= 19496 193
= 1 19424
* 19423 1
* 15159 1
* 14187 1
+ 19500 19501
= 19499 19502
+ 19373 5
* 19504 1
* 19373 1
+ 19506 59
= 19505 19507
all 19508
spec 80 13654 2092
spec 19509 584 19510
spec 19503 19393 19511
refl 19421
law 19513
subst 19498 19421 19493 19512 19514
refl 19494
law 19516
subst 19497 19493 19421 19515 19517
addS 19402 19413
law 19519
subst 19419 19494 19422 19518 19520
subst 19419 19422 19398 19492 19521
+ 19404 193
= 19411 19523
= 1 19416
= 19416 1
* 168 11529
* 583 19392
* 19527 19528
* 590 19384
* 1 19530
= 19531 19409
* 369 19383
= 1 19533
= 19533 1
* 369 267
* 632 13418
= 19537 642
refl 19536
law 19539
subst 19538 267 583 2092 19540
+ 19053 9457
+ 6624 19542
+ 5 19543
= 1 19537
= 19537 1
+ 5 6624
* 17570 19547
* 16977 17431
= 19549 1
+ 19547 19542
+ 17431 1
+ 17 18760
= 19552 19553
spec 16750 6624 16751
spec 19554 19542 19555
* 51 19547
* 112 19547
+ 19557 19558
* 51 17431
* 127 17431
+ 19560 19561
= 19562 1
+ 19547 19558
+ 17431 19561
= 19565 19552
= 19561 1
+ 9457 19053
+ 1 9503
= 18732 19569
spec 15 9457 2092
spec 19570 19053 19571
* 112 6624
+ 148 19573
* 127 6626
+ 146 19575
= 19576 1
+ 9457 19573
+ 9503 19575
= 19579 18732
= 19575 1
* 5 419
* 17 2149
= 19583 70
refl 19582
law 19585
subst 19584 419 6626 17802 19586
* 9457 17
* 9503 1
* 17 9970
= 19589 19590
spec 6650 112 6651
spec 19591 17 19592
* 148 17
* 146 112
= 19595 6658
refl 19594
law 19597
subst 19596 148 9457 18134 19598
= 1 19595
* 146 1
* 127 70
= 19601 19602
spec 9955 5 9956
spec 19603 17 19604
subst 19600 19594 19573 19605 19598
subst 19581 19594 19588 19599 19606
subst 19581 19588 19582 19593 19607
subst 19581 19582 19053 19587 19608
refl 19578
law 19610
subst 19580 19573 19053 19609 19611
+ 1 19575
= 19576 19613
refl 19574
law 19615
subst 19614 148 9457 18134 19616
subst 19577 19578 19568 19612 19617
* 127 25
+ 146 9970
= 19619 19620
* 435 8
+ 6654 10007
= 19622 19623
all 19624
spec 74 112 2092
spec 19625 5 19626
spec 19621 6624 19627
subst 19567 19574 19568 19618 19628
subst 19567 19568 19542 19572 19629
refl 19564
law 19631
subst 19566 19558 19542 19630 19632
+ 1 19561
= 19562 19634
= 19560 1
* 51 6624
+ 233 19637
+ 8823 18179
= 19639 1
+ 5 19637
+ 17 18179
= 19642 25
spec 56 6624 2092
refl 19641
law 19645
subst 19643 19637 6624 19644 19646
+ 1 18179
= 19639 19648
refl 19638
law 19650
subst 19649 233 5 10292 19651
subst 19640 19641 19547 19647 19652
spec 18199 6624 18200
subst 19636 19638 19547 19653 19654
refl 19559
law 19656
subst 19635 19557 19547 19655 19657
subst 19563 19564 19551 19633 19658
spec 18294 19547 18295
subst 19550 19559 19551 19659 19660
subst 19550 19551 19544 19556 19661
* 17570 267
* 16977 13418
= 19664 18292
= 13418 1
* 19272 5
* 17570 17
= 19668 1
+ 233 69
+ 8823 419
= 19671 1
+ 5 69
+ 17 419
= 19674 25
refl 19673
law 19676
subst 19675 69 6624 6683 19677
= 19671 19078
refl 19670
law 19680
subst 19679 233 5 10292 19681
subst 19672 19673 19547 19678 19682
= 18273 18276
spec 8887 17 8888
spec 19684 5 19685
subst 19669 19670 19547 19683 19686
= 13418 10234
= 369 1
spec 14700 51 14701
= 1 17757
= 17757 1
= 17761 193
add0 17
law 19694
refl 19294
law 19696
subst 19693 6196 17 19695 19697
addS 17 0
law 19699
subst 19692 19294 168 19698 19700
refl 19290
law 19702
subst 19691 19290 168 19701 19703
subst 19689 19290 19272 19690 19704
refl 267
law 19706
subst 19688 168 19272 19705 19707
subst 19666 19667 19547 19687 19708
refl 19663
law 19710
subst 19665 267 19547 19709 19711
* 1 13418
= 19537 19713
subst 19714 369 17570 17774 19540
subst 19546 19663 19548 19712 19715
subst 19546 19548 19544 19662 19716
subst 19545 19536 19544 19717 19540
+ 5 9457
* 19272 19719
+ 17 9503
* 17570 19721
= 19722 1
+ 6624 19053
+ 19719 19724
+ 6626 19151
+ 19721 19726
= 19727 1
+ 9457 19724
+ 5 19729
+ 9503 19726
+ 17 19731
= 19732 25
= 19731 1
+ 6624 19568
+ 9503 19151
+ 6626 19736
= 19737 18760
refl 19735
law 19739
subst 19738 19568 19542 19572 19740
+ 9503 18760
+ 6626 18732
= 19742 19743
+ 9459 8
+ 9459 1
+ 5 19746
= 19745 19747
all 19748
spec 34 9457 2092
spec 19749 6624 19750
spec 19744 19053 19751
subst 19734 19735 19543 19741 19752
refl 19730
law 19754
subst 19733 19729 19543 19753 19755
+ 19721 1
+ 17 18732
= 19757 19758
spec 16750 9457 16751
spec 19759 19724 19760
subst 19728 19730 19544 19756 19761
* 51 19719
* 17 19719
+ 19763 19764
* 51 19721
* 112 19721
+ 19766 19767
= 19768 1
+ 19719 19764
+ 19721 19767
= 19771 19757
= 19767 1
+ 69 19187
* 112 9503
+ 419 19775
= 19776 1
+ 6624 19187
+ 6626 19775
= 19779 18760
= 19775 1
* 6624 112
spec 6692 112 6693
* 419 127
= 19784 10048
refl 19197
law 19786
subst 19785 69 6624 6683 19787
= 1 19784
spec 19095 112 19096
subst 19789 19197 19187 19790 19787
subst 19781 19197 19782 19788 19791
subst 19781 19782 19053 19783 19792
refl 19778
law 19794
subst 19780 19187 19053 19793 19795
+ 1 19775
= 19776 19797
refl 19774
law 19799
subst 19798 69 6624 6683 19800
subst 19777 19778 19724 19796 19801
* 112 25
+ 419 324
= 19803 19804
spec 17628 5 17629
spec 19805 9457 19806
subst 19773 19774 19724 19802 19807
refl 19770
law 19809
subst 19772 19764 19724 19808 19810
+ 1 19767
= 19768 19812
= 19766 1
+ 233 18857
* 51 9503
+ 8823 19816
= 19817 1
+ 5 18857
+ 17 19816
= 19820 25
spec 56 9457 2092
refl 19819
law 19823
subst 19821 18857 9457 19822 19824
+ 1 19816
= 19817 19826
refl 19815
law 19828
subst 19827 233 5 10292 19829
subst 19818 19819 19719 19825 19830
spec 18199 9457 18200
subst 19814 19815 19719 19831 19832
refl 19765
law 19834
subst 19813 19763 19719 19833 19835
subst 19769 19770 19725 19811 19836
spec 19684 19719 19685
subst 19723 19765 19725 19837 19838
subst 19723 19725 19544 19762 19839
* 19272 11529
* 17570 19383
= 19842 18273
= 19383 1
* 17570 5
* 16977 17
= 19846 1
+ 233 148
+ 8823 146
= 19849 1
+ 5 148
+ 17 146
= 19852 25
refl 19851
law 19854
subst 19853 148 9457 18134 19855
+ 1 146
= 19849 19857
refl 19848
law 19859
subst 19858 233 5 10292 19860
subst 19850 19851 19719 19856 19861
spec 18294 5 18295
subst 19847 19848 19719 19862 19863
= 19383 10234
refl 11529
law 19866
subst 19865 369 17570 17774 19867
subst 19844 19845 19719 19864 19868
refl 19841
law 19870
subst 19843 11529 19719 19869 19871
* 1 19383
= 19533 19873
refl 19527
law 19875
subst 19874 168 19272 19705 19876
subst 19535 19841 19720 19872 19877
subst 19535 19720 19544 19840 19878
subst 19535 19544 19536 19718 19879
subst 19535 19536 13653 19541 19880
subst 19534 19527 13653 19881 19876
* 15158 1
= 19883 19409
= 1 19530
= 19530 1
* 583 369
* 19887 13653
* 590 632
* 19889 15158
* 1 15158
= 19890 19891
spec 7353 369 7354
refl 19888
law 19894
subst 19892 19887 13653 19893 19895
= 1 19890
* 19889 1
* 590 642
= 19898 19899
spec 7384 369 7385
spec 19900 13653 19901
subst 19897 19888 19528 19902 19895
subst 19886 19888 19357 19896 19903
refl 19528
law 19905
subst 19885 19528 19357 19904 19906
refl 19358
law 19908
subst 19884 19357 19528 19907 19909
subst 19532 13653 19527 19882 19910
* 19383 1
* 14187 19912
* 19533 6606
= 19913 19914
* 14233 59
* 639 10505
= 19916 19917
all 19918
* 8798 59
* 1424 70
= 19920 19921
all 19922
all 19923
spec 425 168 2092
spec 19924 583 19925
spec 19919 11529 19926
spec 19915 19392 19927
subst 19526 19529 19358 19911 19928
refl 19413
law 19930
subst 19525 19413 19358 19929 19931
refl 19407
law 19933
subst 19524 19358 19413 19932 19934
subst 19412 19415 19398 19522 19935
+ 19404 1
= 19405 19937
refl 19403
law 19939
subst 19938 19356 19359 2092 19940
subst 19406 19407 19398 19936 19941
+ 19385 1
* 15159 19943
+ 19404 19500
= 19944 19945
* 19373 8
+ 19374 19506
= 19947 19948
all 19949
spec 74 13654 2092
spec 19950 19393 19951
spec 19946 1 19952
subst 19401 19403 19398 19942 19953
mp 19399 19400 19954
intro 19955
mp 19391 19395 19956
intro 19957
mp 19382 2092 19958
intro 19959
gen 19960
mp 19362 19371 19961
intro 19962
dne 19963
mp 19355 2092 19964
intro 19965
gen 19966
mp 19255 19346 19967
intro 19968
dne 19969
mp 19252 2092 19970
intro 19971
gen 19972
mp 449 2092 19973
intro 19974
dne 19975
intro 19976
intro 19977
intro 19978
intro 19979
gen 19980
gen 19981
gen 19982
gen 19983
mp 472 19242 19984
intro 19985
* 2149 69
= 19987 1
* 112 83
* 112 69
* 127 19990
= 19991 1
* 112 10190
* 146 148
= 1 19994
spec 19603 70 19604
refl 421
law 19997
subst 19995 421 19993 19996 19998
= 19991 9970
= 19990 1
* 17 148
= 1 20002
= 20002 1
= 20002 70
refl 10190
law 20006
subst 20005 70 10234 18809 20007
subst 20004 19185 19049 19206 20008
subst 20003 10190 19049 20009 20007
* 17 64
= 19573 1
* 1 69
= 19582 59
refl 20013
law 20015
subst 20014 69 6624 6683 20016
* 10234 5
spec 18803 5 18804
* 70 5
= 19594 10234
refl 20020
law 20022
subst 20021 70 10234 18809 20023
= 1 19594
spec 6649 5 18814
subst 20025 20020 20011 20026 20023
subst 20012 20020 20018 20024 20027
subst 20012 20018 20013 20019 20028
subst 20012 20013 19049 20017 20029
= 19990 324
refl 83
law 20032
subst 20031 59 64 10237 20033
subst 20001 20011 19049 20030 20034
subst 20001 19049 10190 20010 20035
refl 19989
law 20037
subst 20000 83 10190 20036 20038
subst 19992 19993 421 19999 20039
spec 18110 59 18111
subst 19988 19989 421 20040 20041
gen 20042
gen 20043
gen 20044
gen 20045
mp 426 19986 20046
intro 20047
* 17 18698
s 20049
= 1451 20050
imp 20051 89
all 20052
imp 20053 89
s 59
* 6 20055
= 20056 412
spec 20052 20055 2092
s 64
* 193 20059
* 1 1
* 1 20061
s 20062
= 20060 20063
* 6 5
s 20065
* 13875 20066
= 20067 1
+ 20061 20062
+ 20061 20069
+ 20061 20070
+ 1 20071
+ 1 20072
+ 1 20073
+ 51 20074
+ 51 20075
* 193 193
* 193 20077
s 20078
* 6 6
* 6 20080
s 20081
= 1 20082
= 20082 1
+ 20075 51
+ 410 411
+ 410 20086
+ 410 20087
+ 5 20088
+ 5 20089
+ 5 20090
+ 51 20091
+ 20092 51
= 20093 1
+ 20074 51
+ 51 20095
+ 20091 51
+ 51 20097
= 20098 302
= 20097 1
+ 51 20073
+ 1 20101
spec 18229 20073 18231
+ 20073 51
+ 1 20104
+ 20090 51
+ 5 20106
= 20107 8
= 20106 1
+ 51 20072
+ 1 20110
spec 18229 20072 18231
+ 20072 51
+ 1 20113
+ 20089 51
+ 5 20115
= 20116 8
= 20115 1
+ 51 20071
+ 1 20119
spec 18229 20071 18231
+ 20071 51
+ 1 20122
+ 20088 51
+ 5 20124
= 20125 8
= 20124 1
+ 51 20070
+ 20061 20128
+ 410 302
+ 410 1
+ 51 20131
= 20130 20132
+ 18698 8
+ 18698 1
+ 5 20135
= 20134 20136
all 20137
spec 34 20061 2092
spec 20138 51 20139
spec 20133 20070 20140
+ 20070 51
+ 20061 20142
+ 20087 51
+ 410 20144
= 20145 20131
= 20144 1
+ 51 20069
+ 20061 20148
spec 20133 20069 20140
+ 20069 51
+ 20061 20151
+ 20086 51
+ 410 20153
= 20154 20131
= 20153 1
+ 51 20062
+ 20061 20157
spec 20133 20062 20140
+ 20062 51
+ 20061 20160
+ 411 51
+ 410 20162
= 20163 20131
+ 411 1
+ 1 411
= 20165 20166
spec 15 20062 2092
spec 20167 51 20168
refl 20161
law 20170
subst 20164 20160 20157 20169 20171
+ 20086 1
+ 410 20165
= 20173 20174
+ 18698 5
+ 20176 1
= 20177 20134
all 20178
spec 23 20061 2092
spec 20179 20062 20180
spec 20175 51 20181
subst 20156 20161 20158 20172 20182
subst 20156 20158 20148 20159 20183
refl 20152
law 20185
subst 20155 20151 20148 20184 20186
+ 20087 1
+ 410 20173
= 20188 20189
spec 20179 20069 20180
spec 20190 51 20191
subst 20147 20152 20149 20187 20192
subst 20147 20149 20128 20150 20193
refl 20143
law 20195
subst 20146 20142 20128 20194 20196
+ 20088 1
+ 410 20188
= 20198 20199
spec 20179 20070 20180
spec 20200 51 20201
subst 20127 20143 20129 20197 20202
subst 20127 20129 20119 20141 20203
refl 20123
law 20205
subst 20126 20122 20119 20204 20206
+ 20089 1
+ 5 20198
= 20208 20209
spec 22 20071 16791
spec 20210 51 20211
subst 20118 20123 20120 20207 20212
subst 20118 20120 20110 20121 20213
refl 20114
law 20215
subst 20117 20113 20110 20214 20216
+ 20090 1
+ 5 20208
= 20218 20219
spec 22 20072 16791
spec 20220 51 20221
subst 20109 20114 20111 20217 20222
subst 20109 20111 20101 20112 20223
refl 20105
law 20225
subst 20108 20104 20101 20224 20226
+ 20091 1
+ 5 20218
= 20228 20229
spec 22 20073 16791
spec 20230 51 20231
subst 20100 20105 20102 20227 20232
subst 20100 20102 20075 20103 20233
refl 20096
law 20235
subst 20099 20095 20075 20234 20236
+ 20092 1
+ 51 20228
= 20238 20239
spec 8525 20074 8526
spec 20240 51 20241
subst 20094 20096 20076 20237 20242
s 20075
= 1 20093
+ 20075 0
s 20246
+ 20092 0
s 20248
= 20249 193
add0 20075
law 20251
refl 20247
law 20253
subst 20250 20246 20075 20252 20254
addS 20075 0
law 20256
subst 20094 20247 20244 20255 20257
refl 20085
law 20259
subst 20245 20085 20244 20258 20260
= 20082 193
= 20081 1
+ 1 20061
+ 1 20264
+ 51 20265
* 302 20266
+ 5 410
+ 5 20268
+ 51 20269
* 8521 20270
= 20271 1
+ 1 20070
+ 20266 20273
+ 5 20087
+ 20270 20275
= 20276 1
+ 20265 20273
+ 51 20278
+ 20269 20275
+ 51 20280
= 20281 302
= 20280 1
+ 20264 20273
+ 1 20284
+ 20268 20275
+ 5 20286
= 20287 8
= 20286 1
+ 20061 20273
+ 1 20290
+ 410 20275
+ 5 20292
= 20293 8
+ 410 8
+ 5 20131
= 20295 20296
spec 20138 1 20139
spec 20297 20070 20298
refl 20291
law 20300
subst 20294 20290 20072 20299 20301
+ 20268 1
= 20303 20296
spec 22 20061 16791
spec 20304 20273 20305
subst 20289 20291 20073 20302 20306
refl 20285
law 20308
subst 20288 20284 20073 20307 20309
+ 20269 1
+ 5 20303
= 20311 20312
spec 22 20264 16791
spec 20313 20273 20314
subst 20283 20285 20074 20310 20315
refl 20279
law 20317
subst 20282 20278 20074 20316 20318
+ 20270 1
+ 51 20311
= 20320 20321
spec 8525 20265 8526
spec 20322 20273 20323
subst 20277 20279 20075 20319 20324
* 51 20266
* 1 20266
+ 20326 20327
* 51 20270
* 5 20270
+ 20329 20330
= 20331 1
+ 20266 20327
+ 20270 20330
= 20334 20320
= 20330 1
* 1 20265
+ 52 20337
* 5 20269
+ 6458 20339
= 20340 1
+ 1 20337
+ 5 20339
= 20343 8
= 20339 1
* 1 20264
+ 20061 20346
* 5 20268
+ 410 20348
= 20349 20131
* 5 8
+ 410 59
= 20351 20352
spec 73 1 16890
spec 20353 20061 20354
refl 20347
law 20356
subst 20350 20346 20069 20355 20357
spec 20353 20264 20354
subst 20345 20347 20070 20358 20359
refl 20342
law 20361
subst 20344 20337 20070 20360 20362
+ 1 20339
= 20340 20364
refl 20338
law 20366
subst 20365 52 1 6461 20367
subst 20341 20342 20273 20363 20368
spec 16904 20265 16905
subst 20336 20338 20273 20369 20370
refl 20333
law 20372
subst 20335 20327 20273 20371 20373
+ 1 20330
= 20331 20375
= 20329 1
* 51 20265
+ 18854 20378
* 51 20269
+ 18854 20380
= 20381 1
+ 51 20378
+ 51 20380
= 20384 302
= 20380 1
* 51 20264
+ 55 20387
* 51 20268
+ 233 20389
= 20390 1
+ 1 20387
+ 5 20389
= 20393 8
= 20389 1
* 51 20061
+ 55 20396
* 51 410
+ 233 20398
= 20399 1
+ 1 20396
+ 5 20398
= 20402 8
spec 56 20061 2092
refl 20401
law 20405
subst 20403 20396 20061 20404 20406
+ 1 20398
= 20399 20408
refl 20397
law 20410
subst 20409 55 1 10670 20411
subst 20400 20401 20264 20407 20412
spec 10125 1 10126
spec 10124 20061 20414
subst 20395 20397 20264 20413 20415
refl 20392
law 20417
subst 20394 20387 20264 20416 20418
+ 1 20389
= 20390 20420
refl 20388
law 20422
subst 20421 55 1 10670 20423
subst 20391 20392 20265 20419 20424
spec 10124 20264 20414
subst 20386 20388 20265 20425 20426
refl 20383
law 20428
subst 20385 20378 20265 20427 20429
+ 1 20380
= 20381 20431
refl 20379
law 20433
subst 20432 18854 51 18869 20434
subst 20382 20383 20266 20430 20435
spec 18876 20265 18877
subst 20377 20379 20266 20436 20437
refl 20328
law 20439
subst 20376 20326 20266 20438 20440
subst 20332 20333 20274 20374 20441
spec 8887 1 8888
spec 8886 20266 20443
subst 20272 20328 20274 20442 20444
subst 20272 20274 20075 20325 20445
* 302 20077
* 8521 20080
= 20448 8884
= 20080 1
* 302 302
* 8521 8521
= 20452 1
+ 302 20264
spec 8524 20264 19312
* 1 302
+ 18874 20456
* 51 8521
* 5 8521
+ 20458 20459
= 20460 1
+ 302 20456
+ 8521 20459
= 20463 8522
= 20459 1
+ 52 20061
+ 6458 410
+ 1 410
= 20467 20468
refl 20466
law 20470
subst 20469 52 1 6461 20471
spec 16904 1 16905
subst 20465 20466 20264 20472 20473
refl 20462
law 20475
subst 20464 20456 20264 20474 20476
+ 1 20459
= 20460 20478
= 20458 1
+ 18854 233
= 20481 1
+ 51 55
+ 51 233
= 20484 302
refl 20483
law 20486
subst 20485 55 1 10670 20487
+ 1 233
= 20481 20489
refl 18875
law 20491
subst 20490 18854 51 18869 20492
subst 20482 20483 302 20488 20493
spec 18876 1 18877
subst 20480 18875 302 20494 20495
refl 20457
law 20497
subst 20479 18874 302 20496 20498
subst 20461 20462 20454 20477 20499
spec 8886 302 20443
subst 20453 20457 20454 20500 20501
subst 20453 20454 20266 20455 20502
* 302 193
* 8521 6
= 20505 8884
refl 20504
law 20507
subst 20506 193 302 19335 20508
* 1 6
= 20080 20510
refl 20077
law 20512
subst 20511 193 302 19335 20513
subst 20450 20504 20451 20509 20514
subst 20450 20451 20266 20503 20515
refl 20447
law 20517
subst 20449 20077 20266 20516 20518
* 1 20080
= 20081 20520
refl 20078
law 20522
subst 20521 193 302 19335 20523
subst 20263 20447 20267 20519 20524
subst 20263 20267 20075 20446 20525
refl 20079
law 20527
subst 20262 20078 20075 20526 20528
subst 20084 20244 20085 20261 20529
subst 20084 20085 20076 20243 20530
subst 20083 20079 20076 20531 20528
+ 51 302
+ 51 20264
* 20533 20534
+ 51 8521
+ 51 20268
* 20536 20537
= 20538 1
+ 1 20273
+ 51 20540
+ 20534 20541
+ 5 20275
+ 51 20543
+ 20537 20544
= 20545 1
+ 20264 20541
+ 51 20547
+ 20268 20544
+ 51 20549
= 20550 302
= 20549 1
+ 20061 20541
+ 1 20553
+ 410 20544
+ 5 20555
= 20556 8
= 20555 1
+ 20061 20540
+ 51 20559
+ 410 20543
+ 51 20561
= 20562 302
= 20561 1
spec 20297 20273 20298
subst 20564 20291 20073 20302 20565
refl 20560
law 20567
subst 20563 20559 20073 20566 20568
spec 20133 20540 20140
subst 20558 20560 20101 20569 20570
refl 20554
law 20572
subst 20557 20553 20101 20571 20573
spec 20304 20541 20305
subst 20552 20554 20102 20574 20575
subst 20552 20102 20075 20103 20576
refl 20548
law 20578
subst 20551 20547 20075 20577 20579
+ 20537 1
+ 51 20303
= 20581 20582
spec 8525 20264 8526
spec 20583 20541 20584
subst 20546 20548 20076 20580 20585
* 51 20534
* 302 20534
+ 20587 20588
* 51 20537
* 8521 20537
+ 20590 20591
= 20592 1
+ 20534 20588
+ 20537 20591
= 20595 20581
= 20591 1
+ 1 20069
+ 20534 20598
+ 5 20086
+ 20537 20600
= 20601 1
+ 20264 20598
+ 51 20603
+ 20268 20600
+ 51 20605
= 20606 302
= 20605 1
+ 20061 20598
+ 1 20609
+ 410 20600
+ 5 20611
= 20612 8
spec 20297 20069 20298
refl 20610
law 20615
subst 20613 20609 20273 20614 20616
spec 20304 20598 20305
subst 20608 20610 20540 20617 20618
refl 20604
law 20620
subst 20607 20603 20540 20619 20621
spec 20583 20598 20584
subst 20602 20604 20541 20622 20623
* 1 20534
+ 20587 20625
* 5 20537
+ 20590 20627
= 20628 1
+ 20534 20625
+ 20537 20627
= 20631 20581
= 20627 1
+ 52 20346
+ 6458 20348
= 20635 1
+ 1 20346
+ 5 20348
= 20638 8
refl 20637
law 20640
subst 20639 20346 20069 20355 20641
+ 1 20348
= 20635 20643
refl 20634
law 20645
subst 20644 52 1 6461 20646
subst 20636 20637 20598 20642 20647
spec 16904 20264 16905
subst 20633 20634 20598 20648 20649
refl 20630
law 20651
subst 20632 20625 20598 20650 20652
+ 1 20627
= 20628 20654
= 20590 1
+ 18854 20387
+ 18854 20389
= 20658 1
+ 51 20387
+ 51 20389
= 20661 302
refl 20660
law 20663
subst 20662 20387 20264 20416 20664
= 20658 20420
refl 20657
law 20667
subst 20666 18854 51 18869 20668
subst 20659 20660 20534 20665 20669
spec 18876 20264 18877
subst 20656 20657 20534 20670 20671
refl 20626
law 20673
subst 20655 20587 20534 20672 20674
subst 20629 20630 20599 20653 20675
spec 8886 20534 20443
subst 20597 20626 20599 20676 20677
subst 20597 20599 20541 20624 20678
refl 20594
law 20680
subst 20596 20588 20541 20679 20681
+ 1 20591
= 20592 20683
refl 20589
law 20685
subst 20684 20587 20534 20672 20686
subst 20593 20594 20542 20682 20687
* 20536 1
+ 55 8884
= 20689 20690
spec 8887 302 8888
spec 20691 20534 20692
subst 20539 20589 20542 20688 20693
subst 20539 20542 20076 20586 20694
* 193 1
s 20696
* 20533 20697
* 20536 20066
= 20699 20689
= 20066 1
+ 20264 51
+ 20268 51
= 20703 1
+ 51 20061
+ 1 20705
spec 18229 20061 18231
+ 20061 51
+ 1 20708
+ 410 51
+ 5 20710
= 20711 8
= 20131 20468
spec 15 20061 2092
spec 20713 51 20714
refl 20709
law 20716
subst 20712 20708 20705 20715 20717
spec 20304 51 20305
subst 20704 20709 20706 20718 20719
subst 20704 20706 20534 20707 20720
s 20264
= 1 20703
+ 20264 0
s 20724
+ 20268 0
s 20726
= 20727 193
add0 20264
law 20729
refl 20725
law 20731
subst 20728 20724 20264 20730 20732
addS 20264 0
law 20734
subst 20704 20725 20722 20733 20735
refl 20702
law 20737
subst 20723 20702 20722 20736 20738
= 20066 193
= 20065 1
* 302 1
* 8521 5
= 20743 1
+ 55 20061
+ 233 410
= 20746 20468
refl 20745
law 20748
subst 20747 55 1 10670 20749
spec 8886 1 20443
subst 20744 20745 20264 20750 20751
= 20065 64
refl 20696
law 20754
subst 20753 193 302 19335 20755
subst 20741 20742 20264 20752 20756
refl 20697
law 20758
subst 20740 20696 20264 20757 20759
subst 20701 20722 20702 20739 20760
subst 20701 20702 20534 20721 20761
refl 20698
law 20763
subst 20700 20697 20534 20762 20764
* 1 20066
= 20067 20766
s 193
= 13875 1
+ 302 51
+ 8521 51
= 20771 1
+ 51 19316
+ 51 19288
= 20774 302
refl 20773
law 20776
subst 20775 19316 302 19318 20777
spec 8524 51 19312
subst 20772 20773 20533 20778 20779
s 302
= 1 20771
+ 302 0
s 20783
+ 8521 0
s 20785
= 20786 193
add0 302
law 20788
refl 20784
law 20790
subst 20787 20783 302 20789 20791
addS 302 0
law 20793
subst 20772 20784 20781 20792 20794
refl 20770
law 20796
subst 20782 20770 20781 20795 20797
= 13875 193
refl 20768
law 20800
subst 20799 193 302 19335 20801
subst 20769 20781 20770 20798 20802
subst 20769 20770 20533 20780 20803
* 20768 20697
refl 20805
law 20806
subst 20767 20768 20533 20804 20807
subst 20068 20698 20535 20765 20808
subst 20068 20535 20076 20695 20809
subst 20068 20076 20079 20532 20810
subst 20064 193 5 13171 20811
mp 20057 20058 20812
intro 20813
mp 20054 2092 20814
intro 20815
gen 20816
mp 196 13157 20817
intro 20818
dne 20819
intro 20820
gen 20821
mp 418 20048 20822
intro 20823
mp 192 4209 13094
intro 20825
gen 20826
mp 409 20824 20827
intro 20828
imp 396 89
all 20830
= 15500 17
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 687 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
* 193 5
spec 386 20842 2092
spec 20841 17 20843
imp 695 89
all 20845
imp 20846 89
spec 20845 1 2092
imp 15507 695
* 452 1
+ 20850 5
= 20851 583
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
imp 13383 20856
imp 20857 89
imp 20858 13392
all 20859
= 389 590
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 257 20865
imp 20866 89
= 590 259
imp 20868 89
all 20869
imp 20870 89
imp 20871 89
imp 257 20872
imp 20873 89
imp 20867 20874
all 20875
all 20876
spec 400 112 2092
spec 20877 17 20878
spec 20860 5 20879
spec 20849 1 20880
mp 396 20881 2092
mp 266 20848 20882
intro 20883
mp 20847 2092 20884
intro 20885
gen 20886
mp 20831 20844 20887
intro 20888
dne 20889
gen 20890
gen 20891
gen 20892
mp 407 20829 20893
intro 20894
mp 395 2092 15646
intro 20896
dne 20897
mp 257 2092 20898
mp 393 2092 2092
intro 20900
intro 20901
mp 395 2092 20902
intro 20903
dne 20904
spec 535 1 2092
= 1 15659
subst 20907 389 127 2092 15667
subst 11492 389 259 15668 20908
mp 260 20906 20909
intro 20910
mp 537 2092 20911
intro 20912
gen 20913
mp 392 20905 20914
intro 20915
dne 20916
mp 263 20899 20917
intro 20918
intro 20919
gen 20920
gen 20921
gen 20922
gen 20923
mp 401 20895 20924
intro 20925
= 375 168
imp 20927 89
all 20928
imp 20929 89
imp 20930 89
imp 373 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 385 20936
all 20937
= 13176 0
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
imp 13175 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
ind 385
+ 58 0
= 20950 0
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
imp 306 20955
imp 20956 89
spec 20946 0 2092
mp 306 2092 19257
* 193 0
+ 20960 0
= 20961 0
spec 20952 0 2092
* 6 0
+ 20964 0
= 20965 1
mul0 193
law 20967
add0 20960
law 20969
subst 20966 20960 0 20968 20970
mp 20962 20963 20971
intro 20972
mp 20954 20959 20973
intro 20974
mp 20957 20958 20975
intro 20976
mp 20948 20949 20977
+ 642 5
= 20979 369
imp 20980 89
all 20981
imp 20982 89
imp 20983 89
imp 5988 20984
imp 20985 89
imp 20986 89
all 20987
imp 20988 89
mp 379 2092 2092
intro 20990
intro 20991
mp 381 2092 20992
intro 20993
dne 20994
+ 7638 5
= 20996 632
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
imp 13202 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
= 6 369
imp 21007 89
= 4996 632
imp 21009 89
all 21010
imp 21011 89
+ 642 168
= 21013 369
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
imp 21012 21018
imp 21019 89
spec 21004 6 2092
imp 19287 89
imp 21022 5056
imp 12120 21023
spec 210 6 2092
spec 21024 369 21025
mp 14902 21026 2092
mp 21008 21027 2092
mp 21012 2092 21028
+ 374 6
= 21030 168
spec 21015 1 2092
+ 639 168
= 21033 1
s 375
s 15689
= 21036 193
refl 21035
law 21038
subst 21037 375 17 2092 21039
addS 374 5
law 21041
subst 21034 21035 168 21040 21042
mp 21031 21032 21043
intro 21044
mp 21017 21029 21045
intro 21046
mp 21020 21021 21047
intro 21048
mp 21006 2092 21049
intro 21050
+ 642 0
= 21052 369
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 7500 21057
imp 21058 89
spec 21004 0 2092
spec 306 112 2092
mp 7500 2092 21061
* 369 193
+ 21063 0
= 21064 168
spec 21054 193 2092
+ 16091 0
= 21067 1
+ 374 369
= 15936 1
+ 64 1
+ 64 168
= 21071 21072
= 1 632
= 1 168
refl 6
law 21076
subst 21075 6 369 2092 21077
refl 369
law 21079
subst 21074 369 6 21078 21080
+ 58 6
refl 21082
law 21083
subst 21073 6 369 21081 21084
subst 21070 21030 168 21043 21085
mulS 369 1
law 21087
add0 21063
law 21089
subst 21068 21063 21069 21088 21090
subst 21068 21069 168 21086 21091
mp 21065 21066 21092
intro 21093
mp 21056 21062 21094
intro 21095
mp 21059 21060 21096
intro 21097
mp 21006 2092 21098
intro 21099
mp 21008 21051 21100
intro 21101
dne 21102
mp 21006 2092 21103
intro 21104
gen 21105
mp 378 20995 21106
intro 21107
dne 21108
intro 21109
mp 381 2092 15828
intro 21111
dne 21112
mp 373 21110 21113
mp 20989 2092 21114
intro 21115
gen 21116
mp 384 2092 21117
intro 21118
dne 21119
intro 21120
gen 21121
mp 20938 20978 21122
gen 21123
mp 387 20926 21124
intro 21125
imp 5061 354
imp 315 21127
all 21128
imp 21129 358
imp 21130 89
imp 21131 89
imp 315 21132
imp 21133 89
imp 21134 89
all 21135
imp 21136 89
imp 366 21137
all 21138
imp 4125 354
imp 315 21140
all 21141
imp 21142 200
imp 21143 89
imp 21144 89
imp 315 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
ind 366
= 59 168
imp 21152 89
all 21153
imp 21154 89
imp 4125 21155
imp 315 21156
all 21157
imp 102 89
imp 21158 21159
imp 21160 89
imp 21161 89
imp 306 21162
imp 21163 89
spec 21148 193 2092
= 302 0
imp 21166 89
all 21167
imp 21168 89
spec 181 0 2092
spec 13120 1 13121
spec 13119 0 21171
mp 315 21172 2092
mp 4125 21173 2092
mp 21169 21170 21174
intro 21175
dne 21176
intro 21177
intro 21178
gen 21179
mp 21158 2092 21180
mp 102 21181 15482
intro 21182
mp 21161 20959 21183
intro 21184
mp 21164 21165 21185
intro 21186
mp 21150 21151 21187
= 8 632
imp 21189 89
all 21190
imp 21191 89
imp 21192 354
imp 315 21193
all 21194
imp 706 89
imp 21195 21196
imp 21197 89
imp 21198 89
imp 315 21199
imp 21200 89
imp 21201 89
all 21202
imp 21203 89
* 5 168
= 302 21205
imp 21206 89
all 21207
imp 21208 89
* 17 369
= 59 21210
imp 21211 89
all 21212
imp 21213 89
imp 5061 21214
imp 315 21215
all 21216
= 113 21205
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
imp 21217 21222
imp 21223 89
imp 21224 89
imp 21209 21225
imp 21226 89
spec 21202 20510 2092
spec 322 1 2092
spec 321 6 21229
mp 315 21230 2092
spec 306 5 2092
mp 13115 21231 21232
mp 21209 2092 21233
imp 21075 89
= 70 112
imp 21236 89
all 21237
imp 21238 89
= 70 148
imp 21240 89
all 21241
imp 21242 89
imp 21239 21243
spec 335 1 2092
spec 334 5 21245
spec 21244 168 21246
imp 434 487
imp 315 21248
spec 21249 1 2092
mp 315 21250 2092
spec 337 17 18580
spec 209 168 16179
mp 5061 21253 2092
mp 21235 21254 2092
mp 373 21252 21255
mp 350 21251 21256
mp 354 21247 21257
mp 21214 2092 21258
intro 21259
= 64 21205
spec 21212 5 2092
= 10234 21210
subst 4194 1 168 2092 4196
* 1 369
= 374 21265
spec 66 168 2092
spec 21266 5 21267
subst 21263 168 1 21264 21268
mp 21261 21262 21269
intro 21270
mp 21214 2092 21271
intro 21272
mp 21235 21260 21273
intro 21274
dne 21275
intro 21276
intro 21277
gen 21278
mp 21217 2092 21279
= 8 21205
imp 21281 89
all 21282
imp 21283 89
spec 14692 1 14693
spec 16334 20510 21285
mp 121 21286 2092
spec 345 1 2092
spec 344 6 21288
mp 13115 21289 21232
mp 21284 21287 21290
mp 21221 21280 21291
intro 21292
mp 21224 21234 21293
intro 21294
mp 21227 21228 21295
intro 21296
intro 21297
mp 121 2092 2092
intro 21299
intro 21300
mp 359 2092 21301
intro 21302
dne 21303
mp 121 21298 21304
intro 21305
mp 357 2092 2092
intro 21307
intro 21308
mp 359 2092 21309
intro 21310
dne 21311
mp 357 21306 21312
intro 21313
mp 360 2092 2092
intro 21315
intro 21316
mp 362 2092 21317
intro 21318
dne 21319
mp 360 21314 21320
intro 21321
mp 362 2092 14863
intro 21323
dne 21324
mp 315 21322 21325
intro 21326
mp 363 21327 2092
mp 21204 2092 21328
intro 21329
gen 21330
mp 365 2092 21331
intro 21332
dne 21333
intro 21334
gen 21335
mp 21139 21188 21336
gen 21337
mp 368 21126 21338
intro 21339
+ 16844 1
= 21341 69
imp 21342 89
all 21343
imp 21344 89
= 25 16844
imp 21346 89
all 21347
imp 21348 89
= 113 17615
imp 21350 89
all 21351
imp 21352 89
+ 17615 1
= 21354 5
imp 21355 89
all 21356
imp 21357 89
imp 21358 121
imp 21353 21359
spec 16335 6458 16336
spec 21360 59 21361
= 5 6458
spec 16186 6458 16187
= 1 16844
refl 6458
law 21366
subst 21365 6458 5 16862 21367
mp 21363 21364 21368
mp 21349 21362 21369
= 21354 148
imp 21371 89
all 21372
imp 21373 89
imp 315 21374
imp 5725 21375
= 147 3616
imp 21377 89
all 21378
imp 21379 89
imp 108 21380
imp 5781 21381
all 21382
= 2773 112
imp 21384 89
all 21385
imp 21386 89
= 13022 148
imp 21388 89
all 21389
imp 21390 89
imp 108 21391
imp 21387 21392
all 21393
all 21394
spec 157 5 2092
spec 21395 5 21396
spec 21383 51 21397
spec 21376 1 21398
mp 6166 21399 14896
mp 315 21400 2092
mp 21345 21370 21401
intro 21402
gen 21403
gen 21404
mp 346 21340 21405
intro 21406
+ 19290 1
= 21408 19288
imp 21409 89
all 21410
imp 21411 89
= 8959 18
imp 21413 89
all 21414
imp 21415 89
imp 21416 16332
all 21417
spec 166 5 2092
spec 21418 1 21419
spec 164 51 21420
= 169 19288
imp 21422 89
all 21423
imp 21424 89
= 21408 168
imp 21426 89
all 21427
imp 21428 89
+ 17757 1
= 21430 369
imp 21431 89
all 21432
imp 21433 89
= 21430 5
imp 21435 89
all 21436
imp 21437 89
imp 12120 21438
imp 21434 21439
+ 16999 1
= 21441 17
imp 21442 89
all 21443
imp 21444 89
= 21441 5
imp 21446 89
all 21447
imp 21448 89
imp 108 21449
imp 21445 21450
all 21451
spec 125 19288 2092
spec 21452 6 21453
spec 21440 19316 21454
= 19288 6
imp 19292 21438
spec 110 19288 2092
spec 21457 6 21458
subst 21075 6 8521 19305 21077
subst 19292 8521 6 21460 19289
mp 21456 21459 21461
mp 21429 21455 21462
= 7 19288
imp 21464 89
all 21465
imp 21466 89
= 736 168
imp 21468 89
all 21469
imp 21470 89
imp 186 12120
imp 21471 21472
spec 12125 193 12126
spec 21473 19316 21474
mp 173 21475 2092
= 193 19316
imp 19315 186
spec 110 193 2092
spec 21478 19316 21479
subst 19319 19316 302 19318 19333
subst 19315 302 19316 21481 19335
mp 21477 21480 21482
mp 21467 21476 21483
mp 21425 21463 21484
mp 21412 21421 21485
intro 21486
gen 21487
gen 21488
mp 339 21407 21489
intro 21490
= 9970 419
imp 21492 89
all 21493
imp 21494 89
* 112 64
= 21496 69
spec 21493 64 2092
* 127 6624
= 21499 1
* 324 5
* 3616 17
= 21502 10234
refl 21501
law 21504
subst 21503 324 17 2092 21505
= 1 21502
spec 9955 1 9956
spec 17659 5 21508
subst 21507 21501 21496 21509 21505
subst 21500 21501 69 21506 21510
mp 21497 21498 21511
intro 21512
mp 21495 2092 21513
intro 21514
gen 21515
mp 327 2092 21516
intro 21517
dne 21518
intro 21519
gen 21520
gen 21521
gen 21522
mp 336 21491 21523
intro 21524
+ 18854 1
= 21526 69
imp 21527 89
all 21528
imp 21529 89
= 302 18854
imp 21531 89
all 21532
imp 21533 89
= 21526 5
imp 21535 89
all 21536
imp 21537 89
imp 21538 315
imp 21534 21539
spec 13120 18854 13121
spec 21540 59 21541
= 51 18854
= 51 1
imp 21544 315
spec 110 51 2092
spec 21545 18854 21546
= 1 18854
refl 18854
law 21549
subst 21548 18854 51 18869 21550
mp 21543 21547 21551
mp 21534 21542 21552
= 21526 148
imp 21554 89
all 21555
imp 21556 89
imp 315 21557
imp 564 21558
= 16392 3616
imp 21560 89
all 21561
imp 21562 89
imp 108 21563
imp 430 21564
all 21565
spec 16407 5 16408
spec 21566 51 21567
spec 21559 1 21568
mp 311 21569 2092
mp 315 21570 2092
mp 21530 21553 21571
intro 21572
intro 21573
gen 21574
gen 21575
mp 323 21525 21576
intro 21577
gen 13127
mp 307 21578 21579
intro 21580
= 51 240
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
imp 238 21586
imp 21587 89
= 51 259
imp 21589 89
all 21590
imp 21591 89
imp 21592 89
imp 257 21593
imp 21594 89
= 51 278
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
imp 276 21600
imp 21601 89
imp 21595 21602
imp 251 21603
all 21604
all 21605
imp 21588 89
imp 21606 21607
imp 21608 89
imp 21609 89
imp 21588 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
spec 299 51 2092
s 18854
= 232 21617
imp 21618 89
all 21619
imp 21620 89
* 1 21617
+ 21622 51
= 51 21623
imp 21624 89
all 21625
imp 21626 89
imp 21627 89
imp 21621 21628
imp 21629 89
* 168 51
s 21631
= 7 21632
imp 21633 89
all 21634
imp 21635 89
* 1 21632
+ 21637 5
= 51 21638
imp 21639 89
all 21640
imp 21641 89
imp 21642 89
imp 21636 21643
imp 21644 89
* 270 51
s 21646
= 269 21647
imp 21648 89
all 21649
imp 21650 89
* 1 21647
+ 21652 267
= 51 21653
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
imp 21651 21658
imp 21659 89
imp 21645 21660
imp 251 21661
all 21662
all 21663
imp 21630 89
imp 21664 21665
imp 21666 89
imp 21667 89
imp 21630 21668
imp 21669 89
spec 21613 51 2092
+ 231 0
= 21672 21617
spec 21619 0 2092
= 21672 1
+ 51 51
= 1 21617
= 21617 1
= 1 21676
= 21676 1
+ 51 0
s 21681
= 21682 193
refl 21682
law 21684
subst 21683 21681 51 5996 21685
addS 51 0
law 21687
subst 21680 21682 231 21686 21688
refl 21676
law 21690
subst 21679 21676 231 21689 21691
= 21617 193
refl 21617
law 21694
subst 21693 18854 51 18869 21695
subst 21678 231 21676 21692 21696
subst 21677 21617 21676 21697 21695
+ 21676 0
add0 21676
law 21700
= 21672 19321
refl 21672
law 21703
subst 21702 231 21676 21692 21704
subst 21675 21699 21676 21701 21705
subst 21675 21676 21617 21698 21706
mp 21673 21674 21707
intro 21708
mp 21621 2092 21709
* 0 21617
+ 21711 51
= 51 21712
spec 21625 0 2092
= 1 21712
= 21712 1
+ 0 51
spec 3 51 2092
= 21712 19316
= 21711 1
* 0 21676
spec 49 21676 2092
= 21711 48
refl 21711
law 21724
subst 21723 21617 21676 21697 21725
subst 21720 21721 0 21722 21726
refl 21712
law 21728
subst 21719 21711 0 21727 21729
subst 21716 21717 51 21718 21730
subst 21715 21712 51 21731 21729
mp 21713 21714 21732
intro 21733
mp 21627 21710 21734
intro 21735
mp 21630 2092 21736
mp 21664 2092 14945
mp 21630 21738 21736
intro 21739
mp 21667 21737 21740
intro 21741
mp 21670 21671 21742
intro 21743
mp 21615 21616 21744
intro 21745
mp 301 21581 21746
intro 21747
imp 117 89
= 221 220
* 112 193
= 220 21751
imp 21752 5102
imp 1817 21753
= 21751 221
= 112 5
imp 21755 21756
imp 16332 21757
all 21758
spec 226 5 2092
spec 21759 17 21760
spec 21754 1 21761
imp 21196 434
spec 206 17 2092
spec 21763 5 21764
mp 21749 21765 2092
mp 446 21762 21766
* 112 6
= 1 21768
refl 220
law 21770
subst 21769 220 221 2092 21771
mp 21750 21767 21772
subst 5716 5 17 21773 5974
mp 37 2092 21774
intro 21775
= 21751 220
imp 21777 5100
imp 132 21778
* 127 193
= 21780 221
= 127 5
imp 21781 21782
imp 14689 21783
all 21784
spec 226 17 2092
spec 21785 5 21786
spec 21779 1 21787
mp 117 21788 2092
mp 222 21789 2092
mp 37 2092 21790
intro 21791
mp 21749 21776 21792
intro 21793
dne 21794
intro 21795
gen 21796
gen 21797
gen 21798
mp 230 21748 21799
intro 21800
= 20510 0
= 127 128
= 1 6285
refl 6204
law 21805
subst 21804 6204 112 17764 21806
subst 21803 0 1 4197 21807
subst 6615 113 17 2092 21808
intro 21809
= 21071 0
= 10223 0
imp 21812 191
spec 218 64 2092
spec 21813 1 21814
+ 6624 5
= 21816 1
= 1 21205
mulS 1 5
law 21819
refl 20510
law 21821
subst 21818 20510 21071 21820 21822
subst 21817 20510 0 2092 21823
mp 21811 21815 21824
mp 191 21810 21825
intro 21826
+ 21768 20510
+ 21768 0
= 21828 21829
+ 1 21205
= 21831 19321
= 21205 0
imp 21832 21833
+ 1 21210
= 21835 13
= 21210 5
imp 21836 21837
all 21838
spec 46 20510 2092
spec 21839 0 21840
spec 21834 21768 21841
* 127 168
+ 21843 21205
= 21844 1
* 113 6
* 8958 168
= 21847 1
* 17 6
* 112 168
= 21850 1
+ 21843 0
= 1 21852
add0 21768
law 21854
refl 21829
law 21856
subst 21853 21829 21768 21855 21857
= 1 21843
refl 21768
law 21860
subst 21859 21768 21849 2092 21861
subst 21851 21768 21829 21858 21862
* 1 168
= 21847 21864
refl 21846
law 21866
subst 21865 113 17 2092 21867
subst 21848 21849 21829 21863 21868
+ 9457 112
+ 64 21870
+ 1 21871
= 1 21847
* 14699 8521
+ 5 127
* 21875 19272
= 21876 1
+ 1 64
+ 21878 21870
+ 19547 1
+ 5 10223
= 21880 21881
spec 22 64 16791
spec 21882 21870 21883
* 1 8521
* 112 8521
+ 21885 21886
* 5 19272
* 127 19272
+ 21888 21889
= 21890 1
+ 21878 21886
+ 19547 21889
= 21893 21880
= 21889 1
+ 112 9457
spec 17217 9457 17218
+ 17615 148
* 127 51
+ 21899 146
= 21900 1
+ 112 148
+ 127 146
= 21903 128
refl 21902
law 21905
subst 21904 148 9457 18134 21906
= 21900 19857
spec 53 112 2092
refl 21898
law 21910
subst 21908 17615 112 21909 21911
subst 21901 21902 21896 21907 21912
* 127 302
+ 21899 9970
= 21914 21915
spec 19625 51 19626
spec 21916 5 21917
subst 21895 21898 21896 21913 21918
subst 21895 21896 21870 21897 21919
refl 21892
law 21921
subst 21894 21886 21870 21920 21922
+ 1 21889
= 21890 21924
= 21888 1
+ 52 64
+ 6458 6624
+ 1 6624
= 21928 21929
refl 21927
law 21931
subst 21930 52 1 6461 21932
spec 16904 5 16905
subst 21926 21927 21878 21933 21934
refl 21887
law 21936
subst 21925 21885 21878 21935 21937
subst 21891 21892 21879 21923 21938
* 21875 1
+ 59 9970
= 21940 21941
spec 79 112 16915
spec 21942 8521 21943
subst 21877 21887 21879 21939 21944
subst 21877 21879 21872 21884 21945
* 14699 6
* 21875 168
= 21948 21940
refl 21947
law 21950
subst 21949 6 8521 19305 21951
spec 17217 1 17218
subst 21865 113 14699 21953 21867
subst 21848 21947 21874 21952 21954
subst 21848 21874 21872 21946 21955
subst 21873 21846 21872 21956 21867
+ 21870 21878
+ 9503 127
+ 21959 19547
= 21960 1
+ 64 112
+ 1 21962
+ 9457 21963
+ 6624 127
+ 5 21965
+ 9503 21966
= 21967 1
+ 9457 21962
+ 1 21969
+ 9503 21965
+ 5 21971
= 21972 8
+ 9503 10223
+ 6624 18732
= 21974 21975
spec 19749 64 19750
spec 21976 112 21977
refl 21970
law 21979
subst 21973 21969 21871 21978 21980
spec 19749 1 19750
spec 18734 21962 21982
subst 21968 21970 21872 21981 21983
+ 112 21878
+ 9457 21985
+ 127 19547
+ 9503 21987
= 21988 18732
= 21987 1
+ 112 64
+ 1 21991
+ 127 6624
+ 5 21993
= 21994 8
spec 17217 64 17218
refl 21992
law 21997
subst 21995 21991 21962 21996 21998
spec 17238 64 17239
subst 21990 21992 21963 21999 22000
refl 21986
law 22002
subst 21989 21985 21963 22001 22003
+ 21959 1
+ 9503 128
= 22005 22006
+ 9459 5
+ 22008 1
= 22009 19745
all 22010
spec 23 9457 2092
spec 22011 112 22012
spec 22007 21878 22013
subst 21961 21986 21964 22004 22014
subst 21961 21964 21872 21984 22015
+ 21870 20510
+ 21959 21205
= 22018 22005
= 21205 1
= 21205 59
subst 22021 6 8521 19305 21822
subst 22020 21885 21878 21935 22022
refl 22017
law 22024
subst 22019 20510 21878 22023 22025
= 21844 21831
= 21843 1
= 21843 9970
subst 22029 6 8521 19305 21861
subst 22028 21886 21870 21920 22030
refl 21828
law 22032
subst 22027 21768 21870 22031 22033
subst 21845 22017 21958 22026 22034
subst 21845 21958 21872 22016 22035
subst 21845 21872 21846 21957 22036
subst 21845 21846 21829 21869 22037
mp 21830 21842 22038
mp 21802 21827 22039
mp 5100 2092 22040
intro 22041
gen 22042
mp 116 2092 22043
intro 22044
dne 22045
intro 22046
intro 22047
gen 22048
gen 22049
gen 22050
mp 227 21801 22051
intro 22052
+ 5 193
= 22054 0
= 193 0
imp 22055 22056
imp 217 22057
all 22058
= 19321 0
imp 22060 938
ind 217
mp 22061 22062 12960
= 9 0
nz 8
law 22065
s 18
= 22067 1
+ 17 6
= 1 22069
addS 5 1
law 22071
refl 22054
law 22073
subst 22070 22054 9 22072 22074
subst 22068 22054 0 2092 22075
mp 22064 22066 22076
intro 22077
dne 22078
intro 22079
intro 22080
gen 22081
mp 22059 22063 22082
gen 22083
mp 219 22053 22084
intro 22085
spec 13856 1 13857
mp 108 22087 2092
mp 187 22088 2092
mp 186 12966 22089
mp 204 22090 2092
mp 6161 12962 22091
intro 22092
dne 22093
intro 22094
intro 22095
gen 22096
gen 22097
mp 215 22086 22098
intro 22099
spec 1810 1 2092
= 5207 1
= 1 133
refl 135
law 22104
subst 22103 135 17 2092 22105
subst 5128 17 135 22106 5130
= 5207 128
+ 51 14699
+ 112 193
+ 127 6
= 1 22111
= 22111 1
+ 112 302
+ 127 8521
= 22115 1
+ 51 113
+ 51 8958
= 22118 302
refl 22117
law 22120
subst 22119 113 14699 21953 22121
+ 127 302
+ 51 128
= 22123 22124
spec 17229 51 17230
spec 22125 1 22126
subst 22116 22117 22109 22122 22127
= 22111 128
refl 22110
law 22130
subst 22129 193 302 19335 22131
subst 22113 22114 22109 22128 22132
subst 22112 22110 22109 22133 22131
+ 17570 1
+ 16977 5
= 22136 1
+ 16977 1
= 22138 22124
spec 8525 112 8526
spec 22139 1 22140
subst 22137 22117 22109 22122 22141
= 5207 13
refl 736
law 22144
subst 22143 369 17570 17774 22145
subst 22102 22135 22109 22142 22146
subst 22102 22109 22110 22134 22147
subst 22108 193 5 13171 22148
subst 22102 135 17 22107 22149
mp 1775 22101 22150
intro 22151
mp 1812 2092 22152
intro 22153
gen 22154
mp 196 4210 22155
intro 22156
dne 22157
mp 1778 2092 22158
intro 22159
= 112 113
= 1 6204
refl 6196
law 22163
subst 22162 6196 17 19695 22164
subst 22161 0 1 4197 22165
subst 5104 25 5 2092 22166
mp 37 2092 22167
intro 22168
dne 22169
mp 1778 2092 22170
intro 22171
mp 192 22160 22172
intro 22173
dne 22174
mp 1778 2092 22175
intro 22176
gen 22177
mp 107 2092 22178
intro 22179
dne 22180
intro 22181
intro 22182
gen 22183
gen 22184
mp 211 22100 22185
intro 22186
imp 1362 5005
all 22188
imp 206 22189
all 22190
imp 97 89
imp 22192 4125
all 22193
ind 206
mp 97 2092 4158
intro 22196
dne 22197
intro 22198
gen 22199
mp 22194 22195 22200
spec 175 1 2092
spec 174 17 22202
spec 21763 1 2092
= 633 6
imp 22205 89
all 22206
imp 22207 89
imp 706 22208
spec 175 17 2092
spec 22209 1 22210
mp 121 22211 2092
subst 5109 193 5 13171 22212
mp 1778 2092 22213
intro 22214
mp 358 22204 22215
mp 350 22203 22216
subst 21192 193 5 13171 22217
mp 4013 2092 22218
intro 22219
gen 22220
mp 196 4210 22221
intro 22222
dne 22223
mp 5005 2092 22224
intro 22225
spec 97 6 2092
subst 5061 0 1 4197 22227
mp 5005 2092 22228
intro 22229
mp 192 22226 22230
intro 22231
dne 22232
intro 22233
gen 22234
intro 22235
gen 22236
mp 22191 22201 22237
mp 207 22187 22238
intro 22239
imp 22056 89
= 6 193
imp 22242 89
all 22243
imp 22244 89
imp 22241 22245
imp 198 22246
all 22247
imp 938 89
= 0 193
imp 22250 89
all 22251
imp 22252 89
imp 22249 22253
ind 198
mp 938 2092 4161
intro 22256
dne 22257
intro 22258
mp 22254 22255 22259
= 193 193
spec 22243 1 2092
refl 193
law 22263
mp 22261 22262 22264
intro 22265
intro 22266
intro 22267
gen 22268
mp 22248 22260 22269
mp 199 22240 22270
intro 22271
spec 110 1 2092
spec 109 5 22273
subst 5716 5 1 2092 5974
mp 4194 22274 22275
mp 204 12967 22276
mp 6161 12962 22277
intro 22278
intro 22279
gen 22280
gen 22281
mp 190 22272 22282
intro 22283
nz 1
law 22285
= 22054 6194
+ 1 6
= 22288 19321
= 6 0
imp 22289 22290
+ 1 168
= 22292 13
= 168 5
imp 22293 22294
all 22295
spec 46 193 2092
spec 22296 0 22297
spec 22291 5 22298
= 22069 1
= 1 6196
refl 6194
law 22302
subst 22301 6194 5 6453 22303
subst 19271 5 6194 22304 2092
+ 17 8521
= 22306 1
+ 17 302
= 22308 19281
spec 17072 51 17073
spec 22309 1 22310
subst 22307 8523 19268 19279 22311
= 22069 25
subst 22313 193 302 19335 22074
subst 22300 18228 19268 22312 22314
subst 22300 19268 7 19310 22315
subst 22300 7 6194 22305 22316
mp 22287 22299 22317
mp 22056 22286 22318
mp 89 2092 22319
intro 22320
gen 22321
mp 179 2092 22322
intro 22323
dne 22324
intro 22325
gen 22326
mp 182 22284 22327
intro 22328
spec 21469 1 2092
+ 369 5
= 22331 193
= 1 135
refl 25
law 22334
subst 22333 25 5 2092 22335
subst 5716 5 25 22336 5974
= 22331 1
+ 51 42
s 25
s 135
= 1 22341
= 22341 1
+ 42 51
+ 5 112
+ 22345 51
= 22346 1
+ 1 19272
spec 18229 17 18231
+ 1 19290
+ 5 17757
= 22351 8
refl 22350
law 22353
subst 22352 19290 19272 19690 22354
+ 22345 1
= 22356 17070
spec 22 17 16791
spec 22357 51 22358
subst 22347 22350 22348 22355 22359
subst 22347 22348 22339 22349 22360
s 42
= 1 22346
+ 42 0
s 22364
+ 22345 0
s 22366
= 22367 193
add0 42
law 22369
refl 22365
law 22371
subst 22368 22364 42 22370 22372
addS 42 0
law 22374
subst 22347 22365 22362 22373 22375
refl 22344
law 22377
subst 22363 22344 22362 22376 22378
= 22341 193
spec 14700 1 14701
refl 22340
law 22382
subst 22380 25 42 22381 22383
subst 22343 22362 22344 22379 22384
subst 22343 22344 22339 22361 22385
subst 22342 22340 22339 22386 22383
+ 17570 5
= 22388 1
+ 51 135
= 22390 302
refl 19281
law 22392
subst 22391 25 42 22381 22393
= 22135 22117
spec 8525 17 8526
spec 22395 1 22396
subst 22389 19281 22339 22394 22397
= 22331 13
refl 169
law 22400
subst 22399 168 19272 19705 22401
subst 22338 19280 22339 22398 22402
subst 22338 22339 22340 22387 22403
subst 22332 25 5 22337 22404
mp 170 22330 22405
intro 22406
mp 21471 2092 22407
intro 22408
gen 22409
mp 107 2092 22410
intro 22411
dne 22412
intro 22413
gen 22414
gen 22415
mp 176 22329 22416
intro 22417
spec 130 1 2092
+ 113 5
= 22420 18
= 8959 113
= 8958 112
imp 22422 22423
= 14395 8
= 14394 5
imp 22425 22426
all 22427
spec 40 113 2092
spec 22428 17 22429
spec 22424 5 22430
+ 8958 17
= 22432 1
+ 1 22345
+ 133 5
= 1 22435
= 22435 1
+ 17 127
+ 22438 5
= 22439 1
+ 5 14699
spec 32 112 17088
+ 17 8958
= 22443 25
refl 17070
law 22445
subst 22444 113 14699 21953 22446
+ 22438 1
+ 17 128
= 22448 22449
spec 16750 112 16751
spec 22450 1 22451
subst 22440 17070 22441 22447 22452
subst 22440 22441 22434 22442 22453
= 22435 13
spec 17217 5 17218
refl 159
law 22457
subst 22455 135 22345 22456 22458
subst 22437 22356 22434 22454 22459
subst 22436 159 22434 22460 22458
+ 14699 5
+ 21875 17
= 22463 1
+ 1 135
+ 5 133
= 22466 8
refl 22465
law 22468
subst 22467 135 22345 22456 22469
+ 21875 1
= 22471 17237
spec 22 112 16791
spec 22472 5 22473
subst 22464 22465 22434 22470 22474
= 22432 42
refl 22420
law 22477
subst 22476 113 14699 21953 22478
subst 22433 22462 22434 22475 22479
subst 22433 22434 159 22461 22480
subst 22433 159 18 2092 22481
mp 22421 22431 22482
mp 114 22419 22483
intro 22484
mp 132 2092 22485
intro 22486
gen 22487
mp 162 2092 22488
intro 22489
dne 22490
intro 22491
gen 22492
gen 22493
gen 22494
mp 167 22418 22495
intro 22496
+ 9959 1
= 22498 146
imp 22499 89
all 22500
imp 22501 89
+ 9961 1
= 22503 9959
imp 22504 89
all 22505
imp 22506 89
+ 9457 9970
+ 9959 22508
= 22509 146
spec 22505 22508 2092
+ 9503 64
+ 9961 22512
= 22513 6658
= 1 16648
refl 546
law 22516
subst 22515 546 127 2092 22517
subst 11491 127 546 22518 11582
* 16648 5
+ 9503 22520
+ 9961 22521
* 16648 1
= 22522 22523
= 1 8958
refl 113
law 22526
subst 22525 113 17 2092 22527
subst 5128 17 113 22528 5130
= 22522 1
+ 9457 9459
+ 9999 22531
+ 64 22532
* 546 113
* 16648 8958
= 1 22535
= 22535 1
+ 5 435
* 22538 14699
+ 17 583
* 22540 21875
= 22541 1
+ 64 9457
+ 9999 9459
+ 22543 22544
+ 6624 9503
+ 7359 9476
+ 22546 22547
= 22548 1
+ 9457 22544
+ 64 22550
+ 9503 22547
+ 6624 22552
= 22553 10223
+ 9503 16722
+ 7359 18732
= 22555 22556
spec 19749 9999 19750
spec 22557 9459 22558
refl 22551
law 22560
subst 22554 22550 22532 22559 22561
+ 22546 1
= 22563 21975
spec 11133 9457 11134
spec 22564 22544 22565
subst 22549 22551 22533 22562 22566
* 5 14699
* 435 14699
+ 22568 22569
* 17 21875
* 583 21875
+ 22571 22572
= 22573 1
+ 22543 22569
+ 22546 22572
= 22576 22563
= 22572 1
+ 10007 9959
+ 7367 9961
= 22580 1
+ 9999 9959
+ 7359 9961
= 22583 16722
refl 22582
law 22585
subst 22584 9959 9459 9964 22586
+ 1 9961
= 22580 22588
refl 22579
law 22590
subst 22589 10007 9999 10012 22591
subst 22581 22582 22544 22587 22592
* 583 8
+ 7367 6607
= 22594 22595
spec 10087 1 10088
spec 22596 112 22597
subst 22578 22579 22544 22593 22598
refl 22575
law 22600
subst 22577 22569 22544 22599 22601
+ 1 22572
= 22573 22603
= 22571 1
+ 59 9457
+ 69 9503
= 22607 19569
refl 22606
law 22609
subst 22608 59 64 10237 22610
spec 72 112 10654
subst 22605 22606 22543 22611 22612
refl 22570
law 22614
subst 22604 22568 22543 22613 22615
subst 22574 22575 22545 22602 22616
* 22540 1
+ 70 6607
= 22618 22619
spec 10271 435 10272
spec 22620 14699 22621
subst 22542 22570 22545 22617 22622
subst 22542 22545 22533 22567 22623
* 22538 113
* 22540 8958
= 22626 22618
refl 22625
law 22628
subst 22627 113 14699 21953 22629
* 1 8958
= 22535 22631
spec 8626 5 8627
refl 22534
law 22634
subst 22632 546 22538 22633 22635
subst 22537 22625 22539 22630 22636
subst 22537 22539 22533 22624 22637
subst 22536 22534 22533 22638 22635
+ 9999 9457
+ 64 22640
+ 9459 22641
+ 7359 9503
+ 6624 22643
+ 9476 22644
= 22645 1
+ 9459 22640
+ 64 22647
+ 9476 22643
+ 6624 22649
= 22650 10223
= 22649 1
+ 9459 9457
+ 9999 22653
+ 9476 9503
+ 7359 22655
= 22656 16722
+ 9476 1
+ 1 9476
= 22658 22659
spec 15 9459 2092
spec 22660 9457 22661
refl 22654
law 22663
subst 22657 22653 22531 22662 22664
+ 9476 16722
+ 7359 22658
= 22666 22667
+ 9497 8
+ 9497 1
+ 5 22670
= 22669 22671
all 22672
spec 34 9459 2092
spec 22673 9999 22674
spec 22668 9457 22675
subst 22652 22654 22532 22665 22676
refl 22648
law 22678
subst 22651 22647 22532 22677 22679
+ 9476 10223
+ 6624 22658
= 22681 22682
spec 22673 64 22674
spec 22683 22640 22684
subst 22646 22648 22533 22680 22685
* 546 1
+ 9457 22687
+ 9459 22688
+ 9476 22521
= 22690 22658
= 22521 1
+ 64 9999
+ 9457 22693
+ 6624 7359
+ 9503 22695
= 22696 1
+ 9457 9999
+ 64 22698
+ 9503 7359
+ 6624 22700
= 22701 10223
spec 19570 9999 19571
refl 22699
law 22704
subst 22702 22698 22640 22703 22705
spec 21976 9999 21977
subst 22697 22699 22641 22706 22707
= 22521 18732
= 22520 1
* 22538 1
* 22540 5
= 22712 1
+ 59 10007
+ 69 7367
= 22715 1
+ 64 10007
+ 6624 7367
= 22718 10223
refl 22717
law 22720
subst 22719 10007 9999 10012 22721
= 22715 10668
refl 22714
law 22724
subst 22723 59 64 10237 22725
subst 22716 22717 22693 22722 22726
spec 22620 1 22621
subst 22713 22714 22693 22727 22728
= 22520 64
refl 22687
law 22731
subst 22730 546 22538 22633 22732
subst 22710 22711 22693 22729 22733
refl 22688
law 22735
subst 22709 22687 22693 22734 22736
subst 22692 22694 22641 22708 22737
refl 22689
law 22739
subst 22691 22688 22641 22738 22740
+ 1 22521
= 22522 22742
+ 9959 22688
refl 22744
law 22745
subst 22743 9959 9459 9964 22746
subst 22530 22689 22642 22741 22747
subst 22530 22642 22533 22686 22748
subst 22530 22533 22534 22639 22749
subst 22524 113 17 22529 22750
subst 22514 546 127 22519 22751
mp 22510 22511 22752
intro 22753
mp 22507 2092 22754
intro 22755
gen 22756
mp 116 2092 22757
intro 22758
dne 22759
mp 22502 2092 22760
intro 22761
gen 22762
mp 131 2092 22763
intro 22764
dne 22765
intro 22766
intro 22767
gen 22768
gen 22769
gen 22770
gen 22771
mp 158 22497 22772
intro 22773
+ 1081 1
= 22775 133
imp 22776 89
all 22777
imp 22778 89
+ 4656 1
= 22780 1081
imp 22781 89
all 22782
imp 22783 89
+ 1081 8
= 22785 133
spec 22782 8 2092
+ 4656 18
= 22788 14699
+ 16648 1
= 22788 22790
= 22788 1
+ 112 435
+ 5 22793
+ 1 22794
+ 546 113
+ 16648 8958
= 1 22797
= 22797 1
+ 22538 14699
+ 22540 21875
= 22801 1
+ 1 22793
+ 5 22803
spec 32 22793 17088
+ 435 14699
+ 5 22806
+ 583 21875
+ 17 22808
= 22809 25
= 22808 1
+ 1 1081
+ 5 4656
= 22813 8
spec 8626 112 8627
refl 22812
law 22816
subst 22814 1081 22793 22815 22817
+ 583 8
+ 5 1152
= 22819 22820
spec 8487 1 8488
spec 22821 112 22822
subst 22811 22812 22803 22818 22823
refl 22807
law 22825
subst 22810 22806 22803 22824 22826
+ 22540 1
+ 17 1152
= 22828 22829
spec 16750 435 16751
spec 22830 14699 22831
subst 22802 22807 22804 22827 22832
subst 22802 22804 22795 22805 22833
+ 22538 113
+ 22540 8958
= 22836 22828
refl 22835
law 22838
subst 22837 113 14699 21953 22839
+ 1 8958
= 22797 22841
refl 22796
law 22843
subst 22842 546 22538 22633 22844
subst 22799 22835 22800 22840 22845
subst 22799 22800 22795 22834 22846
subst 22798 22796 22795 22847 22844
+ 22793 13
+ 127 583
+ 22850 16800
= 22851 1
+ 1 22538
+ 112 22853
+ 5 22540
+ 127 22855
= 22856 1
+ 112 22538
+ 1 22858
+ 127 22540
+ 5 22860
= 22861 8
+ 127 25
= 22863 22449
spec 17229 5 17230
spec 22864 435 22865
refl 22859
law 22867
subst 22862 22858 22794 22866 22868
spec 17238 22538 17239
subst 22857 22859 22795 22869 22870
+ 435 13
+ 112 22872
+ 583 16800
+ 127 22874
= 22875 128
= 22874 1
+ 1 546
+ 5 16648
= 22879 8
refl 22878
law 22881
subst 22880 546 22538 22633 22882
spec 22821 5 22822
subst 22877 22878 22853 22883 22884
refl 22873
law 22886
subst 22876 22872 22853 22885 22887
+ 22850 1
+ 127 1152
= 22889 22890
+ 546 1
= 22892 17226
all 22893
spec 23 112 2092
spec 22894 435 22895
spec 22891 13 22896
subst 22852 22873 22854 22888 22897
subst 22852 22854 22795 22871 22898
+ 22793 8
+ 22850 18
= 22901 22889
refl 22900
law 22903
subst 22902 8 13 17030 22904
+ 1 18
= 22788 22906
refl 22785
law 22908
subst 22907 1081 22793 22815 22909
subst 22792 22900 22849 22905 22910
subst 22792 22849 22795 22899 22911
subst 22792 22795 22796 22848 22912
subst 22791 113 17 22529 22913
subst 22789 546 127 22519 22914
mp 22786 22787 22915
intro 22916
mp 22784 2092 22917
intro 22918
gen 22919
mp 116 2092 22920
intro 22921
dne 22922
mp 22779 2092 22923
intro 22924
gen 22925
mp 131 2092 22926
intro 22927
dne 22928
intro 22929
intro 22930
gen 22931
gen 22932
gen 22933
gen 22934
mp 145 22774 22935
intro 22936
= 8960 17
spec 21385 8 2092
+ 435 18
= 22940 1
= 22940 13
= 1 14394
subst 22943 8958 112 2092 14523
subst 4546 112 8958 22944 4548
+ 1 21875
+ 14394 5
= 1 22947
= 22947 1
+ 14696 5
= 22950 1
+ 5 11558
spec 32 127 17088
+ 17 546
= 22954 25
spec 11113 1 11114
refl 17237
law 22957
subst 22955 128 11558 22956 22958
+ 14696 1
+ 17 2773
= 22960 22961
spec 16750 127 16751
spec 22962 1 22963
subst 22951 17237 22952 22959 22964
subst 22951 22952 22946 22953 22965
= 22947 13
spec 11113 5 11114
refl 8959
law 22969
subst 22967 8958 21875 22968 22970
subst 22949 22471 22946 22966 22971
subst 22948 8959 22946 22972 22970
+ 127 13
+ 435 16800
= 22975 1
+ 5 14394
= 22977 8
refl 22841
law 22979
subst 22978 8958 21875 22968 22980
all 22821
spec 34 127 2092
spec 22982 1 22983
spec 17228 5 22984
subst 22976 22841 22946 22981 22985
= 22940 2773
refl 8960
law 22988
subst 22987 8 13 17030 22989
subst 22941 22974 22946 22986 22990
subst 22941 22946 8959 22973 22991
subst 22942 8958 112 22945 22992
subst 22941 113 17 22529 22993
mp 22938 22939 22994
intro 22995
mp 21387 2092 22996
intro 22997
gen 22998
mp 116 2092 22999
intro 23000
dne 23001
mp 16332 2092 23002
intro 23003
gen 23004
mp 116 2092 23005
intro 23006
dne 23007
intro 23008
intro 23009
gen 23010
gen 23011
gen 23012
mp 126 22937 23013
intro 23014
= 6194 1
spec 106 0 2092
= 6196 1
subst 23018 5 1 2092 6453
mp 23016 23017 23019
intro 23020
intro 23021
gen 23022
gen 23023
mp 111 23015 23024
intro 23025
= 19316 193
spec 100 51 2092
= 1 6
subst 23029 193 302 19335 22264
subst 19320 302 193 23030 19318
mp 23027 23028 23031
intro 23032
gen 23033
mp 103 23026 23034
intro 23035
spec 95 1 2092
spec 3 1 2092
mp 3 23037 23038
intro 23039
gen 23040
mp 98 23036 23041
intro 23042
= 19321 1
spec 90 0 2092
mp 23044 23045 19325
intro 23046
gen 23047
mp 93 23043 23048
intro 23049
* 69 193
* 17 221
= 23051 23052
imp 84 23053
all 23054
* 1 0
* 5 23056
= 1048 23057
ind 84
* 69 0
= 23060 1
* 17 0
= 23062 70
= 1 13076
mul0 1
law 23065
refl 23056
law 23067
subst 23064 23056 0 23066 23068
refl 13076
law 23070
subst 23063 0 23056 23069 23071
= 1 23062
mul0 5
law 23074
subst 23073 13076 0 23075 23071
subst 4152 13076 23057 23072 23076
mul0 59
law 23078
subst 23061 0 23057 23077 23079
mp 23058 23059 23080
* 419 6
= 23082 1
+ 82 69
+ 3815 419
= 23085 1
+ 83 69
+ 19990 419
= 23088 1
+ 59 5
* 17 23090
+ 69 17
* 112 23092
= 23093 324
= 1 21849
mulS 5 1
law 23096
refl 221
law 23098
subst 23095 221 23090 23097 23099
refl 23091
law 23101
subst 23094 23090 221 23100 23102
= 1 23093
* 112 890
+ 19990 324
= 23105 23106
spec 17628 59 17629
spec 23107 5 23108
subst 23104 23091 23087 23109 23102
subst 23089 23091 23052 23103 23110
= 23085 19078
refl 23084
law 23113
subst 23112 82 83 2092 23114
subst 23086 23087 23052 23111 23115
mulS 69 1
law 23117
subst 23083 23084 23052 23116 23118
intro 23119
gen 23120
mp 23055 23081 23121
gen 23122
gen 23123
mp 87 23050 23124
intro 23125
* 7572 5
= 23127 1
* 1 18
* 5 7572
= 23130 1
+ 10234 64
+ 9457 6624
= 23133 1
+ 70 64
+ 148 6624
= 23136 12988
spec 66 1 2092
spec 65 5 23138
refl 23135
law 23140
subst 23137 64 59 23139 23141
= 23133 21929
spec 65 17 23138
refl 23132
law 23145
subst 23143 10234 70 23144 23146
subst 23134 23135 77 23142 23147
* 5 113
+ 9457 59
= 23149 23150
spec 73 17 16890
spec 23151 5 23152
subst 23131 23132 77 23148 23153
* 7572 1
* 1 7572
= 23155 23156
spec 66 18 2092
spec 23157 1 23158
subst 23128 23129 77 23154 23159
gen 23160
gen 23161
gen 23162
mp 81 23126 23163
intro 23164
* 17 22054
+ 69 220
= 23166 23167
imp 72 23168
all 23169
* 5 19321
+ 59 13076
= 23171 23172
ind 72
* 17 6194
= 23175 1
= 69 1
+ 59 0
+ 69 0
= 23179 890
refl 23178
law 23181
subst 23180 0 13076 23076 23182
= 1 23179
add0 59
law 23185
subst 23184 23178 59 23186 23182
subst 23177 23178 23172 23183 23187
= 23175 70
refl 23171
law 23190
subst 23189 19321 1 19325 23191
subst 23176 59 23172 23188 23192
mp 23173 23174 23193
* 112 22069
= 23195 1
* 17 9
* 112 22067
= 23198 1
+ 68 17
* 112 18
+ 23201 112
= 23202 1
+ 71 17
+ 419 148
+ 23205 112
= 23206 1
+ 70 17
+ 69 23208
+ 148 112
+ 419 23210
= 23211 911
mulS 17 1
law 23213
subst 21769 220 23208 23214 21771
refl 23209
law 23216
subst 23212 23208 220 23215 23217
+ 23205 1
+ 419 12988
= 23219 23220
+ 2149 5
+ 23222 1
+ 2149 8
= 23223 23224
all 23225
spec 23 69 2092
spec 23226 70 23227
spec 23221 17 23228
subst 23207 23209 23167 23218 23229
= 23202 14699
refl 23200
law 23232
subst 23231 68 71 2092 23233
subst 23203 23204 23167 23230 23234
mulS 17 8
law 23236
subst 23199 23200 23167 23235 23237
= 23195 324
refl 23166
law 23240
subst 23239 22054 9 22072 23241
subst 23196 23197 23167 23238 23242
intro 23243
gen 23244
mp 23170 23194 23245
gen 23246
gen 23247
mp 75 23165 23248
intro 23249
= 221 20842
imp 65 23251
all 23252
= 23056 48
ind 65
= 13076 1
* 0 5
= 1 23257
spec 49 1 2092
refl 48
law 23260
subst 23258 48 0 23259 23261
subst 23256 0 48 23262 23066
mp 23254 23255 23263
= 21849 1
= 23092 1
+ 64 5
= 1 13872
spec 62 1 2092
spec 61 5 23269
refl 20842
law 23271
subst 23268 20842 23267 23270 23272
= 23092 42
refl 23090
law 23275
subst 23274 59 64 2092 23276
subst 23266 23267 20842 23273 23277
subst 23265 23090 20842 23278 23097
intro 23279
gen 23280
mp 23253 23264 23281
gen 23282
mp 67 23250 23283
intro 23284
* 6 193
+ 221 193
= 23286 23287
imp 61 23288
all 23289
+ 23056 0
= 20960 23291
ind 61
= 20964 1
+ 13076 0
= 1 23295
add0 23056
law 23297
refl 23291
law 23299
subst 23296 23291 23056 23298 23300
subst 4152 23056 23291 23301 23069
subst 23294 0 23291 23302 20968
mp 23292 23293 23303
* 168 6
= 23305 1
+ 267 168
= 23307 1
+ 60 6
+ 69 5
+ 23310 168
= 23311 1
+ 60 5
s 23313
+ 23310 17
s 23315
= 23316 1
+ 23090 1
s 23318
+ 23092 5
s 23320
= 23321 1
+ 23090 193
+ 23092 6
= 23324 22288
refl 23323
law 23326
subst 23325 23090 221 23100 23327
= 1 23324
addS 23090 1
law 23330
subst 23329 23323 23319 23331 23327
subst 23322 23323 23287 23328 23332
= 23316 193
+ 23310 1
+ 890 5
= 23335 23336
+ 516 1
+ 911 5
= 23338 23339
all 23340
spec 29 59 2092
spec 23341 1 23342
spec 23337 5 23343
refl 23314
law 23345
subst 23334 23313 23318 23344 23346
subst 23317 23319 23287 23333 23347
addS 60 5
law 23349
subst 23312 23314 23287 23348 23350
= 23307 22292
subst 23352 58 60 2092 21084
subst 23308 23309 23287 23351 23353
mulS 6 1
law 23355
subst 23306 21082 23287 23354 23356
intro 23357
gen 23358
mp 23290 23304 23359
gen 23360
mp 63 23285 23361
intro 23362
* 51 193
= 23364 193
imp 56 23365
all 23366
* 51 0
= 23368 0
ind 56
mul0 51
law 23371
mp 23369 23370 23372
* 51 6
= 23374 1
+ 55 51
+ 233 51
= 23377 1
+ 55 0
s 23379
+ 233 0
s 23381
= 23382 1
s 55
= 234 193
refl 23384
law 23386
subst 23385 55 1 2092 23387
= 23382 193
add0 55
law 23390
refl 23380
law 23392
subst 23389 23379 55 23391 23393
subst 23383 23384 193 23388 23394
addS 55 0
law 23396
subst 23378 23380 193 23395 23397
mulS 51 1
law 23399
subst 23375 23376 193 23398 23400
intro 23401
gen 23402
mp 23367 23373 23403
mp 57 23363 23404
intro 23405
= 6458 1
+ 23056 1
+ 13076 5
= 23409 1
= 23409 13
refl 23408
law 23412
subst 23411 23056 0 23066 23413
subst 23410 2 1 23038 23414
mulS 1 0
law 23416
subst 23407 23408 1 23415 23417
gen 23418
mp 54 23406 23419
intro 23420
* 0 193
= 23422 0
imp 49 23423
all 23424
* 0 0
= 23426 0
ind 49
mul0 0
law 23429
mp 23427 23428 23430
* 0 6
= 23432 1
+ 48 0
+ 23257 0
= 23435 1
add0 48
law 23437
subst 23436 48 0 2092 23438
mulS 0 1
law 23440
subst 23433 23434 0 23439 23441
intro 23442
gen 23443
mp 23425 23431 23444
mp 50 23421 23445
intro 23446
= 113 25
imp 23448 5100
= 128 8
imp 23450 21782
all 23451
spec 40 17 2092
spec 23452 5 23453
spec 23449 1 23454
= 135 1
= 22345 1
spec 14 5 19317
subst 23457 13 8 23458 2092
subst 23456 42 8 23459 22381
mp 36 23455 23460
intro 23461
gen 23462
gen 23463
gen 23464
mp 47 23447 23465
intro 23466
+ 17 193
= 23468 22054
imp 23469 37
imp 38 23470
all 23471
= 6194 19321
imp 23473 104
ind 38
subst 23018 19321 1 19325 2092
subst 5826 6194 1 23476 22304
intro 23477
mp 23474 23475 23478
= 22340 9
inj 25 8
law 23481
+ 112 6
= 23483 1
subst 23484 22054 9 22072 2092
= 1 23483
addS 17 1
law 23487
refl 23468
law 23489
subst 23486 23468 22340 23488 23490
subst 22343 23468 9 23485 23491
mp 23480 23482 23492
mp 36 2092 23493
intro 23494
intro 23495
gen 23496
mp 23472 23479 23497
gen 23498
gen 23499
mp 41 23467 23500
intro 23501
+ 112 18
= 23503 1
+ 7572 5
= 23505 1
+ 16800 1
+ 17 112
+ 23508 1
= 23509 17489
spec 16750 17 16751
spec 23510 1 23511
= 23505 13
spec 14700 5 14701
refl 19
law 23515
subst 23513 18 16800 23514 23516
subst 23506 23507 31 23512 23517
= 1 23505
+ 7572 1
= 23520 17488
spec 8962 5 8963
spec 23521 1 23522
subst 23519 19 20 23523 23516
subst 23504 19 31 23518 23524
gen 23525
gen 23526
gen 23527
mp 35 23502 23528
intro 23529
+ 17 13
+ 135 17
= 1 23532
spec 8962 1 8963
spec 16749 5 23534
refl 26
law 23536
subst 23533 26 23531 23535 23537
= 23503 113
refl 20
law 23540
subst 23539 8 13 17030 23541
subst 23504 23531 26 23538 23542
subst 23506 20 26 23543 23523
gen 23544
gen 23545
gen 23546
mp 30 23530 23547
intro 23548
+ 18 193
+ 17 22054
= 23550 23551
imp 21 23552
all 23553
+ 8 0
+ 5 19321
= 23555 23556
ind 21
+ 18 0
= 23559 1
= 18 25
= 1 6194
refl 19321
law 23563
subst 23562 19321 1 19325 23564
subst 23561 1 19321 23565 6000
add0 8
law 23567
subst 23560 8 23556 23566 23568
mp 23557 23558 23569
+ 7572 6
= 23571 1
s 19
s 23505
= 23574 1
s 20
s 23503
= 23577 1
+ 17 9
+ 112 22067
= 23580 113
refl 23579
law 23582
subst 23581 9 22054 22075 23583
= 1 23580
addS 17 8
law 23586
subst 23585 23579 23576 23587 23583
subst 23578 23579 23551 23584 23588
= 23574 193
refl 23573
law 23591
subst 23590 19 20 2092 23592
subst 23575 23576 23551 23589 23593
addS 18 1
law 23595
subst 23572 23573 23551 23594 23596
intro 23597
gen 23598
mp 23554 23570 23599
gen 23600
gen 23601
mp 24 23549 23602
intro 23603
= 22054 19263
imp 14 23605
all 23606
= 19321 2
ind 14
= 1 12553
refl 2
law 23611
subst 23610 2 1 23038 23612
subst 23016 1 2 23613 19325
mp 23608 23609 23614
s 13
= 1 19266
spec 11 1 2092
spec 10 5 23618
subst 23617 19263 23616 23619 19337
= 22067 193
refl 9
law 23622
subst 23621 8 13 2092 23623
subst 22068 23616 19263 23620 23624
subst 22300 9 19263 23625 22072
intro 23626
gen 23627
mp 23607 23615 23628
gen 23629
mp 16 23604 23630
intro 23631
+ 6 193
s 22054
= 23633 23634
imp 10 23635
all 23636
+ 193 0
= 23638 19322
ind 10
+ 6 0
= 23641 1
subst 22242 1 19321 23565 22264
add0 193
law 23644
subst 23642 193 19322 23643 23645
mp 23639 23640 23646
+ 168 6
= 23648 1
s 7
s 19269
= 23651 1
s 9
s 22067
= 23654 193
refl 23653
law 23656
subst 23655 9 22054 22075 23657
= 23651 193
refl 23650
law 23660
subst 23659 7 9 2092 23661
subst 23652 23653 23634 23658 23662
addS 6 1
law 23664
subst 23649 23650 23634 23663 23665
intro 23666
gen 23667
mp 23637 23647 23668
gen 23669
mp 12 23632 23670
intro 23671
+ 0 193
= 23673 193
imp 3 23674
all 23675
+ 0 0
= 23677 0
ind 3
mp 23678 23679 6096
+ 0 6
= 23681 1
s 2
s 12553
= 23684 193
refl 23683
law 23686
subst 23685 2 1 2092 23687
addS 0 1
law 23689
subst 23682 23683 193 23688 23690
intro 23691
gen 23692
mp 23676 23680 23693
mp 4 23672 23694"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 11
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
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
    (link Peanis.Theory.pa target part7.rest 11 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n4)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n12))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n7 = 0) → (n8 = 0)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n7) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n7) → False)) → False) → ((((n7 * n8) + n11) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = n4) → False)) → False) → (n9 = 0)) → ((((∀ n11 : Nat, (((n4 + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n4 + n11) = n3) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n3) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n3) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n4) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n4) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n9) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n4) * n1))) + n10)) → False)) → False) → False)) → False) → ((n5 = ((n8 * n9) * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n6)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n4))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n12))) + n7)))))))) ∧ ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n7)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n7)) ∧ (((n7 * n8) + n11) = n6))))) ∧ ((((∃ n11 : Nat, (((Nat.succ n3) + n11) = n4)) → (n9 = 0)) ∧ ((∃ n11 : Nat, ((n4 + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n4 + n11) = n3) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n3)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n3) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n4)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n4) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n9) = n12))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n4) * n1))) + n10)))) ∧ (n5 = ((n8 * n9) * n10)))))))))))))))))) :=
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
