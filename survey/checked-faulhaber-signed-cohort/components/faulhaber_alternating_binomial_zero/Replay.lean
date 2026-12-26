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
v n5
s 22
+ 23 2
v n6
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n7
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
v n3
s 53
v n4
* 54 55
s 56
= 52 57
imp 58 8
all 59
imp 60 8
* 2 57
+ 62 12
= 22 63
imp 64 8
all 65
imp 66 8
imp 67 8
imp 61 68
imp 69 8
v n11
s 71
s 72
+ 73 2
= 74 55
imp 75 8
all 76
imp 77 8
= 2 0
imp 78 79
+ 55 2
= 81 72
imp 82 8
all 83
imp 84 8
+ 45 53
v n14
s 87
= 86 88
s 1
+ 90 2
= 91 6
imp 92 8
all 93
imp 94 8
+ 13 1
= 12 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 95 101
imp 102 8
v n19
s 104
= 52 105
imp 106 8
all 107
imp 108 8
* 51 53
s 110
= 44 111
imp 112 8
all 113
imp 114 8
* 2 111
+ 116 4
= 55 117
imp 118 8
all 119
imp 120 8
imp 121 8
imp 115 122
imp 123 8
* 51 4
s 125
+ 126 2
s 51
* 128 53
s 129
= 127 130
imp 131 8
all 132
imp 133 8
* 2 130
+ 135 125
= 55 136
imp 137 8
all 138
imp 139 8
imp 140 8
imp 134 141
imp 142 8
imp 124 143
imp 109 144
all 145
all 146
v n17
s 148
s 149
* 150 4
s 151
= 24 152
imp 153 8
all 154
imp 155 8
* 2 152
+ 157 22
= 12 158
imp 159 8
all 160
imp 161 8
imp 162 8
imp 156 163
imp 164 8
imp 165 8
imp 147 166
imp 167 8
imp 168 8
imp 103 169
imp 170 8
imp 171 8
all 172
imp 173 8
imp 174 8
all 175
imp 176 8
v n12
= 52 178
imp 179 8
all 180
imp 181 8
imp 182 144
all 183
all 184
s 55
+ 186 2
v n10
s 188
* 189 4
s 190
= 187 191
imp 192 8
all 193
imp 194 8
* 2 191
+ 196 55
= 12 197
imp 198 8
all 199
imp 200 8
imp 201 8
imp 195 202
imp 203 8
imp 204 8
imp 185 205
imp 206 8
imp 207 8
imp 103 208
imp 209 8
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
v n8
= 52 217
imp 218 8
all 219
imp 220 8
imp 221 144
all 222
all 223
+ 54 2
* 26 4
s 226
= 225 227
imp 228 8
all 229
imp 230 8
* 2 227
+ 232 53
= 12 233
imp 234 8
all 235
imp 236 8
imp 237 8
imp 231 238
imp 239 8
imp 240 8
imp 224 241
imp 242 8
imp 243 8
imp 103 244
imp 245 8
imp 246 8
all 247
imp 248 8
imp 249 8
all 250
imp 251 8
* 4 2
* 253 55
= 254 12
imp 255 8
imp 252 256
imp 257 8
imp 258 8
imp 216 259
imp 260 8
imp 261 8
imp 177 262
imp 263 8
imp 264 8
imp 89 265
imp 266 8
imp 267 8
all 268
imp 269 8
imp 270 8
all 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 85 279
imp 280 8
imp 80 281
imp 282 8
+ 2 2
= 55 284
imp 285 8
all 286
imp 287 8
= 4 2
imp 288 289
imp 288 8
= 4 0
imp 291 292
imp 293 8
imp 290 294
imp 295 8
imp 296 8
imp 283 297
imp 298 8
imp 299 8
all 300
imp 301 8
+ 12 4
s 303
+ 304 2
s 54
* 306 55
s 307
= 305 308
imp 309 8
all 310
imp 311 8
* 2 308
+ 313 303
= 22 314
imp 315 8
all 316
imp 317 8
imp 318 8
imp 312 319
imp 320 8
imp 321 8
imp 302 322
imp 323 8
imp 324 8
imp 70 325
imp 326 8
imp 327 8
all 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 50 333
all 334
imp 335 8
imp 42 336
imp 337 8
imp 338 8
imp 21 339
imp 340 8
imp 341 8
all 342
imp 343 8
imp 344 8
all 345
imp 346 8
= 187 29
imp 348 8
all 349
imp 350 8
+ 34 55
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 351 357
imp 358 8
+ 72 2
= 360 55
imp 361 8
all 362
imp 363 8
imp 364 79
= 81 71
imp 366 8
all 367
imp 368 8
= 86 87
= 52 104
imp 371 8
all 372
imp 373 8
imp 374 144
all 375
all 376
* 149 4
s 378
= 24 379
imp 380 8
all 381
imp 382 8
* 2 379
+ 384 22
= 12 385
imp 386 8
all 387
imp 388 8
imp 389 8
imp 383 390
imp 391 8
imp 392 8
imp 377 393
imp 394 8
imp 395 8
imp 103 396
imp 397 8
imp 398 8
all 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 262
imp 405 8
imp 406 8
imp 370 407
imp 408 8
imp 409 8
all 410
imp 411 8
imp 412 8
all 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 369 421
imp 422 8
imp 365 423
imp 424 8
imp 425 297
imp 426 8
imp 427 8
all 428
imp 429 8
imp 430 322
imp 431 8
imp 432 8
imp 70 433
imp 434 8
imp 435 8
all 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 50 441
all 442
imp 443 8
imp 359 444
imp 445 8
imp 446 8
imp 21 447
imp 448 8
imp 449 8
all 450
imp 451 8
imp 452 8
all 453
imp 454 8
= 44 45
imp 456 8
all 457
imp 458 8
imp 291 289
imp 288 292
imp 461 8
imp 460 462
imp 463 8
imp 464 8
imp 425 465
imp 466 8
imp 467 8
all 468
imp 469 8
imp 470 322
imp 471 8
imp 472 8
imp 70 473
imp 474 8
imp 475 8
all 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 459 481
all 482
imp 483 8
imp 240 484
imp 485 8
imp 486 8
imp 21 487
imp 488 8
imp 489 8
all 490
imp 491 8
imp 492 8
all 493
imp 494 8
+ 4 2
= 12 496
imp 495 497
imp 455 498
imp 347 499
all 500
all 501
all 502
all 503
all 504
imp 283 465
imp 506 8
imp 507 8
all 508
imp 509 8
imp 510 322
imp 511 8
imp 512 8
imp 70 513
imp 514 8
imp 515 8
all 516
imp 517 8
imp 518 8
all 519
imp 520 8
imp 50 521
all 522
imp 523 8
imp 42 524
imp 525 8
imp 526 8
imp 21 527
imp 528 8
imp 529 8
all 530
imp 531 8
imp 532 8
all 533
imp 534 8
imp 50 481
all 536
imp 537 8
imp 359 538
imp 539 8
imp 540 8
imp 21 541
imp 542 8
imp 543 8
all 544
imp 545 8
imp 546 8
all 547
imp 548 8
imp 459 441
all 550
imp 551 8
imp 240 552
imp 553 8
imp 554 8
imp 21 555
imp 556 8
imp 557 8
all 558
imp 559 8
imp 560 8
all 561
imp 562 8
imp 563 497
imp 549 564
imp 535 565
all 566
all 567
all 568
all 569
all 570
s 23
s 572
* 573 4
s 574
= 187 575
imp 576 8
all 577
imp 578 8
* 2 575
+ 580 55
= 12 581
imp 582 8
all 583
imp 584 8
imp 585 8
imp 579 586
imp 587 8
= 44 27
imp 589 8
all 590
imp 591 8
v n9
s 593
s 594
+ 595 2
= 596 55
imp 597 8
all 598
imp 599 8
imp 600 79
= 81 594
imp 602 8
all 603
imp 604 8
s 178
= 86 606
= 52 149
imp 608 8
all 609
imp 610 8
imp 611 144
all 612
all 613
v n15
s 615
s 616
* 617 4
s 618
= 24 619
imp 620 8
all 621
imp 622 8
* 2 619
+ 624 22
= 12 625
imp 626 8
all 627
imp 628 8
imp 629 8
imp 623 630
imp 631 8
imp 632 8
imp 614 633
imp 634 8
imp 635 8
imp 103 636
imp 637 8
imp 638 8
all 639
imp 640 8
imp 641 8
all 642
imp 643 8
imp 644 262
imp 645 8
imp 646 8
imp 607 647
imp 648 8
imp 649 8
all 650
imp 651 8
imp 652 8
all 653
imp 654 8
imp 655 8
all 656
imp 657 8
imp 658 8
all 659
imp 660 8
imp 605 661
imp 662 8
imp 601 663
imp 664 8
imp 665 297
imp 666 8
imp 667 8
all 668
imp 669 8
imp 670 322
imp 671 8
imp 672 8
imp 70 673
imp 674 8
imp 675 8
all 676
imp 677 8
imp 678 8
all 679
imp 680 8
imp 592 681
all 682
imp 683 8
imp 588 684
imp 685 8
imp 686 8
imp 21 687
imp 688 8
imp 689 8
all 690
imp 691 8
imp 692 8
all 693
imp 694 8
= 225 575
imp 696 8
all 697
imp 698 8
+ 580 53
= 12 700
imp 701 8
all 702
imp 703 8
imp 704 8
imp 699 705
imp 706 8
imp 665 465
imp 708 8
imp 709 8
all 710
imp 711 8
imp 712 322
imp 713 8
imp 714 8
imp 70 715
imp 716 8
imp 717 8
all 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 592 723
all 724
imp 725 8
imp 707 726
imp 727 8
imp 728 8
imp 21 729
imp 730 8
imp 731 8
all 732
imp 733 8
imp 734 8
all 735
imp 736 8
imp 737 289
imp 695 738
all 739
all 740
all 741
imp 571 742
imp 505 743"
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
v n7
s 273
+ 274 1
= 275 127
imp 276 89
all 277
imp 278 89
imp 279 191
= 128 273
imp 281 89
all 282
imp 283 89
+ 273 112
v n10
= 285 286
s 51
+ 288 1
= 289 238
imp 290 89
all 291
imp 292 89
+ 243 51
= 17 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
v n15
= 169 302
imp 303 89
all 304
imp 305 89
* 168 112
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 5
= 127 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 168 5
s 322
+ 323 1
s 168
* 325 112
s 326
= 324 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 322
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
imp 321 340
imp 306 341
all 342
all 343
s 263
+ 345 1
v n13
s 347
* 348 5
s 349
= 346 350
imp 351 89
all 352
imp 353 89
* 1 350
+ 355 263
= 17 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 363 89
imp 344 364
imp 365 89
imp 366 89
imp 301 367
imp 368 89
imp 369 89
all 370
imp 371 89
imp 372 89
all 373
imp 374 89
v n12
= 169 376
imp 377 89
all 378
imp 379 89
imp 380 341
all 381
all 382
s 127
+ 384 1
s 286
* 386 5
s 387
= 385 388
imp 389 89
all 390
imp 391 89
* 1 388
+ 393 127
= 17 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 401 89
imp 383 402
imp 403 89
imp 404 89
imp 301 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
v n8
= 169 414
imp 415 89
all 416
imp 417 89
imp 418 341
all 419
all 420
+ 256 1
v n6
s 423
* 424 5
s 425
= 422 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 112
= 17 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
imp 439 89
imp 421 440
imp 441 89
imp 442 89
imp 301 443
imp 444 89
imp 445 89
all 446
imp 447 89
imp 448 89
all 449
imp 450 89
* 59 127
= 452 17
imp 453 89
imp 451 454
imp 455 89
imp 456 89
imp 413 457
imp 458 89
imp 459 89
imp 375 460
imp 461 89
imp 462 89
imp 287 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 284 477
imp 478 89
imp 280 479
imp 480 89
+ 1 1
= 127 482
imp 483 89
all 484
imp 485 89
imp 486 104
imp 486 89
= 5 0
imp 488 489
imp 490 89
imp 487 491
imp 492 89
imp 493 89
imp 481 494
imp 495 89
imp 496 89
all 497
imp 498 89
s 18
+ 500 1
s 256
* 502 127
s 503
= 501 504
imp 505 89
all 506
imp 507 89
* 1 504
+ 509 18
= 263 510
imp 511 89
all 512
imp 513 89
imp 514 89
imp 508 515
imp 516 89
imp 517 89
imp 499 518
imp 519 89
imp 520 89
imp 272 521
imp 522 89
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 255 529
all 530
imp 531 89
imp 251 532
imp 533 89
imp 534 89
imp 251 535
imp 536 89
imp 537 89
all 538
imp 539 89
imp 540 89
all 541
imp 542 89
all 543
= 0 0
imp 186 545
+ 127 112
= 547 263
= 169 286
imp 549 89
all 550
imp 551 89
imp 552 341
all 553
all 554
s 414
* 556 5
s 557
= 346 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 263
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
imp 571 89
imp 555 572
imp 573 89
imp 574 89
imp 301 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
v n9
= 169 584
imp 585 89
all 586
imp 587 89
imp 588 341
all 589
all 590
* 274 5
s 592
= 385 593
imp 594 89
all 595
imp 596 89
* 1 593
+ 598 127
= 17 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 597 604
imp 605 89
imp 606 89
imp 591 607
imp 608 89
imp 609 89
imp 301 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 615 89
all 616
imp 617 89
* 59 0
= 619 17
imp 620 89
imp 451 621
imp 622 89
imp 623 89
imp 618 624
imp 625 89
imp 626 89
imp 583 627
imp 628 89
imp 629 89
imp 548 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 204 644
imp 645 89
imp 546 646
imp 647 89
imp 186 648
all 649
all 650
= 169 0
imp 652 89
all 653
imp 654 89
imp 655 341
all 656
all 657
imp 301 89
imp 658 659
imp 660 89
imp 661 89
imp 301 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 667 89
all 668
imp 669 89
= 231 17
imp 671 89
all 672
imp 673 89
= 231 5
imp 675 89
all 676
imp 677 89
= 231 69
imp 679 89
all 680
imp 681 89
imp 678 682
imp 674 683
all 684
all 685
* 112 1
= 687 17
imp 688 89
all 689
imp 690 89
= 687 69
imp 692 89
all 693
imp 694 89
imp 691 695
all 696
all 697
all 698
imp 173 108
all 700
all 701
= 25 69
imp 703 89
all 704
imp 705 89
imp 678 706
all 707
all 708
= 8 112
imp 710 89
all 711
imp 712 89
= 59 17
imp 714 89
all 715
imp 716 89
imp 713 717
imp 678 718
all 719
imp 121 89
imp 720 721
imp 722 89
imp 723 89
imp 678 724
imp 725 89
imp 726 89
all 727
imp 728 89
all 729
all 730
= 7 256
imp 732 89
all 733
imp 734 89
* 256 1
+ 736 5
= 737 17
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
imp 744 89
all 745
imp 746 89
all 747
all 748
* 308 1
+ 750 5
= 751 127
imp 752 89
all 753
imp 754 89
imp 755 89
imp 312 756
imp 757 89
imp 758 321
all 759
all 760
all 761
all 762
imp 321 89
all 764
imp 765 89
all 766
all 767
all 768
imp 678 197
all 770
* 5 5
* 5 772
s 773
= 58 774
imp 775 89
all 776
imp 777 89
imp 678 778
all 779
* 112 17
* 781 59
* 148 70
= 782 783
all 784
all 785
all 786
all 787
= 231 127
imp 789 89
all 790
imp 791 89
= 8 127
imp 793 89
all 794
imp 795 89
= 59 263
imp 797 89
all 798
imp 799 89
imp 796 800
imp 678 801
all 802
= 25 112
imp 804 89
all 805
imp 806 89
= 7 17
imp 808 89
all 809
imp 810 89
* 168 263
s 812
* 813 5
* 256 263
s 815
* 816 1
s 817
= 814 818
imp 819 89
all 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 811 825
imp 807 826
imp 803 827
imp 792 828
all 829
all 830
all 831
all 832
s 70
* 5 834
+ 835 1
* 17 836
s 837
s 69
* 839 834
= 838 840
all 841
all 842
all 843
= 59 112
imp 845 89
all 846
imp 847 89
imp 204 848
imp 678 849
all 850
= 7 112
imp 852 89
all 853
imp 854 89
* 6 127
s 856
* 857 1
* 258 17
s 859
= 858 860
imp 861 89
all 862
imp 863 89
imp 855 864
all 865
imp 866 89
all 867
imp 868 89
imp 851 869
imp 674 870
all 871
all 872
s 736
+ 781 5
* 874 875
+ 17 876
* 1 875
+ 878 17
* 879 256
+ 880 5
= 877 881
all 882
all 883
all 884
all 885
* 258 1
= 887 5
imp 888 89
all 889
imp 890 89
+ 263 5
= 892 265
imp 893 89
all 894
imp 895 89
imp 896 89
imp 262 897
imp 898 89
imp 891 899
imp 272 900
all 901
all 902
all 903
all 904
all 905
= 231 112
imp 907 89
all 908
imp 909 89
= 59 127
imp 911 89
all 912
imp 913 89
imp 713 914
imp 678 915
all 916
= 5 265
imp 918 89
all 919
imp 920 89
imp 921 89
imp 262 922
imp 923 89
= 169 263
imp 925 89
all 926
imp 927 89
* 168 423
s 929
= 7 930
imp 931 89
all 932
imp 933 89
* 1 930
+ 935 5
= 273 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 934 941
imp 942 89
= 112 936
imp 944 89
all 945
imp 946 89
imp 947 89
imp 934 948
imp 949 89
imp 943 950
imp 928 951
all 952
all 953
imp 954 89
imp 924 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 713 960
imp 917 961
imp 910 962
all 963
all 964
all 965
all 966
imp 321 796
all 968
all 969
all 970
all 971
imp 200 811
all 973
all 974
= 385 345
imp 976 89
all 977
imp 978 89
* 384 5
+ 980 112
= 981 263
* 384 1
+ 983 17
= 984 263
imp 985 204
imp 982 986
imp 979 987
all 988
all 989
all 990
all 991
all 992
all 993
= 169 256
imp 995 89
all 996
imp 997 89
+ 736 17
= 999 127
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
= 737 127
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 735 1011
imp 1012 89
imp 1013 104
imp 1006 1014
all 1015
all 1016
all 1017
all 1018
imp 321 758
all 1020
all 1021
all 1022
all 1023
= 7 258
imp 1025 89
all 1026
imp 1027 89
+ 264 5
= 263 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 1036 104
imp 272 1037
all 1038
all 1039
all 1040
all 1041
all 1042
= 128 5
imp 1044 89
all 1045
imp 1046 89
* 168 127
s 1048
= 7 1049
imp 1050 89
all 1051
imp 1052 89
* 1 1049
+ 1054 5
= 112 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1053 1060
imp 1061 89
imp 943 1062
imp 928 1063
all 1064
all 1065
imp 1066 89
all 1067
imp 1068 89
imp 1047 1069
imp 720 1070
imp 678 1071
all 1072
all 1073
all 1074
all 1075
s 980
= 422 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 112
= 17 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
= 169 423
imp 1091 89
all 1092
imp 1093 89
* 168 273
s 1095
= 7 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 5
= 414 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
imp 1109 321
imp 1094 1110
all 1111
all 1112
imp 1113 89
imp 1090 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
all 1122
all 1123
all 1124
all 1125
* 168 414
s 1127
= 7 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 5
= 584 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
imp 1141 943
imp 928 1142
all 1143
all 1144
= 169 112
imp 1146 89
all 1147
imp 1148 89
= 263 1055
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1053 1154
imp 1155 89
imp 1156 943
imp 1149 1157
imp 1145 1158
all 1159
all 1160
all 1161
all 1162
all 1163
all 1164
all 1165
imp 1094 341
all 1167
all 1168
imp 1090 89
imp 1169 1170
imp 1171 89
imp 1172 89
imp 301 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
= 169 424
imp 1182 89
all 1183
imp 1184 89
imp 1185 341
all 1186
all 1187
* 384 112
s 1189
+ 1190 1
s 384
* 1192 5
s 1193
= 1191 1194
imp 1195 89
all 1196
imp 1197 89
* 1 1194
+ 1199 1189
= 17 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 1198 1205
imp 1206 89
imp 1207 89
imp 1188 1208
imp 1209 89
imp 1210 89
imp 301 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1181 1219
all 1220
all 1221
imp 1181 89
all 1223
imp 1224 89
all 1225
+ 263 112
= 1227 423
v n11
= 169 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 341
all 1234
all 1235
s 584
* 1237 5
s 1238
= 346 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 263
= 17 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
imp 1252 89
imp 1236 1253
imp 1254 89
imp 1255 89
imp 301 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 385 558
imp 1265 89
all 1266
imp 1267 89
+ 563 127
= 17 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1268 1274
imp 1275 89
imp 1276 89
imp 555 1277
imp 1278 89
imp 1279 89
imp 301 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
= 275 423
imp 1289 89
all 1290
imp 1291 89
= 127 0
imp 1292 1293
+ 423 1
= 1295 273
imp 1296 89
all 1297
imp 1298 89
+ 584 112
= 1300 286
v n14
= 169 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 341
all 1307
all 1308
s 376
* 1310 5
s 1311
= 385 1312
imp 1313 89
all 1314
imp 1315 89
* 1 1312
+ 1317 127
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1316 1323
imp 1324 89
imp 1325 89
imp 1309 1326
imp 1327 89
imp 1328 89
imp 301 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
* 59 414
= 1338 17
imp 1339 89
imp 451 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 89
imp 375 1346
imp 1347 89
imp 1348 89
imp 1301 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1299 1363
imp 1364 89
imp 1294 1365
imp 1366 89
imp 453 1367
imp 451 1368
imp 1288 1369
imp 1264 1370
imp 1228 1371
all 1372
all 1373
all 1374
all 1375
all 1376
all 1377
all 1378
= 51 0
imp 255 1380
+ 0 112
= 1382 127
= 346 593
imp 1384 89
all 1385
imp 1386 89
+ 598 263
= 17 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1387 1393
imp 1394 89
imp 1395 89
imp 591 1396
imp 1397 89
imp 1398 89
imp 301 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
= 385 238
imp 1408 89
all 1409
imp 1410 89
+ 243 127
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1411 1417
imp 1418 89
imp 1419 89
imp 658 1420
imp 1421 89
imp 1422 89
imp 301 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
* 59 51
= 1432 17
imp 1433 89
imp 451 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 1439 89
imp 1407 1440
imp 1441 89
imp 1442 89
imp 1383 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 97 1457
imp 1458 89
imp 1381 1459
imp 1460 89
all 1461
imp 186 89
imp 1463 204
all 1464
all 1465
= 422 238
imp 1467 89
all 1468
imp 1469 89
+ 243 112
= 17 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1470 1476
imp 1477 89
imp 1478 89
imp 658 1479
imp 1480 89
imp 1481 89
imp 301 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
= 1 51
imp 1490 1491
all 1492
= 422 1194
imp 1494 89
all 1495
imp 1496 89
+ 1199 112
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 1505 89
imp 1188 1506
imp 1507 89
imp 1508 89
imp 301 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
= 169 273
imp 1518 89
all 1519
imp 1520 89
imp 1521 341
all 1522
all 1523
* 345 5
s 1525
= 422 1526
imp 1527 89
all 1528
imp 1529 89
* 1 1526
+ 1531 112
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1530 1537
imp 1538 89
imp 1539 89
imp 1524 1540
imp 1541 89
imp 1542 89
imp 301 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
* 168 1
= 5 1552
imp 1553 89
imp 1551 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1517 1559
all 1560
all 1561
= 385 1526
imp 1563 89
all 1564
imp 1565 89
+ 1531 127
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 1574 89
imp 1524 1575
imp 1576 89
imp 1577 89
imp 301 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1551 104
imp 1586 1587
all 1588
all 1589
all 1590
imp 451 453
imp 1288 1592
imp 1264 1593
imp 1228 1594
imp 1367 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
+ 256 17
= 1604 127
= 346 127
imp 1606 89
all 1607
imp 1608 89
imp 1609 489
= 128 263
imp 1611 89
all 1612
imp 1613 89
= 285 414
= 169 347
imp 1616 89
all 1617
imp 1618 89
imp 1619 341
all 1620
all 1621
s 1229
* 1623 5
s 1624
= 346 1625
imp 1626 89
all 1627
imp 1628 89
* 1 1625
+ 1630 263
= 17 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1629 1636
imp 1637 89
imp 1638 89
imp 1622 1639
imp 1640 89
imp 1641 89
imp 301 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
* 59 263
= 1651 17
imp 1652 89
imp 451 1653
imp 1654 89
imp 1655 89
imp 413 1656
imp 1657 89
imp 1658 89
imp 1650 1659
imp 1660 89
imp 1661 89
imp 1615 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1614 1676
imp 1677 89
imp 1610 1678
imp 1679 89
= 346 384
imp 1681 89
all 1682
imp 1683 89
imp 1684 191
= 385 263
imp 1686 89
all 1687
imp 1688 89
+ 274 112
= 1690 414
= 169 1310
imp 1692 89
all 1693
imp 1694 89
imp 1695 341
all 1696
all 1697
s 386
* 1699 5
s 1700
= 385 1701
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
imp 301 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 457
imp 1727 89
imp 1728 89
imp 1650 1729
imp 1730 89
imp 1731 89
imp 1691 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1689 1746
imp 1747 89
imp 1685 1748
imp 1749 89
s 345
+ 1751 1
= 1752 384
imp 1753 89
all 1754
imp 1755 89
imp 1756 216
= 1690 556
= 169 348
imp 1759 89
all 1760
imp 1761 89
imp 1762 341
all 1763
all 1764
s 1623
* 1766 5
s 1767
= 346 1768
imp 1769 89
all 1770
imp 1771 89
* 1 1768
+ 1773 263
= 17 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1772 1779
imp 1780 89
imp 1781 89
imp 1765 1782
imp 1783 89
imp 1784 89
imp 301 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
+ 263 127
* 59 1794
= 1795 17
imp 1796 89
imp 451 1797
imp 1798 89
imp 1799 89
imp 1726 1800
imp 1801 89
imp 1802 89
imp 1793 1803
imp 1804 89
imp 1805 89
imp 1758 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 979 1820
imp 1821 89
imp 1757 1822
imp 1823 89
imp 1750 1824
imp 1680 1825
imp 1605 1826
all 1827
all 1828
all 1829
all 1830
all 1831
imp 1181 678
all 1833
all 1834
= 422 17
imp 1836 89
all 1837
imp 1838 89
imp 1839 191
imp 1288 457
imp 1841 89
imp 1842 89
imp 1264 1843
imp 1844 89
imp 1845 89
imp 1228 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 807 1860
imp 1861 89
imp 1840 1862
imp 1863 89
imp 1864 191
imp 1839 1865
all 1866
all 1867
all 1868
= 385 112
imp 1870 89
all 1871
imp 1872 89
imp 1873 489
= 113 127
imp 1875 89
all 1876
imp 1877 89
+ 423 112
= 1879 273
= 346 388
imp 1881 89
all 1882
imp 1883 89
+ 393 263
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 1892 89
imp 383 1893
imp 1894 89
imp 1895 89
imp 301 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
= 385 1239
imp 1905 89
all 1906
imp 1907 89
+ 1244 127
= 17 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 1916 89
imp 1236 1917
imp 1918 89
imp 1919 89
imp 301 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 1656
imp 1929 89
imp 1930 89
imp 1904 1931
imp 1932 89
imp 1933 89
imp 1880 1934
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
imp 1945 89
all 1946
imp 1947 89
imp 1878 1948
imp 1949 89
imp 1874 1950
imp 1951 89
imp 1873 191
imp 1928 457
imp 1954 89
imp 1955 89
imp 1904 1956
imp 1957 89
imp 1958 89
imp 1880 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1878 1973
imp 1974 89
imp 1953 1975
imp 1976 89
imp 1977 104
imp 1952 1978
all 1979
all 1980
all 1981
all 1982
imp 180 1380
= 547 127
imp 618 1437
imp 1986 89
imp 1987 89
imp 1407 1988
imp 1989 89
imp 1990 89
imp 1985 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 92 2005
imp 2006 89
imp 1984 2007
imp 2008 89
all 2009
= 385 256
imp 2011 89
all 2012
imp 2013 89
imp 2014 191
= 422 127
imp 2016 89
all 2017
imp 2018 89
+ 424 112
= 2020 273
= 169 1623
imp 2022 89
all 2023
imp 2024 89
imp 2025 341
all 2026
all 2027
s 1237
* 2029 5
s 2030
= 385 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 127
= 17 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
imp 2044 89
imp 2028 2045
imp 2046 89
imp 2047 89
imp 301 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 457
imp 2057 89
imp 2058 89
imp 1904 2059
imp 2060 89
imp 2061 89
imp 2021 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2019 2076
imp 2077 89
imp 2015 2078
imp 2079 89
+ 1192 1
= 2081 256
imp 2082 89
all 2083
imp 2084 89
imp 2085 216
= 422 384
imp 2087 89
all 2088
imp 2089 89
= 2020 274
= 346 1701
imp 2092 89
all 2093
imp 2094 89
+ 1706 263
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 1698 2104
imp 2105 89
imp 2106 89
imp 301 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2056 1800
imp 2116 89
imp 2117 89
imp 2115 2118
imp 2119 89
imp 2120 89
imp 2091 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2090 2135
imp 2136 89
imp 2086 2137
imp 2138 89
imp 2080 2139
imp 1952 2140
all 2141
all 2142
all 2143
all 2144
imp 1864 89
all 2146
imp 2147 89
all 2148
all 2149
= 112 482
imp 2151 89
all 2152
imp 2153 89
imp 2154 104
imp 2154 89
imp 2156 489
imp 2157 89
imp 2155 2158
imp 2159 89
imp 2160 89
imp 1977 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
all 2169
all 2170
= 7 423
imp 2172 89
all 2173
imp 2174 89
+ 386 1
= 2176 127
imp 2177 89
all 2178
imp 2179 89
imp 2180 191
= 128 286
imp 2182 89
all 2183
imp 2184 89
= 285 347
v n18
= 169 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 341
all 2192
all 2193
v n16
s 2195
* 2196 5
s 2197
= 346 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 263
= 17 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
imp 2211 89
imp 2194 2212
imp 2213 89
imp 2214 89
imp 301 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 460
imp 2224 89
imp 2225 89
imp 2186 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2185 2240
imp 2241 89
imp 2181 2242
imp 2243 89
imp 2244 494
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 518
imp 2250 89
imp 2251 89
imp 272 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2175 2260
all 2261
imp 2262 89
imp 1574 2263
imp 2264 89
imp 2265 89
imp 251 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 1609 191
imp 1650 460
imp 2276 89
imp 2277 89
imp 1615 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 1614 2292
imp 2293 89
imp 2275 2294
imp 2295 89
imp 2296 494
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
s 547
+ 2302 1
* 1751 5
s 2304
= 2303 2305
imp 2306 89
all 2307
imp 2308 89
* 1 2305
+ 2310 547
= 17 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2309 2316
imp 2317 89
= 7 424
imp 2319 89
all 2320
imp 2321 89
imp 2322 2260
all 2323
imp 2324 89
imp 2318 2325
imp 2326 89
imp 2327 89
imp 251 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2301 2336
imp 2274 2337
all 2338
all 2339
all 2340
all 2341
= 7 263
imp 2343 89
all 2344
imp 2345 89
+ 1237 1
= 2347 127
imp 2348 89
all 2349
imp 2350 89
imp 2351 191
= 128 584
imp 2353 89
all 2354
imp 2355 89
= 285 376
v n17
= 169 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 341
all 2363
all 2364
s 302
* 2366 5
s 2367
= 346 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 263
= 17 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
imp 2381 89
imp 2365 2382
imp 2383 89
imp 2384 89
imp 301 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 460
imp 2394 89
imp 2395 89
imp 2357 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2356 2410
imp 2411 89
imp 2352 2412
imp 2413 89
imp 2414 494
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 518
imp 2420 89
imp 2421 89
imp 272 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2346 2430
all 2431
imp 2432 89
imp 1090 2433
imp 2434 89
imp 2435 89
imp 251 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
all 2447
all 2448
imp 488 104
imp 486 489
imp 2451 89
imp 2450 2452
imp 2453 89
imp 2454 89
imp 481 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 518
imp 2461 89
imp 2462 89
imp 272 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 255 2471
all 2472
imp 2473 89
imp 251 2474
imp 2475 89
imp 2476 89
imp 251 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
all 2485
imp 2156 104
imp 2154 489
imp 2488 89
imp 2487 2489
imp 2490 89
imp 2491 89
imp 1977 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
all 2500
all 2501
imp 2244 2455
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 518
imp 2508 89
imp 2509 89
imp 272 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2175 2518
all 2519
imp 2520 89
imp 1574 2521
imp 2522 89
imp 2523 89
imp 251 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2296 2455
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2322 2518
all 2538
imp 2539 89
imp 2318 2540
imp 2541 89
imp 2542 89
imp 251 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2537 2551
imp 2532 2552
all 2553
all 2554
all 2555
all 2556
imp 2414 2455
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 518
imp 2563 89
imp 2564 89
imp 272 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2346 2573
all 2574
imp 2575 89
imp 1090 2576
imp 2577 89
imp 2578 89
imp 251 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
all 2590
all 2591
imp 2166 191
imp 1839 2593
all 2594
all 2595
all 2596
imp 2497 191
imp 1839 2598
all 2599
all 2600
all 2601
s 424
* 2603 5
s 2604
= 346 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 263
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
= 7 274
imp 2619 89
all 2620
imp 2621 89
+ 1766 1
= 2623 127
imp 2624 89
all 2625
imp 2626 89
imp 2627 191
= 128 1623
imp 2629 89
all 2630
imp 2631 89
s 1302
= 285 2633
v n19
s 2635
= 169 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 341
all 2641
all 2642
s 2358
s 2644
* 2645 5
s 2646
= 346 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 263
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 89
imp 2643 2661
imp 2662 89
imp 2663 89
imp 301 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 460
imp 2673 89
imp 2674 89
imp 2634 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2632 2689
imp 2690 89
imp 2628 2691
imp 2692 89
imp 2693 494
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 518
imp 2699 89
imp 2700 89
imp 272 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2622 2709
all 2710
imp 2711 89
imp 2618 2712
imp 2713 89
imp 2714 89
imp 251 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
= 385 2605
imp 2724 89
all 2725
imp 2726 89
+ 2610 127
= 17 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2727 2733
imp 2734 89
+ 1623 1
= 2736 127
imp 2737 89
all 2738
imp 2739 89
imp 2740 191
= 128 1229
imp 2742 89
all 2743
imp 2744 89
= 285 1302
= 169 2635
imp 2747 89
all 2748
imp 2749 89
imp 2750 341
all 2751
all 2752
* 2644 5
s 2754
= 346 2755
imp 2756 89
all 2757
imp 2758 89
* 1 2755
+ 2760 263
= 17 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2759 2766
imp 2767 89
imp 2768 89
imp 2753 2769
imp 2770 89
imp 2771 89
imp 301 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 460
imp 2781 89
imp 2782 89
imp 2746 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2745 2797
imp 2798 89
imp 2741 2799
imp 2800 89
imp 2801 494
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 518
imp 2807 89
imp 2808 89
imp 272 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2622 2817
all 2818
imp 2819 89
imp 2735 2820
imp 2821 89
imp 2822 89
imp 251 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
= 7 273
imp 2832 89
all 2833
imp 2834 89
imp 2801 2455
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 518
imp 2841 89
imp 2842 89
imp 272 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2835 2851
all 2852
imp 2853 89
imp 439 2854
imp 2855 89
imp 2856 89
imp 251 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
= 17 8
imp 2865 2866
imp 2831 2867
imp 2723 2868
all 2869
all 2870
all 2871
all 2872
all 2873
imp 2874 2874
imp 2693 2455
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 518
imp 2881 89
imp 2882 89
imp 272 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2622 2891
all 2892
imp 2893 89
imp 2618 2894
imp 2895 89
imp 2896 89
imp 251 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2622 2851
all 2906
imp 2907 89
imp 2735 2908
imp 2909 89
imp 2910 89
imp 251 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2835 2817
all 2920
imp 2921 89
imp 439 2922
imp 2923 89
imp 2924 89
imp 251 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 2866
imp 2919 2934
imp 2905 2935
all 2936
all 2937
all 2938
all 2939
all 2940
imp 2941 2941
= 422 2605
imp 2943 89
all 2944
imp 2945 89
+ 2610 112
= 17 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2946 2952
imp 2953 89
imp 2622 2260
all 2955
imp 2956 89
imp 2954 2957
imp 2958 89
imp 2959 89
imp 251 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2346 2817
all 2971
imp 2972 89
imp 1090 2973
imp 2974 89
imp 2975 89
imp 251 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
hyp
spec 2448 17 2988
spec 2987 168 2989
s 274
* 2991 5
s 2992
= 422 2993
imp 2994 89
all 2995
imp 2996 89
* 1 2993
+ 2998 112
= 17 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2997 3004
imp 3005 89
= 7 556
imp 3007 89
all 3008
imp 3009 89
imp 3010 2851
all 3011
imp 3012 89
imp 3006 3013
imp 3014 89
imp 3015 89
imp 251 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
+ 1310 1
= 3027 127
imp 3028 89
all 3029
imp 3030 89
imp 3031 191
= 128 376
imp 3033 89
all 3034
imp 3035 89
= 285 302
v n20
= 169 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 341
all 3043
all 3044
s 2187
* 3046 5
s 3047
= 346 3048
imp 3049 89
all 3050
imp 3051 89
* 1 3048
+ 3053 263
= 17 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3052 3059
imp 3060 89
imp 3061 89
imp 3045 3062
imp 3063 89
imp 3064 89
imp 301 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 460
imp 3074 89
imp 3075 89
imp 3037 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3036 3090
imp 3091 89
imp 3032 3092
imp 3093 89
imp 3094 2455
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 518
imp 3100 89
imp 3101 89
imp 272 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 2346 3110
all 3111
imp 3112 89
imp 1090 3113
imp 3114 89
imp 3115 89
imp 251 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
spec 2591 112 2988
spec 3127 256 3128
= 112 17
s 2991
* 3131 5
s 3132
= 385 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 127
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
s 556
= 7 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 2817
all 3152
imp 3153 89
imp 3146 3154
imp 3155 89
imp 3156 89
imp 251 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
= 422 3133
imp 3166 89
all 3167
imp 3168 89
+ 3138 112
= 17 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3169 3175
imp 3176 89
imp 3151 2851
all 3178
imp 3179 89
imp 3177 3180
imp 3181 89
imp 3182 89
imp 251 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
= 127 1
= 18 1
= 1 112
= 385 2993
imp 3195 89
all 3196
imp 3197 89
+ 2998 127
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
imp 3010 2817
all 3207
imp 3208 89
imp 3206 3209
imp 3210 89
imp 3211 89
imp 251 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
= 346 3133
imp 3221 89
all 3222
imp 3223 89
+ 3138 263
= 17 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3224 3230
imp 3231 89
imp 3151 2891
all 3233
imp 3234 89
imp 3232 3235
imp 3236 89
imp 3237 89
imp 251 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
+ 424 1
s 3147
* 3248 5
s 3249
= 3247 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 423
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
= 7 2029
imp 3264 89
all 3265
imp 3266 89
s 1310
+ 3268 1
= 3269 127
imp 3270 89
all 3271
imp 3272 89
imp 3273 191
= 128 1310
imp 3275 89
all 3276
imp 3277 89
= 285 2366
s 3038
= 169 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 341
all 3285
all 3286
s 3046
* 3288 5
s 3289
= 346 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 263
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
imp 3303 89
imp 3287 3304
imp 3305 89
imp 3306 89
imp 301 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 460
imp 3316 89
imp 3317 89
imp 3279 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3278 3332
imp 3333 89
imp 3274 3334
imp 3335 89
imp 3336 2455
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 518
imp 3342 89
imp 3343 89
imp 272 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3267 3352
all 3353
imp 3354 89
imp 3263 3355
imp 3356 89
imp 3357 89
imp 251 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
= 385 3250
imp 3367 89
all 3368
imp 3369 89
+ 3255 127
= 17 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
imp 3267 3110
all 3379
imp 3380 89
imp 3378 3381
imp 3382 89
imp 3383 89
imp 251 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
* 3147 5
s 3393
= 422 3394
imp 3395 89
all 3396
imp 3397 89
* 1 3394
+ 3399 112
= 17 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3398 3405
imp 3406 89
= 7 1237
imp 3408 89
all 3409
imp 3410 89
imp 3094 494
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 518
imp 3417 89
imp 3418 89
imp 272 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3411 3427
all 3428
imp 3429 89
imp 3407 3430
imp 3431 89
imp 3432 89
imp 251 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
= 112 8
imp 3441 3442
imp 3392 3443
imp 3366 3444
s 2029
* 3446 5
s 3447
= 275 3448
imp 3449 89
all 3450
imp 3451 89
* 1 3448
+ 3453 273
= 17 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3452 3459
imp 3460 89
= 7 1699
imp 3462 89
all 3463
imp 3464 89
s 348
+ 3466 1
= 3467 127
imp 3468 89
all 3469
imp 3470 89
imp 3471 191
= 128 348
imp 3473 89
all 3474
imp 3475 89
= 285 2196
v n21
s 3478
= 169 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 341
all 3484
all 3485
s 2636
* 3487 5
s 3488
= 346 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 263
= 17 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3502 89
imp 3486 3503
imp 3504 89
imp 3505 89
imp 301 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 460
imp 3515 89
imp 3516 89
imp 3477 3517
imp 3518 89
imp 3519 89
all 3520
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
imp 3476 3531
imp 3532 89
imp 3472 3533
imp 3534 89
imp 3535 2455
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 518
imp 3541 89
imp 3542 89
imp 272 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3465 3551
all 3552
imp 3553 89
imp 3461 3554
imp 3555 89
imp 3556 89
imp 251 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
= 385 3448
imp 3566 89
all 3567
imp 3568 89
+ 3453 127
= 17 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3569 3575
imp 3576 89
+ 348 1
= 3578 127
imp 3579 89
all 3580
imp 3581 89
imp 3582 191
= 128 347
imp 3584 89
all 3585
imp 3586 89
= 285 2195
= 169 3478
imp 3589 89
all 3590
imp 3591 89
imp 3592 341
all 3593
all 3594
* 2636 5
s 3596
= 346 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 263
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
imp 301 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 460
imp 3623 89
imp 3624 89
imp 3588 3625
imp 3626 89
imp 3627 89
all 3628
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
imp 3587 3639
imp 3640 89
imp 3583 3641
imp 3642 89
imp 3643 2455
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 518
imp 3649 89
imp 3650 89
imp 272 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3465 3659
all 3660
imp 3661 89
imp 3577 3662
imp 3663 89
imp 3664 89
imp 251 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
= 422 2031
imp 3674 89
all 3675
imp 3676 89
+ 2036 112
= 17 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
= 7 386
imp 3686 89
all 3687
imp 3688 89
imp 3643 494
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 518
imp 3695 89
imp 3696 89
imp 272 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3689 3705
all 3706
imp 3707 89
imp 3685 3708
imp 3709 89
imp 3710 89
imp 251 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
= 127 8
imp 3719 3720
imp 3673 3721
imp 3565 3722
all 3723
s 1699
* 3725 5
s 3726
= 346 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 263
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
= 7 1766
imp 3741 89
all 3742
imp 3743 89
s 2633
+ 3745 1
= 3746 127
imp 3747 89
all 3748
imp 3749 89
imp 3750 191
= 128 2633
imp 3752 89
all 3753
imp 3754 89
= 285 2644
v n22
s 3757
= 169 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 341
all 3763
all 3764
s 3280
* 3766 5
s 3767
= 346 3768
imp 3769 89
all 3770
imp 3771 89
* 1 3768
+ 3773 263
= 17 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3772 3779
imp 3780 89
imp 3781 89
imp 3765 3782
imp 3783 89
imp 3784 89
imp 301 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 460
imp 3794 89
imp 3795 89
imp 3756 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3755 3810
imp 3811 89
imp 3751 3812
imp 3813 89
imp 3814 2455
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 518
imp 3820 89
imp 3821 89
imp 272 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3744 3830
all 3831
imp 3832 89
imp 3740 3833
imp 3834 89
imp 3835 89
imp 251 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
= 385 3727
imp 3845 89
all 3846
imp 3847 89
+ 3732 127
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3848 3854
imp 3855 89
+ 2633 1
= 3857 127
imp 3858 89
all 3859
imp 3860 89
imp 3861 191
= 128 1302
imp 3863 89
all 3864
imp 3865 89
= 285 2358
= 169 3757
imp 3868 89
all 3869
imp 3870 89
imp 3871 341
all 3872
all 3873
* 3280 5
s 3875
= 346 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 263
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3889 89
imp 3874 3890
imp 3891 89
imp 3892 89
imp 301 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 460
imp 3902 89
imp 3903 89
imp 3867 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3866 3918
imp 3919 89
imp 3862 3920
imp 3921 89
imp 3922 2455
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 518
imp 3928 89
imp 3929 89
imp 272 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3744 3938
all 3939
imp 3940 89
imp 3856 3941
imp 3942 89
imp 3943 89
imp 251 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
= 422 1701
imp 3953 89
all 3954
imp 3955 89
+ 1706 112
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
= 7 1623
imp 3965 89
all 3966
imp 3967 89
imp 3922 494
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 518
imp 3974 89
imp 3975 89
imp 272 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3968 3984
all 3985
imp 3986 89
imp 3964 3987
imp 3988 89
imp 3989 89
imp 251 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 2866
imp 3952 3999
imp 3844 4000
all 4001
all 4002
s 2366
+ 4004 1
= 4005 127
imp 4006 89
all 4007
imp 4008 89
imp 4009 191
= 128 2366
imp 4011 89
all 4012
imp 4013 89
= 285 3046
v n23
s 4016
= 169 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 341
all 4022
all 4023
s 3479
* 4025 5
s 4026
= 346 4027
imp 4028 89
all 4029
imp 4030 89
* 1 4027
+ 4032 263
= 17 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4031 4038
imp 4039 89
imp 4040 89
imp 4024 4041
imp 4042 89
imp 4043 89
imp 301 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 460
imp 4053 89
imp 4054 89
imp 4015 4055
imp 4056 89
imp 4057 89
all 4058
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
imp 4014 4069
imp 4070 89
imp 4010 4071
imp 4072 89
imp 4073 2455
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 518
imp 4079 89
imp 4080 89
imp 272 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 2622 4089
all 4090
imp 4091 89
imp 2618 4092
imp 4093 89
imp 4094 89
imp 251 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
+ 2366 1
= 4104 127
imp 4105 89
all 4106
imp 4107 89
imp 4108 191
= 128 302
imp 4110 89
all 4111
imp 4112 89
= 285 2187
= 169 4016
imp 4115 89
all 4116
imp 4117 89
imp 4118 341
all 4119
all 4120
* 3479 5
s 4122
= 346 4123
imp 4124 89
all 4125
imp 4126 89
* 1 4123
+ 4128 263
= 17 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4127 4134
imp 4135 89
imp 4136 89
imp 4121 4137
imp 4138 89
imp 4139 89
imp 301 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 460
imp 4149 89
imp 4150 89
imp 4114 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4113 4165
imp 4166 89
imp 4109 4167
imp 4168 89
imp 4169 2455
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 518
imp 4175 89
imp 4176 89
imp 272 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 2622 4185
all 4186
imp 4187 89
imp 2735 4188
imp 4189 89
imp 4190 89
imp 251 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4169 494
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 518
imp 4205 89
imp 4206 89
imp 272 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 2835 4215
all 4216
imp 4217 89
imp 439 4218
imp 4219 89
imp 4220 89
imp 251 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 2866
imp 4199 4230
imp 4103 4231
all 4232
all 4233
all 4234
mp 2941 2988 2988
spec 2940 127 4236
spec 4235 384 4237
spec 4003 17 4238
spec 3724 1 4239
spec 3445 5 4240
mp 3246 4241 2988
mp 3191 4242 2988
mp 3220 4243 2988
refl 17
law 4245
subst 3194 17 13 4244 4246
= 25 42
spec 15 5 2988
spec 4248 1 4249
subst 3193 13 17 4247 4250
= 3247 3133
imp 4252 89
all 4253
imp 4254 89
+ 3138 423
= 17 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4255 4261
imp 4262 89
imp 3151 2709
all 4264
imp 4265 89
imp 4263 4266
imp 4267 89
imp 4268 89
imp 251 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
= 275 3250
imp 4278 89
all 4279
imp 4280 89
+ 3255 273
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 3336 494
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 518
imp 4295 89
imp 4296 89
imp 272 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 3267 4305
all 4306
imp 4307 89
imp 4289 4308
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
= 346 3250
imp 4320 89
all 4321
imp 4322 89
+ 3255 263
= 17 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4323 4329
imp 4330 89
imp 3267 3427
all 4332
imp 4333 89
imp 4331 4334
imp 4335 89
imp 4336 89
imp 251 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 3411 3110
all 4346
imp 4347 89
imp 3407 4348
imp 4349 89
imp 4350 89
imp 251 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
= 127 25
imp 4359 4360
imp 4345 4361
imp 4319 4362
+ 556 1
= 4364 3448
imp 4365 89
all 4366
imp 4367 89
+ 3453 414
= 17 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 3535 494
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 518
imp 4382 89
imp 4383 89
imp 272 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 3465 4392
all 4393
imp 4394 89
imp 4376 4395
imp 4396 89
imp 4397 89
imp 251 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 3465 3705
all 4407
imp 4408 89
imp 3577 4409
imp 4410 89
imp 4411 89
imp 251 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 3689 3659
all 4421
imp 4422 89
imp 3685 4423
imp 4424 89
imp 4425 89
imp 251 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
= 263 8
imp 4434 4435
imp 4420 4436
imp 4406 4437
all 4438
imp 3814 494
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 518
imp 4445 89
imp 4446 89
imp 272 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 3744 4455
all 4456
imp 4457 89
imp 3740 4458
imp 4459 89
imp 4460 89
imp 251 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 3744 3984
all 4470
imp 4471 89
imp 3856 4472
imp 4473 89
imp 4474 89
imp 251 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 3968 3938
all 4484
imp 4485 89
imp 3964 4486
imp 4487 89
imp 4488 89
imp 251 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 2866
imp 4483 4498
imp 4469 4499
all 4500
all 4501
imp 4073 494
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 518
imp 4508 89
imp 4509 89
imp 272 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 2622 4518
all 4519
imp 4520 89
imp 2618 4521
imp 4522 89
imp 4523 89
imp 251 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 2622 4215
all 4533
imp 4534 89
imp 2735 4535
imp 4536 89
imp 4537 89
imp 251 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 2835 4185
all 4547
imp 4548 89
imp 439 4549
imp 4550 89
imp 4551 89
imp 251 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 2866
imp 4546 4561
imp 4532 4562
all 4563
all 4564
all 4565
mp 2874 2988 2988
spec 2873 127 4567
spec 4566 384 4568
spec 4502 112 4569
spec 4439 5 4570
spec 4363 1 4571
mp 4277 4572 2988
mp 3165 4573 2988
mp 3024 4574 2988
subst 3192 8 17 4251 4575
intro 4576
= 275 274
imp 4578 89
all 4579
imp 4580 89
imp 4581 191
= 275 273
imp 4583 89
all 4584
imp 4585 89
+ 386 112
= 4587 286
= 169 2366
imp 4589 89
all 4590
imp 4591 89
imp 4592 341
all 4593
all 4594
* 3466 5
s 4596
= 385 4597
imp 4598 89
all 4599
imp 4600 89
* 1 4597
+ 4602 127
= 17 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4601 4608
imp 4609 89
imp 4610 89
imp 4595 4611
imp 4612 89
imp 4613 89
imp 301 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 457
imp 4623 89
imp 4624 89
imp 375 4625
imp 4626 89
imp 4627 89
imp 4588 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4586 4642
imp 4643 89
imp 4582 4644
imp 4645 89
= 274 482
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4651 104
imp 4650 489
imp 4653 89
imp 4652 4654
imp 4655 89
imp 4656 89
imp 4646 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
= 4364 112
imp 4665 89
all 4666
imp 4667 89
imp 4668 191
= 113 414
imp 4670 89
all 4671
imp 4672 89
= 1879 1229
= 169 2195
imp 4675 89
all 4676
imp 4677 89
imp 4678 341
all 4679
all 4680
* 2633 5
s 4682
= 346 4683
imp 4684 89
all 4685
imp 4686 89
* 1 4683
+ 4688 263
= 17 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4687 4694
imp 4695 89
imp 4696 89
imp 4681 4697
imp 4698 89
imp 4699 89
imp 301 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 1956
imp 4709 89
imp 4710 89
imp 4674 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4673 4725
imp 4726 89
imp 4669 4727
imp 4728 89
imp 4729 2492
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
spec 2501 127 2988
spec 4737 384 4738
= 422 3448
imp 4740 89
all 4741
imp 4742 89
+ 3453 112
= 17 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 4751 3662
imp 4752 89
imp 4753 89
imp 251 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
= 25 17
= 1 5
refl 1
law 4765
subst 4764 1 0 2988 4766
add0 5
law 4768
subst 4763 0 1 4767 4769
= 385 3394
imp 4771 89
all 4772
imp 4773 89
+ 3399 127
= 17 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4774 4780
imp 4781 89
imp 4782 4348
imp 4783 89
imp 4784 89
imp 251 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
= 346 2031
imp 4794 89
all 4795
imp 4796 89
+ 2036 263
= 17 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4797 4803
imp 4804 89
imp 4805 4423
imp 4806 89
imp 4807 89
imp 251 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
= 4364 556
imp 4817 89
all 4818
imp 4819 89
imp 4820 191
= 4364 414
imp 4822 89
all 4823
imp 4824 89
+ 1623 112
= 4826 1229
= 169 2196
imp 4828 89
all 4829
imp 4830 89
imp 4831 341
all 4832
all 4833
* 3745 5
s 4835
= 385 4836
imp 4837 89
all 4838
imp 4839 89
* 1 4836
+ 4841 127
= 17 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4840 4847
imp 4848 89
imp 4849 89
imp 4834 4850
imp 4851 89
imp 4852 89
imp 301 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 457
imp 4862 89
imp 4863 89
imp 4708 4864
imp 4865 89
imp 4866 89
imp 4827 4867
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
imp 4878 89
all 4879
imp 4880 89
imp 4825 4881
imp 4882 89
imp 4821 4883
imp 4884 89
= 556 482
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4890 104
imp 4889 489
imp 4892 89
imp 4891 4893
imp 4894 89
imp 4895 89
imp 4885 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
s 1227
+ 4902 1
= 4903 3448
imp 4904 89
all 4905
imp 4906 89
+ 3453 1227
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4907 4913
imp 4914 89
imp 4915 3662
imp 4916 89
imp 4917 89
imp 251 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4901 4926
imp 4816 4927
imp 1714 4486
imp 4929 89
imp 4930 89
imp 251 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
= 2347 1237
imp 4940 89
all 4941
imp 4942 89
imp 4943 191
= 2347 584
imp 4945 89
all 4946
imp 4947 89
+ 1310 112
= 4949 376
= 169 2644
imp 4951 89
all 4952
imp 4953 89
imp 4954 341
all 4955
all 4956
* 4004 5
s 4958
= 385 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 127
= 17 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
imp 4972 89
imp 4957 4973
imp 4974 89
imp 4975 89
imp 301 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 457
imp 4985 89
imp 4986 89
imp 2393 4987
imp 4988 89
imp 4989 89
imp 4950 4990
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
imp 4948 5004
imp 5005 89
imp 4944 5006
imp 5007 89
= 1237 482
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5013 104
imp 5012 489
imp 5015 89
imp 5014 5016
imp 5017 89
imp 5018 89
imp 5008 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
= 2303 3727
imp 5025 89
all 5026
imp 5027 89
+ 3732 547
= 17 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
imp 5036 3941
imp 5037 89
imp 5038 89
imp 251 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5024 5047
imp 4939 5048
all 5049
imp 2175 4185
all 5051
imp 5052 89
imp 1574 5053
imp 5054 89
imp 5055 89
imp 251 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 2322 4185
all 5065
imp 5066 89
imp 2318 5067
imp 5068 89
imp 5069 89
imp 251 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 2507 5078
imp 5064 5079
all 5080
all 5081
spec 2556 263 2988
spec 5082 345 5083
spec 5050 5 5084
spec 4928 1 5085
mp 4793 5086 2988
mp 4662 5087 2988
subst 4762 8 5 4770 5088
intro 5089
= 3247 424
imp 5091 89
all 5092
imp 5093 89
imp 4901 191
imp 4581 5095
= 4364 17
imp 5097 89
all 5098
imp 5099 89
= 2347 112
imp 5101 89
all 5102
imp 5103 89
imp 5104 191
= 113 584
imp 5106 89
all 5107
imp 5108 89
= 1879 376
imp 2393 1956
imp 5111 89
imp 5112 89
imp 5110 5113
imp 5114 89
imp 5115 89
all 5116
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
imp 5109 5127
imp 5128 89
imp 5105 5129
imp 5130 89
imp 5131 2492
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 191
imp 5100 5137
all 5138
spec 2601 263 2988
spec 5139 345 5140
spec 5096 1 5141
spec 92 345 2988
mp 5094 5142 5143
mp 4662 5144 2988
mp 191 5090 5145
mp 3392 2988 5146
intro 5147
gen 5148
mp 4664 4739 5149
intro 5150
dne 5151
mp 3191 4577 5152
intro 5153
imp 4650 104
imp 4651 489
imp 5156 89
imp 5155 5157
imp 5158 89
imp 5159 89
imp 4646 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 4729 2161
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
spec 2170 127 2988
spec 5175 384 5176
imp 4751 4409
imp 5178 89
imp 5179 89
imp 251 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
= 113 112
add0 17
law 5190
subst 5189 0 1 4767 5191
= 346 3394
imp 5193 89
all 5194
imp 5195 89
+ 3399 263
= 17 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5196 5202
imp 5203 89
imp 5204 3430
imp 5205 89
imp 5206 89
imp 251 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
= 3247 2031
imp 5216 89
all 5217
imp 5218 89
+ 2036 423
= 17 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 5227 3708
imp 5228 89
imp 5229 89
imp 251 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 4889 104
imp 4890 489
imp 5240 89
imp 5239 5241
imp 5242 89
imp 5243 89
imp 4885 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
s 1879
+ 5250 1
= 5251 3448
imp 5252 89
all 5253
imp 5254 89
+ 3453 1879
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 4409
imp 5264 89
imp 5265 89
imp 251 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5249 5274
imp 5238 5275
imp 1714 3987
imp 5277 89
imp 5278 89
imp 251 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5012 104
imp 5013 489
imp 5289 89
imp 5288 5290
imp 5291 89
imp 5292 89
imp 5008 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5036 4472
imp 5299 89
imp 5300 89
imp 251 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5298 5309
imp 5287 5310
all 5311
imp 2175 4215
all 5313
imp 5314 89
imp 1574 5315
imp 5316 89
imp 5317 89
imp 251 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 2322 4215
all 5327
imp 5328 89
imp 2318 5329
imp 5330 89
imp 5331 89
imp 251 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 2249 5340
imp 5326 5341
all 5342
all 5343
spec 2341 263 2988
spec 5344 345 5345
spec 5312 17 5346
spec 5276 1 5347
mp 5215 5348 2988
mp 5165 5349 2988
subst 5188 25 17 5192 5350
intro 5351
imp 5249 191
imp 4581 5353
imp 5131 2161
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 191
imp 5100 5360
all 5361
spec 2596 263 2988
spec 5362 345 5363
spec 5354 1 5364
mp 5094 5365 5143
mp 5165 5366 2988
mp 191 5352 5367
mp 4345 2988 5368
intro 5369
gen 5370
mp 5167 5177 5371
intro 5372
dne 5373
mp 3165 5154 5374
mp 3130 2988 5375
intro 5376
gen 5377
mp 3026 3129 5378
intro 5379
dne 5380
mp 37 2988 5381
intro 5382
gen 5383
mp 2970 2990 5384
intro 5385
dne 5386
intro 5387
intro 5388
gen 5389
gen 5390
gen 5391
intro 5392
intro 5393
intro 5394
intro 2988
mp 2942 5395 5396
intro 5397
mp 2875 5398 5396
intro 5399
= 17 1
imp 2296 191
imp 1609 5402
= 3247 17
imp 5404 89
all 5405
imp 5406 89
imp 5407 191
= 25 423
imp 5409 89
all 5410
imp 5411 89
= 1227 584
= 346 1312
imp 5414 89
all 5415
imp 5416 89
+ 1317 263
= 17 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 5425 89
imp 1309 5426
imp 5427 89
imp 5428 89
imp 301 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 1843
imp 5438 89
imp 5439 89
imp 5413 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5412 5454
imp 5455 89
imp 5408 5456
imp 5457 89
imp 5458 191
imp 5407 5459
all 5460
spec 1868 112 2988
spec 5461 17 5462
spec 5403 1 5463
mp 1873 5464 2988
mp 1977 5465 2988
mp 2156 2988 2988
subst 5401 1 0 5466 5467
mp 489 2988 5468
intro 5469
mp 2154 2988 2988
mp 489 2988 5471
intro 5472
mp 2156 5470 5473
intro 5474
dne 5475
intro 5476
mp 2488 2988 2988
intro 5478
intro 5479
mp 2490 2988 5480
intro 5481
dne 5482
mp 2488 5477 5483
intro 5484
mp 2487 2988 2988
intro 5486
intro 5487
mp 2490 2988 5488
intro 5489
dne 5490
mp 2487 5485 5491
intro 5492
mp 2491 2988 2988
intro 5494
intro 5495
mp 2493 2988 5496
intro 5497
dne 5498
mp 2491 5493 5499
intro 5500
mp 1977 2988 2988
intro 5502
intro 5503
mp 2493 2988 5504
intro 5505
dne 5506
mp 1977 5501 5507
intro 5508
mp 2494 5509 2988
mp 489 2988 5510
intro 5511
gen 5512
mp 2496 2988 5513
intro 5514
dne 5515
intro 5516
intro 5517
gen 5518
gen 5519
gen 5520
mp 2602 5400 5521
intro 5522
mp 489 2988 5467
intro 5524
subst 5401 1 0 5466 5471
mp 489 2988 5526
intro 5527
mp 2156 5525 5528
intro 5529
dne 5530
intro 5531
mp 2157 2988 2988
intro 5533
intro 5534
mp 2159 2988 5535
intro 5536
dne 5537
mp 2157 5532 5538
intro 5539
mp 2155 2988 2988
intro 5541
intro 5542
mp 2159 2988 5543
intro 5544
dne 5545
mp 2155 5540 5546
intro 5547
mp 2160 2988 2988
intro 5549
intro 5550
mp 2162 2988 5551
intro 5552
dne 5553
mp 2160 5548 5554
intro 5555
mp 2162 2988 5504
intro 5557
dne 5558
mp 1977 5556 5559
intro 5560
mp 2163 5561 2988
mp 489 2988 5562
intro 5563
gen 5564
mp 2165 2988 5565
intro 5566
dne 5567
intro 5568
intro 5569
gen 5570
gen 5571
gen 5572
mp 2597 5523 5573
intro 5574
= 7 345
imp 5576 89
all 5577
imp 5578 89
imp 5579 2573
all 5580
imp 5581 89
imp 1505 5582
imp 5583 89
imp 5584 89
imp 251 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 2590 5596
all 5597
= 4364 127
imp 5599 89
all 5600
imp 5601 89
imp 5602 191
= 128 414
imp 5604 89
all 5605
imp 5606 89
= 285 1229
imp 4708 460
imp 5609 89
imp 5610 89
imp 5608 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5607 5625
imp 5626 89
imp 5603 5627
imp 5628 89
imp 5629 2455
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 518
imp 5635 89
imp 5636 89
imp 272 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 255 5645
all 5646
imp 5647 89
imp 1478 5648
imp 5649 89
imp 5650 89
imp 251 5651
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
ind 2590
spec 5660 0 2988
spec 2485 1 2988
mp 2485 5664 5665
intro 5666
mp 5662 5663 5667
= 422 2305
imp 5669 89
all 5670
imp 5671 89
+ 2310 112
= 17 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5672 5678
imp 5679 89
imp 5680 2540
imp 5681 89
imp 5682 89
imp 251 5683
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
imp 2537 89
all 5695
= 3247 112
imp 5697 89
all 5698
imp 5699 89
imp 5700 191
= 113 423
imp 5702 89
all 5703
imp 5704 89
= 1879 584
imp 5437 1956
imp 5707 89
imp 5708 89
imp 5706 5709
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
imp 5705 5723
imp 5724 89
imp 5701 5725
imp 5726 89
imp 5727 2492
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
spec 2501 17 2988
spec 5735 5 5736
imp 2954 2908
imp 5738 89
imp 5739 89
imp 251 5740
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
spec 5749 8 2988
= 346 426
imp 5753 89
all 5754
imp 5755 89
+ 431 263
= 17 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
imp 5764 2854
imp 5765 89
imp 5766 89
imp 251 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
= 3247 263
imp 5776 89
all 5777
imp 5778 89
imp 5779 191
+ 263 1
= 5781 423
imp 5782 89
all 5783
imp 5784 89
+ 414 112
= 5786 584
= 385 1625
imp 5788 89
all 5789
imp 5790 89
+ 1630 127
= 17 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5791 5797
imp 5798 89
imp 5799 89
imp 1622 5800
imp 5801 89
imp 5802 89
imp 301 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 457
imp 5812 89
imp 5813 89
imp 5437 5814
imp 5815 89
imp 5816 89
imp 5787 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5785 5831
imp 5832 89
imp 5780 5833
imp 5834 89
= 263 482
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5840 104
imp 5839 489
imp 5842 89
imp 5841 5843
imp 5844 89
imp 5845 89
imp 5835 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
= 4903 2605
imp 5852 89
all 5853
imp 5854 89
+ 2610 1227
= 17 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5855 5861
imp 5862 89
imp 5863 2908
imp 5864 89
imp 5865 89
imp 251 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5851 5874
imp 5775 5875
= 7 414
imp 5877 89
all 5878
imp 5879 89
imp 5880 3110
all 5881
imp 5882 89
imp 606 5883
imp 5884 89
imp 5885 89
imp 251 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 1292 191
imp 1337 457
imp 5896 89
imp 5897 89
imp 375 5898
imp 5899 89
imp 5900 89
imp 1301 5901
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
imp 5912 89
all 5913
imp 5914 89
imp 1299 5915
imp 5916 89
imp 5895 5917
imp 5918 89
= 423 482
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5924 104
imp 5923 489
imp 5926 89
imp 5925 5927
imp 5928 89
imp 5929 89
imp 5919 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
= 2303 2993
imp 5936 89
all 5937
imp 5938 89
+ 2998 547
= 17 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5939 5945
imp 5946 89
imp 3010 3110
all 5948
imp 5949 89
imp 5947 5950
imp 5951 89
imp 5952 89
imp 251 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5935 5961
imp 5894 5962
all 5963
imp 2175 3659
all 5965
imp 5966 89
imp 1574 5967
imp 5968 89
imp 5969 89
imp 251 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 2322 3659
all 5979
imp 5980 89
imp 2318 5981
imp 5982 89
imp 5983 89
imp 251 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5634 5992
imp 5978 5993
all 5994
all 5995
spec 2556 112 2988
spec 5996 17 5997
spec 5964 5 5998
spec 5876 1 5999
mp 2532 6000 2988
mp 2537 6001 2988
mp 2551 5752 6002
intro 6003
mp 5751 2988 6004
intro 6005
gen 6006
mp 5696 5737 6007
intro 6008
dne 6009
mp 5694 2988 6010
intro 6011
gen 6012
mp 2589 2988 6013
intro 6014
dne 6015
intro 6016
gen 6017
mp 5598 5668 6018
gen 6019
mp 2592 5575 6020
intro 6021
s 1794
+ 6023 1
= 6024 2605
imp 6025 89
all 6026
imp 6027 89
+ 2610 1794
= 17 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 6036 2908
imp 6037 89
imp 6038 89
imp 251 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
+ 423 263
s 6048
+ 6049 1
= 6050 2993
imp 6051 89
all 6052
imp 6053 89
+ 2998 6048
= 17 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
imp 6062 5950
imp 6063 89
imp 6064 89
imp 251 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
= 169 1237
imp 6074 89
all 6075
imp 6076 89
= 7 813
imp 6078 89
all 6079
imp 6080 89
* 1 813
+ 6082 5
= 423 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6081 6088
imp 6089 89
imp 6090 321
imp 6077 6091
all 6092
all 6093
imp 6094 89
imp 6062 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
= 169 386
imp 6103 89
all 6104
imp 6105 89
imp 943 321
imp 6106 6107
all 6108
all 6109
imp 6110 89
imp 3407 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
+ 112 17
= 584 1102
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 1100 6125
imp 6126 89
imp 6127 321
imp 1094 6128
all 6129
all 6130
imp 6131 89
imp 1090 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
all 6140
all 6141
spec 1125 5 2988
spec 6142 1 6143
spec 1123 384 6144
spec 6119 6120 6145
+ 273 423
s 6147
+ 6148 1
= 6149 3394
imp 6150 89
all 6151
imp 6152 89
+ 3399 6147
= 17 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
imp 3411 3659
all 6162
imp 6163 89
imp 6161 6164
imp 6165 89
imp 6166 89
imp 251 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
+ 414 273
s 6176
+ 6177 1
= 6178 2031
imp 6179 89
all 6180
imp 6181 89
+ 2036 6176
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 3689 3938
all 6191
imp 6192 89
imp 6190 6193
imp 6194 89
imp 6195 89
imp 251 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
= 112 244
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 242 6209
imp 6210 89
= 112 6154
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6153 6216
imp 6217 89
= 423 265
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 262 6223
imp 6224 89
= 423 510
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 508 6230
imp 6231 89
imp 6232 89
imp 3648 6233
imp 6234 89
imp 6235 89
imp 6225 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 3411 6244
all 6245
imp 6246 89
imp 6218 6247
imp 6248 89
imp 6249 89
imp 6211 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
spec 6202 5 2988
spec 6253 1 2988
* 51 112
s 6258
= 231 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 0
= 127 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
= 231 274
imp 6273 89
all 6274
imp 6275 89
= 231 556
imp 6277 89
all 6278
imp 6279 89
* 51 127
s 6281
= 7 6282
imp 6283 89
all 6284
imp 6285 89
* 1 6282
+ 6287 5
= 263 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6286 6293
imp 6294 89
* 51 17
s 6296
= 7 6297
imp 6298 89
all 6299
imp 6300 89
* 1 6297
+ 6302 5
= 112 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6301 6308
imp 6309 89
imp 6295 6310
imp 6280 6311
spec 6093 0 2988
spec 6312 0 6313
spec 235 423 2988
mp 6276 6314 6315
mp 6272 6316 2988
mp 251 2988 6317
mp 6062 2988 2988
= 1 273
imp 6320 89
* 256 423
s 6322
= 169 6323
imp 6324 89
all 6325
imp 6326 89
* 1 6323
+ 6328 17
= 273 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6327 6334
imp 6335 89
* 502 423
s 6337
= 501 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 18
= 273 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
imp 6351 89
imp 3099 6352
imp 6353 89
imp 6354 89
imp 6336 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
= 7 584
imp 6363 89
all 6364
imp 6365 89
* 256 273
s 6367
= 169 6368
imp 6369 89
all 6370
imp 6371 89
* 1 6368
+ 6373 17
= 414 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6372 6379
imp 6380 89
* 502 273
s 6382
= 501 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 18
= 414 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
imp 6396 89
imp 3648 6397
imp 6398 89
imp 6399 89
imp 6381 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6366 6408
spec 6409 1 2988
mp 5880 6410 2988
* 384 263
s 6412
= 169 6413
imp 6414 89
all 6415
imp 6416 89
* 1 6413
+ 6418 17
= 423 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6417 6424
imp 6425 89
= 3578 263
imp 6427 89
all 6428
imp 6429 89
imp 6430 191
= 5781 347
imp 6432 89
all 6433
imp 6434 89
= 5786 2195
imp 3622 5814
imp 6437 89
imp 6438 89
imp 6436 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6435 6453
imp 6454 89
imp 6431 6455
imp 6456 89
imp 6457 5846
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
* 1192 263
s 6463
= 501 6464
imp 6465 89
all 6466
imp 6467 89
* 1 6464
+ 6469 18
= 423 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6468 6475
imp 6476 89
imp 6477 89
imp 6462 6478
imp 6479 89
imp 6480 89
imp 6426 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
* 345 423
s 6490
= 169 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 17
= 273 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
= 3857 423
imp 6505 89
all 6506
imp 6507 89
imp 6508 191
= 1295 1302
imp 6510 89
all 6511
imp 6512 89
= 1300 2358
imp 3901 5898
imp 6515 89
imp 6516 89
imp 6514 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6513 6531
imp 6532 89
imp 6509 6533
imp 6534 89
imp 6535 5930
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
* 1751 423
s 6541
= 501 6542
imp 6543 89
all 6544
imp 6545 89
* 1 6542
+ 6547 18
= 273 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6546 6553
imp 6554 89
imp 6555 89
imp 6540 6556
imp 6557 89
imp 6558 89
imp 6504 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
= 422 6413
imp 6568 89
all 6569
imp 6570 89
+ 6418 112
= 423 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6571 6577
imp 6578 89
s 135
+ 6580 1
= 6581 6464
imp 6582 89
all 6583
imp 6584 89
+ 6469 135
= 423 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6585 6591
imp 6592 89
imp 6593 89
imp 6462 6594
imp 6595 89
imp 6596 89
imp 6579 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
spec 6565 5 2988
spec 6600 1 2988
= 422 386
imp 6605 89
all 6606
imp 6607 89
= 385 1623
imp 6609 89
all 6610
imp 6611 89
* 384 273
s 6613
= 7 6614
imp 6615 89
all 6616
imp 6617 89
* 1 6614
+ 6619 5
= 414 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6618 6625
imp 6626 89
= 7 6413
imp 6628 89
all 6629
imp 6630 89
+ 6418 5
= 423 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6631 6637
imp 6638 89
imp 6627 6639
imp 6612 6640
imp 1695 1142
all 6642
spec 6643 17 2988
spec 6641 5 6644
mp 6608 6645 2988
mp 6336 6646 2988
mp 272 2988 6647
mp 3099 2988 2988
+ 502 1
= 6650 386
imp 6651 89
all 6652
imp 6653 89
= 2081 1623
imp 6655 89
all 6656
imp 6657 89
* 1192 273
s 6659
= 7 6660
imp 6661 89
all 6662
imp 6663 89
* 1 6660
+ 6665 5
= 414 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6664 6671
imp 6672 89
= 7 6464
imp 6674 89
all 6675
imp 6676 89
+ 6469 5
= 423 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6677 6683
imp 6684 89
imp 6673 6685
imp 6658 6686
spec 6643 168 2988
spec 6687 8 6688
= 422 286
imp 6690 89
all 6691
imp 6692 89
= 385 5
imp 6694 89
all 6695
imp 6696 89
= 2081 6
imp 6698 89
all 6699
imp 6700 89
imp 6697 6701
spec 175 168 2988
spec 6702 584 6703
mp 6693 6704 2988
mp 6654 6689 6705
mp 6351 6706 2988
mp 517 6649 6707
intro 6708
mp 3101 6648 6709
intro 6710
mp 3104 6604 6711
intro 6712
mp 6602 6603 6713
intro 6714
intro 6715
mp 6351 2988 2988
intro 6717
intro 6718
mp 6353 2988 6719
intro 6720
dne 6721
mp 6351 6716 6722
intro 6723
intro 6649
intro 6725
mp 6353 2988 6726
intro 6727
dne 6728
mp 3099 6724 6729
intro 6730
mp 6354 2988 2988
intro 6732
intro 6733
mp 6356 2988 6734
intro 6735
dne 6736
mp 6354 6731 6737
intro 6738
mp 6336 2988 2988
intro 6740
intro 6741
mp 6356 2988 6742
intro 6743
dne 6744
mp 6336 6739 6745
intro 6746
mp 6357 6747 2988
mp 6567 2988 6748
intro 6749
gen 6750
mp 6359 2988 6751
intro 6752
dne 6753
mp 6489 2988 6754
intro 6755
gen 6756
mp 6362 6411 6757
intro 6758
dne 6759
intro 6760
= 8 414
imp 6762 89
all 6763
imp 6764 89
spec 210 1 2988
spec 209 273 6766
spec 701 1 2988
spec 700 273 6768
mp 3010 6769 2988
mp 6765 6767 6770
mp 6321 6771 2988
mp 5880 6761 6772
mp 3110 2988 6773
intro 6774
= 169 816
imp 6776 89
all 6777
imp 6778 89
* 1 816
+ 6780 17
= 423 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6779 6786
imp 6787 89
* 502 263
s 6789
= 501 6790
imp 6791 89
all 6792
imp 6793 89
* 1 6790
+ 6795 18
= 423 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6794 6801
imp 6802 89
imp 6803 89
imp 3648 6804
imp 6805 89
imp 6806 89
imp 6788 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
subst 4764 1 273 2988 4766
* 1237 112
s 6817
= 4364 6818
imp 6819 89
all 6820
imp 6821 89
* 1 6818
+ 6823 414
= 127 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6822 6829
imp 6830 89
= 2736 286
imp 6832 89
all 6833
imp 6834 89
imp 6835 191
+ 286 1
= 6837 1229
imp 6838 89
all 6839
imp 6840 89
+ 347 112
= 6842 1302
= 385 2198
imp 6844 89
all 6845
imp 6846 89
+ 2203 127
= 17 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 6847 6853
imp 6854 89
imp 6855 89
imp 2194 6856
imp 6857 89
imp 6858 89
imp 301 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 457
imp 6868 89
imp 6869 89
imp 2780 6870
imp 6871 89
imp 6872 89
imp 6843 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6841 6887
imp 6888 89
imp 6836 6889
imp 6890 89
= 286 482
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6896 104
imp 6895 489
imp 6898 89
imp 6897 6899
imp 6900 89
imp 6901 89
imp 6891 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
+ 414 5
s 6908
+ 6909 1
* 2029 112
s 6911
= 6910 6912
imp 6913 89
all 6914
imp 6915 89
* 1 6912
+ 6917 6908
= 127 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6916 6923
imp 6924 89
imp 6925 89
imp 6907 6926
imp 6927 89
imp 6928 89
imp 6831 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
* 386 127
s 6935
= 169 6936
imp 6937 89
all 6938
imp 6939 89
* 1 6936
+ 6941 17
= 263 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6940 6947
imp 6948 89
= 3027 1229
imp 6950 89
all 6951
imp 6952 89
imp 6953 191
+ 1229 1
= 6955 376
imp 6956 89
all 6957
imp 6958 89
+ 1302 112
= 6960 302
= 385 2755
imp 6962 89
all 6963
imp 6964 89
+ 2760 127
= 17 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6965 6971
imp 6972 89
imp 6973 89
imp 2753 6974
imp 6975 89
imp 6976 89
imp 301 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 457
imp 6986 89
imp 6987 89
imp 3073 6988
imp 6989 89
imp 6990 89
imp 6961 6991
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
imp 7002 89
all 7003
imp 7004 89
imp 6959 7005
imp 7006 89
imp 6954 7007
imp 7008 89
= 1229 482
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 7014 104
imp 7013 489
imp 7016 89
imp 7015 7017
imp 7018 89
imp 7019 89
imp 7009 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
* 1699 127
s 7026
= 501 7027
imp 7028 89
all 7029
imp 7030 89
* 1 7027
+ 7032 18
= 263 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7031 7038
imp 7039 89
imp 7040 89
imp 7025 7041
imp 7042 89
imp 7043 89
imp 6949 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
spec 7050 423 2988
* 556 17
s 7052
= 275 7053
imp 7054 89
all 7055
imp 7056 89
* 1 7053
+ 7058 273
= 112 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7057 7064
imp 7065 89
= 2176 584
imp 7067 89
all 7068
imp 7069 89
imp 7070 191
+ 584 1
= 7072 286
imp 7073 89
all 7074
imp 7075 89
+ 376 112
= 7077 347
= 385 2368
imp 7079 89
all 7080
imp 7081 89
+ 2373 127
= 17 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7082 7088
imp 7089 89
imp 7090 89
imp 2365 7091
imp 7092 89
imp 7093 89
imp 301 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 457
imp 7103 89
imp 7104 89
imp 2223 7105
imp 7106 89
imp 7107 89
imp 7078 7108
imp 7109 89
imp 7110 89
all 7111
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
imp 7076 7122
imp 7123 89
imp 7071 7124
imp 7125 89
= 584 482
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
= 423 1
imp 7131 7132
= 423 0
imp 7130 7134
imp 7135 89
imp 7133 7136
imp 7137 89
imp 7138 89
imp 7126 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
* 3147 17
s 7145
= 6149 7146
imp 7147 89
all 7148
imp 7149 89
* 1 7146
+ 7151 6147
= 112 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7150 7157
imp 7158 89
imp 7159 89
imp 7144 7160
imp 7161 89
imp 7162 89
imp 7066 7163
imp 7164 89
spec 6932 263 2988
* 556 127
s 7167
= 275 7168
imp 7169 89
all 7170
imp 7171 89
* 1 7168
+ 7173 273
= 263 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7172 7179
imp 7180 89
* 1237 263
s 7182
= 7 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 5
= 423 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
= 7 6818
imp 7197 89
all 7198
imp 7199 89
+ 6823 5
= 127 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7200 7206
imp 7207 89
imp 7196 7208
imp 4943 7209
imp 943 1156
imp 6106 7211
all 7212
spec 7213 273 2988
spec 7210 423 7214
spec 92 274 2988
mp 4820 7215 7216
mp 7181 7217 2988
mp 7066 2988 7218
mp 7144 2988 2988
mp 7159 7220 2988
intro 7221
mp 7162 7219 7222
intro 7223
mp 7165 7166 7224
intro 7225
mp 6934 7051 7226
intro 7227
subst 6815 273 1 6816 7228
mp 3110 2988 7229
intro 7230
mp 6321 6775 7231
intro 7232
dne 7233
intro 7234
gen 7235
mp 5949 6319 7236
intro 7237
mp 6064 6318 7238
intro 7239
mp 6067 6257 7240
intro 7241
mp 6255 6256 7242
intro 7243
intro 7244
mp 6094 2988 2988
intro 7246
intro 7247
mp 6096 2988 7248
intro 7249
dne 7250
mp 6094 7245 7251
intro 7252
intro 6319
intro 7254
mp 6096 2988 7255
intro 7256
dne 7257
mp 6062 7253 7258
intro 7259
mp 6097 7260 2988
mp 6204 2988 7261
intro 7262
gen 7263
mp 6099 2988 7264
intro 7265
dne 7266
mp 6175 2988 7267
intro 7268
gen 7269
mp 6102 6146 7270
intro 7271
dne 7272
intro 7273
mp 2520 2988 2988
intro 7275
intro 7276
mp 2522 2988 7277
intro 7278
dne 7279
mp 2520 7274 7280
intro 7281
mp 1574 2988 2988
intro 7283
intro 7284
mp 2522 2988 7285
intro 7286
dne 7287
mp 1574 7282 7288
intro 7289
mp 2523 2988 2988
intro 7291
intro 7292
mp 2525 2988 7293
intro 7294
dne 7295
mp 2523 7290 7296
intro 7297
mp 251 2988 2988
intro 7299
intro 7300
mp 2525 2988 7301
intro 7302
dne 7303
mp 251 7298 7304
intro 7305
mp 2526 7306 2988
mp 6073 2988 7307
intro 7308
gen 7309
mp 2528 2988 7310
intro 7311
dne 7312
mp 6047 2988 7313
intro 7314
gen 7315
mp 2531 2988 7316
intro 7317
dne 7318
intro 7319
intro 7320
gen 7321
gen 7322
gen 7323
gen 7324
mp 2557 6022 7325
intro 7326
= 385 17
imp 7328 89
all 7329
imp 7330 89
imp 7331 191
= 25 127
imp 7333 89
all 7334
imp 7335 89
= 1227 273
imp 1904 1843
imp 7338 89
imp 7339 89
imp 7337 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7336 7354
imp 7355 89
imp 7332 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
spec 2149 5 2988
spec 7361 1 7362
imp 5696 89
= 17 482
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
spec 5695 1 2988
= 1 1
imp 7369 7371
imp 7368 191
imp 7373 89
imp 7372 7374
imp 7375 89
imp 7376 89
imp 1864 7377
imp 7378 89
spec 2495 1 2988
mp 1864 2988 2988
intro 4766
mp 7372 2988 7382
mp 7368 2988 2988
intro 7384
dne 7385
intro 7386
mp 7373 7383 7387
intro 7388
mp 7376 7381 7389
intro 7390
mp 7379 7380 7391
intro 7392
mp 2497 7370 7393
intro 7394
mp 7364 2988 7395
intro 7396
= 0 1
imp 2156 7398
imp 2154 545
imp 7400 89
imp 7399 7401
imp 7402 89
imp 7403 89
imp 1977 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
spec 5695 0 2988
imp 7369 7398
imp 7368 545
imp 7412 89
imp 7411 7413
imp 7414 89
imp 7415 89
imp 1864 7416
imp 7417 89
spec 7407 1 2988
mp 7411 2988 7387
refl 0
law 7421
intro 7422
mp 7412 7420 7423
intro 7424
mp 7415 7381 7425
intro 7426
mp 7418 7419 7427
intro 7428
mp 7409 7410 7429
intro 7430
mp 7364 2988 7431
intro 7432
mp 7369 7397 7433
intro 7434
dne 7435
mp 7364 2988 7436
intro 7437
gen 7438
mp 2147 7363 7439
intro 7440
dne 7441
gen 7442
gen 7443
mp 2502 7327 7444
intro 7445
= 0 244
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 242 7451
imp 7452 89
= 0 265
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 262 7458
imp 7459 89
= 3247 127
imp 7461 89
all 7462
imp 7463 89
imp 7464 191
= 128 423
imp 7466 89
all 7467
imp 7468 89
= 285 584
imp 5437 460
imp 7471 89
imp 7472 89
imp 7470 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7469 7487
imp 7488 89
imp 7465 7489
imp 7490 89
imp 7491 2455
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
= 0 510
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 508 7501
imp 7502 89
imp 7503 89
imp 7496 7504
imp 7505 89
imp 7506 89
imp 7460 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 255 7515
all 7516
imp 7517 89
imp 7453 7518
imp 7519 89
imp 7520 89
imp 7453 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
spec 2483 0 2988
* 51 0
s 7528
= 231 7529
imp 7530 89
all 7531
imp 7532 89
* 1 7529
+ 7534 0
= 0 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7533 7540
imp 7541 89
* 256 0
s 7543
= 169 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 17
= 0 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
* 502 0
s 7558
= 501 7559
imp 7560 89
all 7561
imp 7562 89
* 1 7559
+ 7564 18
= 0 7565
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 7563 7570
imp 7571 89
imp 7572 89
imp 2537 7573
imp 7574 89
imp 7575 89
imp 7557 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 255 7584
all 7585
imp 7586 89
imp 7542 7587
imp 7588 89
imp 7589 89
imp 7542 7590
imp 7591 89
spec 7524 0 2988
spec 235 7528 2988
mp 7533 2988 7594
* 0 7529
+ 7596 0
= 0 7597
spec 7537 0 2988
= 1 7597
= 7597 1
+ 0 0
add0 0
law 7603
+ 1 0
= 7597 7605
= 7596 1
* 0 51
spec 49 51 2988
= 7596 48
= 7529 193
mul0 51
law 7612
refl 7529
law 7614
subst 7611 7528 0 7613 7615
refl 7596
law 7617
subst 7610 7529 51 7616 7618
subst 7607 7608 0 7609 7619
refl 7597
law 7621
subst 7606 7596 0 7620 7622
subst 7601 7602 0 7604 7623
subst 7600 7597 0 7624 7622
mp 7598 7599 7625
intro 7626
mp 7539 7595 7627
intro 7628
mp 7542 2988 7629
spec 181 1 2988
imp 97 186
imp 655 7632
= 422 5
imp 7634 89
all 7635
imp 7636 89
imp 108 7637
imp 1839 7638
all 7639
spec 125 193 2988
spec 7640 0 7641
spec 7633 1 7642
mp 255 7643 2988
spec 97 1 2988
mp 97 7644 7645
mp 180 7631 7646
intro 7647
dne 7648
intro 7649
gen 7650
mp 7586 7630 7651
intro 7652
mp 7589 7630 7653
intro 7654
mp 7592 7593 7655
intro 7656
mp 7526 7527 7657
intro 7658
gen 7659
mp 2486 7446 7660
intro 7661
imp 5579 2430
all 7663
imp 7664 89
imp 1505 7665
imp 7666 89
imp 7667 89
imp 251 7668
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
imp 2447 7679
all 7680
imp 5629 494
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 518
imp 7687 89
imp 7688 89
imp 272 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 255 7697
all 7698
imp 7699 89
imp 1478 7700
imp 7701 89
imp 7702 89
imp 251 7703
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
ind 2447
spec 7712 0 2988
spec 543 1 2988
mp 543 7716 7717
intro 7718
mp 7714 7715 7719
imp 5680 2325
imp 7721 89
imp 7722 89
imp 251 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 2301 89
all 7735
imp 5727 2161
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
spec 2170 17 2988
spec 7744 5 7745
imp 2954 2820
imp 7747 89
imp 7748 89
imp 251 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
spec 7758 8 2988
imp 5764 2922
imp 7762 89
imp 7763 89
imp 251 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 5839 104
imp 5840 489
imp 7774 89
imp 7773 7775
imp 7776 89
imp 7777 89
imp 5835 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 5863 2820
imp 7784 89
imp 7785 89
imp 251 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7783 7794
imp 7772 7795
imp 5880 3427
all 7797
imp 7798 89
imp 606 7799
imp 7800 89
imp 7801 89
imp 251 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 5923 104
imp 5924 489
imp 7812 89
imp 7811 7813
imp 7814 89
imp 7815 89
imp 5919 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 3010 3427
all 7822
imp 7823 89
imp 5947 7824
imp 7825 89
imp 7826 89
imp 251 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7821 7835
imp 7810 7836
all 7837
imp 2175 3705
all 7839
imp 7840 89
imp 1574 7841
imp 7842 89
imp 7843 89
imp 251 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 2322 3705
all 7853
imp 7854 89
imp 2318 7855
imp 7856 89
imp 7857 89
imp 251 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7686 7866
imp 7852 7867
all 7868
all 7869
spec 2341 112 2988
spec 7870 17 7871
spec 7838 5 7872
spec 7796 1 7873
mp 2274 7874 2988
mp 2301 7875 2988
mp 2336 7761 7876
intro 7877
mp 7760 2988 7878
intro 7879
gen 7880
mp 7736 7746 7881
intro 7882
dne 7883
mp 7734 2988 7884
intro 7885
gen 7886
mp 2446 2988 7887
intro 7888
dne 7889
intro 7890
gen 7891
mp 7681 7720 7892
gen 7893
mp 2449 7662 7894
intro 7895
imp 6036 2820
imp 7897 89
imp 7898 89
imp 251 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 6062 7824
imp 7908 89
imp 7909 89
imp 251 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 3411 3705
all 7919
imp 7920 89
imp 6161 7921
imp 7922 89
imp 7923 89
imp 251 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 3689 3984
all 7933
imp 7934 89
imp 6190 7935
imp 7936 89
imp 7937 89
imp 251 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 3694 6233
imp 7947 89
imp 7948 89
imp 6225 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 3411 7957
all 7958
imp 7959 89
imp 6218 7960
imp 7961 89
imp 7962 89
imp 6211 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
spec 7944 5 2988
spec 7966 1 2988
imp 3416 6352
imp 7971 89
imp 7972 89
imp 6336 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 3694 6397
imp 7981 89
imp 7982 89
imp 6381 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 6366 7991
spec 7992 1 2988
mp 5880 7993 2988
imp 6457 7778
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 6478
imp 8000 89
imp 8001 89
imp 6426 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 6535 7816
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 6556
imp 8016 89
imp 8017 89
imp 6504 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 7999 6594
imp 8027 89
imp 8028 89
imp 6579 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
spec 8024 5 2988
spec 8032 1 2988
mp 3416 2988 2988
mp 517 8037 6707
intro 8038
mp 3418 6648 8039
intro 8040
mp 3421 8036 8041
intro 8042
mp 8034 8035 8043
intro 8044
intro 8045
mp 7971 2988 6719
intro 8047
dne 8048
mp 6351 8046 8049
intro 8050
intro 8037
intro 8052
mp 7971 2988 8053
intro 8054
dne 8055
mp 3416 8051 8056
intro 8057
mp 7972 2988 2988
intro 8059
intro 8060
mp 7974 2988 8061
intro 8062
dne 8063
mp 7972 8058 8064
intro 8065
mp 7974 2988 6742
intro 8067
dne 8068
mp 6336 8066 8069
intro 8070
mp 7975 8071 2988
mp 8026 2988 8072
intro 8073
gen 8074
mp 7977 2988 8075
intro 8076
dne 8077
mp 8010 2988 8078
intro 8079
gen 8080
mp 7980 7994 8081
intro 8082
dne 8083
intro 8084
mp 5880 8085 6772
mp 3427 2988 8086
intro 8087
imp 3694 6804
imp 8089 89
imp 8090 89
imp 6788 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 6895 104
imp 6896 489
imp 8101 89
imp 8100 8102
imp 8103 89
imp 8104 89
imp 6891 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 6926
imp 8111 89
imp 8112 89
imp 6831 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 7013 104
imp 7014 489
imp 8120 89
imp 8119 8121
imp 8122 89
imp 8123 89
imp 7009 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 7041
imp 8130 89
imp 8131 89
imp 6949 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
spec 8138 423 2988
imp 7130 7132
imp 7131 7134
imp 8141 89
imp 8140 8142
imp 8143 89
imp 8144 89
imp 7126 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 7160
imp 8151 89
imp 8152 89
imp 7066 8153
imp 8154 89
spec 8116 263 2988
mp 8150 2988 2988
mp 7159 8157 2988
intro 8158
mp 8152 7219 8159
intro 8160
mp 8155 8156 8161
intro 8162
mp 8118 8139 8163
intro 8164
subst 8099 273 1 6816 8165
mp 3427 2988 8166
intro 8167
mp 6321 8088 8168
intro 8169
dne 8170
intro 8171
gen 8172
mp 7823 6319 8173
intro 8174
mp 7909 6318 8175
intro 8176
mp 7912 7970 8177
intro 8178
mp 7968 7969 8179
intro 8180
intro 8181
mp 6094 8182 7251
intro 8183
mp 6062 8184 7258
intro 8185
mp 6097 8186 2988
mp 7946 2988 8187
intro 8188
gen 8189
mp 6099 2988 8190
intro 8191
dne 8192
mp 7932 2988 8193
intro 8194
gen 8195
mp 6102 6146 8196
intro 8197
dne 8198
intro 8199
mp 2262 2988 2988
intro 8201
intro 8202
mp 2264 2988 8203
intro 8204
dne 8205
mp 2262 8200 8206
intro 8207
mp 2264 2988 7285
intro 8209
dne 8210
mp 1574 8208 8211
intro 8212
mp 2265 2988 2988
intro 8214
intro 8215
mp 2267 2988 8216
intro 8217
dne 8218
mp 2265 8213 8219
intro 8220
mp 2267 2988 7301
intro 8222
dne 8223
mp 251 8221 8224
intro 8225
mp 2268 8226 2988
mp 7918 2988 8227
intro 8228
gen 8229
mp 2270 2988 8230
intro 8231
dne 8232
mp 7907 2988 8233
intro 8234
gen 8235
mp 2273 2988 8236
intro 8237
dne 8238
intro 8239
intro 8240
gen 8241
gen 8242
gen 8243
gen 8244
mp 2342 7896 8245
intro 8246
imp 7736 89
imp 2154 7398
imp 2156 545
imp 8250 89
imp 8249 8251
imp 8252 89
imp 8253 89
imp 1977 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
spec 7735 0 2988
imp 7368 7398
imp 7369 545
imp 8262 89
imp 8261 8263
imp 8264 89
imp 8265 89
imp 1864 8266
imp 8267 89
spec 8257 1 2988
mp 8261 2988 7387
mp 8262 8270 7423
intro 8271
mp 8265 7381 8272
intro 8273
mp 8268 8269 8274
intro 8275
mp 8259 8260 8276
intro 8277
mp 8248 2988 8278
intro 8279
spec 7735 1 2988
imp 7368 7371
imp 7369 191
imp 8283 89
imp 8282 8284
imp 8285 89
imp 8286 89
imp 1864 8287
imp 8288 89
spec 2164 1 2988
mp 8282 2988 7382
mp 8283 8291 7387
intro 8292
mp 8286 7381 8293
intro 8294
mp 8289 8290 8295
intro 8296
mp 2166 8281 8297
intro 8298
mp 8248 2988 8299
intro 8300
mp 7369 8280 8301
intro 8302
dne 8303
mp 8248 2988 8304
intro 8305
gen 8306
mp 2147 7363 8307
intro 8308
dne 8309
gen 8310
gen 8311
mp 2171 8247 8312
intro 8313
= 6650 17
imp 8315 89
all 8316
imp 8317 89
imp 8318 191
= 25 256
imp 8320 89
all 8321
imp 8322 89
= 1227 424
imp 4805 89
imp 2028 8325
imp 8326 89
imp 8327 89
imp 301 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 1843
imp 8337 89
imp 8338 89
imp 8324 8339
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
imp 8323 8353
imp 8354 89
imp 8319 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
all 8360
imp 2149 8361
all 8362
imp 674 191
= 25 0
imp 8365 89
all 8366
imp 8367 89
= 1227 0
= 346 238
imp 8370 89
all 8371
imp 8372 89
+ 243 263
= 17 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8373 8379
imp 8380 89
imp 8381 89
imp 658 8382
imp 8383 89
imp 8384 89
imp 301 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 1843
imp 8394 89
imp 8395 89
imp 8369 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8368 8410
imp 8411 89
imp 8364 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
all 8417
ind 2149
imp 678 545
imp 216 89
all 8421
imp 8422 89
= 547 0
imp 8393 627
imp 8425 89
imp 8426 89
imp 8424 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8423 8441
imp 8442 89
imp 8420 8443
imp 8444 89
spec 8415 0 2988
imp 678 8445
spec 650 0 2988
spec 8447 1 8448
imp 7398 89
imp 8450 678
imp 97 8451
spec 210 0 2988
spec 8452 1 8453
mp 97 8454 7645
subst 191 0 1 2988 7422
mp 191 2988 8456
intro 8457
mp 8450 8455 8458
mp 678 8449 8459
mp 8445 8446 8460
intro 8461
mp 8417 2988 8462
intro 8463
imp 678 1380
imp 8393 1988
imp 8466 89
imp 8467 89
imp 8424 8468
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
imp 8423 8482
imp 8483 89
imp 8465 8484
imp 8485 89
spec 8415 51 2988
spec 1461 0 2988
subst 8486 0 1 4767 8488
mp 8486 8487 8489
intro 8490
mp 8417 2988 8491
intro 8492
mp 192 8464 8493
intro 8494
dne 8495
gen 8496
mp 8418 8419 8497
spec 198 1 2988
mp 192 8499 2988
= 2081 112
imp 8501 89
all 8502
imp 8503 89
imp 8504 191
= 113 384
imp 8506 89
all 8507
imp 8508 89
= 1879 274
imp 2115 1956
imp 8511 89
imp 8512 89
imp 8510 8513
imp 8514 89
imp 8515 89
all 8516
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
imp 8509 8527
imp 8528 89
imp 8505 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
= 346 17
imp 8535 89
all 8536
imp 8537 89
imp 8538 191
= 25 263
imp 8540 89
all 8541
imp 8542 89
= 1227 414
imp 1650 1843
imp 8545 89
imp 8546 89
imp 8544 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8543 8561
imp 8562 89
imp 8539 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
spec 8568 1 2988
= 1752 127
imp 8570 89
all 8571
imp 8572 89
imp 8573 191
= 128 345
imp 8575 89
all 8576
imp 8577 89
= 285 556
imp 1793 460
imp 8580 89
imp 8581 89
imp 8579 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8578 8596
imp 8597 89
imp 8574 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
= 346 256
imp 8604 89
all 8605
imp 8606 89
imp 8607 191
= 422 263
imp 8609 89
all 8610
imp 8611 89
= 2020 414
imp 1650 2059
imp 8614 89
imp 8615 89
imp 8613 8616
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
imp 8612 8630
imp 8631 89
imp 8608 8632
imp 8633 89
imp 8634 89
all 8635
imp 5458 89
all 8637
imp 8638 89
spec 8639 6 2988
+ 2603 1
= 8641 263
imp 8642 89
all 8643
imp 8644 89
imp 8645 191
= 5781 424
imp 8647 89
all 8648
imp 8649 89
= 5786 1237
= 169 2633
imp 8652 89
all 8653
imp 8654 89
imp 8655 341
all 8656
all 8657
* 3268 5
s 8659
= 346 8660
imp 8661 89
all 8662
imp 8663 89
* 1 8660
+ 8665 263
= 17 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8664 8671
imp 8672 89
imp 8673 89
imp 8658 8674
imp 8675 89
imp 8676 89
imp 301 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 5814
imp 8686 89
imp 8687 89
imp 8651 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8650 8702
imp 8703 89
imp 8646 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8573 216
imp 413 1800
imp 8711 89
imp 8712 89
imp 1793 8713
imp 8714 89
imp 8715 89
imp 8579 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8578 8730
imp 8731 89
imp 8710 8732
imp 8733 89
spec 8707 8 2988
= 8641 5
imp 8736 89
all 8737
imp 8738 89
= 18 0
imp 8739 8740
= 8 424
imp 8742 89
all 8743
imp 8744 89
= 547 1237
* 59 6048
= 8747 17
imp 8748 89
imp 451 8749
imp 8750 89
imp 8751 89
imp 618 8752
imp 8753 89
imp 8754 89
imp 8685 8755
imp 8756 89
imp 8757 89
imp 8746 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8745 8772
imp 8773 89
imp 8741 8774
imp 8775 89
= 1 127
refl 112
law 8778
subst 8777 112 168 2988 8779
= 346 112
imp 8781 89
all 8782
imp 8783 89
imp 8784 489
= 113 263
imp 8786 89
all 8787
imp 8788 89
= 1879 414
imp 1650 1931
imp 8791 89
imp 8792 89
imp 8790 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8789 8807
imp 8808 89
imp 8785 8809
imp 8810 89
= 17 0
imp 7464 8812
* 59 423
= 8814 17
imp 8815 89
imp 451 8816
imp 8817 89
imp 8818 89
imp 413 8819
imp 8820 89
imp 8821 89
imp 5437 8822
imp 8823 89
imp 8824 89
imp 7470 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 7469 8839
imp 8840 89
imp 8813 8841
imp 8842 89
= 3247 384
imp 8844 89
all 8845
imp 8846 89
imp 8847 191
= 385 423
imp 8849 89
all 8850
imp 8851 89
= 1690 584
imp 5437 1729
imp 8854 89
imp 8855 89
imp 8853 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8852 8870
imp 8871 89
imp 8848 8872
imp 8873 89
= 8641 384
imp 8875 89
all 8876
imp 8877 89
imp 8878 8365
= 385 424
imp 8880 89
all 8881
imp 8882 89
= 1690 1237
+ 423 127
* 59 8885
= 8886 17
imp 8887 89
imp 451 8888
imp 8889 89
imp 8890 89
imp 1726 8891
imp 8892 89
imp 8893 89
imp 8685 8894
imp 8895 89
imp 8896 89
imp 8884 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8883 8911
imp 8912 89
imp 8879 8913
imp 8914 89
imp 8874 8915
imp 8843 8916
= 275 263
imp 8918 89
all 8919
imp 8920 89
imp 8921 489
= 5781 273
imp 8923 89
all 8924
imp 8925 89
= 5786 286
imp 5811 1656
imp 8928 89
imp 8929 89
imp 375 8930
imp 8931 89
imp 8932 89
imp 8927 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8926 8947
imp 8948 89
imp 8922 8949
imp 8950 89
= 275 345
imp 8952 89
all 8953
imp 8954 89
imp 8955 191
= 346 273
imp 8957 89
all 8958
imp 8959 89
+ 556 112
= 8961 286
= 385 1768
imp 8963 89
all 8964
imp 8965 89
+ 1773 127
= 17 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8966 8972
imp 8973 89
imp 8974 89
imp 1765 8975
imp 8976 89
imp 8977 89
imp 301 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 457
imp 8987 89
imp 8988 89
imp 375 8989
imp 8990 89
imp 8991 89
imp 8962 8992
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
imp 9003 89
all 9004
imp 9005 89
imp 8960 9006
imp 9007 89
imp 8956 9008
imp 9009 89
+ 2991 1
= 9011 345
imp 9012 89
all 9013
imp 9014 89
imp 9015 216
= 346 274
imp 9017 89
all 9018
imp 9019 89
= 8961 386
= 346 4597
imp 9022 89
all 9023
imp 9024 89
+ 4602 263
= 17 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 9025 9031
imp 9032 89
imp 9033 89
imp 4595 9034
imp 9035 89
imp 9036 89
imp 301 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 8986 1800
imp 9046 89
imp 9047 89
imp 9045 9048
imp 9049 89
imp 9050 89
imp 9021 9051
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
imp 9062 89
all 9063
imp 9064 89
imp 9020 9065
imp 9066 89
imp 9016 9067
imp 9068 89
imp 9010 9069
imp 8951 9070
all 9071
imp 4668 489
imp 4708 1931
imp 9074 89
imp 9075 89
imp 4674 9076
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
imp 9087 89
all 9088
imp 9089 89
imp 4673 9090
imp 9091 89
imp 9073 9092
imp 9093 89
= 4364 256
imp 9095 89
all 9096
imp 9097 89
imp 9098 191
= 422 414
imp 9100 89
all 9101
imp 9102 89
= 2020 1229
imp 4708 2059
imp 9105 89
imp 9106 89
imp 9104 9107
imp 9108 89
imp 9109 89
all 9110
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
imp 9103 9121
imp 9122 89
imp 9099 9123
imp 9124 89
+ 3147 1
= 9126 256
imp 9127 89
all 9128
imp 9129 89
imp 9130 216
= 422 556
imp 9132 89
all 9133
imp 9134 89
= 2020 1623
= 346 4836
imp 9137 89
all 9138
imp 9139 89
+ 4841 263
= 17 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9140 9146
imp 9147 89
imp 9148 89
imp 4834 9149
imp 9150 89
imp 9151 89
imp 301 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 2118
imp 9161 89
imp 9162 89
imp 9136 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9135 9177
imp 9178 89
imp 9131 9179
imp 9180 89
imp 9125 9181
imp 9094 9182
all 9183
all 9184
spec 2144 127 2988
spec 9185 17 9186
spec 9072 5 9187
spec 8917 1 9188
mp 8811 9189 2988
mp 8634 9190 2988
subst 8776 168 112 8780 9191
mp 8734 8735 9192
intro 9193
mp 8709 2988 9194
intro 9195
gen 9196
mp 8636 8640 9197
intro 9198
dne 9199
mp 8603 2988 9200
intro 9201
gen 9202
mp 7360 8569 9203
intro 9204
dne 9205
mp 8534 2988 9206
intro 9207
gen 9208
mp 196 8500 9209
intro 9210
dne 9211
mp 8360 2988 9212
intro 9213
+ 325 1
= 9215 5
imp 9216 89
all 9217
imp 9218 89
imp 9219 1380
= 8 168
imp 9221 89
all 9222
imp 9223 89
= 547 345
imp 6106 341
all 9226
all 9227
imp 5204 89
imp 9228 9229
imp 9230 89
imp 9231 89
imp 301 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 1988
imp 9241 89
imp 9242 89
imp 9225 9243
imp 9244 89
imp 9245 89
all 9246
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
imp 9224 9257
imp 9258 89
imp 9220 9259
imp 9260 89
spec 8358 51 2988
= 6650 5
imp 9263 89
all 9264
imp 9265 89
imp 9266 1380
= 8 256
imp 9268 89
all 9269
imp 9270 89
= 547 424
imp 8336 1988
imp 9273 89
imp 9274 89
imp 9272 9275
imp 9276 89
imp 9277 89
all 9278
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
imp 9271 9289
imp 9290 89
imp 9267 9291
imp 9292 89
spec 1461 6 2988
subst 9293 0 1 4767 9294
mp 9261 9262 9295
intro 9296
mp 8360 2988 9297
intro 9298
mp 192 9214 9299
intro 9300
dne 9301
gen 9302
intro 9303
gen 9304
mp 8363 8498 9305
mp 2150 8314 9306
intro 9307
imp 1873 89
imp 3130 89
= 17 112
imp 9311 89
= 112 1
imp 9313 89
imp 9314 6697
imp 1047 9315
spec 210 17 2988
spec 9316 112 9317
= 346 5
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
= 8 263
imp 9324 89
all 9325
imp 9326 89
imp 9323 9327
spec 1465 112 2988
spec 9328 17 9329
mp 9309 9330 2988
mp 1878 9318 9331
subst 3194 17 112 2988 4246
mp 3130 2988 9333
intro 9334
mp 9312 9332 9335
imp 1756 8740
imp 1726 8752
imp 9338 89
imp 9339 89
imp 1793 9340
imp 9341 89
imp 9342 89
imp 1758 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 979 9357
imp 9358 89
imp 9337 9359
imp 9360 89
imp 1684 489
imp 1726 1656
imp 9363 89
imp 9364 89
imp 1650 9365
imp 9366 89
imp 9367 89
imp 1691 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 1689 9382
imp 9383 89
imp 9362 9384
imp 9385 89
imp 1609 8812
imp 1650 8822
imp 9388 89
imp 9389 89
imp 1615 9390
imp 9391 89
imp 9392 89
all 9393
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
imp 1614 9404
imp 9405 89
imp 9387 9406
imp 9407 89
+ 384 5
= 9409 263
= 112 0
imp 5779 9411
* 59 273
= 9413 17
imp 9414 89
imp 451 9415
imp 9416 89
imp 9417 89
imp 5811 9418
imp 9419 89
imp 9420 89
imp 5437 9421
imp 9422 89
imp 9423 89
imp 5787 9424
imp 9425 89
imp 9426 89
all 9427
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
imp 5785 9438
imp 9439 89
imp 9412 9440
imp 9441 89
= 3247 345
imp 9443 89
all 9444
imp 9445 89
imp 9446 191
= 346 423
imp 9448 89
all 9449
imp 9450 89
= 8961 584
imp 5437 8989
imp 9453 89
imp 9454 89
imp 9452 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9451 9469
imp 9470 89
imp 9447 9471
imp 9472 89
= 8641 345
imp 9474 89
all 9475
imp 9476 89
= 113 0
imp 9477 9478
= 346 424
imp 9480 89
all 9481
imp 9482 89
= 8961 1237
+ 273 127
* 59 9485
= 9486 17
imp 9487 89
imp 451 9488
imp 9489 89
imp 9490 89
imp 8986 9491
imp 9492 89
imp 9493 89
imp 8685 9494
imp 9495 89
imp 9496 89
imp 9484 9497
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
imp 9508 89
all 9509
imp 9510 89
imp 9483 9511
imp 9512 89
imp 9479 9513
imp 9514 89
imp 9473 9515
imp 9442 9516
imp 9410 9517
+ 345 17
= 9519 423
imp 1292 489
imp 1337 1656
imp 9522 89
imp 9523 89
imp 375 9524
imp 9525 89
imp 9526 89
imp 1301 9527
imp 9528 89
imp 9529 89
all 9530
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
imp 1299 9541
imp 9542 89
imp 9521 9543
imp 9544 89
= 275 424
imp 9546 89
all 9547
imp 9548 89
imp 9549 191
= 3247 273
imp 9551 89
all 9552
imp 9553 89
+ 1237 112
= 9555 286
= 385 8660
imp 9557 89
all 9558
imp 9559 89
+ 8665 127
= 17 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9560 9566
imp 9567 89
imp 9568 89
imp 8658 9569
imp 9570 89
imp 9571 89
imp 301 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 457
imp 9581 89
imp 9582 89
imp 375 9583
imp 9584 89
imp 9585 89
imp 9556 9586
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
imp 9597 89
all 9598
imp 9599 89
imp 9554 9600
imp 9601 89
imp 9550 9602
imp 9603 89
= 9011 424
imp 9605 89
all 9606
imp 9607 89
imp 9608 216
= 3247 274
imp 9610 89
all 9611
imp 9612 89
= 9555 386
imp 9580 1800
imp 9615 89
imp 9616 89
imp 9045 9617
imp 9618 89
imp 9619 89
imp 9614 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9613 9634
imp 9635 89
imp 9609 9636
imp 9637 89
imp 9604 9638
imp 9545 9639
imp 9520 9640
all 9641
+ 424 17
= 9643 273
= 4364 273
imp 9645 89
all 9646
imp 9647 89
imp 9648 489
+ 273 1
= 9650 414
imp 9651 89
all 9652
imp 9653 89
+ 286 112
= 9655 1229
= 385 350
imp 9657 89
all 9658
imp 9659 89
+ 355 127
= 17 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9660 9666
imp 9667 89
imp 9668 89
imp 344 9669
imp 9670 89
imp 9671 89
imp 301 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 1656
imp 9681 89
imp 9682 89
imp 4708 9683
imp 9684 89
imp 9685 89
imp 9656 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9654 9700
imp 9701 89
imp 9649 9702
imp 9703 89
= 4364 274
imp 9705 89
all 9706
imp 9707 89
imp 9708 191
= 275 414
imp 9710 89
all 9711
imp 9712 89
= 4587 1229
imp 4708 4625
imp 9715 89
imp 9716 89
imp 9714 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9713 9731
imp 9732 89
imp 9709 9733
imp 9734 89
= 9126 274
imp 9736 89
all 9737
imp 9738 89
imp 9739 216
= 275 556
imp 9741 89
all 9742
imp 9743 89
= 4587 1623
imp 4622 1800
imp 9746 89
imp 9747 89
imp 9160 9748
imp 9749 89
imp 9750 89
imp 9745 9751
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
imp 9744 9765
imp 9766 89
imp 9740 9767
imp 9768 89
imp 9735 9769
imp 9704 9770
imp 9644 9771
all 9772
all 9773
= 1604 414
imp 2351 489
imp 2393 1659
imp 9777 89
imp 9778 89
imp 2357 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 2356 9793
imp 9794 89
imp 9776 9795
imp 9796 89
= 2347 384
imp 9798 89
all 9799
imp 9800 89
imp 9801 191
= 385 584
imp 9803 89
all 9804
imp 9805 89
= 1690 376
imp 2393 1729
imp 9808 89
imp 9809 89
imp 9807 9810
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
imp 9821 89
all 9822
imp 9823 89
imp 9806 9824
imp 9825 89
imp 9802 9826
imp 9827 89
+ 2029 1
= 9829 384
imp 9830 89
all 9831
imp 9832 89
imp 9833 216
= 385 1237
imp 9835 89
all 9836
imp 9837 89
= 1690 1310
= 346 4959
imp 9840 89
all 9841
imp 9842 89
+ 4964 263
= 17 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9843 9849
imp 9850 89
imp 9851 89
imp 4957 9852
imp 9853 89
imp 9854 89
imp 301 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 1803
imp 9864 89
imp 9865 89
imp 9839 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9838 9880
imp 9881 89
imp 9834 9882
imp 9883 89
imp 9828 9884
imp 9797 9885
imp 9775 9886
all 9887
all 9888
all 9889
spec 1831 127 2988
spec 9890 112 9891
spec 9774 1 9892
spec 9642 17 9893
spec 9518 5 9894
mp 2016 9895 2988
mp 9408 9896 2988
mp 9386 9897 2988
mp 9361 2988 9898
intro 9899
gen 9900
mp 2018 9336 9901
intro 9902
dne 9903
mp 2139 2988 9904
intro 9905
imp 1756 191
imp 1793 1729
imp 9908 89
imp 9909 89
imp 1758 9910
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
imp 979 9924
imp 9925 89
imp 9907 9926
imp 9927 89
= 1 18
= 13 51
= 1 17
= 422 112
imp 9932 89
all 9933
imp 9934 89
imp 9935 1380
imp 5189 89
all 9937
imp 9938 89
= 1879 423
imp 1928 1437
imp 9941 89
imp 9942 89
imp 1264 9943
imp 9944 89
imp 9945 89
imp 9940 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9939 9960
imp 9961 89
imp 9936 9962
imp 9963 89
imp 9935 489
imp 1264 1931
imp 9966 89
imp 9967 89
imp 9940 9968
imp 9969 89
imp 9970 89
all 9971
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
imp 9939 9982
imp 9983 89
imp 9965 9984
imp 9985 89
= 385 127
imp 9987 89
all 9988
imp 9989 89
imp 9990 8812
= 128 127
imp 9992 89
all 9993
imp 9994 89
= 285 273
imp 1904 8822
imp 9997 89
imp 9998 89
imp 9996 9999
imp 10000 89
imp 10001 89
all 10002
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
imp 9995 10013
imp 10014 89
imp 9991 10015
imp 10016 89
imp 9990 191
imp 1904 460
imp 10019 89
imp 10020 89
imp 9996 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 9995 10035
imp 10036 89
imp 10018 10037
imp 10038 89
imp 10039 5401
imp 10017 10040
= 346 263
imp 10042 89
all 10043
imp 10044 89
imp 10045 489
= 5781 263
imp 10047 89
all 10048
imp 10049 89
= 5786 414
imp 1650 8930
imp 10052 89
imp 10053 89
imp 10051 10054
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
imp 10050 10068
imp 10069 89
imp 10046 10070
imp 10071 89
imp 10045 191
imp 1650 5814
imp 10074 89
imp 10075 89
imp 10051 10076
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
imp 10050 10090
imp 10091 89
imp 10073 10092
imp 10093 89
imp 10094 104
imp 10072 10095
all 10096
imp 5700 489
imp 5437 1931
imp 10099 89
imp 10100 89
imp 5706 10101
imp 10102 89
imp 10103 89
all 10104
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
imp 5705 10115
imp 10116 89
imp 10098 10117
imp 10118 89
imp 5727 104
imp 10119 10120
all 10121
all 10122
spec 1982 17 2988
spec 10123 17 10124
spec 10097 5 10125
spec 10041 51 10126
= 7 127
imp 10128 89
all 10129
imp 10130 89
imp 10131 8812
= 285 127
imp 1407 8822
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
imp 1047 10150
imp 10151 89
imp 10132 10152
imp 10153 89
subst 10154 112 17 2988 2988
mp 9986 10127 10155
spec 2009 17 2988
mp 9964 10156 10157
refl 5
law 10159
subst 9931 5 51 10158 10160
= 231 51
imp 1750 191
imp 1684 10163
spec 5461 168 5462
spec 10164 1 10165
= 7 384
imp 10167 89
all 10168
imp 10169 89
subst 8777 112 17 2988 8779
spec 92 168 2988
subst 10170 17 112 10171 10172
mp 2014 10166 10173
mp 2080 10174 2988
subst 4764 1 0 10175 4766
add0 51
law 10177
subst 10162 0 1 10176 10178
subst 9930 51 5 10161 10179
refl 8
law 10181
subst 9929 8 51 10180 10182
imp 10170 1380
= 1690 127
imp 1726 1437
imp 10186 89
imp 10187 89
imp 1407 10188
imp 10189 89
imp 10190 89
imp 10185 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 6697 10205
imp 10206 89
imp 10184 10207
imp 10208 89
= 256 193
refl 168
law 10211
subst 10210 17 112 10171 10212
spec 2009 168 2988
subst 10209 168 256 10213 10214
subst 9928 51 8 10183 10215
mp 2139 2988 10216
intro 10217
mp 9310 9906 10218
intro 10219
dne 10220
mp 2139 2988 10221
intro 10222
= 13 0
spec 5403 5 5463
mp 1873 10225 2988
mp 1952 10226 2988
subst 9931 5 0 10227 10160
= 2 0
= 113 256
imp 10230 89
all 10231
imp 10232 89
imp 1047 9322
imp 1609 10234
= 3247 5
imp 10236 89
all 10237
imp 10238 89
imp 108 10239
imp 5407 10240
all 10241
spec 125 256 2988
spec 10242 17 10243
spec 10235 168 10244
mp 1873 10245 2988
spec 102 17 2988
mp 10233 10246 10247
mp 2014 10166 10248
mp 2080 10249 2988
subst 4764 1 0 10250 4766
subst 10229 0 1 10251 7604
subst 10224 0 5 10228 10252
subst 9929 8 0 10253 10182
= 1752 5
imp 10255 89
all 10256
imp 10257 89
imp 10258 545
= 8 345
imp 10260 89
all 10261
imp 10262 89
= 547 556
imp 1793 627
imp 10265 89
imp 10266 89
imp 10264 10267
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
imp 10263 10281
imp 10282 89
imp 10259 10283
imp 10284 89
imp 10258 10285
spec 650 256 2988
spec 10286 168 10287
= 1752 6
imp 10289 89
all 10290
imp 10291 89
imp 9322 10292
spec 175 256 2988
spec 10293 17 10294
mp 1873 10295 2988
mp 2085 10288 10296
subst 9928 0 8 10254 10297
mp 2139 2988 10298
intro 10299
mp 9309 10223 10300
intro 10301
dne 10302
intro 10303
intro 10304
gen 10305
gen 10306
gen 10307
gen 10308
mp 2145 9308 10309
intro 10310
spec 1225 1 2988
= 169 17
imp 10313 89
all 10314
imp 10315 89
imp 10316 1380
imp 4763 89
all 10318
imp 10319 89
= 1227 263
imp 1288 1437
imp 10322 89
imp 10323 89
imp 583 10324
imp 10325 89
imp 10326 89
imp 10321 10327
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
imp 10338 89
all 10339
imp 10340 89
imp 10320 10341
imp 10342 89
imp 10317 10343
imp 10344 89
* 52 51
= 10346 1
+ 5 0
= 10348 5
+ 17 0
= 10350 17
= 1432 5
imp 10352 9964
imp 1490 10353
imp 1586 10354
imp 1586 10355
imp 10351 10356
+ 112 0
= 10358 112
imp 5764 89
imp 421 10360
imp 10361 89
imp 10362 89
imp 301 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
= 385 426
imp 10372 89
all 10373
imp 10374 89
+ 431 127
= 17 10376
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 10375 10381
imp 10382 89
imp 10383 89
imp 421 10384
imp 10385 89
imp 10386 89
imp 301 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 9990 1380
imp 413 1437
imp 10397 89
imp 10398 89
imp 1904 10399
imp 10400 89
imp 10401 89
imp 9996 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 9995 10416
imp 10417 89
imp 10396 10418
imp 10419 89
imp 1433 10420
imp 1490 10421
imp 10395 10422
imp 10371 10423
imp 10359 10424
all 10425
+ 127 0
= 10427 127
imp 10045 1380
imp 5811 1437
imp 10430 89
imp 10431 89
imp 1650 10432
imp 10433 89
imp 10434 89
imp 10051 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10050 10449
imp 10450 89
imp 10429 10451
imp 10452 89
imp 1433 10453
imp 1490 10454
imp 618 10455
imp 1407 10456
imp 10428 10457
all 10458
all 10459
= 3247 423
imp 10461 89
all 10462
imp 10463 89
imp 10464 1380
= 1295 423
imp 10466 89
all 10467
imp 10468 89
= 1300 584
imp 1337 1437
imp 10471 89
imp 10472 89
imp 5437 10473
imp 10474 89
imp 10475 89
imp 10470 10476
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
imp 10469 10490
imp 10491 89
imp 10465 10492
imp 10493 89
imp 1433 10494
imp 451 10495
imp 1288 10496
imp 583 10497
imp 10321 10498
all 10499
all 10500
all 10501
imp 4586 1293
= 9650 273
imp 10504 89
all 10505
imp 10506 89
= 9655 286
imp 9680 1343
imp 10509 89
imp 10510 89
imp 375 10511
imp 10512 89
imp 10513 89
imp 10508 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10507 10528
imp 10529 89
imp 10503 10530
imp 10531 89
imp 453 10532
imp 451 10533
imp 1928 10534
imp 1264 10535
imp 9940 10536
all 10537
all 10538
all 10539
all 10540
= 4364 423
imp 10542 89
all 10543
imp 10544 89
imp 10545 1293
= 1295 414
imp 10547 89
all 10548
imp 10549 89
= 1300 1229
imp 4708 1346
imp 10552 89
imp 10553 89
imp 10551 10554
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
imp 10550 10568
imp 10569 89
imp 10546 10570
imp 10571 89
imp 453 10572
imp 451 10573
imp 1288 10574
imp 1904 10575
imp 7337 10576
all 10577
all 10578
all 10579
all 10580
all 10581
spec 1378 5 2988
spec 10582 5 10583
spec 10541 51 10584
spec 10502 0 10585
spec 10460 1 10586
spec 10426 1 10587
spec 10357 51 10588
mp 10349 10589 4769
mp 1181 10590 2988
mp 1181 10591 2988
mp 670 10592 2988
* 5 51
* 10594 51
= 10595 1
spec 53 1 2988
= 10595 52
refl 10346
law 10599
subst 10598 52 1 10597 10600
subst 10596 52 1 10597 10601
mp 10347 10593 10602
mp 10345 2988 10603
intro 10604
gen 10605
mp 1224 10312 10606
intro 10607
dne 10608
gen 10609
mp 2010 10311 10610
intro 10611
= 422 558
imp 10613 89
all 10614
imp 10615 89
+ 563 112
= 17 10617
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 10616 10622
imp 10623 89
imp 10624 89
imp 555 10625
imp 10626 89
imp 10627 89
imp 301 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
spec 1225 127 2988
= 127 112
imp 451 89
all 10641
spec 1225 17 2988
= 263 127
= 69 193
imp 10645 89
all 10646
= 59 0
imp 10648 89
spec 198 59 2988
= 0 59
imp 678 8450
spec 189 0 2988
spec 10652 59 10653
= 231 148
imp 10655 89
all 10656
imp 10657 89
imp 678 10658
imp 910 10659
spec 685 5 2988
spec 10660 1 10661
= 422 388
imp 10663 89
all 10664
imp 10665 89
+ 393 112
= 17 10667
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 10666 10672
imp 10673 89
imp 10674 89
imp 383 10675
imp 10676 89
imp 10677 89
imp 301 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 678
spec 1834 423 2988
spec 10687 5 10688
mp 1928 10689 2988
mp 674 10662 10690
= 422 593
imp 10692 89
all 10693
imp 10694 89
+ 598 112
= 17 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
imp 10703 89
imp 591 10704
imp 10705 89
imp 10706 89
imp 301 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 678
spec 1834 112 2988
spec 10716 1 10717
mp 451 10718 2988
mp 678 10691 10719
mp 682 10654 10720
= 1 69
refl 59
law 10723
subst 10722 59 0 2988 10724
mp 10651 10721 10725
intro 10726
mp 10649 10650 10727
= 423 263
* 423 193
* 263 193
= 10730 10731
* 273 193
= 10733 10730
= 273 423
imp 10734 10735
* 414 193
= 10737 221
= 414 5
imp 10738 10739
all 10740
spec 229 423 2988
spec 10741 263 10742
spec 10736 1 10743
* 273 1
* 423 1
= 10745 10746
* 273 781
= 10748 1
* 69 423
* 263 69
* 781 273
= 10752 1
* 69 263
* 781 423
= 10755 1
* 17 263
* 5 10757
* 423 781
= 1 10759
= 10759 1
* 5 17
* 263 10762
* 17 112
* 423 10764
= 10765 1
* 263 17
* 5 10767
* 423 112
* 17 10769
= 10770 70
* 1 423
= 10746 10772
spec 66 263 2988
spec 10773 17 10774
refl 10768
law 10776
subst 10771 10767 10757 10775 10777
* 5 263
* 10779 17
* 17 423
* 10781 1
* 17 10746
= 10782 10783
* 148 1
* 112 59
= 10785 10786
all 10787
spec 86 5 2988
spec 10788 263 10789
spec 10784 17 10790
* 263 5
* 10792 17
* 423 17
* 10794 112
* 1 112
= 10795 10796
spec 10773 5 10774
refl 10793
law 10799
subst 10797 10792 10779 10798 10800
= 1 10795
* 10794 1
* 423 70
= 10803 10804
* 273 5
* 10806 1
* 273 59
= 10807 10808
all 10809
spec 86 263 2988
spec 10810 5 10811
spec 10805 17 10812
subst 10802 10793 10763 10813 10800
subst 10766 10793 10780 10801 10814
subst 10766 10780 10768 10791 10815
subst 10766 10768 10758 10778 10816
= 10759 10746
= 687 10796
spec 66 17 2988
spec 10819 5 10820
refl 10751
law 10822
subst 10818 69 10762 10821 10823
subst 10761 10763 10758 10817 10824
subst 10760 10751 10758 10825 10823
* 10762 263
* 10764 1
* 17 687
= 10828 10829
spec 10788 17 10789
spec 10830 263 10831
= 10755 10772
refl 10754
law 10834
subst 10833 69 10762 10821 10835
subst 10756 10827 10758 10832 10836
subst 10756 10758 10751 10826 10837
= 1 10755
= 3247 1625
imp 10840 89
all 10841
imp 10842 89
+ 1630 423
= 17 10844
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 10843 10849
imp 10850 89
imp 10851 89
imp 1622 10852
imp 10853 89
imp 10854 89
imp 301 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
= 9485 414
= 2347 414
imp 10865 89
all 10866
imp 10867 89
= 263 0
imp 10868 10869
+ 414 1
= 10871 584
imp 10872 89
all 10873
imp 10874 89
+ 1229 112
= 10876 376
= 385 4683
imp 10878 89
all 10879
imp 10880 89
+ 4688 127
= 17 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10881 10887
imp 10888 89
imp 10889 89
imp 4681 10890
imp 10891 89
imp 10892 89
imp 301 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
* 59 584
= 10902 17
imp 10903 89
imp 451 10904
imp 10905 89
imp 10906 89
imp 10901 10907
imp 10908 89
imp 10909 89
imp 2393 10910
imp 10911 89
imp 10912 89
imp 10877 10913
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
imp 10924 89
all 10925
imp 10926 89
imp 10875 10927
imp 10928 89
imp 10870 10929
imp 10930 89
imp 7070 7134
* 59 286
= 10933 17
imp 10934 89
imp 451 10935
imp 10936 89
imp 10937 89
imp 7102 10938
imp 10939 89
imp 10940 89
imp 2223 10941
imp 10942 89
imp 10943 89
imp 7078 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 7076 10958
imp 10959 89
imp 10932 10960
imp 10961 89
+ 414 263
= 10963 584
= 275 1312
imp 10965 89
all 10966
imp 10967 89
+ 1317 273
= 17 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 89
imp 1309 10977
imp 10978 89
imp 10979 89
imp 301 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
* 687 423
= 10989 127
imp 10636 10990
imp 10863 10991
imp 10988 10992
imp 10964 10993
imp 10962 10994
= 273 0
imp 6835 10996
* 59 1229
= 10998 17
imp 10999 89
imp 451 11000
imp 11001 89
imp 11002 89
imp 6867 11003
imp 11004 89
imp 11005 89
imp 2780 11006
imp 11007 89
imp 11008 89
imp 6843 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 6841 11023
imp 11024 89
imp 10997 11025
imp 11026 89
+ 584 423
= 11028 286
= 4364 350
imp 11030 89
all 11031
imp 11032 89
+ 355 414
= 17 11034
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 11033 11039
imp 11040 89
imp 11041 89
imp 344 11042
imp 11043 89
imp 11044 89
imp 301 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
= 422 1239
imp 11054 89
all 11055
imp 11056 89
+ 1244 112
= 17 11058
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 11057 11063
imp 11064 89
imp 11065 89
imp 1236 11066
imp 11067 89
imp 11068 89
imp 301 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
= 9413 263
imp 11077 11078
imp 1337 11079
imp 11053 11080
imp 11029 11081
imp 11027 11082
all 11083
= 414 0
imp 6953 11085
* 59 376
= 11087 17
imp 11088 89
imp 451 11089
imp 11090 89
imp 11091 89
imp 6985 11092
imp 11093 89
imp 11094 89
imp 3073 11095
imp 11096 89
imp 11097 89
imp 6961 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 6959 11112
imp 11113 89
imp 11086 11114
imp 11115 89
+ 286 273
= 11117 1229
imp 10686 1339
imp 9680 11119
imp 4708 11120
imp 11118 11121
imp 11116 11122
all 11123
all 11124
= 3578 376
imp 11126 89
all 11127
imp 11128 89
= 584 0
imp 11129 11130
+ 376 1
= 11132 347
imp 11133 89
all 11134
imp 11135 89
+ 302 112
= 11137 2195
= 385 3048
imp 11139 89
all 11140
imp 11141 89
+ 3053 127
= 17 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11142 11148
imp 11149 89
imp 11150 89
imp 3045 11151
imp 11152 89
imp 11153 89
imp 301 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
* 59 347
= 11163 17
imp 11164 89
imp 451 11165
imp 11166 89
imp 11167 89
imp 11162 11168
imp 11169 89
imp 11170 89
imp 3622 11171
imp 11172 89
imp 11173 89
imp 11138 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11136 11188
imp 11189 89
imp 11131 11190
imp 11191 89
imp 451 10903
imp 10901 11193
imp 2393 11194
imp 10877 11195
imp 11192 11196
all 11197
all 11198
all 11199
= 3857 347
imp 11201 89
all 11202
imp 11203 89
imp 11204 1293
+ 347 1
= 11206 1302
imp 11207 89
all 11208
imp 11209 89
+ 2195 112
= 11211 2358
= 385 3597
imp 11213 89
all 11214
imp 11215 89
+ 3602 127
= 17 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11216 11222
imp 11223 89
imp 11224 89
imp 3595 11225
imp 11226 89
imp 11227 89
imp 301 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 1343
imp 11237 89
imp 11238 89
imp 3901 11239
imp 11240 89
imp 11241 89
imp 11212 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11210 11256
imp 11257 89
imp 11205 11258
imp 11259 89
imp 7102 1592
imp 2223 11261
imp 7078 11262
imp 11260 11263
all 11264
all 11265
all 11266
all 11267
= 4104 423
imp 11269 89
all 11270
imp 11271 89
imp 11272 1293
= 1295 302
imp 11274 89
all 11275
imp 11276 89
= 1300 2187
imp 4148 1346
imp 11279 89
imp 11280 89
imp 11278 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11277 11295
imp 11296 89
imp 11273 11297
imp 11298 89
= 1227 1302
imp 2780 1593
imp 11300 11301
imp 11299 11302
all 11303
all 11304
all 11305
all 11306
all 11307
spec 1602 414 2988
spec 11308 273 11309
spec 11268 263 11310
spec 11200 127 11311
spec 11125 112 11312
spec 11084 17 11313
spec 10995 5 11314
mp 10931 11315 2988
mp 10864 11316 2988
mp 10863 11317 2988
mp 1904 11318 2988
mp 618 11319 2988
subst 10839 10754 112 11320 10835
subst 3192 10754 10751 10838 11321
imp 10868 7134
imp 10901 10938
imp 11324 89
imp 11325 89
imp 2393 11326
imp 11327 89
imp 11328 89
imp 10877 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 10875 11343
imp 11344 89
imp 11323 11345
imp 11346 89
imp 7070 10996
imp 7102 11003
imp 11349 89
imp 11350 89
imp 2223 11351
imp 11352 89
imp 11353 89
imp 7078 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 7076 11368
imp 11369 89
imp 11348 11370
imp 11371 89
* 687 273
= 11373 127
imp 10636 11374
imp 10863 11375
imp 10988 11376
imp 10964 11377
imp 11372 11378
imp 6835 11085
imp 6867 11092
imp 11381 89
imp 11382 89
imp 2780 11383
imp 11384 89
imp 11385 89
imp 6843 11386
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
imp 11397 89
all 11398
imp 11399 89
imp 6841 11400
imp 11401 89
imp 11380 11402
imp 11403 89
= 1338 263
imp 11077 11405
imp 1337 11406
imp 11053 11407
imp 11029 11408
imp 11404 11409
all 11410
imp 6953 11130
imp 6985 11168
imp 11413 89
imp 11414 89
imp 3073 11415
imp 11416 89
imp 11417 89
imp 6961 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 6959 11432
imp 11433 89
imp 11412 11434
imp 11435 89
imp 10686 10903
imp 9680 11437
imp 4708 11438
imp 11118 11439
imp 11436 11440
all 11441
all 11442
= 286 0
imp 11129 11444
* 59 1302
= 11446 17
imp 11447 89
imp 451 11448
imp 11449 89
imp 11450 89
imp 11162 11451
imp 11452 89
imp 11453 89
imp 3622 11454
imp 11455 89
imp 11456 89
imp 11138 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11136 11471
imp 11472 89
imp 11445 11473
imp 11474 89
imp 451 10934
imp 10901 11476
imp 2393 11477
imp 10877 11478
imp 11475 11479
all 11480
all 11481
all 11482
spec 11268 423 11310
spec 11483 127 11484
spec 11443 112 11485
spec 11411 17 11486
spec 11379 5 11487
mp 11347 11488 2988
mp 10864 11489 2988
mp 10863 11490 2988
mp 1904 11491 2988
mp 618 11492 2988
subst 10753 112 10751 11322 11493
* 5 10781
= 1 10752
* 10762 423
spec 10830 423 10831
* 1 273
= 10752 11499
refl 10750
law 11501
subst 11500 69 10762 10821 11502
subst 10753 11497 11495 11498 11503
subst 11496 10750 11495 11504 11502
* 423 10762
* 273 10764
= 11507 1
* 5 10794
* 273 112
* 17 11510
= 11511 70
= 10745 11499
spec 66 423 2988
spec 11513 17 11514
refl 11509
law 11516
subst 11512 10794 10781 11515 11517
* 5 423
* 11519 17
* 17 273
* 11521 1
* 17 10745
= 11522 11523
spec 10788 423 10789
spec 11524 17 11525
* 423 5
* 11527 17
* 273 17
* 11529 112
= 11530 10796
spec 11513 5 11514
refl 11528
law 11533
subst 11531 11527 11519 11532 11534
= 1 11530
* 11529 1
* 273 70
= 11537 11538
* 414 5
* 11540 1
* 414 59
= 11541 11542
all 11543
spec 86 423 2988
spec 11544 5 11545
spec 11539 17 11546
subst 11536 11528 11506 11547 11534
subst 11508 11528 11520 11535 11548
subst 11508 11520 11509 11526 11549
subst 11508 11509 11495 11518 11550
= 10748 10745
* 423 69
refl 11553
law 11554
subst 11552 69 10762 10821 11555
subst 10749 11506 11495 11551 11556
subst 10749 11495 10750 11505 11557
subst 10749 10750 10751 11494 11558
subst 10747 69 193 2988 11559
mp 10732 10744 11560
mp 10729 2988 11561
intro 11562
gen 11563
mp 10647 10728 11564
intro 11565
dne 11566
mp 10644 2988 11567
intro 11568
gen 11569
mp 10642 10643 11570
intro 11571
dne 11572
mp 10640 2988 11573
intro 11574
gen 11575
mp 10638 10639 11576
intro 11577
dne 11578
mp 3130 2988 11579
intro 11580
gen 11581
mp 10638 10639 11582
intro 11583
dne 11584
mp 37 2988 11585
intro 11586
gen 11587
mp 1877 9331 11588
intro 11589
dne 11590
mp 104 2988 11591
intro 11592
subst 4764 1 0 5466 4766
subst 5401 0 1 11594 10227
mp 104 2988 11595
intro 11596
mp 9309 11593 11597
intro 11598
dne 11599
intro 11600
intro 11601
gen 11602
gen 11603
gen 11604
gen 11605
mp 1983 10612 11606
intro 11607
mp 1840 2988 2988
intro 11609
intro 11610
mp 1863 2988 11611
intro 11612
dne 11613
mp 1839 11614 2988
intro 11615
intro 11616
gen 11617
gen 11618
gen 11619
mp 1869 11608 11620
intro 11621
imp 1517 678
all 11623
imp 1834 11624
all 11625
imp 1490 678
all 11627
ind 1834
spec 1492 1 2988
mp 1490 11630 2988
subst 4764 1 51 11631 4766
spec 235 0 2988
subst 678 51 1 11632 11633
intro 11634
gen 11635
mp 11628 11629 11636
= 169 274
imp 11638 89
all 11639
imp 11640 89
imp 11641 341
all 11642
all 11643
imp 5680 89
imp 11644 11645
imp 11646 89
imp 11647 89
imp 301 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
= 5 736
imp 11657 89
imp 451 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11656 11663
spec 1561 5 2988
spec 11664 1 11665
mp 1517 11666 2988
subst 9931 5 1552 2988 10160
= 231 256
imp 11669 89
all 11670
imp 11671 89
= 231 384
imp 11673 89
all 11674
imp 11675 89
= 231 980
imp 11677 89
all 11678
imp 11679 89
imp 678 11680
imp 11676 11681
spec 685 168 2988
spec 11682 1 11683
spec 235 17 2988
mp 11672 11684 11685
imp 451 678
spec 11687 1 2988
mp 1551 11688 2988
mp 678 11686 11689
subst 678 1552 5 11668 11690
intro 11691
mp 1553 2988 2988
intro 11693
intro 11694
mp 1555 2988 11695
intro 11696
dne 11697
mp 1553 11692 11698
intro 11699
mp 1551 2988 2988
intro 11701
intro 11702
mp 1555 2988 11703
intro 11704
dne 11705
mp 1551 11700 11706
intro 11707
mp 1556 11708 2988
mp 674 2988 11709
intro 11710
gen 11711
mp 1558 11667 11712
intro 11713
dne 11714
intro 11715
gen 11716
intro 11717
gen 11718
mp 11626 11637 11719
mp 1835 11622 11720
intro 11721
imp 9477 8740
imp 8986 8752
imp 11724 89
imp 11725 89
imp 8685 11726
imp 11727 89
imp 11728 89
imp 9484 11729
imp 11730 89
imp 11731 89
all 11732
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
imp 9483 11743
imp 11744 89
imp 11723 11745
imp 11746 89
= 6120 0
imp 9608 11748
* 59 6147
= 11750 17
imp 11751 89
imp 451 11752
imp 11753 89
imp 11754 89
imp 9580 11755
imp 11756 89
imp 11757 89
imp 9045 11758
imp 11759 89
imp 11760 89
imp 9614 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 9613 11775
imp 11776 89
imp 11749 11777
imp 11778 89
imp 9739 8424
* 59 6176
= 11781 17
imp 11782 89
imp 451 11783
imp 11784 89
imp 11785 89
imp 4622 11786
imp 11787 89
imp 11788 89
imp 9160 11789
imp 11790 89
imp 11791 89
imp 9745 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 9744 11806
imp 11807 89
imp 11780 11808
imp 11809 89
* 345 1
* 425 11811
* 11812 547
* 274 17
= 11813 11814
* 556 112
s 11816
+ 11817 1
= 11818 3394
imp 11819 89
all 11820
imp 11821 89
+ 3399 11816
= 17 11823
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
imp 11822 11828
imp 11829 89
imp 11830 89
imp 9228 11831
imp 11832 89
imp 11833 89
imp 301 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
* 1237 127
s 11843
+ 11844 1
= 11845 2031
imp 11846 89
all 11847
imp 11848 89
+ 2036 11843
= 17 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 11849 11855
imp 11856 89
imp 11857 89
imp 2028 11858
imp 11859 89
imp 11860 89
imp 301 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
* 386 263
s 11870
+ 11871 1
= 11872 1701
imp 11873 89
all 11874
imp 11875 89
+ 1706 11870
= 17 11877
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 11876 11882
imp 11883 89
imp 11884 89
imp 1698 11885
imp 11886 89
imp 11887 89
imp 301 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
+ 424 345
= 11897 274
+ 274 424
= 11899 556
* 1623 423
s 11901
+ 11902 1
= 11903 1768
imp 11904 89
all 11905
imp 11906 89
+ 1773 11901
= 17 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 11907 11913
imp 11914 89
imp 11915 89
imp 1765 11916
imp 11917 89
imp 11918 89
imp 301 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 3685 89
imp 2028 11928
imp 11929 89
imp 11930 89
imp 301 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
* 11814 1
* 11940 1794
= 11941 11816
= 9829 556
imp 11943 89
all 11944
imp 11945 89
= 1794 0
imp 11946 11947
= 4364 1237
imp 11949 89
all 11950
imp 11951 89
= 4826 1310
+ 584 414
* 59 11954
= 11955 17
imp 11956 89
imp 451 11957
imp 11958 89
imp 11959 89
imp 4861 11960
imp 11961 89
imp 11962 89
imp 9863 11963
imp 11964 89
imp 11965 89
imp 11953 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11952 11980
imp 11981 89
imp 11948 11982
imp 11983 89
imp 11942 11984
imp 11939 11985
imp 11896 11986
imp 11927 11987
imp 11900 11988
+ 556 274
= 11990 1237
* 1310 273
s 11992
+ 11993 1
= 11994 8660
imp 11995 89
all 11996
imp 11997 89
+ 8665 11992
= 17 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11998 12004
imp 12005 89
imp 12006 89
imp 8658 12007
imp 12008 89
imp 12009 89
imp 301 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 3964 89
imp 1698 12019
imp 12020 89
imp 12021 89
imp 301 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
= 8747 11843
+ 1699 1
= 12032 1237
imp 12033 89
all 12034
imp 12035 89
= 6048 0
imp 12036 12037
= 2347 386
imp 12039 89
all 12040
imp 12041 89
= 4949 348
= 169 3046
imp 12044 89
all 12045
imp 12046 89
imp 12047 341
all 12048
all 12049
s 2196
* 12051 5
s 12052
= 346 12053
imp 12054 89
all 12055
imp 12056 89
* 1 12053
+ 12058 263
= 17 12059
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 12057 12064
imp 12065 89
imp 12066 89
imp 12050 12067
imp 12068 89
imp 12069 89
imp 301 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
+ 286 584
* 59 12079
= 12080 17
imp 12081 89
imp 451 12082
imp 12083 89
imp 12084 89
imp 4984 12085
imp 12086 89
imp 12087 89
imp 12078 12088
imp 12089 89
imp 12090 89
imp 12043 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12042 12105
imp 12106 89
imp 12038 12107
imp 12108 89
imp 12031 12109
imp 12030 12110
imp 8986 12111
imp 12018 12112
imp 11991 12113
all 12114
+ 1237 556
= 12116 386
= 422 1768
imp 12118 89
all 12119
imp 12120 89
+ 1773 112
= 17 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12121 12127
imp 12128 89
imp 12129 89
imp 1765 12130
imp 12131 89
imp 12132 89
imp 301 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
= 2623 386
imp 12142 89
all 12143
imp 12144 89
= 6147 0
imp 12145 12146
= 2176 1623
imp 12148 89
all 12149
imp 12150 89
+ 348 112
= 12152 2633
= 385 12053
imp 12154 89
all 12155
imp 12156 89
+ 12058 127
= 17 12158
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 12157 12163
imp 12164 89
imp 12165 89
imp 12050 12166
imp 12167 89
imp 12168 89
imp 301 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
+ 1229 286
* 59 12178
= 12179 17
imp 12180 89
imp 451 12181
imp 12182 89
imp 12183 89
imp 12177 12184
imp 12185 89
imp 12186 89
imp 2672 12187
imp 12188 89
imp 12189 89
imp 12153 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12151 12204
imp 12205 89
imp 12147 12206
imp 12207 89
imp 11751 12208
imp 12141 12209
imp 9580 12210
imp 9045 12211
imp 12117 12212
all 12213
all 12214
= 3269 1623
imp 12216 89
all 12217
imp 12218 89
= 6176 0
imp 12219 12220
= 2736 1310
imp 12222 89
all 12223
imp 12224 89
+ 2633 112
= 12226 2366
= 385 2647
imp 12228 89
all 12229
imp 12230 89
+ 2652 127
= 17 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 12231 12237
imp 12238 89
imp 12239 89
imp 2643 12240
imp 12241 89
imp 12242 89
imp 301 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
+ 376 1229
* 59 12252
= 12253 17
imp 12254 89
imp 451 12255
imp 12256 89
imp 12257 89
imp 12251 12258
imp 12259 89
imp 12260 89
imp 3315 12261
imp 12262 89
imp 12263 89
imp 12227 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12225 12278
imp 12279 89
imp 12221 12280
imp 12281 89
imp 11782 12282
imp 451 12283
imp 4622 12284
imp 9160 12285
imp 9745 12286
all 12287
all 12288
all 12289
= 3467 1310
imp 12291 89
all 12292
imp 12293 89
imp 12294 1293
= 3027 348
imp 12296 89
all 12297
imp 12298 89
+ 2366 112
= 12300 2196
= 385 3290
imp 12302 89
all 12303
imp 12304 89
+ 3295 127
= 17 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12305 12311
imp 12312 89
imp 12313 89
imp 3287 12314
imp 12315 89
imp 12316 89
imp 301 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 1343
imp 12326 89
imp 12327 89
imp 3514 12328
imp 12329 89
imp 12330 89
imp 12301 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 12299 12345
imp 12346 89
imp 12295 12347
imp 12348 89
imp 453 12349
imp 451 12350
imp 4861 12351
imp 9863 12352
imp 11953 12353
all 12354
all 12355
all 12356
all 12357
= 1227 348
= 3746 423
imp 12360 89
all 12361
imp 12362 89
imp 12363 1293
= 1295 2633
imp 12365 89
all 12366
imp 12367 89
= 1300 2644
imp 3793 1346
imp 12370 89
imp 12371 89
imp 12369 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12368 12386
imp 12387 89
imp 12364 12388
imp 12389 89
imp 453 12390
imp 451 12391
imp 1288 12392
imp 12078 12393
imp 12359 12394
all 12395
all 12396
all 12397
all 12398
all 12399
spec 1378 274 2988
spec 12400 424 12401
spec 12358 547 12402
spec 12290 345 12403
spec 12215 11814 12404
spec 12115 425 12405
spec 11989 11811 12406
= 11899 1
+ 424 263
s 12409
+ 274 423
s 12411
= 12412 193
refl 12410
law 12414
subst 12413 12409 273 2988 12415
+ 263 423
+ 51 12417
+ 51 12418
= 1 12412
= 12412 1
+ 12418 51
+ 423 273
+ 51 12423
+ 12424 51
= 12425 1
+ 12417 51
+ 51 12427
+ 12423 51
+ 51 12429
= 12430 231
= 12429 1
+ 51 423
+ 263 12433
+ 423 231
+ 51 1295
= 12435 12436
+ 273 8
+ 5 9650
= 12438 12439
all 12440
spec 34 263 2988
spec 12441 51 12442
spec 12437 423 12443
+ 423 51
+ 263 12445
+ 273 51
+ 423 12447
= 12448 1295
+ 1 273
= 9650 12450
spec 15 423 2988
spec 12451 51 12452
refl 12446
law 12454
subst 12449 12445 12433 12453 12455
+ 12423 1
+ 423 9650
= 12457 12458
+ 273 5
+ 12460 1
= 12461 12438
all 12462
spec 23 263 2988
spec 12463 423 12464
spec 12459 51 12465
subst 12432 12446 12434 12456 12466
subst 12432 12434 12418 12444 12467
refl 12428
law 12469
subst 12431 12427 12418 12468 12470
+ 12424 1
+ 51 12457
= 12472 12473
+ 51 5
+ 12475 1
+ 51 8
= 12476 12477
all 12478
spec 23 51 2988
spec 12479 12417 12480
spec 12474 51 12481
subst 12426 12428 12419 12471 12482
s 12418
= 1 12425
+ 12418 0
s 12486
+ 12424 0
s 12488
= 12489 193
add0 12418
law 12491
refl 12487
law 12493
subst 12490 12486 12418 12492 12494
addS 12418 0
law 12496
subst 12426 12487 12484 12495 12497
refl 12422
law 12499
subst 12485 12422 12484 12498 12500
= 12411 1
+ 12433 263
+ 51 273
+ 12504 423
= 12505 1
+ 51 6048
+ 51 6147
= 12508 231
spec 12451 263 12452
refl 12507
law 12511
subst 12509 6048 12417 12510 12512
+ 12504 1
+ 51 9650
= 12514 12515
spec 12479 423 12480
spec 12516 263 12517
subst 12506 12507 12418 12513 12518
+ 1 423
= 12411 12520
= 274 1
= 1 12447
= 12447 1
+ 423 0
s 12525
+ 273 0
s 12527
= 12528 193
add0 423
law 12530
refl 12526
law 12532
subst 12529 12525 423 12531 12533
addS 423 0
law 12535
subst 12524 12526 424 12534 12536
refl 12445
law 12538
subst 12523 12445 424 12537 12539
subst 12522 12445 12433 12453 12540
refl 12409
law 12542
subst 12521 424 12433 12541 12543
subst 12502 12503 12418 12519 12544
subst 12413 12409 12418 12545 12415
subst 12421 12484 12422 12501 12546
subst 12421 12422 12419 12483 12547
subst 12420 12410 12419 12548 12415
+ 51 263
+ 12433 12550
+ 12504 12433
= 12552 1
+ 423 12550
+ 51 12554
+ 273 12433
+ 51 12556
= 12557 231
= 12556 1
+ 273 231
= 12560 12515
+ 414 8
+ 5 10871
= 12562 12563
all 12564
spec 34 423 2988
spec 12565 51 12566
spec 12561 263 12567
subst 12559 12507 12418 12513 12568
refl 12555
law 12570
subst 12558 12554 12418 12569 12571
spec 12516 12550 12517
subst 12553 12555 12419 12572 12573
+ 12433 345
+ 12504 424
= 12576 12514
= 424 1
+ 263 51
= 1295 12520
spec 15 263 2988
spec 12580 51 12581
= 1 12445
= 12445 1
+ 263 0
s 12585
= 12526 193
add0 263
law 12588
refl 12586
law 12590
subst 12587 12585 263 12589 12591
addS 263 0
law 12593
subst 12584 12586 345 12592 12594
refl 12579
law 12596
subst 12583 12579 345 12595 12597
subst 12578 12579 12550 12582 12598
refl 12575
law 12600
subst 12577 345 12550 12599 12601
+ 1 424
= 11899 12603
refl 11897
law 12605
subst 12604 424 12433 12541 12606
subst 12408 12575 12551 12602 12607
subst 12408 12551 12419 12574 12608
subst 12408 12419 12410 12549 12609
subst 12408 12410 274 12416 12610
mp 11898 12407 12611
= 422 1625
imp 12613 89
all 12614
imp 12615 89
+ 1630 112
= 17 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12616 12622
imp 12623 89
imp 12624 89
imp 1622 12625
imp 12626 89
imp 12627 89
imp 301 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
* 1623 112
s 12637
+ 12638 1
= 12639 1768
imp 12640 89
all 12641
imp 12642 89
+ 1773 12637
= 17 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 12643 12649
imp 12650 89
imp 12651 89
imp 1765 12652
imp 12653 89
imp 12654 89
imp 301 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 12636 12663
spec 1221 273 2988
spec 12664 17 12665
mp 1904 12666 2988
mp 11896 12612 12667
* 386 112
s 12669
+ 12670 1
= 12671 1701
imp 12672 89
all 12673
imp 12674 89
+ 1706 12669
= 17 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 12675 12681
imp 12682 89
imp 12683 89
imp 1698 12684
imp 12685 89
imp 12686 89
imp 301 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 10686 12695
spec 1221 423 2988
spec 12696 5 12697
mp 1928 12698 2988
mp 11869 12668 12699
+ 6818 1
= 12701 2031
imp 12702 89
all 12703
imp 12704 89
+ 2036 6817
= 17 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12705 12711
imp 12712 89
imp 12713 89
imp 2028 12714
imp 12715 89
imp 12716 89
imp 301 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 11077 12725
spec 1221 263 2988
spec 12726 1 12727
mp 10636 12728 2988
mp 11842 12700 12729
* 11814 425
* 12731 1794
= 12732 1
* 5 11811
* 12734 127
* 424 12735
* 425 1
* 12737 112
* 345 12738
+ 12736 12739
* 17 425
* 12741 263
* 274 12742
* 11814 5
* 12744 127
* 424 12745
+ 12743 12746
= 12747 1
* 424 17
* 345 17
+ 12749 12750
* 274 112
* 424 112
+ 12752 12753
* 193 112
= 12754 12755
= 1 414
= 1 12411
subst 12758 12409 273 2988 12543
refl 273
law 12760
subst 12757 273 12409 12759 12761
= 12754 1
+ 10757 10781
+ 17 12764
+ 17 12765
* 12410 17
* 12412 112
= 1 12768
= 12768 1
* 12419 17
+ 51 12424
* 12772 112
= 12773 1
* 12418 17
+ 6296 12775
* 12424 112
+ 6258 12777
= 12778 1
+ 17 12775
+ 112 12777
= 12781 113
= 12777 1
* 12417 17
+ 6296 12784
* 12423 112
+ 6258 12786
= 12787 1
+ 17 12784
+ 112 12786
= 12790 113
= 12786 1
+ 10767 10794
+ 10769 11510
= 12794 1
+ 10757 10794
* 112 423
+ 12797 11510
+ 12797 1
= 12798 12799
refl 12796
law 12801
subst 12800 10794 10781 11515 12802
+ 1 11510
= 12794 12804
refl 12793
law 12806
subst 12805 10767 10757 10775 12807
subst 12795 12796 12764 12803 12808
* 12423 1
+ 10746 10745
= 12810 12811
* 12460 1
+ 10745 59
= 12813 12814
all 12815
spec 80 263 2988
spec 12816 423 12817
spec 12812 17 12818
subst 12792 12793 12764 12809 12819
refl 12789
law 12821
subst 12791 12784 12764 12820 12822
+ 1 12786
= 12787 12824
spec 56 17 2988
refl 12785
law 12827
subst 12825 6296 17 12826 12828
subst 12788 12789 12765 12823 12829
* 12424 1
+ 55 12810
= 12831 12832
* 12475 1
+ 55 59
= 12834 12835
all 12836
spec 80 51 2988
spec 12837 12417 12838
spec 12833 17 12839
subst 12783 12785 12765 12830 12840
refl 12780
law 12842
subst 12782 12775 12765 12841 12843
+ 1 12777
= 12778 12845
refl 12776
law 12847
subst 12846 6296 17 12826 12848
subst 12779 12780 12766 12844 12849
* 12772 1
+ 55 12831
= 12851 12852
spec 12837 12418 12838
spec 12853 17 12854
subst 12774 12776 12766 12850 12855
= 12768 10796
refl 12767
law 12858
subst 12857 12410 12419 12548 12859
subst 12770 12771 12766 12856 12860
subst 12769 12767 12766 12861 12859
+ 17 10781
+ 17 10757
+ 12863 12864
* 112 273
+ 112 12866
+ 112 12797
+ 12867 12868
= 12869 1
+ 10781 12864
+ 17 12871
+ 12866 12868
+ 112 12873
= 12874 113
= 12873 1
+ 10781 10757
+ 17 12877
+ 12866 12797
+ 112 12879
= 12880 113
+ 12866 1
+ 1 12866
= 12882 12883
spec 15 10781 2988
spec 12884 10757 12885
refl 12878
law 12887
subst 12881 12877 12764 12886 12888
+ 12866 113
+ 112 12882
= 12890 12891
* 127 414
+ 12893 8
+ 12893 1
+ 5 12895
= 12894 12896
all 12897
spec 34 10781 2988
spec 12898 17 12899
spec 12892 10757 12900
subst 12876 12878 12765 12889 12901
refl 12872
law 12903
subst 12875 12871 12765 12902 12904
+ 12867 1
= 12906 12891
+ 127 5
+ 12908 1
+ 127 8
= 12909 12910
all 12911
spec 23 17 2988
spec 12912 10781 12913
spec 12907 12864 12914
subst 12870 12872 12766 12905 12915
+ 12863 12750
+ 12867 12753
= 12918 12906
= 12753 1
* 12550 17
* 12433 112
= 12922 1
+ 6296 10767
+ 6258 10769
= 12925 1
+ 17 10767
+ 112 10769
= 12928 113
refl 12927
law 12930
subst 12929 10767 10757 10775 12931
+ 1 10769
= 12925 12933
refl 12924
law 12935
subst 12934 6296 17 12826 12936
subst 12926 12927 12864 12932 12937
* 12433 1
+ 55 10746
= 12939 12940
spec 12837 263 12838
spec 12941 17 12942
subst 12923 12924 12864 12938 12943
= 12753 10796
refl 12750
law 12946
subst 12945 345 12550 12599 12947
subst 12920 12921 12864 12944 12948
refl 12917
law 12950
subst 12919 12750 12864 12949 12951
+ 1 12753
= 12754 12953
= 12752 1
* 12433 17
* 12504 112
= 12957 1
+ 6296 10794
+ 6258 11510
= 12960 1
+ 17 10794
+ 112 11510
= 12963 113
refl 12962
law 12965
subst 12964 10794 10781 11515 12966
= 12960 12804
refl 12959
law 12969
subst 12968 6296 17 12826 12970
subst 12961 12962 12863 12967 12971
* 12504 1
+ 55 10745
= 12973 12974
spec 12837 423 12838
spec 12975 17 12976
subst 12958 12959 12863 12972 12977
= 12752 10796
refl 12749
law 12980
subst 12979 424 12433 12541 12981
subst 12955 12956 12863 12978 12982
refl 12751
law 12984
subst 12954 12749 12863 12983 12985
subst 12763 12917 12865 12952 12986
subst 12763 12865 12766 12916 12987
subst 12763 12766 12767 12862 12988
subst 12756 12409 273 12762 12989
* 274 1
+ 12991 12746
= 12992 12754
= 1 12742
+ 423 345
= 12995 273
imp 9648 1293
imp 4708 10511
imp 12998 89
imp 12999 89
imp 9656 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 9654 13014
imp 13015 89
imp 12997 13016
imp 13017 89
+ 273 424
= 13019 414
* 70 263
= 13021 112
imp 11939 13022
imp 1904 13023
imp 10863 13024
imp 13020 13025
imp 10931 13026
+ 414 274
= 13028 584
= 8814 127
imp 12030 13030
imp 5811 13031
imp 10988 13032
imp 13029 13033
imp 10962 13034
all 13035
+ 584 556
= 13037 286
imp 12141 9414
imp 1337 13039
imp 375 13040
imp 13038 13041
imp 11027 13042
all 13043
all 13044
imp 451 1339
imp 9680 13046
imp 4708 13047
imp 9656 13048
imp 11116 13049
all 13050
all 13051
all 13052
imp 11129 1293
imp 11162 1343
imp 13055 89
imp 13056 89
imp 3622 13057
imp 13058 89
imp 13059 89
imp 11138 13060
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
imp 11136 13074
imp 13075 89
imp 13054 13076
imp 13077 89
imp 10901 1592
imp 2393 13079
imp 10877 13080
imp 13078 13081
all 13082
all 13083
all 13084
all 13085
imp 6508 1293
imp 3901 1346
imp 13088 89
imp 13089 89
imp 6514 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 6513 13104
imp 13105 89
imp 13087 13106
imp 13107 89
= 1227 347
imp 2223 1593
imp 13109 13110
imp 13108 13111
all 13112
all 13113
all 13114
all 13115
all 13116
spec 1602 273 2988
spec 13117 423 13118
spec 13086 127 13119
spec 13053 345 13120
spec 13045 17 13121
spec 13036 5 13122
spec 13027 11811 13123
mp 13018 13124 2988
= 13019 1
subst 12758 12409 12418 12545 12543
= 13019 9650
refl 12995
law 13129
subst 13128 345 12550 12599 13130
subst 13126 12554 12418 12569 13131
subst 13126 12418 12409 13127 13132
subst 13126 12409 273 2988 13133
mp 12996 13125 13134
mp 1904 13135 2988
mp 1928 13136 2988
mp 11842 13137 12729
refl 12735
law 13139
subst 12994 12735 17 13138 13140
* 424 1
+ 12752 13142
= 13143 12754
= 1 12745
= 12409 273
imp 9708 9411
imp 4622 9418
imp 13148 89
imp 13149 89
imp 4708 13150
imp 13151 89
imp 13152 89
imp 9714 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 9713 13167
imp 13168 89
imp 13147 13169
imp 13170 89
= 2347 556
imp 13172 89
all 13173
imp 13174 89
imp 13175 1293
= 4364 584
imp 13177 89
all 13178
imp 13179 89
= 4826 376
imp 4861 1343
imp 13182 89
imp 13183 89
imp 2393 13184
imp 13185 89
imp 13186 89
imp 13181 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
imp 13180 13201
imp 13202 89
imp 13176 13203
imp 13204 89
= 12411 414
* 11940 127
= 13207 112
imp 11077 13208
imp 11896 13209
imp 10863 13210
imp 13206 13211
imp 13205 13212
= 2176 1237
imp 13214 89
all 13215
imp 13216 89
imp 13217 10869
= 2347 286
imp 13219 89
all 13220
imp 13221 89
= 4949 347
imp 4984 10907
imp 13224 89
imp 13225 89
imp 2223 13226
imp 13227 89
imp 13228 89
imp 13223 13229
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
imp 13222 13243
imp 13244 89
imp 13218 13245
imp 13246 89
+ 556 273
= 13248 584
= 1651 127
imp 10686 13250
imp 8986 13251
imp 10988 13252
imp 13249 13253
imp 13247 13254
all 13255
= 2736 386
imp 13257 89
all 13258
imp 13259 89
imp 13260 7134
= 2176 1229
imp 13262 89
all 13263
imp 13264 89
= 12152 1302
imp 12177 10938
imp 13267 89
imp 13268 89
imp 2780 13269
imp 13270 89
imp 13271 89
imp 13266 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13265 13286
imp 13287 89
imp 13261 13288
imp 13289 89
+ 1237 414
= 13291 286
imp 12636 8815
imp 9580 13293
imp 375 13294
imp 13292 13295
imp 13290 13296
all 13297
all 13298
= 3027 1623
imp 13300 89
all 13301
imp 13302 89
imp 13303 10996
= 2736 376
imp 13305 89
all 13306
imp 13307 89
= 12226 302
imp 12251 11003
imp 13310 89
imp 13311 89
imp 3073 13312
imp 13313 89
imp 13314 89
imp 13309 13315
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
imp 13308 13329
imp 13330 89
imp 13304 13331
imp 13332 89
imp 451 9414
imp 4622 13334
imp 4708 13335
imp 9714 13336
imp 13333 13337
all 13338
all 13339
all 13340
= 3578 1310
imp 13342 89
all 13343
imp 13344 89
imp 13345 1293
= 3027 347
imp 13347 89
all 13348
imp 13349 89
= 12300 2195
imp 3622 12328
imp 13352 89
imp 13353 89
imp 13351 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13350 13368
imp 13369 89
imp 13346 13370
imp 13371 89
imp 4861 1592
imp 2393 13373
imp 13181 13374
imp 13372 13375
all 13376
all 13377
all 13378
all 13379
spec 13117 424 13118
spec 13380 112 13381
spec 13341 263 13382
spec 13299 17 13383
spec 13256 425 13384
spec 13213 1 13385
mp 13171 13386 2988
mp 13146 13387 2988
mp 1904 13388 2988
mp 11869 13389 12699
mp 10636 13390 2988
refl 12738
law 13392
subst 13145 12738 17 13391 13393
subst 13144 17 12738 13394 12985
subst 12993 17 12735 13141 13395
subst 12748 12751 11814 12990 13396
* 5 112
* 1 13398
* 112 263
* 5 13400
* 1 13401
* 263 423
* 112 13403
* 5 13404
* 1 13405
* 5 12797
* 1 13407
* 5 127
* 1 13409
* 127 263
* 5 13411
* 1 13412
* 127 13403
* 5 13414
* 1 13415
* 127 423
* 5 13417
* 1 13418
+ 13416 13419
+ 13413 13420
+ 13410 13421
+ 13408 13422
+ 13406 13423
+ 13402 13424
+ 13399 13425
= 1 12747
+ 13406 13408
+ 13402 13428
+ 13399 13429
+ 13422 13430
* 17 13403
* 5 13432
* 423 273
* 263 13434
* 17 13435
* 5 13436
* 263 273
* 17 13438
* 5 13439
+ 13437 13440
+ 13433 13441
+ 10758 13442
* 17 127
* 5 13444
* 17 13417
* 5 13446
* 127 13434
* 17 13448
* 5 13449
* 127 273
* 17 13451
* 5 13452
+ 13450 13453
+ 13447 13454
+ 13445 13455
+ 13443 13456
= 13457 1
+ 13408 13421
+ 13406 13459
+ 13402 13460
+ 13399 13461
+ 13410 13462
+ 13453 13442
+ 13450 13464
+ 13447 13465
+ 13445 13466
+ 10758 13467
= 13468 1
+ 13410 13461
+ 13399 13470
+ 10758 13466
+ 13445 13472
+ 13445 1
= 13473 13474
= 13472 1
+ 13410 13460
+ 13402 13477
+ 10758 13465
+ 13447 13479
+ 13447 1
= 13480 13481
= 13479 1
+ 13410 13459
+ 13406 13484
+ 10758 13464
+ 13450 13486
+ 13450 1
= 13487 13488
+ 13453 1
+ 10758 13490
+ 10758 1
+ 13453 13492
= 13491 13493
* 17 12797
+ 13495 8
+ 13495 1
+ 5 13497
= 13496 13498
all 13499
spec 34 13410 2988
spec 13500 13408 13501
spec 13494 13421 13502
refl 13485
law 13504
subst 13489 13484 13423 13503 13505
+ 10758 13488
+ 13450 13492
= 13507 13508
spec 13500 13406 13501
spec 13509 13459 13510
subst 13483 13485 13424 13506 13511
refl 13478
law 13513
subst 13482 13477 13424 13512 13514
+ 10758 13481
+ 13447 13492
= 13516 13517
spec 13500 13402 13501
spec 13518 13460 13519
subst 13476 13478 13425 13515 13520
refl 13471
law 13522
subst 13475 13470 13425 13521 13523
+ 10758 13474
+ 13445 13492
= 13525 13526
spec 13500 13399 13501
spec 13527 13461 13528
subst 13469 13471 13426 13524 13529
+ 13421 13430
+ 13410 13531
+ 13442 13456
+ 10758 13533
= 13534 13492
= 13533 1
+ 13408 13420
+ 13406 13537
+ 13402 13538
+ 13399 13539
+ 13413 13540
+ 13453 13441
+ 13450 13542
+ 13447 13543
+ 13445 13544
+ 13433 13545
= 13546 1
+ 13413 13539
+ 13399 13548
+ 13433 13544
+ 13445 13550
= 13551 13474
= 13550 1
+ 13413 13538
+ 13402 13554
+ 13433 13543
+ 13447 13556
= 13557 13481
= 13556 1
+ 13413 13537
+ 13406 13560
+ 13433 13542
+ 13450 13562
= 13563 13488
+ 13433 13490
+ 13433 1
+ 13453 13566
= 13565 13567
* 112 13434
* 17 13569
+ 13570 8
+ 13570 1
+ 5 13572
= 13571 13573
all 13574
spec 34 13413 2988
spec 13575 13408 13576
spec 13568 13420 13577
refl 13561
law 13579
subst 13564 13560 13459 13578 13580
+ 13433 13488
+ 13450 13566
= 13582 13583
spec 13575 13406 13576
spec 13584 13537 13585
subst 13559 13561 13460 13581 13586
refl 13555
law 13588
subst 13558 13554 13460 13587 13589
+ 13433 13481
+ 13447 13566
= 13591 13592
spec 13575 13402 13576
spec 13593 13538 13594
subst 13553 13555 13461 13590 13595
refl 13549
law 13597
subst 13552 13548 13461 13596 13598
+ 13433 13474
+ 13445 13566
= 13600 13601
spec 13575 13399 13576
spec 13602 13539 13603
subst 13547 13549 13462 13599 13604
+ 13420 13430
+ 13413 13606
+ 13441 13456
+ 13433 13608
= 13609 13566
= 13608 1
+ 13408 13419
+ 13406 13612
+ 13402 13613
+ 13399 13614
+ 13416 13615
+ 13453 13440
+ 13450 13617
+ 13447 13618
+ 13445 13619
+ 13437 13620
= 13621 1
+ 13416 13614
+ 13399 13623
+ 13437 13619
+ 13445 13625
= 13626 13474
= 13625 1
+ 13416 13613
+ 13402 13629
+ 13437 13618
+ 13447 13631
= 13632 13481
= 13631 1
+ 13416 13612
+ 13406 13635
+ 13437 13617
+ 13450 13637
= 13638 13488
+ 13437 13490
+ 13437 1
+ 13453 13641
= 13640 13642
* 273 414
* 423 13644
* 112 13645
* 17 13646
+ 13647 8
+ 13647 1
+ 5 13649
= 13648 13650
all 13651
spec 34 13416 2988
spec 13652 13408 13653
spec 13643 13419 13654
refl 13636
law 13656
subst 13639 13635 13537 13655 13657
+ 13437 13488
+ 13450 13641
= 13659 13660
spec 13652 13406 13653
spec 13661 13612 13662
subst 13634 13636 13538 13658 13663
refl 13630
law 13665
subst 13633 13629 13538 13664 13666
+ 13437 13481
+ 13447 13641
= 13668 13669
spec 13652 13402 13653
spec 13670 13613 13671
subst 13628 13630 13539 13667 13672
refl 13624
law 13674
subst 13627 13623 13539 13673 13675
+ 13437 13474
+ 13445 13641
= 13677 13678
spec 13652 13399 13653
spec 13679 13614 13680
subst 13622 13624 13540 13676 13681
+ 13419 13430
+ 13416 13683
+ 13440 13456
+ 13437 13685
= 13686 13641
= 13685 1
+ 13419 13429
+ 13399 13689
+ 13440 13455
+ 13445 13691
= 13692 13474
= 13691 1
+ 13419 13428
+ 13402 13695
+ 13440 13454
+ 13447 13697
= 13698 13481
= 13697 1
+ 13419 13408
+ 13406 13701
+ 13440 13453
+ 13450 13703
= 13704 13488
+ 13440 1
+ 1 13440
= 13706 13707
spec 15 13419 2988
spec 13708 13408 13709
refl 13702
law 13711
subst 13705 13701 13612 13710 13712
+ 13440 13488
+ 13450 13706
= 13714 13715
* 423 414
* 112 13717
* 17 13718
+ 13719 8
+ 13719 1
+ 5 13721
= 13720 13722
all 13723
spec 34 13419 2988
spec 13724 13406 13725
spec 13716 13408 13726
subst 13700 13702 13613 13713 13727
refl 13696
law 13729
subst 13699 13695 13613 13728 13730
+ 13440 13481
+ 13447 13706
= 13732 13733
spec 13724 13402 13725
spec 13734 13428 13735
subst 13694 13696 13614 13731 13736
refl 13690
law 13738
subst 13693 13689 13614 13737 13739
+ 13440 13474
+ 13445 13706
= 13741 13742
spec 13724 13399 13725
spec 13743 13429 13744
subst 13688 13690 13615 13740 13745
refl 13684
law 13747
subst 13687 13683 13615 13746 13748
+ 13441 1
+ 13437 13706
= 13750 13751
+ 13647 5
+ 13753 1
= 13754 13648
all 13755
spec 23 13416 2988
spec 13756 13419 13757
spec 13752 13430 13758
subst 13611 13684 13616 13749 13759
subst 13611 13616 13540 13682 13760
refl 13607
law 13762
subst 13610 13606 13540 13761 13763
+ 13442 1
+ 13433 13750
= 13765 13766
+ 13570 5
+ 13768 1
= 13769 13571
all 13770
spec 23 13413 2988
spec 13771 13420 13772
spec 13767 13430 13773
subst 13536 13607 13541 13764 13774
subst 13536 13541 13462 13605 13775
refl 13532
law 13777
subst 13535 13531 13462 13776 13778
+ 13443 1
+ 10758 13765
= 13780 13781
+ 13495 5
+ 13783 1
= 13784 13496
all 13785
spec 23 13410 2988
spec 13786 13421 13787
spec 13782 13430 13788
subst 13458 13532 13463 13779 13789
subst 13458 13463 13426 13530 13790
+ 13422 12739
+ 13443 12746
= 13793 13780
= 12746 1
+ 13399 13408
* 12550 13796
+ 13445 13453
* 12433 13798
= 13799 1
+ 13402 13406
+ 13796 13801
+ 13447 13450
+ 13798 13803
= 13804 1
+ 13408 13801
+ 13399 13806
+ 13453 13803
+ 13445 13808
= 13809 13474
= 13808 1
+ 13408 13406
+ 13402 13812
+ 13453 13450
+ 13447 13814
= 13815 13481
+ 1 13453
= 13490 13817
spec 15 13408 2988
spec 13818 13406 13819
refl 13813
law 13821
subst 13816 13812 13428 13820 13822
+ 13453 13481
+ 13447 13490
= 13824 13825
* 263 414
* 112 13827
* 17 13828
+ 13829 8
+ 13829 1
+ 5 13831
= 13830 13832
all 13833
spec 34 13408 2988
spec 13834 13402 13835
spec 13826 13406 13836
subst 13811 13813 13429 13823 13837
refl 13807
law 13839
subst 13810 13806 13429 13838 13840
+ 13798 1
+ 13445 13490
= 13842 13843
* 17 13400
+ 13845 5
+ 13846 1
+ 13845 8
= 13847 13848
all 13849
spec 23 13399 2988
spec 13850 13408 13851
spec 13844 13801 13852
subst 13805 13807 13430 13841 13853
* 51 13796
* 263 13796
+ 13855 13856
* 51 13798
* 423 13798
+ 13858 13859
= 13860 1
+ 13796 13856
+ 13798 13859
= 13863 13842
= 13859 1
* 263 13399
* 263 13408
+ 13866 13867
* 423 13445
* 423 13453
+ 13869 13870
= 13871 1
+ 13402 13867
+ 13447 13870
= 13874 13481
= 13870 1
* 263 13407
* 1 13877
* 423 13452
* 5 13879
= 13880 59
= 13879 1
* 263 12797
* 5 13883
* 423 13451
* 17 13885
= 13886 70
= 13885 1
* 13400 423
* 13417 1
* 127 10746
= 13890 13891
* 10792 1
* 263 59
= 13893 13894
all 13895
spec 86 112 2988
spec 13896 263 13897
spec 13892 423 13898
* 263 112
* 13900 423
* 423 127
* 13902 273
= 13903 11499
spec 10773 112 10774
refl 13901
law 13906
subst 13904 13900 13400 13905 13907
= 1 13903
* 13902 1
* 127 1
* 423 13911
= 13910 13912
spec 10810 112 10811
spec 13913 423 13914
subst 13909 13901 13883 13915 13907
subst 13888 13901 13889 13908 13916
subst 13888 13889 13404 13899 13917
refl 13884
law 13919
subst 13887 13883 13404 13918 13920
* 10779 12797
spec 10784 12797 10790
* 10792 12797
* 10794 13451
* 1 13451
= 13925 13926
refl 13924
law 13928
subst 13927 10792 10779 10798 13929
= 1 13925
spec 10805 12797 10812
subst 13931 13924 13877 13932 13929
subst 13882 13924 13922 13930 13933
subst 13882 13922 13884 13923 13934
subst 13882 13884 13405 13921 13935
refl 13878
law 13937
subst 13881 13877 13405 13936 13938
* 1 263
* 13940 13407
* 11519 1
* 5 10746
= 13942 13943
spec 86 1 2988
spec 85 263 13945
spec 13944 13407 13946
* 263 1
* 13948 13407
* 11527 13452
* 1 13452
= 13950 13951
spec 10773 1 10774
refl 13949
law 13954
subst 13952 13948 13940 13953 13955
= 1 13950
* 11527 1
* 423 59
= 13958 13959
spec 10810 1 10811
spec 13960 13407 13961
subst 13957 13949 13867 13962 13955
subst 13876 13949 13941 13956 13963
subst 13876 13941 13878 13947 13964
subst 13876 13878 13406 13939 13965
refl 13873
law 13967
subst 13875 13867 13406 13966 13968
+ 1 13870
= 13871 13970
= 13869 1
* 263 13398
* 1 13973
* 423 13444
* 5 13975
= 13976 59
= 13975 1
* 5 13900
* 17 13902
= 13980 70
refl 13979
law 13982
subst 13981 13900 13400 13905 13983
* 10779 112
spec 10784 112 10790
* 10792 112
* 10794 127
* 1 127
= 13988 13989
refl 13987
law 13991
subst 13990 10792 10779 10798 13992
= 1 13988
spec 10805 112 10812
subst 13994 13987 13973 13995 13992
subst 13978 13987 13985 13993 13996
subst 13978 13985 13979 13986 13997
subst 13978 13979 13401 13984 13998
refl 13974
law 14000
subst 13977 13973 13401 13999 14001
* 13940 13398
spec 13944 13398 13946
* 13948 13398
* 11527 13444
* 1 13444
= 14006 14007
refl 14005
law 14009
subst 14008 13948 13940 13953 14010
= 1 14006
spec 13960 13398 13961
subst 14012 14005 13866 14013 14010
subst 13972 14005 14003 14011 14014
subst 13972 14003 13974 14004 14015
subst 13972 13974 13402 14002 14016
refl 13868
law 14018
subst 13971 13866 13402 14017 14019
subst 13872 13873 13801 13969 14020
* 423 13474
+ 13869 10746
= 14022 14023
* 273 8
+ 10806 10745
= 14025 14026
all 14027
spec 74 263 2988
spec 14028 13399 14029
spec 14024 13408 14030
subst 13865 13868 13801 14021 14031
refl 13862
law 14033
subst 13864 13856 13801 14032 14034
+ 1 13859
= 13860 14036
= 13858 1
* 51 13399
* 51 13408
+ 14039 14040
* 51 13445
* 51 13453
+ 14042 14043
= 14044 1
+ 13399 14040
+ 13445 14043
= 14047 13474
spec 56 13408 2988
refl 14046
law 14050
subst 14048 14040 13408 14049 14051
+ 1 14043
= 14044 14053
spec 56 13399 2988
refl 14041
law 14056
subst 14054 14039 13399 14055 14057
subst 14045 14046 13796 14052 14058
* 51 13474
+ 14042 55
= 14060 14061
* 51 8
+ 237 55
= 14063 14064
all 14065
spec 74 51 2988
spec 14066 13399 14067
spec 14062 13408 14068
subst 14038 14041 13796 14059 14069
refl 13857
law 14071
subst 14037 13855 13796 14070 14072
subst 13861 13862 13802 14035 14073
spec 12941 13796 12942
subst 13800 13857 13802 14074 14075
subst 13800 13802 13430 13854 14076
* 12550 12738
* 12433 12745
= 14079 12939
= 12745 1
* 1 11519
+ 64 14082
* 14083 112
* 5 11521
+ 10762 14085
* 14086 127
= 14087 1
* 64 112
* 14082 112
+ 14089 14090
* 10762 127
* 14085 127
+ 14092 14093
= 14094 1
+ 13399 14090
+ 13445 14093
= 14097 13474
= 14093 1
* 11519 112
* 1 14100
* 11521 127
* 5 14102
= 14103 59
= 14102 1
* 5 10769
* 273 127
* 17 14107
= 14108 70
spec 11513 112 11514
refl 14106
law 14111
subst 14109 10769 12797 14110 14112
spec 11524 112 11525
subst 14105 14106 13407 14113 14114
refl 14101
law 14116
subst 14104 14100 13407 14115 14117
* 14085 1
* 5 11522
= 14119 14120
spec 85 11519 13945
spec 14121 112 14122
subst 14099 14101 13408 14118 14123
refl 14096
law 14125
subst 14098 14090 13408 14124 14126
+ 1 14093
= 14094 14128
* 10762 1
* 5 70
= 14130 14131
spec 85 5 13945
spec 14132 112 14133
refl 14091
law 14135
subst 14129 14089 13399 14134 14136
subst 14095 14096 13796 14127 14137
* 14086 1
+ 14130 14119
= 14139 14140
+ 10764 5
* 14142 1
+ 10828 59
= 14143 14144
all 14145
spec 80 64 2988
spec 14146 14082 14147
spec 14141 112 14148
subst 14088 14091 13796 14138 14149
= 12745 13989
= 12744 1
+ 5 11519
* 14153 1
+ 17 11521
* 14155 5
= 14156 1
+ 59 13942
* 11521 5
+ 69 14159
= 14160 1
+ 64 13942
+ 10762 14159
+ 10762 1
= 14163 14164
= 14159 1
* 5 10772
* 5 273
* 17 14168
= 14169 1
* 64 423
spec 14132 423 14133
* 69 273
= 14173 11499
* 1 17
= 70 14175
spec 66 5 2988
spec 14176 1 14177
refl 8814
law 14179
subst 14174 59 64 14178 14180
= 1 14173
spec 10788 1 10789
spec 84 423 14183
subst 14182 8814 14167 14184 14180
subst 14170 8814 14171 14181 14185
subst 14170 14171 14082 14172 14186
* 17 10806
= 14188 70
spec 11513 1 11514
refl 13943
law 14191
subst 14189 10746 10772 14190 14192
spec 11524 1 11525
subst 14166 13943 14167 14193 14194
subst 14166 14167 14082 14187 14195
refl 14162
law 14197
subst 14165 13942 14082 14196 14198
+ 1 14159
= 14160 14200
refl 14158
law 14202
subst 14201 59 64 14178 14203
subst 14161 14162 14083 14199 14204
* 14155 1
+ 70 11522
= 14206 14207
* 135 1
+ 687 59
= 14209 14210
all 14211
spec 80 5 2988
spec 14212 11519 14213
spec 14208 1 14214
subst 14157 14158 14083 14205 14215
= 12744 64
= 11814 1
* 12433 5
* 12504 17
= 14220 1
+ 237 11527
+ 6296 11529
= 14223 1
+ 5 11527
+ 17 11529
= 14226 25
refl 14225
law 14228
subst 14227 11527 11519 11532 14229
+ 1 11529
= 14223 14231
spec 56 5 2988
refl 14222
law 14234
subst 14232 237 5 14233 14235
subst 14224 14225 14153 14230 14236
spec 12975 5 12976
subst 14221 14222 14153 14237 14238
= 11814 14175
refl 425
law 14241
subst 14240 424 12433 12541 14242
subst 14218 14219 14153 14239 14243
refl 12737
law 14245
subst 14217 425 14153 14244 14246
subst 14152 14154 14083 14216 14247
subst 14151 12737 14083 14248 13393
subst 14081 14084 13796 14150 14249
refl 14078
law 14251
subst 14080 12738 13796 14250 14252
* 1 12745
= 12746 14254
refl 12739
law 14256
subst 14255 345 12550 12599 14257
subst 13795 14078 13797 14253 14258
subst 13795 13797 13430 14077 14259
refl 13792
law 14261
subst 13794 12739 13430 14260 14262
+ 1 12746
= 12747 14264
= 12743 1
+ 13410 13413
* 12433 14267
+ 10758 13433
* 12504 14269
= 14270 1
+ 14267 13420
+ 14269 1
+ 10758 13566
= 14273 14274
spec 13786 13413 13787
spec 14275 13420 14276
* 51 14267
* 423 14267
+ 14278 14279
* 51 14269
* 273 14269
+ 14281 14282
= 14283 1
+ 14267 14279
+ 14269 14282
= 14286 14273
= 14282 1
+ 13419 13416
spec 13708 13416 13709
* 423 13410
* 423 13413
+ 14291 14292
* 273 10758
* 273 13433
+ 14294 14295
= 14296 1
+ 13419 14292
+ 13440 14295
= 14299 13706
= 14295 1
* 423 13412
* 1 14302
* 273 13432
* 5 14304
= 14305 59
= 14304 1
* 423 13411
* 5 14308
* 273 13403
* 17 14310
= 14311 70
= 14310 1
* 423 263
* 127 14314
* 273 423
* 263 14316
= 14317 13948
spec 11513 263 11514
refl 14315
law 14320
subst 14318 14314 13403 14319 14321
* 13417 263
* 13438 1
* 263 10745
= 14324 14325
all 13960
spec 86 127 2988
spec 14327 423 14328
spec 14326 263 14329
* 13902 263
* 273 263
* 14332 423
= 14333 10772
spec 11513 127 11514
refl 14331
law 14336
subst 14334 13902 13417 14335 14337
= 1 14333
* 14332 1
* 273 13948
= 14340 14341
spec 11544 127 11545
spec 14342 263 14343
subst 14339 14331 14308 14344 14337
subst 14313 14331 14323 14338 14345
subst 14313 14323 14315 14330 14346
subst 14313 14315 13414 14322 14347
refl 14309
law 14349
subst 14312 14308 13414 14348 14350
* 11519 13411
spec 11524 13411 11525
* 11527 13411
* 11529 13403
* 1 13403
= 14355 14356
refl 14354
law 14358
subst 14357 11527 11519 11532 14359
= 1 14355
spec 11539 13411 11546
subst 14361 14354 14302 14362 14359
subst 14307 14354 14352 14360 14363
subst 14307 14352 14309 14353 14364
subst 14307 14309 13415 14351 14365
refl 14303
law 14367
subst 14306 14302 13415 14366 14368
* 10772 13412
* 14168 1
* 5 10745
= 14371 14372
spec 85 423 13945
spec 14373 13412 14374
* 10746 13412
* 10806 13432
* 1 13432
= 14377 14378
refl 14376
law 14380
subst 14379 10746 10772 14190 14381
= 1 14377
spec 11544 1 11545
spec 10809 13412 14384
subst 14383 14376 14292 14385 14381
subst 14301 14376 14370 14382 14386
subst 14301 14370 14303 14375 14387
subst 14301 14303 13416 14369 14388
refl 14298
law 14390
subst 14300 14292 13416 14389 14391
+ 1 14295
= 14296 14393
= 14294 1
* 423 13409
* 1 14396
* 273 10757
* 5 14398
= 14399 59
= 14398 1
* 5 13902
* 17 14332
= 14403 70
refl 14402
law 14405
subst 14404 13902 13417 14335 14406
* 11519 127
spec 11524 127 11525
* 11527 127
* 11529 263
= 14411 13940
refl 14410
law 14413
subst 14412 11527 11519 11532 14414
= 1 14411
spec 11539 127 11546
subst 14416 14410 14396 14417 14414
subst 14401 14410 14408 14415 14418
subst 14401 14408 14402 14409 14419
subst 14401 14402 13418 14407 14420
refl 14397
law 14422
subst 14400 14396 13418 14421 14423
* 10772 13409
spec 14373 13409 14374
* 10746 13409
* 10806 10757
* 1 10757
= 14428 14429
refl 14427
law 14431
subst 14430 10746 10772 14190 14432
= 1 14428
spec 10809 13409 14384
subst 14434 14427 14291 14435 14432
subst 14395 14427 14425 14433 14436
subst 14395 14425 14397 14426 14437
subst 14395 14397 13419 14424 14438
refl 14293
law 14440
subst 14394 14291 13419 14439 14441
subst 14297 14298 14289 14392 14442
* 273 13492
+ 14294 10745
= 14444 14445
* 414 8
* 414 1
+ 11540 14448
= 14447 14449
all 14450
spec 74 423 2988
spec 14451 13410 14452
spec 14446 13413 14453
subst 14288 14293 14289 14443 14454
subst 14288 14289 13420 14290 14455
refl 14285
law 14457
subst 14287 14279 13420 14456 14458
+ 1 14282
= 14283 14460
= 14281 1
* 51 13410
* 51 13413
+ 14463 14464
* 51 10758
* 51 13433
+ 14466 14467
= 14468 1
+ 13410 14464
+ 10758 14467
= 14471 13492
spec 56 13413 2988
refl 14470
law 14474
subst 14472 14464 13413 14473 14475
+ 1 14467
= 14468 14477
spec 56 13410 2988
refl 14465
law 14480
subst 14478 14463 13410 14479 14481
subst 14469 14470 14267 14476 14482
* 51 13492
+ 14466 55
= 14484 14485
spec 14066 13410 14067
spec 14486 13413 14487
subst 14462 14465 14267 14483 14488
refl 14280
law 14490
subst 14461 14278 14267 14489 14491
subst 14284 14285 14272 14459 14492
spec 12975 14267 12976
subst 14271 14280 14272 14493 14494
subst 14271 14272 13422 14277 14495
* 12433 12735
* 12504 12742
= 14498 12973
= 12742 1
* 1 10779
+ 64 14501
* 14502 127
+ 10762 11495
* 14504 263
= 14505 1
* 64 127
* 14501 127
+ 14507 14508
* 11495 263
+ 10827 14510
= 14511 1
+ 13410 14508
+ 10758 14510
= 14514 13492
= 14510 1
* 10779 127
* 1 14517
* 10781 263
* 5 14519
= 14520 59
= 14519 1
* 263 127
* 5 14523
* 17 14314
= 14525 70
spec 10773 127 10774
refl 14524
law 14528
subst 14526 14523 13411 14527 14529
spec 10784 127 10790
subst 14522 14524 13412 14530 14531
refl 14518
law 14533
subst 14521 14517 13412 14532 14534
* 11495 1
* 5 10782
= 14536 14537
spec 85 10779 13945
spec 14538 127 14539
subst 14516 14518 13413 14535 14540
refl 14513
law 14542
subst 14515 14508 13413 14541 14543
+ 1 14510
= 14511 14545
spec 14132 127 14133
refl 14509
law 14548
subst 14546 14507 13410 14547 14549
subst 14512 14513 14267 14544 14550
* 14504 1
+ 14130 14536
= 14552 14553
spec 14146 14501 14147
spec 14554 127 14555
subst 14506 14509 14267 14551 14556
= 12742 13940
= 12741 1
+ 1 13940
* 5 14560
* 17 14153
= 14562 1
* 5 13940
+ 59 14564
* 17 11519
+ 69 14566
= 14567 1
+ 64 14564
+ 10762 14566
= 14570 14164
= 14566 1
* 64 263
spec 14132 263 14133
= 10750 10772
refl 1651
law 14576
subst 14575 59 64 14178 14577
= 1 10750
spec 84 263 14183
subst 14579 1651 14564 14580 14577
subst 14572 1651 14573 14578 14581
subst 14572 14573 14501 14574 14582
refl 14569
law 14584
subst 14571 14564 14501 14583 14585
+ 1 14566
= 14567 14587
refl 14565
law 14589
subst 14588 59 64 14178 14590
subst 14568 14569 14502 14586 14591
* 112 8
+ 148 687
= 14593 14594
all 14595
spec 74 5 2988
spec 14596 1 14597
spec 72 13940 14598
subst 14563 14565 14502 14592 14599
= 12741 70
= 425 1
* 12550 1
= 14219 1
+ 55 13948
= 14222 1
+ 1 13948
= 14225 8
refl 14607
law 14609
subst 14608 13948 13940 13953 14610
+ 1 11527
= 14222 14612
spec 56 1 2988
refl 14605
law 14615
subst 14613 55 1 14614 14616
subst 14606 14607 14560 14611 14617
spec 12941 1 12942
subst 14604 14605 14560 14618 14619
= 425 64
refl 11811
law 14622
subst 14621 345 12550 12599 14623
subst 14602 14603 14560 14620 14624
refl 12734
law 14626
subst 14601 11811 14560 14625 14627
subst 14559 14561 14502 14600 14628
subst 14558 12734 14502 14629 13140
subst 14500 14503 14267 14557 14630
refl 14497
law 14632
subst 14499 12735 14267 14631 14633
* 1 12742
= 12743 14635
refl 12736
law 14637
subst 14636 424 12433 12541 14638
subst 14266 14497 14268 14634 14639
subst 14266 14268 13422 14496 14640
refl 12740
law 14642
subst 14265 12736 13422 14641 14643
subst 12748 13792 13431 14263 14644
subst 12748 13431 13426 13791 14645
subst 13427 12740 13426 14646 14643
* 5 13403
* 1 14648
+ 14649 14082
+ 14501 14650
+ 64 14651
+ 112 127
* 14652 14653
* 17 13434
* 5 14655
+ 14656 14085
+ 11495 14657
+ 10762 14658
+ 127 263
* 14659 14660
= 14661 1
+ 13399 13410
+ 14663 13461
+ 13445 10758
+ 14665 13466
= 14666 1
+ 14665 1
= 14668 13526
spec 13850 13410 13851
spec 14669 13461 14670
subst 14667 13471 13426 13524 14671
* 64 14653
* 14651 14653
+ 14673 14674
* 10762 14660
* 14658 14660
+ 14676 14677
= 14678 1
+ 14663 14674
+ 14665 14677
= 14681 14668
= 14677 1
+ 13402 13413
+ 14684 13538
+ 13447 13433
+ 14686 13543
= 14687 1
+ 14686 1
= 14689 13592
* 112 13438
* 17 14691
+ 14692 5
+ 14693 1
+ 14692 8
= 14694 14695
all 14696
spec 23 13402 2988
spec 14697 13413 14698
spec 14690 13538 14699
subst 14688 13555 13461 13590 14700
* 14501 14653
* 14650 14653
+ 14702 14703
* 11495 14660
* 14657 14660
+ 14705 14706
= 14707 1
+ 14684 14703
+ 14686 14706
= 14710 14689
= 14706 1
+ 13406 13416
+ 14713 13612
+ 13450 13437
+ 14715 13617
= 14716 1
+ 14715 1
= 14718 13660
* 263 13644
* 112 14720
* 17 14721
+ 14722 5
+ 14723 1
+ 14722 8
= 14724 14725
all 14726
spec 23 13406 2988
spec 14727 13416 14728
spec 14719 13612 14729
subst 14717 13636 13538 13658 14730
* 14649 14653
* 14082 14653
+ 14732 14733
* 14656 14660
* 14085 14660
+ 14735 14736
= 14737 1
+ 14713 14733
+ 14715 14736
= 14740 14718
= 14736 1
* 14082 127
+ 14090 14743
* 14085 263
+ 14093 14745
= 14746 1
+ 13408 14743
+ 13453 14745
= 14749 13490
= 14745 1
* 1 14408
* 11521 263
* 5 14753
= 14754 59
= 14753 1
subst 14756 14402 13418 14407 14409
refl 14752
law 14758
subst 14755 14408 13418 14757 14759
spec 14121 127 14122
subst 14751 14752 13419 14760 14761
refl 14748
law 14763
subst 14750 14743 13419 14762 14764
+ 1 14745
= 14746 14766
refl 14744
law 14768
subst 14767 14090 13408 14124 14769
subst 14747 14748 13612 14765 14770
* 14085 128
+ 14093 14119
= 14772 14773
* 112 414
* 17 14775
* 14776 8
* 14776 5
* 14776 1
+ 14778 14779
= 14777 14780
all 14781
spec 74 14082 2988
spec 14782 112 14783
spec 14774 127 14784
subst 14742 14744 13612 14771 14785
refl 14739
law 14787
subst 14741 14733 13612 14786 14788
+ 1 14736
= 14737 14790
= 14735 1
* 14649 112
* 14649 127
+ 14793 14794
* 14656 127
* 14656 263
+ 14796 14797
= 14798 1
+ 13406 14794
+ 13450 14797
= 14801 13488
= 14797 1
* 14648 127
* 1 14804
* 14655 263
* 5 14806
= 14807 59
= 14806 1
* 13403 127
* 5 14810
* 13434 263
* 17 14812
= 14813 70
= 14812 1
* 263 13417
* 423 13438
= 14817 1
* 13411 423
* 13403 1
* 263 10746
= 14820 14821
spec 14327 263 14328
spec 14822 423 14823
* 14523 423
* 14314 273
= 14826 11499
refl 14825
law 14828
subst 14827 14523 13411 14527 14829
= 1 14826
* 14314 1
* 423 13948
= 14832 14833
spec 10810 127 10811
spec 14834 423 14835
subst 14831 14825 14816 14836 14829
subst 14818 14825 14819 14830 14837
subst 14818 14819 13414 14824 14838
* 263 13902
* 423 14332
= 14841 10746
refl 14840
law 14843
subst 14842 13902 13417 14335 14844
* 13434 1
* 423 10745
= 14846 14847
spec 10810 423 10811
spec 14848 127 14849
subst 14815 14840 14816 14845 14850
subst 14815 14816 13414 14839 14851
refl 14811
law 14853
subst 14814 14810 13414 14852 14854
* 14655 1
* 17 14846
= 14856 14857
spec 10788 13403 10789
spec 14858 127 14859
subst 14809 14811 13415 14855 14860
refl 14805
law 14862
subst 14808 14804 13415 14861 14863
* 14656 1
* 5 14856
= 14865 14866
spec 85 14648 13945
spec 14867 127 14868
subst 14803 14805 13416 14864 14869
refl 14800
law 14871
subst 14802 14794 13416 14870 14872
+ 1 14797
= 14798 14874
= 14796 1
* 14648 112
* 1 14877
* 14655 127
* 5 14879
= 14880 59
= 14879 1
* 13403 112
* 5 14883
* 13434 127
* 17 14885
= 14886 70
= 14885 1
* 263 10769
* 423 14107
= 14890 10746
refl 14889
law 14892
subst 14891 10769 12797 14110 14893
spec 14848 112 14849
subst 14888 14889 13883 14894 14895
subst 14888 13883 13404 13918 14896
refl 14884
law 14898
subst 14887 14883 13404 14897 14899
spec 14858 112 14859
subst 14882 14884 13405 14900 14901
refl 14878
law 14903
subst 14881 14877 13405 14902 14904
spec 14867 112 14868
subst 14876 14878 13406 14905 14906
refl 14795
law 14908
subst 14875 14793 13406 14907 14909
subst 14799 14800 14713 14873 14910
* 14656 128
+ 14796 14865
= 14912 14913
* 112 13644
* 17 14915
* 14916 8
* 14916 5
* 14916 1
+ 14918 14919
= 14917 14920
all 14921
spec 74 14649 2988
spec 14922 112 14923
spec 14914 127 14924
subst 14792 14795 14713 14911 14925
refl 14734
law 14927
subst 14791 14732 14713 14926 14928
subst 14738 14739 14714 14789 14929
* 14657 1
+ 14865 14119
= 14931 14932
+ 14916 5
* 14934 1
+ 14919 59
= 14935 14936
all 14937
spec 80 14649 2988
spec 14938 14082 14939
spec 14933 14653 14940
subst 14712 14734 14714 14930 14941
subst 14712 14714 13538 14731 14942
refl 14709
law 14944
subst 14711 14703 13538 14943 14945
+ 1 14706
= 14707 14947
= 14705 1
* 14501 112
+ 14950 14508
* 11495 127
+ 14952 14510
= 14953 1
+ 13402 14508
+ 13447 14510
= 14956 13481
refl 14955
law 14958
subst 14957 14508 13413 14541 14959
= 14953 14545
= 14952 1
* 1 13985
* 10781 127
* 5 14964
= 14965 59
= 14964 1
subst 14967 13979 13401 13984 13986
refl 14963
law 14969
subst 14966 13985 13401 14968 14970
spec 14538 112 14539
subst 14962 14963 13402 14971 14972
refl 14951
law 14974
subst 14961 14950 13402 14973 14975
subst 14954 14955 14684 14960 14976
* 11495 128
+ 14952 14536
= 14978 14979
* 17 12866
* 14981 8
* 14981 5
* 14981 1
+ 14983 14984
= 14982 14985
all 14986
spec 74 14501 2988
spec 14987 112 14988
spec 14980 127 14989
subst 14949 14951 14684 14977 14990
refl 14704
law 14992
subst 14948 14702 14684 14991 14993
subst 14708 14709 14685 14946 14994
* 14658 1
+ 14536 14931
= 14996 14997
+ 14981 5
* 14999 1
+ 14984 59
= 15000 15001
all 15002
spec 80 14501 2988
spec 15003 14650 15004
spec 14998 14653 15005
subst 14683 14704 14685 14995 15006
subst 14683 14685 13461 14701 15007
refl 14680
law 15009
subst 14682 14674 13461 15008 15010
+ 1 14677
= 14678 15012
= 14676 1
+ 14089 14507
+ 14092 10827
= 15016 1
+ 13399 14507
+ 13445 10827
= 15019 13474
refl 15018
law 15021
subst 15020 14507 13410 14547 15022
+ 1 10827
= 15016 15024
refl 15015
law 15026
subst 15025 14089 13399 14134 15027
subst 15017 15018 14663 15023 15028
* 10762 128
+ 14092 14130
= 15030 15031
* 10764 8
* 10764 5
+ 15034 10828
= 15033 15035
all 15036
spec 74 64 2988
spec 15037 112 15038
spec 15032 127 15039
subst 15014 15015 14663 15029 15040
refl 14675
law 15042
subst 15013 14673 14663 15041 15043
subst 14679 14680 14664 15011 15044
* 14659 1
+ 14130 14996
= 15046 15047
spec 14146 14651 14147
spec 15048 14653 15049
subst 14662 14675 14664 15045 15050
subst 14662 14664 13426 14672 15051
* 14652 547
* 14659 1794
= 15054 15046
+ 1 263
= 5781 15056
spec 15 127 2988
spec 15057 112 15058
refl 15053
law 15060
subst 15055 547 14653 15059 15061
* 1 1794
= 12732 15063
= 12731 1
* 14153 14560
* 14155 14153
= 15067 1
+ 14502 14650
+ 14504 1
+ 11495 1
+ 10762 15071
= 15070 15072
+ 14142 1
+ 10764 8
= 15074 15075
all 15076
spec 23 64 2988
spec 15077 14501 15078
spec 15073 14650 15079
* 11519 14560
+ 14561 15081
* 11521 14153
+ 14562 15083
= 15084 1
+ 14502 15081
+ 14504 15083
= 15087 15070
= 15083 1
+ 14082 14649
+ 14085 1
+ 1 14085
= 15091 15092
spec 15 14082 2988
spec 15093 14649 15094
* 11519 13940
+ 13942 15096
* 11521 11519
+ 14159 15098
= 15099 1
+ 14082 15096
+ 14085 15098
= 15102 15091
= 15098 1
* 5 14356
* 5 13434
* 17 15106
= 15107 1
* 64 13403
spec 14132 13403 14133
* 59 13403
* 69 13434
* 1 13434
= 15112 15113
refl 15111
law 15115
subst 15114 59 64 14178 15116
= 1 15112
spec 84 13403 14183
subst 15118 15111 15105 15119 15116
subst 15108 15111 15109 15117 15120
subst 15108 15109 14649 15110 15121
* 423 13940
* 5 15123
* 273 11519
* 17 15125
= 15126 70
= 15125 1
* 1 14314
* 5 14316
= 15130 59
refl 15129
law 15132
subst 15131 14314 13403 14319 15133
* 10772 263
spec 14373 263 14374
* 10746 263
* 10806 423
= 15138 10772
refl 15137
law 15140
subst 15139 10746 10772 14190 15141
= 1 15138
spec 10809 263 14384
subst 15143 15137 15123 15144 15141
subst 15128 15137 15135 15142 15145
subst 15128 15135 15129 15136 15146
subst 15128 15129 14356 15134 15147
refl 15124
law 15149
subst 15127 15123 14356 15148 15150
spec 11524 13940 11525
subst 15104 15124 15105 15151 15152
subst 15104 15105 14649 15122 15153
refl 15101
law 15155
subst 15103 15096 14649 15154 15156
+ 1 15098
= 15099 15158
refl 15097
law 15160
subst 15159 13942 14082 14196 15161
subst 15100 15101 15090 15157 15162
* 11521 8
+ 14159 11522
= 15164 15165
* 14775 8
* 14775 5
* 14775 1
+ 15168 15169
= 15167 15170
all 15171
spec 74 11519 2988
spec 15172 1 15173
spec 15166 13940 15174
subst 15089 15097 15090 15163 15175
subst 15089 15090 14650 15095 15176
refl 15086
law 15178
subst 15088 15081 14650 15177 15179
+ 1 15083
= 15084 15181
refl 15082
law 15183
subst 15182 14561 14502 14600 15184
subst 15085 15086 15069 15180 15185
spec 14208 14560 14214
subst 15068 15082 15069 15186 15187
subst 15068 15069 14652 15080 15188
* 14153 11811
* 14155 425
= 15191 14206
refl 15190
law 15193
subst 15192 11811 14560 14625 15194
* 1 425
= 12731 15196
refl 11812
law 15198
subst 15197 425 14153 14244 15199
subst 15065 15190 15066 15195 15200
subst 15065 15066 14652 15189 15201
refl 11813
law 15203
subst 15064 11812 14652 15202 15204
subst 12733 15053 14654 15062 15205
subst 12733 14654 13426 15052 15206
subst 12733 13426 12740 14647 15207
subst 12733 12740 11814 13397 15208
mp 11815 12730 15209
mp 11810 2988 15210
intro 15211
gen 15212
mp 10638 10639 15213
intro 15214
dne 15215
mp 11779 2988 15216
intro 15217
gen 15218
mp 10638 10639 15219
intro 15220
dne 15221
mp 11747 2988 15222
intro 15223
gen 15224
mp 10638 10639 15225
intro 15226
dne 15227
intro 15228
intro 15229
intro 15230
gen 15231
gen 15232
gen 15233
gen 15234
gen 15235
mp 1832 11722 15236
intro 15237
mp 1364 2988 2988
intro 15239
intro 15240
mp 1366 2988 15241
intro 15242
dne 15243
spec 1297 112 2988
mp 1228 15245 2988
intro 15246
mp 1299 15244 15247
= 10754 112
= 10755 127
* 127 112
* 15251 273
= 15252 263
* 14523 414
= 15254 423
* 14314 584
= 15256 1
= 2347 350
imp 15258 89
all 15259
imp 15260 89
+ 355 584
= 17 15262
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 15261 15267
imp 15268 89
imp 15269 89
imp 344 15270
imp 15271 89
imp 15272 89
imp 301 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
= 2176 4683
imp 15282 89
all 15283
imp 15284 89
+ 4688 286
= 17 15286
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 15285 15291
imp 15292 89
imp 15293 89
imp 4681 15294
imp 15295 89
imp 15296 89
imp 301 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
= 422 4683
imp 15306 89
all 15307
imp 15308 89
+ 4688 112
= 17 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 15309 15315
imp 15316 89
imp 15317 89
imp 4681 15318
imp 15319 89
imp 15320 89
imp 301 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
= 273 1
imp 15329 15330
imp 15305 15331
= 422 2368
imp 15333 89
all 15334
imp 15335 89
+ 2373 112
= 17 15337
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 15336 15342
imp 15343 89
imp 15344 89
imp 2365 15345
imp 15346 89
imp 15347 89
imp 301 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 104
imp 7102 15357
all 15358
spec 1590 286 2988
spec 15359 423 15360
spec 15332 17 15361
mp 15281 15362 2988
mp 375 15363 2988
refl 423
law 15365
subst 6320 423 17 15364 15366
* 13940 584
= 15368 112
= 1 423
= 4364 1312
imp 15371 89
all 15372
imp 15373 89
+ 1317 414
= 17 15375
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
imp 15374 15380
imp 15381 89
imp 15382 89
imp 1309 15383
imp 15384 89
imp 15385 89
imp 301 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
= 422 350
imp 15395 89
all 15396
imp 15397 89
+ 355 112
= 17 15399
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 15398 15404
imp 15405 89
imp 15406 89
imp 344 15407
imp 15408 89
imp 15409 89
imp 301 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 7132
imp 15281 15419
imp 15329 104
imp 10901 15421
all 15422
spec 1590 584 2988
spec 15423 263 15424
spec 15420 5 15425
mp 15394 15426 2988
mp 1337 15427 2988
refl 263
law 15429
subst 15370 263 5 15428 15430
* 70 584
= 15432 112
= 1 263
= 275 388
imp 15435 89
all 15436
imp 15437 89
+ 393 273
= 17 15439
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
imp 15438 15444
imp 15445 89
imp 15446 89
imp 383 15447
imp 15448 89
imp 15449 89
imp 301 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
= 4364 1625
imp 15459 89
all 15460
imp 15461 89
+ 1630 414
= 17 15463
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
imp 15462 15468
imp 15469 89
imp 15470 89
imp 1622 15471
imp 15472 89
imp 15473 89
imp 301 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
= 263 1
imp 12636 15483
imp 15482 15484
= 422 1312
imp 15486 89
all 15487
imp 15488 89
+ 1317 112
= 17 15490
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
imp 15489 15495
imp 15496 89
imp 15497 89
imp 1309 15498
imp 15499 89
imp 15500 89
imp 301 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15509 104
imp 1337 15510
all 15511
spec 1590 273 2988
spec 15512 127 15513
spec 15485 1 15514
mp 15458 15515 2988
imp 928 341
all 15517
all 15518
* 256 5
s 15520
= 385 15521
imp 15522 89
all 15523
imp 15524 89
* 1 15521
+ 15526 127
= 17 15527
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
imp 15525 15532
imp 15533 89
imp 15534 89
imp 15519 15535
imp 15536 89
imp 15537 89
imp 301 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
+ 584 273
= 1300 15547
+ 1 127
+ 1 414
= 15549 15550
= 127 414
imp 15551 15552
= 15056 13
= 263 5
imp 15554 15555
all 15556
spec 46 112 2988
spec 15557 273 15558
spec 15553 584 15559
+ 286 127
= 15561 1
+ 286 414
= 1 15563
refl 15547
law 15565
subst 15564 15547 286 2988 15566
subst 15562 286 15547 15567 2988
mp 15548 15560 15568
subst 15546 112 273 15569 2988
mp 10686 15516 15570
refl 127
law 15572
subst 15434 127 1 15571 15573
subst 15433 1 127 15574 2988
subst 15369 5 263 15431 15575
subst 15257 17 423 15367 15576
intro 15577
mp 1339 2988 2988
intro 15579
intro 15580
mp 1341 2988 15581
intro 15582
dne 15583
mp 1339 15578 15584
intro 15585
mp 451 2988 2988
intro 15587
intro 15588
mp 1341 2988 15589
intro 15590
dne 15591
mp 451 15586 15592
intro 15593
mp 1342 2988 2988
intro 15595
intro 15596
mp 1344 2988 15597
intro 15598
dne 15599
mp 1342 15594 15600
intro 15601
mp 1337 2988 2988
intro 15603
intro 15604
mp 1344 2988 15605
intro 15606
dne 15607
mp 1337 15602 15608
intro 15609
mp 1345 2988 2988
intro 15611
intro 15612
mp 1347 2988 15613
intro 15614
dne 15615
mp 1345 15610 15616
intro 15617
mp 375 2988 2988
intro 15619
intro 15620
mp 1347 2988 15621
intro 15622
dne 15623
mp 375 15618 15624
intro 15625
mp 1348 2988 2988
intro 15627
intro 15628
mp 1350 2988 15629
intro 15630
dne 15631
mp 1348 15626 15632
intro 15633
mp 1301 2988 2988
intro 15635
intro 15636
mp 1350 2988 15637
intro 15638
dne 15639
mp 1301 15634 15640
intro 15641
mp 1351 15642 2988
mp 15255 2988 15643
intro 15644
gen 15645
mp 1353 2988 15646
intro 15647
dne 15648
mp 15253 2988 15649
intro 15650
gen 15651
mp 1356 2988 15652
intro 15653
dne 15654
mp 15250 2988 15655
intro 15656
gen 15657
mp 1359 2988 15658
intro 15659
dne 15660
mp 15249 2988 15661
intro 15662
gen 15663
mp 1362 15248 15664
intro 15665
dne 15666
intro 15667
intro 15668
intro 15669
intro 15670
intro 15671
gen 15672
gen 15673
gen 15674
gen 15675
gen 15676
gen 15677
gen 15678
mp 1603 15238 15679
intro 15680
= 385 2305
imp 15682 89
all 15683
imp 15684 89
+ 2310 127
= 17 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15685 15691
imp 15692 89
imp 15693 89
imp 11644 15694
imp 15695 89
imp 15696 89
imp 301 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 11656 104
imp 15705 15706
all 15707
all 15708
imp 1590 15709
all 15710
imp 1490 104
imp 1431 15712
all 15713
all 15714
ind 1590
spec 1492 5 2988
mp 1431 15717 2988
subst 5401 51 1 11632 15718
intro 15719
intro 15720
gen 15721
gen 15722
mp 15715 15716 15723
= 17 736
imp 15725 89
imp 451 15726
imp 15727 89
imp 15728 89
all 15729
= 169 556
imp 15731 89
all 15732
imp 15733 89
imp 15734 341
all 15735
all 15736
imp 2954 89
imp 15737 15738
imp 15739 89
imp 15740 89
imp 301 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
= 5 983
imp 15750 89
imp 10715 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15749 15756
spec 1561 17 2988
spec 15757 5 15758
mp 15705 15759 2988
= 17 983
imp 15761 89
imp 10715 15762
imp 15763 89
imp 15764 89
all 15765
imp 2735 89
imp 15737 15767
imp 15768 89
imp 15769 89
imp 301 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 6077 341
all 15779
all 15780
imp 3006 89
imp 15781 15782
imp 15783 89
imp 15784 89
imp 301 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
= 5 11811
imp 15794 89
imp 10636 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15793 15800
spec 1561 112 2988
spec 15801 5 15802
mp 15778 15803 2988
= 12750 1
mp 15761 2988 2988
intro 15806
intro 15807
mp 15763 2988 15808
intro 15809
dne 15810
subst 3194 17 983 15811 4246
= 12750 11811
imp 10636 5401
imp 583 15814
imp 11077 104
imp 1928 15816
all 15817
spec 15818 5 2988
spec 15815 1 15819
= 112 980
imp 15821 89
imp 618 15822
mp 618 2988 2988
intro 15824
intro 15825
mp 15823 2988 15826
intro 15827
dne 15828
mp 618 15820 15829
mp 10715 2988 2988
intro 15831
intro 15832
mp 15763 2988 15833
intro 15834
dne 15835
mp 10715 15830 15836
refl 980
law 15838
subst 15813 5 1 15837 15839
subst 15805 983 17 15812 15840
mp 15821 2988 2988
intro 15842
intro 15843
mp 15823 2988 15844
intro 15845
dne 15846
subst 3192 980 17 15841 15847
mp 3130 2988 15848
intro 15849
gen 15850
mp 15766 15804 15851
intro 15852
dne 15853
mp 37 2988 15854
intro 15855
gen 15856
mp 15730 15760 15857
intro 15858
dne 15859
intro 15860
intro 15861
gen 15862
gen 15863
intro 15864
gen 15865
mp 15711 15724 15866
mp 1591 15681 15867
intro 15868
imp 15730 89
= 112 983
imp 15871 89
imp 10715 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
s 12750
= 7 15878
imp 15879 89
all 15880
imp 15881 89
* 1 15878
+ 15883 5
= 112 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15882 15889
imp 15890 89
imp 15891 89
all 15892
= 263 314
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
imp 312 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
all 15903
spec 768 5 2988
spec 15904 1 15905
spec 766 112 15906
= 127 11811
imp 15908 89
imp 10636 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
spec 15912 1 2988
= 127 294
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 293 15920
imp 15921 89
= 423 314
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 312 15927
imp 15928 89
= 423 333
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 331 15934
imp 15935 89
imp 15929 15936
imp 418 15937
all 15938
all 15939
= 169 426
imp 15941 89
all 15942
imp 15943 89
+ 431 17
= 127 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 15944 15950
imp 15951 89
imp 15952 89
imp 15940 15953
imp 15954 89
imp 15955 89
imp 15922 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
spec 10713 17 2988
= 289 6297
imp 15963 89
all 15964
imp 15965 89
+ 6302 51
= 112 15967
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 15966 15972
imp 15973 89
* 325 127
s 15975
= 324 15976
imp 15977 89
all 15978
imp 15979 89
* 1 15976
+ 15981 322
= 263 15982
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 15980 15987
imp 15988 89
imp 1156 15989
imp 1521 15990
all 15991
all 15992
imp 15993 15892
imp 15994 89
imp 15995 89
imp 15974 15996
imp 15997 89
spec 15959 5 2988
mp 15974 2988 2988
= 7 816
imp 16001 89
all 16002
imp 16003 89
+ 6780 5
= 423 16005
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 16004 16010
imp 16011 89
+ 15521 1
= 16013 6790
imp 16014 89
all 16015
imp 16016 89
+ 6795 15520
= 423 16018
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 16017 16023
imp 16024 89
imp 16012 16025
imp 9135 16026
* 325 423
s 16028
= 324 16029
imp 16030 89
all 16031
imp 16032 89
* 1 16029
+ 16034 322
= 273 16035
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 16033 16040
imp 16041 89
imp 943 16042
imp 6077 16043
all 16044
spec 16045 5 2988
spec 16027 1 16046
= 9650 274
imp 16048 89
all 16049
imp 16050 89
= 10871 5
imp 16052 89
all 16053
imp 16054 89
imp 16055 7637
imp 9103 16056
imp 108 6697
imp 7331 16058
all 16059
spec 125 6 2988
spec 16060 423 16061
spec 16057 424 16062
mp 1521 16063 2988
spec 102 423 2988
mp 16051 16064 16065
mp 11641 16047 16066
mp 1156 16067 2988
intro 16068
intro 16069
gen 16070
gen 16071
mp 15993 2988 16072
mp 15891 16073 2988
intro 16074
mp 15995 16000 16075
intro 16076
mp 15998 15999 16077
intro 16078
mp 15961 15962 16079
intro 16080
mp 10715 2988 16081
+ 1526 1
* 1751 17
s 16084
= 16083 16085
imp 16086 89
all 16087
imp 16088 89
* 1 16085
+ 16090 1525
= 112 16091
imp 16092 89
all 16093
imp 16094 89
imp 16095 89
imp 16089 16096
imp 16097 89
= 385 16085
imp 16099 89
all 16100
imp 16101 89
+ 16090 127
= 112 16103
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
imp 16102 16108
imp 16109 89
* 2603 112
s 16111
= 346 16112
imp 16113 89
all 16114
imp 16115 89
* 1 16112
+ 16117 263
= 127 16118
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 16116 16123
imp 16124 89
= 7 16112
imp 16126 89
all 16127
imp 16128 89
+ 16117 5
= 127 16130
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
imp 16129 16135
imp 16136 89
imp 16137 3192
imp 16125 16138
* 2991 127
s 16140
= 169 16141
imp 16142 89
all 16143
imp 16144 89
* 1 16141
+ 16146 17
= 263 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16145 16152
imp 16153 89
= 7 16141
imp 16155 89
all 16156
imp 16157 89
+ 16146 5
= 263 16159
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 16158 16164
imp 16165 89
imp 16166 104
imp 16154 16167
all 16168
imp 16012 104
imp 6788 16170
all 16171
all 16172
= 273 265
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 262 16178
imp 16179 89
= 273 1029
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
imp 1028 16185
imp 16186 89
imp 16187 104
imp 16180 16188
all 16189
all 16190
all 16191
spec 1042 17 2988
spec 16192 5 16193
spec 16173 384 16194
spec 16169 112 16195
spec 16139 983 16196
mp 16110 16197 2988
= 346 345
imp 16199 89
all 16200
imp 16201 89
s 12753
= 7 16203
imp 16204 89
all 16205
imp 16206 89
* 1 16203
+ 16208 5
= 127 16209
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 16207 16214
imp 16215 89
+ 426 1
= 16217 16112
imp 16218 89
all 16219
imp 16220 89
+ 16117 425
= 127 16222
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
imp 16221 16227
imp 16228 89
imp 16216 16229
imp 5094 16230
imp 11641 15990
all 16232
spec 16233 127 2988
spec 16231 1 16234
spec 92 384 2988
mp 16202 16235 16236
mp 15891 16237 2988
mp 16098 16198 16238
mp 15871 16082 16239
intro 16240
mp 15874 15915 16241
intro 16242
mp 15914 2988 16243
intro 16244
gen 16245
mp 15893 15907 16246
intro 16247
dne 16248
intro 16249
mp 1505 2988 2988
intro 16251
intro 16252
mp 1507 2988 16253
intro 16254
dne 16255
mp 1505 16250 16256
intro 16257
mp 1188 2988 2988
intro 16259
intro 16260
mp 1507 2988 16261
intro 16262
dne 16263
mp 1188 16258 16264
intro 16265
mp 1508 2988 2988
intro 16267
intro 16268
mp 1510 2988 16269
intro 16270
dne 16271
mp 1508 16266 16272
intro 16273
mp 301 2988 2988
intro 16275
intro 16276
mp 1510 2988 16277
intro 16278
dne 16279
mp 301 16274 16280
intro 16281
mp 1511 16282 2988
mp 15877 2988 16283
intro 16284
gen 16285
mp 1513 2988 16286
intro 16287
dne 16288
mp 15870 2988 16289
intro 16290
gen 16291
mp 1516 2988 16292
intro 16293
dne 16294
intro 16295
gen 16296
gen 16297
mp 1562 15869 16298
intro 16299
= 5 51
= 17 51
= 385 6297
imp 16303 89
all 16304
imp 16305 89
+ 6302 127
= 112 16307
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
imp 16306 16312
imp 16313 89
imp 6310 9313
imp 16314 16315
= 169 6259
imp 16317 89
all 16318
imp 16319 89
+ 6264 17
= 127 16321
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
imp 16320 16326
imp 16327 89
= 7 6259
imp 16329 89
all 16330
imp 16331 89
+ 6264 5
= 127 16333
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
imp 16332 16338
imp 16339 89
imp 16340 104
imp 16328 16341
all 16342
= 423 1029
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 1028 16348
imp 16349 89
imp 16350 104
imp 6225 16351
all 16352
all 16353
all 16354
spec 1042 5 2988
spec 16355 1 16356
spec 1040 0 16357
spec 16343 17 16358
spec 16316 51 16359
mp 1478 16360 2988
mp 301 16361 2988
intro 16362
mp 1478 2988 2988
intro 16364
intro 16365
mp 1480 2988 16366
intro 16367
dne 16368
mp 1478 16363 16369
intro 16370
mp 658 2988 2988
intro 16372
intro 16373
mp 1480 2988 16374
intro 16375
dne 16376
mp 658 16371 16377
intro 16378
mp 1481 2988 2988
intro 16380
intro 16381
mp 1483 2988 16382
intro 16383
dne 16384
mp 1481 16379 16385
intro 16386
mp 1483 2988 16277
intro 16388
dne 16389
mp 301 16387 16390
intro 16391
mp 1484 16392 2988
mp 16302 2988 16393
intro 16394
gen 16395
mp 1486 2988 16396
intro 16397
dne 16398
mp 16301 2988 16399
intro 16400
gen 16401
mp 1489 2988 16402
intro 16403
dne 16404
intro 16405
gen 16406
mp 1493 16300 16407
intro 16408
imp 204 89
spec 974 1 2988
spec 973 5 16411
mp 16410 16412 2988
mp 186 2988 16413
intro 16414
dne 16415
intro 16416
gen 16417
gen 16418
mp 1466 16409 16419
intro 16420
imp 655 1380
= 2 17
imp 16423 89
all 16424
imp 16425 89
= 1382 263
imp 583 1440
imp 16428 89
imp 16429 89
imp 16427 16430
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
imp 16441 89
all 16442
imp 16443 89
imp 16426 16444
imp 16445 89
imp 16422 16446
imp 16447 89
* 55 51
= 16449 1
+ 0 5
= 16451 5
+ 0 17
= 16453 17
= 16449 5
= 422 0
imp 16456 89
all 16457
imp 16458 89
imp 16459 1380
= 2 112
imp 16461 89
all 16462
imp 16463 89
= 1382 423
imp 1264 1440
imp 16466 89
imp 16467 89
imp 16465 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16464 16482
imp 16483 89
imp 16460 16484
imp 16485 89
imp 16455 16486
imp 1551 16487
imp 670 16488
imp 1586 16489
imp 16454 16490
= 1382 112
= 385 0
imp 16493 89
all 16494
imp 16495 89
imp 16496 1380
= 2 127
imp 16498 89
all 16499
imp 16500 89
= 1382 273
imp 1904 1440
imp 16503 89
imp 16504 89
imp 16502 16505
imp 16506 89
imp 16507 89
all 16508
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
imp 16501 16519
imp 16520 89
imp 16497 16521
imp 16522 89
imp 1433 16523
imp 451 16524
imp 1431 16525
imp 10371 16526
imp 16492 16527
all 16528
+ 0 127
= 16530 127
= 346 0
imp 16532 89
all 16533
imp 16534 89
imp 16535 1380
= 2 263
imp 16537 89
all 16538
imp 16539 89
= 1382 414
imp 1650 1440
imp 16542 89
imp 16543 89
imp 16541 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
imp 16540 16558
imp 16559 89
imp 16536 16560
imp 16561 89
imp 1433 16562
imp 10715 16563
imp 1431 16564
imp 1407 16565
imp 16531 16566
all 16567
all 16568
= 3247 0
imp 16570 89
all 16571
imp 16572 89
imp 16573 1380
= 2 423
imp 16575 89
all 16576
imp 16577 89
= 1382 584
imp 5437 1440
imp 16580 89
imp 16581 89
imp 16579 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
imp 16578 16596
imp 16597 89
imp 16574 16598
imp 16599 89
imp 1433 16600
imp 451 16601
imp 1431 16602
imp 583 16603
imp 16427 16604
all 16605
all 16606
all 16607
= 275 0
imp 16609 89
all 16610
imp 16611 89
imp 16612 1293
= 2 273
imp 16614 89
all 16615
imp 16616 89
= 1382 286
imp 1431 1343
imp 16619 89
imp 16620 89
imp 375 16621
imp 16622 89
imp 16623 89
imp 16618 16624
imp 16625 89
imp 16626 89
all 16627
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
imp 16617 16638
imp 16639 89
imp 16613 16640
imp 16641 89
imp 453 16642
imp 451 16643
imp 1431 16644
imp 1264 16645
imp 16465 16646
all 16647
all 16648
all 16649
all 16650
spec 10582 0 10583
spec 16651 51 16652
spec 16608 5 16653
spec 16569 1 16654
spec 16529 51 16655
spec 16491 1 16656
spec 3 5 2988
mp 16452 16657 16658
mp 1181 16659 2988
mp 670 16660 2988
mp 1181 16661 2988
* 237 51
= 16663 1
= 16663 52
refl 16449
law 16666
subst 16665 55 1 14614 16667
subst 16664 52 1 10597 16668
mp 16450 16662 16669
mp 16448 2988 16670
intro 16671
gen 16672
mp 1224 10312 16673
intro 16674
dne 16675
gen 16676
mp 1462 16421 16677
intro 16678
spec 181 423 2988
= 9650 5
imp 16681 89
all 16682
imp 16683 89
= 4364 5
imp 16685 89
all 16686
imp 16687 89
imp 16684 16688
imp 9648 16689
= 2347 17
imp 16691 89
all 16692
imp 16693 89
= 2347 5
imp 16695 89
all 16696
imp 16697 89
imp 108 16698
imp 16694 16699
all 16700
spec 125 424 2988
spec 16701 263 16702
spec 16690 423 16703
mp 1292 16704 2988
mp 1299 16705 15247
mp 4586 16680 16706
intro 16707
dne 16708
intro 16709
mp 1294 2988 16710
+ 414 423
= 16712 584
imp 11077 9415
imp 16714 89
imp 16715 89
imp 5811 16716
imp 16717 89
imp 16718 89
imp 5437 16719
imp 16720 89
imp 16721 89
imp 16713 16722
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
spec 1361 112 2988
+ 273 263
= 16735 414
= 275 1625
imp 16737 89
all 16738
imp 16739 89
+ 1630 273
= 17 16741
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 16740 16746
imp 16747 89
imp 16748 89
imp 1622 16749
imp 16750 89
imp 16751 89
imp 301 16752
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
all 16758
imp 16759 89
imp 13030 89
imp 10636 16761
imp 16762 89
imp 16763 89
imp 413 16764
imp 16765 89
imp 16766 89
imp 16760 16767
imp 16768 89
imp 16769 89
imp 16736 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
spec 16731 17 2988
= 8885 273
= 3247 388
imp 16781 89
all 16782
imp 16783 89
+ 393 423
= 17 16785
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16784 16790
imp 16791 89
imp 16792 89
imp 383 16793
imp 16794 89
imp 16795 89
imp 301 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
imp 13022 89
imp 10715 16805
imp 16806 89
imp 16807 89
imp 1264 16808
imp 16809 89
imp 16810 89
imp 16804 16811
imp 16812 89
imp 16813 89
imp 16780 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
spec 16776 5 2988
spec 16817 1 2988
mp 1228 2988 2988
mp 1264 2988 2988
mp 1288 2988 2988
mp 453 15587 2988
intro 16825
mp 456 16824 16826
intro 16827
mp 1842 16823 16828
intro 16829
mp 1845 16822 16830
intro 16831
mp 1848 16821 16832
intro 16833
mp 16819 16820 16834
intro 16835
mp 16778 16779 16836
intro 16837
mp 16733 16734 16838
intro 16839
intro 16840
mp 1364 16711 16841
intro 16842
intro 16843
intro 16844
intro 16845
intro 16846
intro 16847
gen 16848
gen 16849
gen 16850
gen 16851
gen 16852
gen 16853
gen 16854
mp 1379 16679 16855
intro 16856
imp 1517 89
all 16858
imp 16859 89
imp 1225 16860
all 16861
imp 1490 89
all 16863
imp 16864 89
ind 1225
spec 16863 51 2988
mp 670 16867 2988
intro 16868
mp 16865 16866 16869
imp 11656 89
all 16871
imp 16872 89
spec 16871 58 2988
* 345 112
s 16875
+ 16876 1
= 16877 2305
imp 16878 89
all 16879
imp 16880 89
+ 2310 16875
= 17 16882
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
imp 16881 16887
imp 16888 89
imp 16889 89
imp 11644 16890
imp 16891 89
imp 16892 89
imp 301 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 1551 16901
spec 1221 5 2988
spec 16902 1 16903
mp 1181 16904 2988
mp 1219 16874 16905
intro 16906
mp 16873 2988 16907
intro 16908
gen 16909
mp 1224 2988 16910
intro 16911
dne 16912
intro 16913
gen 16914
mp 16862 16870 16915
mp 1226 16857 16916
intro 16917
* 345 127
s 16919
+ 16920 1
= 16921 2305
imp 16922 89
all 16923
imp 16924 89
+ 2310 16919
= 17 16926
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
imp 16925 16931
imp 16932 89
imp 16933 89
imp 11644 16934
imp 16935 89
imp 16936 89
imp 301 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
* 424 263
s 16946
+ 16947 1
= 16948 2605
imp 16949 89
all 16950
imp 16951 89
+ 2610 16946
= 17 16953
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
imp 16952 16958
imp 16959 89
imp 16960 89
imp 15737 16961
imp 16962 89
imp 16963 89
imp 301 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 15734 6091
all 16973
all 16974
imp 16975 89
imp 16960 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
all 16982
imp 6077 6107
all 16984
all 16985
imp 16986 89
imp 3006 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
* 256 17
spec 1123 256 6144
spec 16995 16996 16997
* 274 423
s 16999
+ 17000 1
= 17001 2993
imp 17002 89
all 17003
imp 17004 89
+ 2998 16999
= 17 17006
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
imp 17005 17011
imp 17012 89
imp 17013 89
imp 15781 17014
imp 17015 89
imp 17016 89
imp 301 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
* 556 273
s 17026
+ 17027 1
= 17028 3394
imp 17029 89
all 17030
imp 17031 89
+ 3399 17026
= 17 17033
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 17032 17038
imp 17039 89
imp 17040 89
imp 9228 17041
imp 17042 89
imp 17043 89
imp 301 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
all 17050
imp 17051 89
= 112 294
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 293 17057
imp 17058 89
= 263 333
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 331 17064
imp 17065 89
imp 15900 17066
imp 6077 17067
all 17068
all 17069
= 112 17006
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 17005 17075
imp 17076 89
imp 17077 89
imp 17070 17078
imp 17079 89
imp 17080 89
imp 17059 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
spec 17050 5 2988
spec 17084 1 2988
= 289 6259
imp 17089 89
all 17090
imp 17091 89
+ 6264 51
= 127 17093
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 17092 17098
imp 17099 89
= 231 424
imp 17101 89
all 17102
imp 17103 89
imp 6276 6311
spec 16974 0 2988
spec 17105 51 17106
spec 235 263 2988
mp 17104 17107 17108
mp 17100 17109 2988
mp 301 2988 17110
= 5 273
imp 17112 89
* 325 263
s 17114
= 324 17115
imp 17116 89
all 17117
imp 17118 89
* 1 17115
+ 17120 322
= 423 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
imp 17119 17126
imp 17127 89
= 9215 556
imp 17129 89
all 17130
imp 17131 89
= 6650 1237
imp 17133 89
all 17134
imp 17135 89
= 7 6338
imp 17137 89
all 17138
imp 17139 89
+ 6343 5
= 273 17141
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
imp 17140 17146
imp 17147 89
= 7 504
imp 17149 89
all 17150
imp 17151 89
+ 509 5
= 263 17153
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
imp 17152 17158
imp 17159 89
imp 17148 17160
imp 17136 17161
imp 1109 6090
imp 6106 17163
all 17164
spec 17165 6 2988
spec 17162 58 17166
= 6650 6
imp 17168 89
all 17169
imp 17170 89
imp 7637 17171
spec 175 6 2988
spec 17172 273 17173
mp 418 17174 2988
mp 17132 17167 17175
= 422 584
imp 17177 89
all 17178
imp 17179 89
= 7 6323
imp 17181 89
all 17182
imp 17183 89
+ 6328 5
= 273 17185
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
imp 17184 17190
imp 17191 89
= 16013 6338
imp 17193 89
all 17194
imp 17195 89
+ 6343 15520
= 273 17197
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
imp 17196 17202
imp 17203 89
imp 17192 17204
imp 17180 17205
* 325 273
s 17207
= 324 17208
imp 17209 89
all 17210
imp 17211 89
* 1 17208
+ 17213 322
= 414 17214
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 17212 17219
imp 17220 89
imp 1109 17221
imp 552 17222
all 17223
spec 17224 5 2988
spec 17206 1 17225
mp 418 17226 2988
all 17165
imp 2025 1142
all 17229
all 17230
= 422 1237
imp 17232 89
all 17233
imp 17234 89
imp 1036 17192
imp 17235 17236
imp 17231 17237
* 168 584
s 17239
= 7 17240
imp 17241 89
all 17242
imp 17243 89
* 1 17240
+ 17245 5
= 286 17246
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 17244 17251
imp 17252 89
imp 17253 1109
imp 1695 17254
all 17255
all 17256
imp 6090 1109
imp 6106 17258
imp 17257 17259
all 17260
* 168 286
s 17262
= 7 17263
imp 17264 89
all 17265
imp 17266 89
* 1 17263
+ 17268 5
= 1229 17269
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 17267 17274
imp 17275 89
imp 17276 1141
imp 928 17277
all 17278
all 17279
imp 943 1141
imp 1149 17281
imp 17280 17282
all 17283
all 17284
* 168 1229
s 17286
= 7 17287
imp 17288 89
all 17289
imp 17290 89
* 1 17287
+ 17292 5
= 376 17293
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
imp 17291 17298
imp 17299 89
= 286 936
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
imp 934 17305
imp 17306 89
imp 17300 17307
imp 928 17308
all 17309
all 17310
= 414 1055
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 1053 17316
imp 17317 89
imp 17318 17253
imp 1149 17319
imp 17311 17320
all 17321
all 17322
all 17323
* 168 376
s 17325
= 7 17326
imp 17327 89
all 17328
imp 17329 89
* 1 17326
+ 17331 5
= 347 17332
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
imp 17330 17337
imp 17338 89
imp 17339 943
imp 928 17340
all 17341
all 17342
imp 1156 17276
imp 1149 17344
imp 17343 17345
all 17346
all 17347
all 17348
all 17349
= 1302 1134
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
imp 1132 17355
imp 17356 89
imp 17357 943
imp 928 17358
all 17359
all 17360
= 376 936
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
imp 934 17366
imp 17367 89
imp 1156 17368
imp 1149 17369
imp 17361 17370
all 17371
all 17372
all 17373
all 17374
all 17375
spec 1165 263 2988
spec 17376 127 17377
spec 17350 112 17378
spec 17324 17 17379
spec 17285 274 17380
spec 17261 5 17381
spec 17238 1 17382
mp 17228 17383 2988
mp 15734 17384 2988
mp 321 17385 2988
mp 6090 17227 17386
mp 17128 17176 17387
intro 17388
= 25 414
imp 17390 89
all 17391
imp 17392 89
imp 5401 89
imp 17394 7637
imp 121 17395
spec 210 5 2988
spec 17396 273 17397
= 422 6
imp 17399 89
all 17400
imp 17401 89
imp 17402 121
spec 701 5 2988
spec 17403 273 17404
mp 15734 17405 2988
mp 17393 17398 17406
mp 17113 17407 2988
mp 418 17389 17408
mp 340 2988 17409
intro 17410
* 6 17
s 17412
+ 17413 1
s 6
* 17415 127
s 17416
= 17414 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 17412
= 263 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
subst 9931 5 273 2988 10160
+ 1239 1
* 2029 127
s 17433
= 17432 17434
imp 17435 89
all 17436
imp 17437 89
* 1 17434
+ 17439 1238
= 263 17440
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
imp 17438 17445
imp 17446 89
= 7 11817
imp 17448 89
all 17449
imp 17450 89
* 1 11817
+ 17452 5
= 127 17453
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 17451 17458
imp 17459 89
= 275 11817
imp 17461 89
all 17462
imp 17463 89
+ 17452 273
= 127 17465
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
imp 17464 17470
imp 17471 89
= 4364 11844
imp 17473 89
all 17474
imp 17475 89
* 1 11844
+ 17477 414
= 263 17478
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
imp 17476 17483
imp 17484 89
= 7 11844
imp 17486 89
all 17487
imp 17488 89
+ 17477 5
= 263 17490
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
imp 17489 17495
imp 17496 89
imp 17497 15330
imp 17485 17498
= 169 11871
imp 17500 89
all 17501
imp 17502 89
* 1 11871
+ 17504 17
= 423 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
imp 17503 17510
imp 17511 89
= 7 11871
imp 17513 89
all 17514
imp 17515 89
+ 17504 5
= 423 17517
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
imp 17516 17522
imp 17523 89
imp 17524 104
imp 17512 17525
all 17526
imp 17192 104
imp 6336 17528
all 17529
all 17530
= 414 265
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
imp 262 17536
imp 17537 89
= 414 1029
imp 17539 89
all 17540
imp 17541 89
imp 17542 89
imp 1028 17543
imp 17544 89
imp 17545 104
imp 17538 17546
all 17547
all 17548
all 17549
spec 1042 112 2988
spec 17550 17 17551
spec 17531 273 17552
spec 17527 423 17553
spec 17499 1 17554
* 556 263
s 17556
= 275 17557
imp 17558 89
all 17559
imp 17560 89
* 1 17557
+ 17562 273
= 423 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17561 17568
imp 17569 89
* 1237 423
s 17571
= 7 17572
imp 17573 89
all 17574
imp 17575 89
* 1 17572
+ 17577 5
= 273 17578
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
imp 17576 17583
imp 17584 89
imp 17585 17497
imp 4943 17586
spec 17165 273 2988
spec 17587 423 17588
mp 4820 17589 7216
mp 17570 17590 2988
mp 17472 17555 17591
= 169 857
imp 17593 89
all 17594
imp 17595 89
* 1 857
+ 17597 17
= 263 17598
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 17596 17603
imp 17604 89
subst 17605 5 273 2988 2988
mp 17460 17592 17606
subst 17447 423 1 17607 2988
subst 17430 273 5 17431 17608
mp 340 2988 17609
intro 17610
mp 17113 17411 17611
intro 17612
dne 17613
intro 17614
intro 17615
gen 17616
gen 17617
mp 15737 2988 17618
mp 16960 17619 2988
intro 17620
mp 16963 17111 17621
intro 17622
mp 16966 17088 17623
intro 17624
mp 17086 17087 17625
intro 17626
intro 17627
mp 16975 2988 2988
intro 17629
intro 17630
mp 16977 2988 17631
intro 17632
dne 17633
mp 16975 17628 17634
intro 17635
mp 16960 2988 2988
intro 17637
intro 17638
mp 16977 2988 17639
intro 17640
dne 17641
mp 16960 17636 17642
intro 17643
mp 16978 17644 2988
mp 17052 2988 17645
intro 17646
gen 17647
mp 16980 2988 17648
intro 17649
dne 17650
mp 17025 2988 17651
intro 17652
gen 17653
mp 16983 16998 17654
intro 17655
dne 17656
intro 17657
mp 1090 2988 2988
intro 17659
intro 17660
mp 1171 2988 17661
intro 17662
dne 17663
mp 1090 17658 17664
intro 17665
mp 1169 2988 2988
intro 17667
intro 17668
mp 1171 2988 17669
intro 17670
dne 17671
mp 1169 17666 17672
intro 17673
mp 1172 2988 2988
intro 17675
intro 17676
mp 1174 2988 17677
intro 17678
dne 17679
mp 1172 17674 17680
intro 17681
mp 1174 2988 16277
intro 17683
dne 17684
mp 301 17682 17685
intro 17686
mp 1175 17687 2988
mp 16972 2988 17688
intro 17689
gen 17690
mp 1177 2988 17691
intro 17692
dne 17693
mp 16945 2988 17694
intro 17695
gen 17696
mp 1180 2988 17697
intro 17698
dne 17699
intro 17700
gen 17701
gen 17702
mp 1222 16918 17703
intro 17704
= 7 6368
imp 17706 89
all 17707
imp 17708 89
+ 6373 5
= 414 17710
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 17709 17715
imp 17716 89
imp 17717 89
all 17718
imp 1141 89
all 17720
imp 17721 89
= 286 314
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
imp 312 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
all 17732
spec 768 423 2988
spec 17733 263 17734
spec 17722 5 17735
* 384 414
s 17737
= 7 17738
imp 17739 89
all 17740
imp 17741 89
* 1 17738
+ 17743 5
= 584 17744
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
imp 17742 17749
imp 17750 89
* 384 423
s 17752
= 169 17753
imp 17754 89
all 17755
imp 17756 89
* 1 17753
+ 17758 17
= 273 17759
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
imp 17757 17764
imp 17765 89
= 7 17753
imp 17767 89
all 17768
imp 17769 89
+ 17758 5
= 273 17771
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
imp 17770 17776
imp 17777 89
imp 17778 104
imp 17766 17779
* 345 273
s 17781
= 169 17782
imp 17783 89
all 17784
imp 17785 89
* 1 17782
+ 17787 17
= 414 17788
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
imp 17786 17793
imp 17794 89
= 7 17782
imp 17796 89
all 17797
imp 17798 89
+ 17787 5
= 414 17800
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
imp 17799 17805
imp 17806 89
imp 17807 104
imp 17795 17808
all 17809
* 256 414
s 17811
= 169 17812
imp 17813 89
all 17814
imp 17815 89
* 1 17812
+ 17817 17
= 584 17818
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
imp 17816 17823
imp 17824 89
= 7 17812
imp 17826 89
all 17827
imp 17828 89
+ 17817 5
= 584 17830
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
imp 17829 17835
imp 17836 89
imp 17837 104
imp 17825 17838
all 17839
all 17840
= 286 265
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
imp 262 17846
imp 17847 89
= 286 1029
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
imp 1028 17853
imp 17854 89
imp 17855 104
imp 17848 17856
all 17857
all 17858
all 17859
spec 1042 263 2988
spec 17860 127 17861
spec 17841 17 17862
spec 17810 1 17863
spec 17780 5 17864
imp 17751 17778
imp 1689 17866
imp 1094 17254
all 17868
spec 17869 17 2988
spec 17867 1 17870
mp 2019 17871 2988
mp 17717 17872 2988
mp 16012 17865 17873
mp 6788 17874 2988
subst 17751 1 5 17875 2988
mp 6381 2988 17876
intro 17877
gen 17878
mp 17719 17736 17879
intro 17880
dne 17881
intro 17882
intro 17883
intro 17884
gen 17885
gen 17886
gen 17887
gen 17888
gen 17889
gen 17890
gen 17891
mp 1166 17705 17892
intro 17893
imp 796 717
imp 678 17895
all 17896
+ 263 17
+ 17898 1
= 17899 5
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
imp 17897 17904
imp 17905 89
imp 17906 89
imp 678 17907
imp 17908 89
imp 17909 89
all 17910
+ 1879 1
= 17912 5
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 720 17917
imp 17918 89
imp 17919 89
imp 678 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
spec 730 113 2988
spec 17925 5 17926
imp 1141 321
imp 1521 17928
all 17929
all 17930
imp 17931 89
imp 1574 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 1109 1062
imp 1094 17941
all 17942
all 17943
imp 17944 89
all 17945
= 5781 5
imp 17947 89
all 17948
imp 17949 89
imp 9327 717
imp 678 17951
all 17952
= 1295 5
imp 17954 89
all 17955
imp 17956 89
imp 1141 1062
imp 1521 17958
all 17959
all 17960
imp 17961 89
all 17962
imp 17963 89
imp 17957 17964
imp 17953 17965
imp 678 17966
imp 17253 1062
imp 928 17968
all 17969
all 17970
imp 17971 89
all 17972
imp 17973 89
imp 16684 17974
imp 720 17975
imp 678 17976
all 17977
= 1229 936
imp 17979 89
all 17980
imp 17981 89
imp 17982 89
imp 934 17983
imp 17984 89
imp 17985 1062
imp 928 17986
all 17987
all 17988
imp 17989 89
all 17990
imp 17991 89
imp 16055 17992
imp 720 17993
imp 678 17994
all 17995
all 17996
spec 1075 127 2988
spec 17997 112 17998
spec 17978 17 17999
spec 17967 1 18000
mp 678 18001 2988
mp 17897 18002 2988
= 5781 17898
imp 18004 89
all 18005
imp 18006 89
= 1295 1879
imp 18008 89
all 18009
imp 18010 89
imp 17916 17957
imp 18011 18012
= 9650 17
imp 18014 89
all 18015
imp 18016 89
imp 108 16684
imp 18017 18018
all 18019
spec 125 127 2988
spec 18020 12908 18021
spec 18013 1 18022
= 12908 12908
spec 18005 5 2988
refl 12908
law 18026
mp 18024 18025 18027
intro 18028
mp 18007 18023 18029
mp 17903 18030 2988
mp 17950 18003 18031
imp 17253 321
imp 418 18033
all 18034
all 18035
imp 18036 89
imp 5764 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
= 385 16876
imp 18046 89
all 18047
imp 18048 89
* 1 16876
+ 18050 127
= 5 18051
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
imp 18049 18056
imp 18057 89
= 127 6083
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 6081 18063
imp 18064 89
= 112 6083
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
imp 6081 18070
imp 18071 89
imp 18065 18072
imp 1521 18073
all 18074
all 18075
imp 18076 89
imp 18058 18077
imp 18078 89
imp 18079 89
all 18080
imp 9327 848
imp 678 18082
all 18083
= 8 423
imp 18085 89
all 18086
imp 18087 89
imp 18088 914
imp 678 18089
all 18090
* 424 127
s 18092
= 169 18093
imp 18094 89
all 18095
imp 18096 89
* 1 18093
+ 18098 17
= 5 18099
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 18097 18104
imp 18105 89
= 263 936
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
imp 934 18111
imp 18112 89
imp 18113 950
imp 418 18114
all 18115
all 18116
imp 18117 89
imp 18106 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 713 18123
imp 18091 18124
imp 910 18125
imp 713 800
imp 678 18127
all 18128
= 5 6781
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 6779 18134
imp 18135 89
= 423 1102
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 1100 18141
imp 18142 89
= 112 1102
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
imp 1100 18148
imp 18149 89
imp 18143 18150
imp 928 18151
all 18152
all 18153
imp 18154 89
imp 18136 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 796 18160
imp 18129 18161
imp 792 18162
all 18163
spec 966 1 2988
spec 965 5 18165
spec 18164 112 18166
spec 18126 17 18167
mp 674 18168 2988
mp 18084 18169 2988
= 17912 17
imp 18171 89
all 18172
imp 18173 89
= 113 1879
imp 18175 89
all 18176
imp 18177 89
= 128 9485
imp 18179 89
all 18180
imp 18181 89
+ 9485 1
= 18183 5
imp 18184 89
all 18185
imp 18186 89
imp 18187 1047
imp 18182 18188
= 5781 17
imp 18190 89
all 18191
imp 18192 89
imp 108 17950
imp 18193 18194
all 18195
spec 125 17 2988
spec 18196 17898 18197
spec 18189 5 18198
+ 17 263
= 18200 17898
spec 18176 263 2988
+ 1 112
= 113 18203
spec 15 17 2988
spec 18204 263 18205
mp 18201 18202 18206
intro 18207
mp 18178 18199 18208
mp 18174 18209 2988
mp 117 18170 18210
= 3247 593
imp 18212 89
all 18213
imp 18214 89
+ 598 423
= 17 18216
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
imp 18215 18221
imp 18222 89
imp 17276 321
imp 588 18224
all 18225
all 18226
imp 18227 89
imp 18223 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
spec 18234 1 2988
imp 1141 18072
imp 1521 18238
all 18239
all 18240
imp 18241 89
imp 18058 18242
imp 18243 89
spec 18040 17 2988
mp 18058 2988 2988
= 263 17185
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 17184 18251
imp 18252 89
= 127 17185
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 17184 18258
imp 18259 89
imp 18253 18260
imp 9103 18261
= 263 1102
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
imp 1100 18267
imp 18268 89
imp 18143 18269
imp 588 18270
all 18271
spec 18272 5 2988
spec 18262 1 18273
mp 1521 18274 2988
* 256 584
s 18276
= 7 18277
imp 18278 89
all 18279
imp 18280 89
* 1 18277
+ 18282 5
= 286 18283
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 18281 18288
imp 18289 89
imp 18290 18253
imp 9103 18291
imp 17276 18143
imp 588 18293
all 18294
spec 18295 5 2988
spec 18292 1 18296
mp 1521 18297 2988
mp 1141 18298 2988
mp 18065 18275 18299
intro 18300
intro 18301
gen 18302
gen 18303
mp 18241 18246 18304
intro 18305
mp 18244 18245 18306
intro 18307
mp 18042 18237 18308
intro 18309
intro 18310
mp 18076 2988 2988
intro 18312
intro 18313
mp 18078 2988 18314
intro 18315
dne 18316
mp 18076 18311 18317
intro 18318
intro 18246
intro 18320
mp 18078 2988 18321
intro 18322
dne 18323
mp 18058 18319 18324
intro 18325
mp 18079 18326 2988
mp 18236 2988 18327
intro 18328
gen 18329
mp 18081 18211 18330
intro 18331
dne 18332
mp 18045 2988 18333
intro 18334
gen 18335
mp 17946 18032 18336
intro 18337
dne 18338
intro 18339
mp 17903 2988 2988
intro 18341
intro 18342
mp 17905 2988 18343
intro 18344
dne 18345
mp 17903 18340 18346
intro 18347
mp 17897 2988 2988
intro 18349
intro 18350
mp 17905 2988 18351
intro 18352
dne 18353
mp 17897 18348 18354
intro 18355
mp 17906 2988 2988
intro 18357
intro 18358
mp 17908 2988 18359
intro 18360
dne 18361
mp 17906 18356 18362
intro 18363
mp 678 2988 2988
intro 18365
intro 18366
mp 17908 2988 18367
intro 18368
dne 18369
mp 678 18364 18370
intro 18371
mp 17909 18372 2988
mp 17940 2988 18373
intro 18374
gen 18375
mp 17911 17927 18376
intro 18377
dne 18378
gen 18379
gen 18380
gen 18381
gen 18382
mp 1126 17894 18383
intro 18384
= 169 127
imp 18386 89
all 18387
imp 18388 89
imp 1109 18072
imp 18389 18390
all 18391
all 18392
imp 18393 89
all 18394
imp 18395 89
imp 713 18396
all 18397
spec 18397 5 2988
spec 92 5 2988
mp 10320 18399 18400
intro 18401
= 169 384
imp 18403 89
all 18404
imp 18405 89
imp 18406 18390
all 18407
all 18408
imp 18409 89
all 18410
imp 18411 89
imp 855 18412
imp 18397 18413
all 18414
imp 655 1063
all 18416
all 18417
imp 18418 89
all 18419
imp 18420 89
imp 16426 18421
ind 18397
= 0 314
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 312 18428
imp 18429 89
imp 6090 18430
imp 655 18431
all 18432
all 18433
spec 18419 0 2988
spec 181 5 2988
imp 97 7637
imp 16459 18437
spec 16060 0 16061
spec 18438 5 18439
mp 655 18440 2988
spec 97 5 2988
mp 16426 18441 18442
mp 10316 18436 18443
intro 18444
dne 18445
intro 18446
intro 18447
gen 18448
gen 18449
mp 18434 18435 18450
intro 18451
intro 18452
mp 18422 18423 18453
mp 713 2988 2988
= 169 345
imp 18456 89
all 18457
imp 18458 89
imp 1141 950
imp 18459 18460
all 18461
all 18462
imp 18463 89
all 18464
imp 18465 89
imp 17192 89
all 18467
imp 1109 89
all 18469
imp 18470 89
= 584 314
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 312 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
all 18481
spec 768 263 2988
spec 18482 127 18483
spec 18471 5 18484
imp 17253 18150
imp 1185 18486
all 18487
all 18488
imp 18489 89
all 18490
imp 18491 89
= 5 6419
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
imp 6417 18497
imp 18498 89
imp 18269 18150
imp 1094 18500
all 18501
all 18502
imp 18503 89
imp 18499 18504
imp 18505 89
imp 18506 89
all 18507
= 231 263
imp 18509 89
all 18510
imp 18511 89
= 59 423
imp 18513 89
all 18514
imp 18515 89
imp 9327 18516
imp 678 18517
all 18518
= 5 6497
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 6495 18524
imp 18525 89
= 423 1134
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
imp 1132 18531
imp 18532 89
= 112 1134
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
imp 1132 18538
imp 18539 89
imp 18533 18540
imp 1521 18541
all 18542
all 18543
imp 18544 89
imp 18526 18545
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
imp 9327 18550
imp 18519 18551
imp 18512 18552
= 231 423
imp 18554 89
all 18555
imp 18556 89
= 59 273
imp 18558 89
all 18559
imp 18560 89
imp 713 18561
imp 678 18562
all 18563
= 5 6374
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
imp 6372 18569
imp 18570 89
= 273 17246
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 17244 18576
imp 18577 89
= 112 17246
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
imp 17244 18583
imp 18584 89
imp 18578 18585
imp 928 18586
all 18587
all 18588
imp 18589 89
imp 18571 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
imp 18088 18595
imp 18564 18596
imp 18557 18597
all 18598
= 414 936
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
imp 934 18604
imp 18605 89
imp 18606 950
imp 928 18607
all 18608
all 18609
imp 18610 89
imp 924 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 713 18616
imp 917 18617
imp 910 18618
all 18619
all 18620
spec 966 5 2988
spec 18621 112 18622
spec 18599 17 18623
spec 18553 1 18624
mp 792 18625 2988
= 8 273
imp 18627 89
all 18628
imp 18629 89
imp 18630 18516
imp 678 18631
spec 18632 1 2988
mp 678 18633 2988
imp 17950 108
imp 8543 18635
spec 125 1 2988
spec 124 112 18637
spec 18636 263 18638
mp 796 18639 2988
mp 7469 18640 2988
mp 18088 18634 18641
intro 18642
intro 18643
gen 18644
mp 803 18626 18645
= 9650 127
imp 18647 89
all 18648
imp 18649 89
imp 16055 108
imp 17393 18651
spec 124 423 18637
spec 18652 112 18653
imp 6627 6765
= 8 584
imp 18656 89
all 18657
imp 18658 89
imp 1141 18659
all 18660
= 8 286
imp 18662 89
all 18663
imp 18664 89
imp 17729 18665
all 18666
all 18667
spec 971 423 2988
spec 18668 263 18669
spec 18661 17 18670
spec 18655 1 18671
mp 17192 18672 2988
mp 18630 18654 18673
mp 18650 18674 2988
mp 796 18646 18675
imp 17276 18540
imp 11641 18677
all 18678
all 18679
imp 18680 89
all 18681
imp 18682 89
spec 18681 1 2988
= 5 263
imp 18685 89
= 422 273
imp 18687 89
all 18688
imp 18689 89
= 423 17830
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
imp 17829 18695
imp 18696 89
= 127 17830
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
imp 17829 18702
imp 18703 89
imp 18697 18704
imp 18690 18705
= 263 17246
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
imp 17244 18711
imp 18712 89
imp 18578 18713
imp 418 18714
all 18715
spec 18716 5 2988
spec 18706 1 18717
mp 1094 18718 2988
* 256 286
s 18720
= 7 18721
imp 18722 89
all 18723
imp 18724 89
* 1 18721
+ 18726 5
= 1229 18727
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
imp 18725 18732
imp 18733 89
imp 18734 18697
imp 18690 18735
imp 17300 18578
imp 418 18737
all 18738
spec 18739 5 2988
spec 18736 1 18740
mp 1094 18741 2988
mp 17253 18742 2988
mp 18269 18719 18743
intro 18744
spec 17396 263 17397
spec 17403 263 17404
mp 1185 18747 2988
mp 5412 18746 18748
mp 18686 18749 2988
mp 1094 18745 18750
mp 18150 2988 18751
intro 18752
* 6 414
s 18754
= 169 18755
imp 18756 89
all 18757
imp 18758 89
* 1 18755
+ 18760 17
= 127 18761
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
imp 18759 18766
imp 18767 89
subst 9931 5 263 2988 10160
* 424 584
s 18770
= 7 18771
imp 18772 89
all 18773
imp 18774 89
* 1 18771
+ 18776 5
= 286 18777
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
imp 18775 18782
imp 18783 89
* 274 414
s 18785
= 7 18786
imp 18787 89
all 18788
imp 18789 89
* 1 18786
+ 18791 5
= 127 18792
imp 18793 89
all 18794
imp 18795 89
imp 18796 89
imp 18790 18797
imp 18798 89
= 385 18771
imp 18800 89
all 18801
imp 18802 89
+ 18776 127
= 286 18804
imp 18805 89
all 18806
imp 18807 89
imp 18808 89
imp 18803 18809
imp 18810 89
* 274 286
s 18812
= 346 18813
imp 18814 89
all 18815
imp 18816 89
* 1 18813
+ 18818 263
= 1229 18819
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 18817 18824
imp 18825 89
= 7 18813
imp 18827 89
all 18828
imp 18829 89
+ 18818 5
= 1229 18831
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
imp 18830 18836
imp 18837 89
imp 18838 3192
imp 18826 18839
* 556 1229
s 18841
= 169 18842
imp 18843 89
all 18844
imp 18845 89
* 1 18842
+ 18847 17
= 376 18848
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
imp 18846 18853
imp 18854 89
= 7 18842
imp 18856 89
all 18857
imp 18858 89
+ 18847 5
= 376 18860
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
imp 18859 18865
imp 18866 89
imp 18867 104
imp 18855 18868
all 18869
* 256 376
s 18871
= 169 18872
imp 18873 89
all 18874
imp 18875 89
* 1 18872
+ 18877 17
= 347 18878
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
imp 18876 18883
imp 18884 89
= 7 18872
imp 18886 89
all 18887
imp 18888 89
+ 18877 5
= 347 18890
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
imp 18889 18895
imp 18896 89
imp 18897 104
imp 18885 18898
all 18899
all 18900
= 1302 265
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
imp 262 18906
imp 18907 89
= 1302 1029
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 1028 18913
imp 18914 89
imp 18915 104
imp 18908 18916
all 18917
all 18918
all 18919
spec 1042 584 2988
spec 18920 414 18921
spec 18901 263 18922
spec 18870 112 18923
spec 18840 1 18924
mp 18811 18925 2988
mp 18784 18926 2988
subst 18799 112 1 18927 2988
intro 18928
* 6 286
s 18930
= 169 18931
imp 18932 89
all 18933
imp 18934 89
* 1 18931
+ 18936 17
= 1229 18937
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
imp 18935 18942
imp 18943 89
subst 15370 263 5 18769 15430
subst 18944 5 263 18945 2988
mp 18784 18929 18946
subst 18768 263 5 18769 18947
mp 18150 2988 18948
intro 18949
mp 18686 18753 18950
intro 18951
dne 18952
intro 18953
intro 18954
gen 18955
gen 18956
mp 18489 18684 18957
intro 18958
intro 18959
mp 18503 2988 2988
intro 18961
intro 18962
mp 18505 2988 18963
intro 18964
dne 18965
mp 18503 18960 18966
intro 18967
mp 18499 2988 2988
intro 18969
intro 18970
mp 18505 2988 18971
intro 18972
dne 18973
mp 18499 18968 18974
intro 18975
mp 18506 18976 2988
mp 18683 2988 18977
intro 18978
gen 18979
mp 18508 18676 18980
intro 18981
dne 18982
mp 18492 2988 18983
intro 18984
gen 18985
mp 18468 18485 18986
intro 18987
dne 18988
mp 18466 2988 18989
intro 18990
gen 18991
mp 18395 18455 18992
intro 18993
dne 18994
intro 18995
= 25 168
imp 18997 89
all 18998
imp 18999 89
imp 186 108
imp 19000 19001
spec 124 193 18637
spec 19002 17 19003
spec 102 1 2988
mp 102 19004 19005
mp 855 19006 2988
mp 713 18996 19007
intro 19008
intro 19009
gen 19010
mp 18415 18454 19011
mp 18398 18402 19012
intro 19013
intro 19014
intro 19015
gen 19016
gen 19017
gen 19018
gen 19019
mp 1076 18385 19020
intro 19021
+ 887 5
= 19023 263
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
imp 1028 19028
imp 19029 89
+ 887 17
= 19031 263
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 262 19036
imp 19037 89
* 6413 1
+ 19039 112
= 19040 423
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
imp 6571 19045
imp 19046 89
+ 19039 5
= 19048 423
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 6631 19053
imp 19054 89
imp 19055 5401
imp 19047 19056
* 6491 1
+ 19058 17
= 19059 273
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 6495 19064
imp 19065 89
= 7 6491
imp 19067 89
all 19068
imp 19069 89
+ 19058 5
= 19071 273
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
imp 19070 19076
imp 19077 89
imp 19078 104
imp 19066 19079
all 19080
= 999 414
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
imp 998 19086
imp 19087 89
= 737 414
imp 19089 89
all 19090
imp 19091 89
imp 19092 89
imp 735 19093
imp 19094 89
imp 19095 104
imp 19088 19096
all 19097
all 19098
spec 1018 127 2988
spec 19099 307 19100
spec 19081 5 19101
spec 19057 1 19102
imp 6639 19055
* 930 1
+ 19105 5
= 19106 273
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
imp 934 19111
imp 19112 89
imp 943 19113
all 19114
= 414 314
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
imp 312 19120
imp 19121 89
= 751 414
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
imp 312 19127
imp 19128 89
imp 19122 19129
all 19130
all 19131
spec 1023 127 2988
spec 19132 112 19133
spec 19115 17 19134
spec 19104 5 19135
mp 272 19136 2988
mp 19038 19103 19137
spec 19104 1 19135
mp 1036 19139 2988
mp 19030 19138 19140
intro 19141
intro 19142
gen 19143
gen 19144
gen 19145
gen 19146
gen 19147
mp 1043 19022 19148
intro 19149
mp 312 2988 2988
intro 19151
intro 19152
mp 320 2988 19153
intro 19154
dne 19155
mp 312 2988 19156
mp 318 2988 2988
intro 19158
intro 19159
mp 320 2988 19160
intro 19161
dne 19162
spec 19033 1 2988
* 258 5
+ 19165 17
= 19166 1
subst 15434 127 314 2988 15573
= 19166 42
= 887 264
spec 66 308 2988
spec 19170 1 19171
refl 751
law 19173
subst 19169 750 313 19172 19174
subst 19167 314 127 19168 19175
mp 752 19164 19176
intro 19177
mp 19035 2988 19178
intro 19179
gen 19180
mp 317 19163 19181
intro 19182
dne 19183
mp 755 19157 19184
intro 19185
intro 19186
gen 19187
gen 19188
gen 19189
gen 19190
mp 1024 19150 19191
intro 19192
imp 985 89
all 19194
+ 980 17
= 981 19196
= 15549 18203
imp 19198 10640
spec 15557 17 15558
spec 19199 980 19200
+ 12750 127
= 19202 1
+ 11811 112
+ 12750 112
= 19204 19205
imp 713 5401
imp 121 19207
spec 214 5 2988
spec 19208 1 19209
= 422 345
imp 19211 89
all 19212
imp 19213 89
+ 1525 112
= 19215 423
+ 11811 127
= 19217 423
imp 19218 204
imp 19216 19219
imp 8883 19220
+ 425 127
= 19222 273
+ 13142 263
= 19224 273
imp 19225 204
imp 19223 19226
imp 9020 19227
all 19228
= 3247 556
imp 19230 89
all 19231
imp 19232 89
+ 592 263
= 19234 414
+ 12991 17
= 19236 414
imp 19237 204
imp 19235 19238
imp 19233 19239
all 19240
all 19241
+ 557 112
= 19243 584
* 556 1
+ 19245 17
= 19246 584
imp 19247 204
imp 19244 19248
imp 9838 19249
all 19250
all 19251
all 19252
= 981 286
= 984 286
imp 19255 204
imp 19254 19256
imp 979 19257
all 19258
all 19259
all 19260
all 19261
spec 993 263 2988
spec 19262 127 19263
spec 19253 17 19264
spec 19242 112 19265
spec 19229 1 19266
spec 19221 5 19267
mp 19214 19268 2988
mp 985 19269 2988
mp 982 19270 2988
mp 108 19210 19271
= 19202 423
= 19204 423
imp 19274 713
imp 19273 19275
imp 9483 19276
+ 425 263
= 19278 273
+ 13142 127
= 19280 273
imp 19281 204
imp 19279 19282
imp 9613 19283
all 19284
+ 592 423
= 19286 414
imp 19287 19238
imp 9744 19288
all 19289
all 19290
spec 19253 112 19264
spec 19291 17 19292
spec 19285 5 19293
spec 19277 1 19294
mp 979 19295 2988
mp 982 19296 2988
mp 985 19297 2988
mp 204 19272 19298
subst 9931 5 1 19299 10160
subst 4764 1 5 19300 4766
refl 19196
law 19302
subst 19206 5 1 19301 19303
= 1 19215
refl 984
law 19306
subst 19305 984 263 2988 19307
subst 7132 984 19196 19304 19308
subst 19203 263 19196 19309 2988
mp 19197 19201 19310
mp 3130 2988 19311
intro 19312
gen 19313
mp 19195 2988 19314
intro 19315
dne 19316
mp 37 2988 19317
intro 19318
gen 19319
mp 1002 2988 19320
intro 19321
dne 19322
intro 19323
mp 1010 2988 2988
intro 19325
intro 19326
mp 1012 2988 19327
intro 19328
dne 19329
mp 1010 19324 19330
intro 19331
mp 735 2988 2988
intro 19333
intro 19334
mp 1012 2988 19335
intro 19336
dne 19337
mp 735 19332 19338
intro 19339
mp 1013 19340 2988
intro 19341
mp 1003 2988 2988
intro 19343
intro 19344
mp 1005 2988 19345
intro 19346
dne 19347
mp 1003 19342 19348
intro 19349
mp 998 2988 2988
intro 19351
intro 19352
mp 1005 2988 19353
intro 19354
dne 19355
mp 998 19350 19356
intro 19357
mp 1006 19358 2988
intro 19359
intro 19360
gen 19361
gen 19362
gen 19363
gen 19364
mp 1019 19193 19365
intro 19366
s 19202
+ 19368 1
= 19369 19202
imp 19370 89
all 19371
imp 19372 89
spec 181 981 2988
+ 19215 1
= 19375 19202
imp 19376 89
all 19377
imp 19378 89
= 19369 19215
imp 19380 89
all 19381
imp 19382 89
+ 12753 263
s 19384
+ 19385 1
+ 12749 127
= 19386 19387
imp 19388 89
all 19389
imp 19390 89
+ 19387 1
= 19392 5
imp 19393 89
all 19394
imp 19395 89
= 19386 5
imp 19397 89
all 19398
imp 19399 89
imp 19396 19400
imp 19391 19401
* 274 127
+ 19403 423
s 19404
+ 19405 1
= 19406 17
imp 19407 89
all 19408
imp 19409 89
= 19406 5
imp 19411 89
all 19412
imp 19413 89
imp 108 19414
imp 19410 19415
all 19416
s 981
spec 125 19418 2988
spec 19417 984 19419
spec 19402 981 19420
+ 12750 345
+ 19422 1
= 19423 19215
imp 19424 89
all 19425
imp 19426 89
= 19369 19422
imp 19428 89
all 19429
imp 19430 89
+ 12753 424
= 19386 19432
imp 19433 89
all 19434
imp 19435 89
+ 19432 1
= 19437 5
imp 19438 89
all 19439
imp 19440 89
imp 19441 19400
imp 19436 19442
+ 980 384
spec 19417 19444 19419
spec 19443 984 19445
+ 12750 384
+ 19447 1
= 19448 19422
imp 19449 89
all 19450
imp 19451 89
= 19369 19447
imp 19453 89
all 19454
imp 19455 89
+ 12753 345
= 19386 19457
imp 19458 89
all 19459
imp 19460 89
+ 19457 1
= 19462 5
imp 19463 89
all 19464
imp 19465 89
imp 19466 19400
imp 19461 19467
+ 980 256
spec 19417 19469 19419
spec 19468 19444 19470
= 19418 19469
= 19368 1
imp 19473 19400
spec 110 19418 2988
spec 19474 19469 19475
= 1 19447
addS 980 112
law 19478
refl 19469
law 19480
subst 19477 19469 19418 19479 19481
mp 19472 19476 19482
mp 19456 19471 19483
+ 12750 1
= 19485 12750
imp 19486 89
all 19487
imp 19488 89
+ 12753 1
= 19490 12753
imp 19491 89
all 19492
imp 19493 89
+ 12753 5
= 19462 19495
imp 19496 89
all 19497
imp 19498 89
imp 9322 19499
imp 19494 19500
+ 19403 1
= 19502 19403
imp 19503 89
all 19504
imp 19505 89
+ 19403 17
+ 19507 1
+ 19403 5
= 19508 19509
imp 19510 89
all 19511
imp 19512 89
imp 108 19513
imp 19506 19514
all 19515
+ 17556 1
= 19517 112
imp 19518 89
all 19519
imp 19520 89
+ 17556 17
+ 19522 1
= 19523 135
imp 19524 89
all 19525
imp 19526 89
imp 108 19527
imp 19521 19528
all 19529
all 19530
spec 144 980 2988
spec 19531 980 19532
spec 19516 256 19533
spec 19501 384 19534
spec 92 980 2988
mp 19489 19535 19536
mp 979 19537 2988
mp 19452 19484 19538
mp 19431 19446 19539
+ 1525 1
= 19541 19215
imp 19542 89
all 19543
imp 19544 89
= 19423 1525
imp 19546 89
all 19547
imp 19548 89
= 19437 12749
imp 19550 89
all 19551
imp 19552 89
+ 12749 1
= 19554 5
imp 19555 89
all 19556
imp 19557 89
imp 19558 19441
imp 19553 19559
+ 19403 274
+ 19561 1
= 19562 17
imp 19563 89
all 19564
imp 19565 89
= 19562 5
imp 19567 89
all 19568
imp 19569 89
imp 108 19570
imp 19566 19571
all 19572
spec 125 19444 2988
spec 19573 983 19574
spec 19560 984 19575
* 345 168
+ 19577 1
= 19578 1525
imp 19579 89
all 19580
imp 19581 89
= 19423 19577
imp 19583 89
all 19584
imp 19585 89
* 424 256
= 19437 19587
imp 19588 89
all 19589
imp 19590 89
+ 19587 1
= 19592 5
imp 19593 89
all 19594
imp 19595 89
imp 19596 19441
imp 19591 19597
* 384 6
spec 19573 19599 19574
spec 19598 983 19600
= 19444 19599
= 19422 1
imp 19603 19441
spec 110 19444 2988
spec 19604 19599 19605
= 1 19577
mulS 384 5
law 19608
refl 19599
law 19610
subst 19607 19599 19444 19609 19611
mp 19602 19606 19612
mp 19586 19601 19613
= 19592 425
imp 19615 89
all 19616
imp 19617 89
imp 7637 19618
imp 5094 19619
+ 11814 1
= 19621 592
imp 19622 89
all 19623
imp 19624 89
imp 108 19625
imp 4581 19626
all 19627
+ 7052 1
= 19629 148
imp 19630 89
all 19631
imp 19632 89
imp 108 19633
imp 4668 19634
all 19635
all 19636
spec 157 384 2988
spec 19637 384 19638
spec 19628 6 19639
spec 19620 1 19640
mp 16202 19641 16236
mp 186 19642 2988
mp 19582 19614 19643
mp 19549 19576 19644
= 984 984
spec 19543 17 2988
mp 19646 19647 19307
intro 19648
mp 19545 19645 19649
mp 19427 19540 19650
mp 19383 19421 19651
= 984 981
= 19215 1
imp 19654 19396
spec 110 984 2988
spec 19655 981 19656
= 1 19202
refl 981
law 19659
subst 19658 981 263 2988 19660
subst 19654 263 981 19661 2988
mp 19653 19657 19662
mp 19379 19652 19663
mp 19373 19374 19664
intro 19665
mp 186 19666 16413
intro 19667
dne 19668
intro 19669
intro 19670
intro 19671
gen 19672
gen 19673
gen 19674
gen 19675
gen 19676
gen 19677
mp 994 19367 19678
intro 19679
imp 4764 89
spec 209 5 6766
imp 721 713
spec 206 5 2988
spec 19683 1 19684
mp 200 19685 2988
mp 204 19682 19686
imp 5401 121
spec 110 5 2988
spec 19688 1 19689
subst 4764 1 5 2988 4766
mp 104 19690 19691
mp 108 2988 19692
intro 19693
mp 19681 19687 19694
intro 19695
gen 19696
gen 19697
mp 975 19680 19698
intro 19699
+ 5 313
= 19701 127
spec 8541 313 2988
* 5 258
+ 17 19704
= 19705 1
spec 4248 313 4249
subst 19706 314 127 19168 19707
mp 19702 19703 19708
intro 19709
mp 8543 2988 19710
intro 19711
gen 19712
mp 317 19163 19713
intro 19714
dne 19715
intro 19716
gen 19717
gen 19718
gen 19719
gen 19720
mp 972 19700 19721
intro 19722
* 6 263
s 19724
* 19725 1
* 6413 17
s 19727
= 19726 19728
imp 19729 89
all 19730
imp 19731 89
imp 10131 19732
all 19733
imp 19734 89
all 19735
imp 204 800
imp 678 19737
all 19738
* 6 423
s 19740
* 19741 1
* 6323 17
s 19743
= 19742 19744
imp 19745 89
all 19746
imp 19747 89
imp 855 19748
all 19749
imp 19750 89
all 19751
imp 19752 89
imp 19739 19753
imp 792 19754
spec 872 17 2988
spec 19755 5 19756
mp 910 19757 2988
mp 917 19758 2988
= 5 6572
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 6571 19764
imp 19765 89
imp 1109 18150
imp 1094 19767
all 19768
all 19769
imp 19770 89
imp 19766 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
s 19165
* 257 263
+ 19778 17
* 19777 19779
+ 263 19780
= 19781 265
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
imp 262 19786
imp 19787 89
* 6491 112
s 19789
* 6490 273
+ 19791 127
* 19790 19792
+ 273 19793
= 19794 936
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 934 19799
imp 19800 89
imp 943 19801
imp 928 19802
all 19803
all 19804
imp 19805 89
imp 19788 19806
imp 19807 89
s 750
* 307 127
+ 19810 5
* 19809 19811
+ 127 19812
spec 19774 19813 2988
= 25 257
imp 19815 89
all 19816
imp 19817 89
imp 121 17402
spec 175 5 2988
spec 19819 307 19820
= 128 257
imp 19822 89
all 19823
imp 19824 89
imp 17950 121
imp 8789 19826
= 128 17
imp 19828 89
all 19829
imp 19830 89
imp 108 1047
imp 19831 19832
all 19833
spec 125 5 2988
spec 19834 112 19835
spec 19827 307 19836
mp 7336 19837 2988
+ 6281 1
= 19839 257
imp 19840 89
all 19841
imp 19842 89
= 128 6281
imp 19844 89
all 19845
imp 19846 89
* 51 263
= 5781 19848
imp 19849 89
all 19850
imp 19851 89
+ 19848 1
= 19853 5
imp 19854 89
all 19855
imp 19856 89
imp 19857 17950
imp 19852 19858
= 1295 17
imp 19860 89
all 19861
imp 19862 89
imp 108 17957
imp 19863 19864
all 19865
spec 125 112 2988
spec 19866 6258 19867
spec 19859 307 19868
= 112 6258
imp 3192 17950
spec 110 112 2988
spec 19871 6258 19872
= 1 6281
spec 56 112 2988
refl 6258
law 19876
subst 19874 6258 112 19875 19877
mp 19870 19873 19878
mp 19847 19869 19879
= 19853 980
imp 19881 89
all 19882
imp 19883 89
imp 17950 19884
imp 11676 19885
= 231 345
imp 19887 89
all 19888
imp 19889 89
+ 6296 1
= 19891 1525
imp 19892 89
all 19893
imp 19894 89
imp 108 19895
imp 19890 19896
all 19897
= 19891 148
imp 19899 89
all 19900
imp 19901 89
imp 108 19902
imp 910 19903
all 19904
all 19905
spec 157 51 2988
spec 19906 168 19907
spec 19898 112 19908
spec 19886 112 19909
mp 11672 19910 11685
spec 92 112 2988
mp 9995 19911 19912
mp 19843 19880 19913
mp 19825 19838 19914
mp 19818 19821 19915
mp 262 2988 19916
* 1 19811
+ 19918 127
* 19919 308
+ 19920 5
= 19813 19921
spec 19783 19919 2988
s 887
* 19924 19779
+ 263 19925
* 1 19779
+ 19927 263
* 19928 258
+ 19929 17
= 19926 19930
s 19039
* 6412 423
+ 19933 5
* 19932 19934
+ 423 19935
* 1 19934
+ 19937 423
* 19938 6413
+ 19939 5
= 19936 19940
all 19941
s 19058
* 6490 17
+ 19944 5
* 19943 19945
+ 17 19946
* 1 19945
+ 19948 17
* 19949 6491
+ 19950 5
= 19947 19951
all 19952
all 19953
spec 885 307 2988
spec 19954 127 19955
spec 19942 5 19956
spec 19931 1 19957
mp 19922 19923 19958
intro 19959
mp 19785 19917 19960
intro 19961
mp 19788 2988 19962
= 19105 19793
imp 19964 89
all 19965
imp 19966 89
* 6368 1
= 19968 5
imp 19969 89
all 19970
imp 19971 89
= 6908 6374
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
imp 6372 19977
imp 19978 89
imp 19972 19979
imp 6381 19980
+ 19933 112
* 19728 19982
= 169 17738
imp 19984 89
all 19985
imp 19986 89
+ 17743 17
= 584 19988
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
imp 19987 19993
imp 19994 89
* 17738 1
= 19996 5
imp 19997 89
all 19998
imp 19999 89
+ 584 5
= 20001 19988
imp 20002 89
all 20003
imp 20004 89
imp 20005 89
imp 19987 20006
imp 20007 89
imp 20000 20008
imp 19995 20009
all 20010
= 169 18277
imp 20012 89
all 20013
imp 20014 89
+ 18282 17
= 286 20016
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
imp 20015 20021
imp 20022 89
* 18277 1
= 20024 5
imp 20025 89
all 20026
imp 20027 89
+ 286 5
= 20029 20016
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 20015 20034
imp 20035 89
imp 20028 20036
imp 20023 20037
all 20038
all 20039
= 1229 265
imp 20041 89
all 20042
imp 20043 89
imp 20044 89
imp 262 20045
imp 20046 89
+ 1229 5
= 20048 265
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 262 20053
imp 20054 89
imp 891 20055
imp 20047 20056
all 20057
all 20058
all 20059
spec 905 423 2988
spec 20060 263 20061
spec 20040 5 20062
spec 20011 1 20063
spec 19981 19983 20064
mp 943 20065 2988
= 19105 19790
imp 20067 89
all 20068
imp 20069 89
* 424 273
s 20071
* 20072 127
s 20073
= 19968 20074
imp 20075 89
all 20076
imp 20077 89
* 20074 5
= 19968 20079
imp 20080 89
all 20081
imp 20082 89
imp 20078 20083
= 19996 17
imp 20085 89
all 20086
imp 20087 89
= 19996 69
imp 20089 89
all 20090
imp 20091 89
imp 20088 20092
all 20093
spec 698 19725 2988
spec 20094 19728 20095
spec 20084 19982 20096
* 6 273
s 20098
* 20099 1
= 20100 20074
imp 20101 89
all 20102
imp 20103 89
imp 2175 20104
spec 20105 5 2988
mp 928 20106 2988
mp 20070 20097 20107
mp 19967 20066 20108
intro 20109
intro 20110
gen 20111
gen 20112
mp 19805 19963 20113
intro 20114
mp 19808 19814 20115
intro 20116
mp 19776 2988 20117
intro 20118
gen 20119
mp 19736 19759 20120
intro 20121
dne 20122
intro 20123
intro 20124
intro 20125
gen 20126
gen 20127
gen 20128
gen 20129
mp 967 19723 20130
intro 20131
mp 262 2988 2988
intro 20133
intro 20134
mp 271 2988 20135
intro 20136
dne 20137
mp 262 2988 20138
mp 269 2988 2988
intro 20140
intro 20141
mp 271 2988 20142
intro 20143
dne 20144
+ 423 17
= 20146 6572
imp 20147 89
all 20148
imp 20149 89
= 19039 17
imp 20151 89
all 20152
+ 6496 127
= 285 20154
imp 20155 89
all 20156
imp 20157 89
* 8 6413
+ 20159 112
= 20146 20160
spec 20156 8 2988
* 18 6491
+ 20163 127
= 18203 20164
* 5 6413
+ 20166 112
subst 6320 423 20167 2988 15366
* 17 6491
+ 20169 127
+ 20170 1
= 20171 20164
* 6491 5
= 1 20173
refl 19039
law 20175
subst 20174 19039 17 2988 20176
subst 3194 17 19039 20177 4246
+ 20170 20173
= 20179 1
* 1 13411
+ 10779 112
+ 13412 20182
+ 5 20183
+ 13940 20184
+ 20181 20185
+ 1 20186
= 1 20164
= 20164 1
+ 13412 10779
+ 5 20190
+ 13940 20191
+ 20181 20192
+ 1 20193
+ 20194 112
+ 13432 10781
+ 17 20196
+ 11519 20197
+ 14648 20198
+ 5 20199
+ 20200 127
= 20201 1
+ 20193 112
+ 1 20203
+ 20199 127
+ 5 20205
= 20206 8
= 20205 1
+ 20192 112
+ 20181 20209
+ 20198 127
+ 14648 20211
+ 14648 1
= 20212 20213
= 20211 1
+ 20191 112
+ 13940 20216
+ 20197 127
+ 11519 20218
+ 11519 1
= 20219 20220
= 20218 1
+ 20190 112
+ 5 20223
+ 20196 127
+ 17 20225
= 20226 25
+ 20196 1
+ 10781 1
+ 13432 20229
= 20228 20230
+ 13569 5
+ 20232 1
+ 13569 8
= 20233 20234
all 20235
spec 23 13412 2988
spec 20236 10779 20237
spec 20231 112 20238
refl 20224
law 20240
subst 20227 20223 20183 20239 20241
+ 20197 1
+ 17 20228
= 20243 20244
+ 112 8
= 159 20246
all 20247
spec 23 5 2988
spec 20248 20190 20249
spec 20245 112 20250
subst 20222 20224 20184 20242 20251
refl 20217
law 20253
subst 20221 20216 20184 20252 20254
+ 20198 1
+ 11519 20243
= 20256 20257
+ 11521 5
+ 20259 1
+ 11521 8
= 20260 20261
all 20262
spec 23 13940 2988
spec 20263 20191 20264
spec 20258 112 20265
subst 20215 20217 20185 20255 20266
refl 20210
law 20268
subst 20214 20209 20185 20267 20269
+ 20199 1
+ 14648 20256
= 20271 20272
+ 14655 5
+ 20274 1
+ 14655 8
= 20275 20276
all 20277
spec 23 20181 2988
spec 20278 20192 20279
spec 20273 112 20280
subst 20208 20210 20186 20270 20281
refl 20204
law 20283
subst 20207 20203 20186 20282 20284
+ 20200 1
+ 5 20271
= 20286 20287
spec 23 1 2988
spec 22 20193 20289
spec 20288 112 20290
subst 20202 20204 20187 20285 20291
= 20164 15549
= 20163 1
+ 13411 263
+ 51 20295
* 13 20296
+ 5 17
+ 13403 423
+ 51 20299
* 20298 20300
= 20301 1
+ 20181 13940
+ 1 20303
+ 20304 20191
+ 14648 11519
+ 5 20306
+ 20307 20197
= 20308 1
+ 20303 20191
+ 1 20310
+ 20306 20197
+ 5 20312
= 20313 8
+ 20306 1
+ 14648 20220
= 20315 20316
spec 20278 13940 20279
spec 20317 20191 20318
refl 20311
law 20320
subst 20314 20310 20193 20319 20321
+ 20307 1
+ 5 20315
= 20323 20324
spec 22 20303 20289
spec 20325 20191 20326
subst 20309 20311 20194 20322 20327
* 1 20296
* 5 20296
+ 20329 20330
* 5 20300
* 17 20300
+ 20332 20333
= 20334 1
+ 20304 20330
+ 20307 20333
= 20337 20323
= 20333 1
* 5 20295
+ 10594 20340
* 17 51
* 17 20299
+ 20342 20343
= 20344 1
+ 5 20340
+ 17 20343
= 20347 25
+ 13403 1
* 17 20349
+ 13432 70
= 20350 20351
spec 14596 13411 14597
spec 20352 263 20353
refl 20346
law 20355
subst 20348 20340 20190 20354 20356
+ 1 20343
= 20344 20358
spec 53 5 2988
refl 20341
law 20361
subst 20359 10594 5 20360 20362
subst 20345 20346 20191 20357 20363
* 17 231
+ 20342 70
= 20365 20366
spec 14596 51 14597
spec 20367 20295 20368
subst 20339 20341 20191 20364 20369
refl 20336
law 20371
subst 20338 20330 20191 20370 20372
+ 1 20333
= 20334 20374
= 20332 1
* 1 20295
+ 52 20377
* 5 20299
+ 10594 20379
= 20380 1
+ 1 20377
+ 5 20379
= 20383 8
* 5 20349
+ 14648 59
= 20385 20386
spec 74 1 2988
spec 73 13411 20388
spec 20387 263 20389
refl 20382
law 20391
subst 20384 20377 20303 20390 20392
+ 1 20379
= 20380 20394
refl 20378
law 20396
subst 20395 52 1 10597 20397
subst 20381 20382 20304 20393 20398
* 5 231
+ 10594 59
= 20400 20401
spec 73 51 20388
spec 20402 20295 20403
subst 20376 20378 20304 20399 20404
refl 20331
law 20406
subst 20375 20329 20304 20405 20407
subst 20335 20336 20305 20373 20408
* 20298 1
+ 59 70
= 20410 20411
spec 80 1 2988
spec 79 5 20413
spec 20412 20296 20414
subst 20302 20331 20305 20409 20415
subst 20302 20305 20194 20328 20416
* 13 6413
* 20298 6491
= 20419 20410
= 6491 1
+ 20295 51
+ 20299 51
= 20423 1
+ 13411 12550
+ 13403 231
+ 51 20349
= 20426 20427
+ 13434 8
+ 13434 1
+ 5 20430
= 20429 20431
all 20432
spec 34 13411 2988
spec 20433 51 20434
spec 20428 263 20435
+ 13411 12579
+ 13403 12445
= 20438 20349
refl 20437
law 20440
subst 20439 12579 12550 12582 20441
+ 20299 1
+ 13403 1295
= 20443 20444
+ 13434 5
+ 20446 1
= 20447 20429
all 20448
spec 23 13411 2988
spec 20449 263 20450
spec 20445 51 20451
subst 20424 20437 20425 20442 20452
subst 20424 20425 20296 20436 20453
s 20295
= 1 20423
+ 20295 0
s 20457
+ 20299 0
s 20459
= 20460 193
add0 20295
law 20462
refl 20458
law 20464
subst 20461 20457 20295 20463 20465
addS 20295 0
law 20467
subst 20424 20458 20455 20466 20468
refl 20422
law 20470
subst 20456 20422 20455 20469 20471
= 6491 193
= 6490 1
+ 51 127
* 20475 263
* 12550 423
= 20477 1
+ 263 13411
spec 12580 13411 12581
+ 19848 13411
* 51 423
+ 20482 13403
+ 1 13403
= 20483 20484
spec 56 263 2988
refl 20481
law 20487
subst 20485 19848 263 20486 20488
= 14603 14605
spec 12837 127 12838
spec 20490 263 20491
subst 20478 20481 20479 20489 20492
subst 20478 20479 20295 20480 20493
= 6490 10772
= 345 1
+ 127 51
spec 15057 51 15058
= 1 12579
= 12579 1
s 10427
= 12586 193
add0 127
law 20503
refl 20501
law 20505
subst 20502 10427 127 20504 20506
addS 127 0
law 20508
subst 20500 20501 384 20507 20509
refl 20497
law 20511
subst 20499 20497 384 20510 20512
subst 20496 20497 20475 20498 20513
refl 6412
law 20515
subst 20495 384 20475 20514 20516
subst 20474 20476 20295 20494 20517
refl 6413
law 20519
subst 20473 6412 20295 20518 20520
subst 20421 20455 20422 20472 20521
subst 20421 20422 20296 20454 20522
refl 20418
law 20524
subst 20420 6413 20296 20523 20525
= 20163 6496
refl 20159
law 20528
subst 20527 8 13 4250 20529
subst 20294 20418 20297 20526 20530
subst 20294 20297 20194 20417 20531
refl 20160
law 20533
subst 20293 20159 20194 20532 20534
subst 20189 20195 20187 20292 20535
subst 20188 20160 20187 20536 20534
+ 20184 20304
+ 10781 127
+ 13432 20539
+ 17 20540
+ 20541 20307
= 20542 1
+ 13940 20183
+ 20181 20544
+ 1 20545
+ 5 20546
+ 11519 20540
+ 14648 20548
+ 5 20549
+ 17 20550
= 20551 1
+ 5 20545
+ 1 20553
+ 17 20549
+ 5 20555
= 20556 8
= 20555 1
+ 5 20544
+ 20181 20559
+ 17 20548
+ 14648 20561
= 20562 20213
+ 17 20220
+ 11519 25
= 20564 20565
+ 5 113
= 20246 20567
all 20568
spec 34 5 2988
spec 20569 13940 20570
spec 20566 20183 20571
refl 20560
law 20573
subst 20563 20559 20185 20572 20574
+ 17 20213
+ 14648 25
= 20576 20577
spec 20569 20181 20570
spec 20578 20544 20579
subst 20558 20560 20186 20575 20580
refl 20554
law 20582
subst 20557 20553 20186 20581 20583
spec 20569 1 20570
spec 32 20545 20585
subst 20552 20554 20187 20584 20586
+ 20183 20304
+ 5 20588
+ 20540 20307
+ 17 20590
= 20591 25
= 20590 1
+ 13940 20182
+ 20181 20594
+ 1 20595
+ 13412 20596
+ 11519 20539
+ 14648 20598
+ 5 20599
+ 13432 20600
= 20601 1
+ 13412 20595
+ 1 20603
+ 13432 20599
+ 5 20605
= 20606 8
= 20605 1
+ 13412 20594
+ 20181 20609
+ 13432 20598
+ 14648 20611
= 20612 20213
+ 13432 20220
+ 13432 1
+ 11519 20615
= 20614 20616
+ 13569 1
+ 5 20618
= 20234 20619
all 20620
spec 34 13412 2988
spec 20621 13940 20622
spec 20617 20182 20623
refl 20610
law 20625
subst 20613 20609 20544 20624 20626
+ 13432 20213
+ 14648 20615
= 20628 20629
spec 20621 20181 20622
spec 20630 20594 20631
subst 20608 20610 20545 20627 20632
refl 20604
law 20634
subst 20607 20603 20545 20633 20635
+ 13432 8
+ 5 20615
= 20637 20638
spec 20621 1 20622
spec 20639 20595 20640
subst 20602 20604 20546 20636 20641
+ 20182 20304
+ 13412 20643
+ 20539 20307
+ 13432 20645
= 20646 20615
= 20645 1
+ 13940 112
+ 20181 20649
+ 1 20650
+ 10779 20651
+ 11519 127
+ 14648 20653
+ 5 20654
+ 10781 20655
= 20656 1
+ 10779 20650
+ 1 20658
+ 10781 20654
+ 5 20660
= 20661 8
= 20660 1
+ 10779 20649
+ 20181 20664
+ 10781 20653
+ 14648 20666
= 20667 20213
+ 10781 20220
+ 11519 20229
= 20669 20670
+ 12866 8
+ 5 12882
= 20672 20673
all 20674
spec 34 10779 2988
spec 20675 13940 20676
spec 20671 112 20677
refl 20665
law 20679
subst 20668 20664 20594 20678 20680
+ 10781 20213
+ 14648 20229
= 20682 20683
spec 20675 20181 20676
spec 20684 20649 20685
subst 20663 20665 20595 20681 20686
refl 20659
law 20688
subst 20662 20658 20595 20687 20689
+ 10781 8
+ 5 20229
= 20691 20692
spec 20675 1 20676
spec 20693 20650 20694
subst 20657 20659 20596 20690 20695
+ 112 20304
+ 10779 20697
+ 127 20307
+ 10781 20699
= 20700 20229
= 20699 1
+ 112 20303
+ 1 20703
+ 127 20306
+ 5 20705
= 20706 8
= 20705 1
+ 112 13940
+ 20181 20709
+ 127 11519
+ 14648 20711
= 20712 20213
= 128 15549
spec 15 112 2988
spec 20714 13940 20715
refl 20710
law 20717
subst 20713 20709 20649 20716 20718
+ 127 20213
+ 14648 128
= 20720 20721
+ 263 8
+ 5 5781
= 20723 20724
all 20725
spec 34 112 2988
spec 20726 20181 20727
spec 20722 13940 20728
subst 20708 20710 20650 20719 20729
refl 20704
law 20731
subst 20707 20703 20650 20730 20732
+ 5 128
= 12910 20734
spec 20726 1 20727
spec 20735 20303 20736
subst 20702 20704 20651 20733 20737
refl 20698
law 20739
subst 20701 20697 20651 20738 20740
+ 20539 1
+ 10781 128
= 20742 20743
+ 12866 5
+ 20745 1
= 20746 20672
all 20747
spec 23 10779 2988
spec 20748 112 20749
spec 20744 20304 20750
subst 20648 20698 20652 20741 20751
subst 20648 20652 20596 20696 20752
refl 20644
law 20754
subst 20647 20643 20596 20753 20755
+ 20540 1
+ 13432 20742
= 20757 20758
spec 20236 20182 20237
spec 20759 20304 20760
subst 20593 20644 20597 20756 20761
subst 20593 20597 20546 20642 20762
refl 20589
law 20764
subst 20592 20588 20546 20763 20765
+ 20541 1
+ 17 20757
= 20767 20768
spec 20248 20183 20249
spec 20769 20304 20770
subst 20543 20589 20547 20766 20771
subst 20543 20547 20187 20587 20772
+ 20184 19039
+ 20541 20173
= 20775 20767
= 20173 1
* 20296 1
* 20300 5
= 20779 1
* 20295 1
+ 55 20781
* 20299 5
+ 237 20783
= 20784 1
+ 1 20781
+ 5 20783
= 20787 8
= 20783 1
* 13411 1
+ 20790 13948
* 13403 5
+ 20792 11527
= 20793 1
+ 20181 13948
+ 14648 11527
= 20796 20213
refl 20795
law 20798
subst 20797 13948 13940 13953 20799
= 20793 14612
= 20792 1
* 127 13940
* 263 11519
= 20804 1
* 13989 263
* 10779 1
* 5 13948
= 20807 20808
spec 85 127 13945
spec 20809 263 20810
* 13911 263
* 10792 423
= 20813 10772
= 13948 13940
spec 66 127 2988
spec 20815 1 20816
refl 20812
law 20818
subst 20814 13911 13989 20817 20819
= 1 20813
spec 14327 1 14328
spec 13895 263 20822
subst 20821 20812 20803 20823 20819
subst 20805 20812 20806 20820 20824
subst 20805 20806 20181 20811 20825
* 127 13948
* 263 11527
= 20828 13948
refl 20827
law 20830
subst 20829 13948 13940 13953 20831
spec 14822 1 14823
subst 20802 20827 20803 20832 20833
subst 20802 20803 20181 20826 20834
refl 20791
law 20836
subst 20801 20790 20181 20835 20837
subst 20794 20795 20303 20800 20838
* 20299 1
+ 14820 10746
= 20840 20841
* 20446 1
+ 14846 59
= 20843 20844
all 20845
spec 80 13411 2988
spec 20846 263 20847
spec 20842 1 20848
subst 20789 20791 20303 20839 20849
refl 20786
law 20851
subst 20788 20781 20303 20850 20852
+ 1 20783
= 20784 20854
refl 20782
law 20856
subst 20855 55 1 14614 20857
subst 20785 20786 20304 20853 20858
* 20300 1
+ 55 20840
= 20860 20861
spec 12837 20295 12838
spec 20862 1 20863
subst 20780 20782 20304 20859 20864
= 20173 64
subst 20866 6413 20296 20523 20176
subst 20777 20778 20304 20865 20867
refl 20774
law 20869
subst 20776 19039 20304 20868 20870
+ 1 20173
= 20179 20872
= 20170 1
= 20170 15549
= 20169 1
= 20169 70
refl 20166
law 20878
subst 20877 6413 20296 20523 20879
subst 20876 20330 20191 20370 20880
refl 20167
law 20882
subst 20875 20166 20191 20881 20883
subst 20874 20216 20184 20252 20884
+ 20167 19039
refl 20886
law 20887
subst 20873 20167 20184 20885 20888
subst 20180 20774 20538 20871 20889
subst 20180 20538 20187 20773 20890
subst 20180 20187 20160 20537 20891
subst 20172 19039 17 20178 20892
subst 20165 20167 423 20168 20893
mp 20161 20162 20894
intro 20895
mp 20158 2988 20896
intro 20897
gen 20898
mp 20153 2988 20899
intro 20900
dne 20901
mp 20150 2988 20902
intro 20903
gen 20904
mp 268 20145 20905
intro 20906
dne 20907
mp 896 20139 20908
intro 20909
intro 20910
intro 20911
gen 20912
gen 20913
gen 20914
gen 20915
gen 20916
mp 906 20132 20917
intro 20918
+ 15251 17
* 1077 20920
+ 112 20921
= 20922 1
* 1 10764
* 112 112
* 17 20925
* 1 20926
+ 17 10764
+ 5 20928
+ 20927 20929
+ 20924 20930
+ 13399 20931
+ 64 20932
* 5 20920
+ 20934 112
* 20935 384
+ 20936 17
= 1 20937
= 20937 1
+ 20927 20928
+ 20924 20940
+ 13399 20941
+ 64 20942
+ 20943 5
* 112 127
* 5 20945
* 127 127
* 112 20947
* 5 20948
+ 112 20945
+ 20949 20950
+ 20946 20951
+ 13445 20952
+ 10762 20953
+ 20954 17
= 20955 1
+ 20942 5
+ 64 20957
+ 20953 17
+ 10762 20959
= 20960 14164
= 20959 1
+ 20941 5
+ 13399 20963
+ 20952 17
+ 13445 20965
= 20966 13474
= 20965 1
+ 20940 5
+ 20924 20969
+ 20951 17
+ 20946 20971
+ 20946 1
= 20972 20973
= 20971 1
+ 20928 5
+ 20927 20976
+ 20950 17
+ 20949 20978
+ 20949 1
= 20979 20980
= 20978 1
+ 5 10764
+ 17 20983
+ 112 25
+ 17 113
= 20985 20986
all 20735
spec 34 17 2988
spec 20988 5 20989
spec 20987 10764 20990
+ 17 14142
+ 20945 17
+ 112 20993
= 20994 113
+ 20945 1
+ 1 20945
= 20996 20997
spec 15 10764 2988
spec 20998 5 20999
refl 20992
law 21001
subst 20995 14142 20983 21000 21002
+ 20950 1
+ 112 20996
= 21004 21005
spec 12912 10764 12913
spec 21006 5 21007
subst 20982 20992 20984 21003 21008
subst 20982 20984 20929 20991 21009
refl 20977
law 21011
subst 20981 20976 20929 21010 21012
+ 20951 1
+ 20949 21004
= 21014 21015
* 263 263
* 127 21017
* 17 21018
+ 21019 5
+ 21020 1
+ 21019 8
= 21021 21022
all 21023
spec 23 20927 2988
spec 21024 20928 21025
spec 21016 5 21026
subst 20975 20977 20930 21013 21027
refl 20970
law 21029
subst 20974 20969 20930 21028 21030
+ 20952 1
+ 20946 21014
= 21032 21033
* 17 13411
+ 21035 5
+ 21036 1
+ 21035 8
= 21037 21038
all 21039
spec 23 20924 2988
spec 21040 20940 21041
spec 21034 5 21042
subst 20968 20970 20931 21031 21043
refl 20964
law 21045
subst 20967 20963 20931 21044 21046
+ 20953 1
+ 13445 21032
= 21048 21049
spec 13850 20941 13851
spec 21050 5 21051
subst 20962 20964 20932 21047 21052
refl 20958
law 21054
subst 20961 20957 20932 21053 21055
+ 20954 1
+ 10762 21048
= 21057 21058
spec 15077 20942 15078
spec 21059 5 21060
subst 20956 20958 20933 21056 21061
= 20937 42
= 20936 1
+ 20924 17
+ 64 21065
+ 51 112
* 21066 21067
+ 20946 112
+ 10762 21069
* 21070 20475
= 21071 1
+ 64 13399
+ 21073 20941
+ 10762 13445
+ 21075 1
+ 10762 13474
= 21076 21077
spec 15077 13399 15078
spec 21078 20941 21079
* 64 21067
* 21065 21067
+ 21081 21082
* 10762 20475
* 21069 20475
+ 21084 21085
= 21086 1
+ 21073 21082
+ 21075 21085
= 21089 21076
= 21085 1
+ 20924 20927
+ 21092 20928
+ 20946 20949
+ 21094 1
+ 20946 20980
= 21095 21096
spec 21040 20927 21041
spec 21097 20928 21098
* 20924 21067
* 17 21067
+ 21100 21101
* 20946 20475
* 112 20475
+ 21103 21104
= 21105 1
+ 21092 21101
+ 21094 21104
= 21108 21095
= 21104 1
+ 20342 10764
* 112 51
+ 21112 20945
= 21113 20997
spec 53 17 2988
refl 21111
law 21116
subst 21114 20342 17 21115 21117
* 112 231
+ 21112 687
= 21119 21120
* 127 8
* 127 5
+ 21123 13911
= 21122 21124
all 21125
spec 74 17 2988
spec 21126 51 21127
spec 21121 112 21128
subst 21110 21111 20928 21118 21129
refl 21107
law 21131
subst 21109 21101 20928 21130 21132
+ 1 21104
= 21105 21134
= 21103 1
* 20924 51
* 20924 112
+ 21137 21138
* 20946 51
* 20946 127
+ 21140 21141
= 21142 1
+ 20924 21138
+ 20946 21141
= 21145 20973
= 21141 1
* 10764 112
* 1 21148
* 20945 127
* 5 21150
= 21151 59
* 20945 1
* 112 13911
= 21153 21154
* 21123 1
* 127 59
= 21156 21157
all 21158
spec 86 17 2988
spec 21159 112 21160
spec 21155 112 21161
refl 21149
law 21163
subst 21152 21148 20926 21162 21164
* 20946 1
* 5 21153
= 21166 21167
spec 85 10764 13945
spec 21168 112 21169
subst 21147 21149 20927 21165 21170
refl 21144
law 21172
subst 21146 21138 20927 21171 21173
+ 1 21141
= 21142 21175
spec 53 20924 2988
refl 21139
law 21178
subst 21176 21137 20924 21177 21179
subst 21143 21144 21092 21174 21180
* 20946 231
+ 21140 21166
= 21182 21183
* 21035 8
* 21035 5
* 21035 1
+ 21186 21187
= 21185 21188
all 21189
spec 74 20924 2988
spec 21190 51 21191
spec 21184 112 21192
subst 21136 21139 21092 21181 21193
refl 21102
law 21195
subst 21135 21100 21092 21194 21196
subst 21106 21107 21093 21133 21197
* 21069 1
+ 21166 687
= 21199 21200
* 21036 1
+ 21187 59
= 21202 21203
all 21204
spec 80 20924 2988
spec 21205 17 21206
spec 21201 21067 21207
subst 21091 21102 21093 21198 21208
subst 21091 21093 20941 21099 21209
refl 21088
law 21211
subst 21090 21082 20941 21210 21212
+ 1 21085
= 21086 21214
= 21084 1
* 64 51
+ 21217 14089
* 10762 51
+ 21219 14092
= 21220 1
+ 64 14089
+ 10762 14092
= 21223 14164
refl 21222
law 21225
subst 21224 14089 13399 14134 21226
+ 1 14092
= 21220 21228
spec 53 64 2988
refl 21218
law 21231
subst 21229 21217 64 21230 21232
subst 21221 21222 21073 21227 21233
* 10762 231
+ 21219 14130
= 21235 21236
spec 15037 51 15038
spec 21237 112 21238
subst 21216 21218 21073 21234 21239
refl 21083
law 21241
subst 21215 21081 21073 21240 21242
subst 21087 21088 21074 21213 21243
* 21070 1
+ 14130 21199
= 21245 21246
spec 14146 21065 14147
spec 21247 21067 21248
subst 21072 21083 21074 21244 21249
subst 21072 21074 20943 21080 21250
* 21066 256
* 21070 384
= 21253 21245
= 384 1
+ 112 51
spec 20714 51 20715
= 1 20497
= 20497 1
s 10358
= 20501 193
add0 112
law 21262
refl 21260
law 21264
subst 21261 10358 112 21263 21265
addS 112 0
law 21267
subst 21259 21260 256 21266 21268
refl 21256
law 21270
subst 21258 21256 256 21269 21271
subst 21255 21256 21067 21257 21272
refl 21252
law 21274
subst 21254 256 21067 21273 21275
* 1 384
= 20936 21277
= 20935 1
+ 64 20924
+ 21280 17
+ 10762 20946
+ 21282 1
+ 10762 20973
= 21283 21284
spec 15077 20924 15078
spec 21285 17 21286
= 20935 18203
= 20934 1
* 1 20983
* 5 25
+ 10762 59
= 21291 21292
spec 73 5 20388
spec 21293 10764 21294
= 20934 59
= 20920 1
= 20920 42
= 13911 13989
spec 66 112 2988
spec 21299 17 21300
refl 875
law 21302
subst 21298 781 10764 21301 21303
subst 21297 14142 20983 21000 21304
refl 878
law 21306
subst 21296 875 20983 21305 21307
subst 21289 21290 21280 21295 21308
refl 879
law 21310
subst 21288 878 21280 21309 21311
subst 21279 21281 21066 21287 21312
refl 880
law 21314
subst 21278 879 21066 21313 21315
subst 21064 21252 21068 21276 21316
subst 21064 21068 20943 21251 21317
refl 881
law 21319
subst 21063 880 20943 21318 21320
subst 20939 20944 20933 21062 21321
subst 20938 881 20933 21322 21320
+ 20927 20983
+ 20924 21324
+ 13399 21325
+ 64 21326
+ 17 21327
+ 17 20945
+ 20949 21329
+ 20946 21330
+ 13445 21331
+ 10762 21332
+ 112 21333
= 21334 1
+ 17 21326
+ 64 21336
+ 112 21332
+ 10762 21338
= 21339 14164
= 21338 1
+ 17 21325
+ 13399 21342
+ 112 21331
+ 13445 21344
= 21345 13474
= 21344 1
+ 17 21324
+ 20924 21348
+ 112 21330
+ 20946 21350
= 21351 20973
= 21350 1
+ 20927 20984
+ 112 21329
+ 20949 21355
= 21356 20980
refl 21354
law 21358
subst 21357 20984 20929 20991 21359
+ 112 20980
+ 20949 113
= 21361 21362
spec 20988 20927 20989
spec 21363 20983 21364
subst 21353 21354 20930 21360 21365
refl 21349
law 21367
subst 21352 21348 20930 21366 21368
+ 112 20973
+ 20946 113
= 21370 21371
spec 20988 20924 20989
spec 21372 21324 21373
subst 21347 21349 20931 21369 21374
refl 21343
law 21376
subst 21346 21342 20931 21375 21377
+ 112 13474
+ 13445 113
= 21379 21380
spec 20988 13399 20989
spec 21381 21325 21382
subst 21341 21343 20932 21378 21383
refl 21337
law 21385
subst 21340 21336 20932 21384 21386
+ 112 14164
+ 10762 113
= 21388 21389
spec 20988 64 20989
spec 21390 21326 21391
subst 21335 21337 20933 21387 21392
= 20922 113
= 20921 1
+ 1 10796
+ 51 21396
* 21397 20983
+ 5 13409
+ 51 21399
* 21400 21329
= 21401 1
+ 13399 21092
+ 64 21403
+ 20983 21404
+ 13445 21094
+ 10762 21406
+ 21329 21407
= 21408 1
+ 20927 10764
+ 20924 21410
+ 13399 21411
+ 64 21412
+ 5 21413
+ 20949 20945
+ 20946 21415
+ 13445 21416
+ 10762 21417
+ 17 21418
= 21419 1
+ 5 21412
+ 64 21421
+ 17 21417
+ 10762 21423
= 21424 14164
= 21423 1
+ 5 21411
+ 13399 21427
+ 17 21416
+ 13445 21429
= 21430 13474
= 21429 1
+ 5 21410
+ 20924 21433
+ 17 21415
+ 20946 21435
= 21436 20973
+ 17 20980
+ 20949 25
= 21438 21439
spec 20569 20927 20570
spec 21440 10764 21441
refl 21434
law 21443
subst 21437 21433 21324 21442 21444
+ 17 20973
+ 20946 25
= 21446 21447
spec 20569 20924 20570
spec 21448 21410 21449
subst 21432 21434 21325 21445 21450
refl 21428
law 21452
subst 21431 21427 21325 21451 21453
+ 17 13474
+ 13445 25
= 21455 21456
spec 20569 13399 20570
spec 21457 21411 21458
subst 21426 21428 21326 21454 21459
refl 21422
law 21461
subst 21425 21421 21326 21460 21462
+ 17 14164
+ 10762 25
= 21464 21465
spec 20569 64 20570
spec 21466 21412 21467
subst 21420 21422 21327 21463 21468
+ 10764 21404
+ 5 21470
+ 20945 21407
+ 17 21472
= 21473 25
= 21472 1
+ 10764 21403
+ 64 21476
+ 20945 21406
+ 10762 21478
= 21479 14164
= 21478 1
+ 10764 21092
+ 13399 21482
+ 20945 21094
+ 13445 21484
= 21485 13474
= 21484 1
+ 10764 20927
+ 20924 21488
+ 20945 20949
+ 20946 21490
= 21491 20973
spec 20998 20927 20999
refl 21489
law 21494
subst 21492 21488 21410 21493 21495
+ 20945 20973
+ 20946 20996
= 21497 21498
+ 13411 8
+ 13411 1
+ 5 21501
= 21500 21502
all 21503
spec 34 10764 2988
spec 21504 20924 21505
spec 21499 20927 21506
subst 21487 21489 21411 21496 21507
refl 21483
law 21509
subst 21486 21482 21411 21508 21510
+ 20945 13474
+ 13445 20996
= 21512 21513
spec 21504 13399 21505
spec 21514 21092 21515
subst 21481 21483 21412 21511 21516
refl 21477
law 21518
subst 21480 21476 21412 21517 21519
+ 20945 14164
+ 10762 20996
= 21521 21522
spec 21504 64 21505
spec 21523 21403 21524
subst 21475 21477 21413 21520 21525
refl 21471
law 21527
subst 21474 21470 21413 21526 21528
+ 21329 1
+ 17 20996
= 21530 21531
spec 20248 10764 20249
spec 21532 21404 21533
subst 21409 21471 21414 21529 21534
subst 21409 21414 21327 21469 21535
* 51 20983
* 21396 20983
+ 21537 21538
* 51 21329
* 21399 21329
+ 21540 21541
= 21542 1
+ 20983 21538
+ 21329 21541
= 21545 21530
= 21541 1
+ 13399 20927
+ 21280 21548
+ 13445 20949
+ 21282 21550
= 21551 1
+ 20924 21548
+ 64 21553
+ 20946 21550
+ 10762 21555
= 21556 14164
+ 20946 13474
+ 13445 20973
= 21558 21559
+ 21035 1
+ 5 21561
= 21038 21562
all 21563
spec 34 20924 2988
spec 21564 13399 21565
spec 21560 20927 21566
refl 21554
law 21568
subst 21557 21553 21403 21567 21569
spec 21285 21548 21286
subst 21552 21554 21404 21570 21571
* 10796 20983
+ 21290 21573
* 5 21329
* 13409 21329
+ 21575 21576
= 21577 1
+ 21280 21573
+ 21282 21576
= 21580 21283
= 21576 1
* 10796 5
* 10796 10764
+ 21583 21584
* 13409 17
* 13409 20945
+ 21586 21587
= 21588 1
+ 13399 21584
+ 13445 21587
= 21591 13474
= 21587 1
* 112 10764
* 1 21594
* 127 20945
* 5 21596
= 21597 59
= 21596 1
* 781 112
* 15251 127
= 21601 13989
refl 21600
law 21603
subst 21602 781 10764 21301 21604
= 1 21601
* 15251 1
* 127 687
= 21607 21608
spec 13896 17 13897
spec 21609 112 21610
subst 21606 21600 21594 21611 21604
subst 21599 21600 21148 21605 21612
subst 21599 21148 20926 21162 21613
refl 21595
law 21615
subst 21598 21594 20926 21614 21616
* 13409 1
* 5 13911
= 21618 21619
spec 85 112 13945
spec 21620 10764 21621
subst 21593 21595 20927 21617 21622
refl 21590
law 21624
subst 21592 21584 20927 21623 21625
+ 1 21587
= 21588 21627
= 21586 1
* 1 148
* 5 146
= 21631 59
spec 21299 5 21300
refl 21630
law 21634
subst 21632 148 13398 21633 21635
spec 21620 5 21621
subst 21629 21630 13399 21636 21637
refl 21585
law 21639
subst 21628 21583 13399 21638 21640
subst 21589 21590 21548 21626 21641
* 13409 25
+ 21586 21618
= 21643 21644
* 10757 8
* 10757 5
* 10757 1
+ 21647 21648
= 21646 21649
all 21650
spec 74 10796 2988
spec 21651 5 21652
spec 21645 10764 21653
subst 21582 21585 21548 21642 21654
refl 21579
law 21656
subst 21581 21573 21548 21655 21657
+ 1 21576
= 21577 21659
refl 21574
law 21661
subst 21660 21290 21280 21295 21662
subst 21578 21579 21549 21658 21663
* 21399 1
+ 59 21618
= 21665 21666
spec 79 10796 20413
spec 21667 20983 21668
subst 21547 21574 21549 21664 21669
subst 21547 21549 21404 21572 21670
refl 21544
law 21672
subst 21546 21538 21404 21671 21673
+ 1 21541
= 21542 21675
= 21540 1
* 51 10764
+ 237 21678
* 51 20945
+ 6296 21680
= 21681 1
+ 5 21678
+ 17 21680
= 21684 25
spec 56 10764 2988
refl 21683
law 21687
subst 21685 21678 10764 21686 21688
+ 1 21680
= 21681 21690
refl 21679
law 21692
subst 21691 237 5 14233 21693
subst 21682 21683 20983 21689 21694
* 51 25
+ 6296 55
= 21696 21697
spec 14066 5 14067
spec 21698 10764 21699
subst 21677 21679 20983 21695 21700
refl 21539
law 21702
subst 21676 21537 20983 21701 21703
subst 21543 21544 21405 21674 21704
* 21400 1
+ 55 21665
= 21706 21707
spec 12837 21396 12838
spec 21708 20983 21709
subst 21402 21539 21405 21705 21710
subst 21402 21405 21327 21536 21711
* 21397 875
* 21400 20920
= 21714 21706
refl 21713
law 21716
subst 21715 875 20983 21305 21717
* 1 20920
= 20921 21719
= 1077 1
+ 21396 51
+ 21399 51
= 21723 1
+ 51 10796
+ 1 21725
+ 5 231
= 21727 12477
spec 34 1 2988
spec 33 51 21729
spec 21728 10796 21730
+ 10796 51
+ 1 21732
+ 13409 51
+ 5 21734
= 21735 8
+ 13409 1
+ 1 13409
= 21737 21738
spec 15 10796 2988
spec 21739 51 21740
refl 21733
law 21742
subst 21736 21732 21725 21741 21743
+ 21399 1
+ 5 21737
= 21745 21746
spec 22 10796 20289
spec 21747 51 21748
subst 21724 21733 21726 21744 21749
subst 21724 21726 21397 21731 21750
s 21396
= 1 21723
+ 21396 0
s 21754
+ 21399 0
s 21756
= 21757 193
add0 21396
law 21759
refl 21755
law 21761
subst 21758 21754 21396 21760 21762
addS 21396 0
law 21764
subst 21724 21755 21752 21763 21765
refl 21722
law 21767
subst 21753 21722 21752 21766 21768
= 1077 193
= 980 1
* 21067 1
* 20475 5
= 21773 1
+ 55 687
+ 237 21123
= 21776 1
+ 1 687
+ 5 21123
= 21779 8
spec 21299 1 21300
refl 21778
law 21782
subst 21780 687 10796 21781 21783
+ 1 21123
= 21776 21785
refl 21775
law 21787
subst 21786 55 1 14614 21788
subst 21777 21778 21396 21784 21789
* 20475 1
+ 55 13911
= 21791 21792
spec 12837 112 12838
spec 21793 1 21794
subst 21774 21775 21396 21790 21795
= 980 64
refl 736
law 21798
subst 21797 256 21067 21273 21799
subst 21771 21772 21396 21796 21800
refl 874
law 21802
subst 21770 736 21396 21801 21803
subst 21721 21752 21722 21769 21804
subst 21721 21722 21397 21751 21805
refl 876
law 21807
subst 21720 874 21397 21806 21808
subst 21395 21713 21398 21718 21809
subst 21395 21398 21327 21712 21810
refl 877
law 21812
subst 21394 876 21327 21811 21813
subst 20923 21328 20933 21393 21814
subst 20923 20933 881 21323 21815
gen 21816
gen 21817
gen 21818
gen 21819
mp 886 20919 21820
intro 21821
imp 855 19732
all 21823
imp 21824 89
all 21825
imp 21826 89
imp 204 21827
all 21828
spec 21828 1 2988
spec 92 1 2988
mp 92 21830 21831
intro 21832
imp 735 19732
all 21834
imp 21835 89
all 21836
imp 21837 89
imp 811 21838
imp 21828 21839
all 21840
imp 255 864
all 21842
imp 21843 89
all 21844
imp 21845 89
imp 97 21846
ind 21828
* 6 112
s 21849
* 21850 1
* 308 0
s 21852
= 21851 21853
imp 21854 89
all 21855
imp 21856 89
imp 255 21857
all 21858
spec 21844 0 2988
mp 21859 21860 7651
intro 21861
intro 21862
mp 21847 21848 21863
spec 19002 5 19003
mp 102 21865 19005
mp 811 21866 2988
mp 204 2988 21867
* 6491 17
s 21869
= 19742 21870
imp 21871 89
all 21872
imp 21873 89
imp 10170 21874
all 21875
imp 21876 89
all 21877
imp 21878 89
* 816 5
= 21880 19932
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
all 21885
* 930 5
= 21887 19943
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 10131 21894
imp 9995 21895
imp 18519 21896
imp 18512 21897
imp 18088 18561
imp 678 21899
all 21900
* 1096 5
s 19968
= 21902 21903
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 811 21910
imp 8543 21911
imp 21901 21912
imp 18557 21913
all 21914
= 231 273
imp 21916 89
all 21917
imp 21918 89
= 59 414
imp 21920 89
all 21921
imp 21922 89
imp 796 21923
imp 678 21924
all 21925
* 1128 5
* 17812 1
s 21928
= 21927 21929
imp 21930 89
all 21931
imp 21932 89
imp 21933 89
all 21934
imp 21935 89
imp 811 21936
imp 807 21937
imp 21926 21938
imp 21919 21939
all 21940
all 21941
spec 832 112 2988
spec 21942 17 21943
spec 21915 17 21944
spec 21898 5 21945
mp 792 21946 2988
mp 803 21947 2988
spec 92 17 2988
mp 9939 21948 21949
mp 1149 21950 2988
* 20072 17
s 21952
= 20100 21953
imp 21954 89
all 21955
imp 21956 89
imp 5579 21957
all 21958
imp 21959 89
all 21960
imp 21961 89
* 18755 1
* 18786 17
s 21964
= 21963 21965
imp 21966 89
all 21967
imp 21968 89
imp 2322 21969
all 21970
imp 21971 89
all 21972
imp 21973 89
* 127 21953
+ 21975 17
* 20072 21976
s 21977
= 20100 21978
imp 21979 89
all 21980
imp 21981 89
imp 5579 21982
all 21983
* 17 19932
+ 21985 1
spec 21972 21986 2988
* 1128 1
= 21988 5
imp 21989 89
all 21990
imp 21991 89
s 20173
* 19790 21993
* 112 21993
+ 21995 5
* 6491 21996
s 21997
= 1 21978
* 20072 1
s 22000
* 127 22001
+ 22002 1
* 20072 22003
s 22004
* 20074 22001
= 22005 22006
* 18786 1
s 22008
* 5 22009
+ 22010 1
* 18786 22011
s 22012
* 18786 5
s 22014
* 22015 22009
= 22013 22016
all 22017
spec 843 6491 2988
spec 22018 112 22019
spec 22007 5 22020
refl 21998
law 22022
subst 21999 21998 21994 22021 22023
imp 8777 89
* 20074 21953
= 20100 22026
imp 22027 89
all 22028
imp 22029 89
* 18786 263
s 22031
= 21988 22032
imp 22033 89
all 22034
imp 22035 89
* 22032 5
= 21988 22037
imp 22038 89
all 22039
imp 22040 89
imp 22036 22041
= 20024 17
imp 22043 89
all 22044
imp 22045 89
= 20024 69
imp 22047 89
all 22048
imp 22049 89
imp 22046 22050
all 22051
* 193 423
s 22053
spec 698 22054 2988
spec 22052 19790 22055
spec 22042 21993 22056
= 21963 22032
imp 22058 89
all 22059
imp 22060 89
imp 2175 22061
spec 22062 1 2988
spec 209 127 6766
spec 700 127 6768
mp 5579 22065 2988
mp 9327 22064 22066
mp 22025 22067 2988
mp 2346 22063 22068
mp 20104 22057 22069
mp 22030 2988 22070
intro 22071
* 18786 112
s 22073
* 22032 22074
= 21963 22075
imp 22076 89
all 22077
imp 22078 89
subst 4764 1 127 2988 4766
* 424 414
s 22081
* 22082 1
= 22083 5
imp 22084 89
all 22085
imp 22086 89
* 21993 19790
= 1 22026
* 20074 1
* 1 20074
= 22090 22091
spec 66 19790 2988
spec 22092 21993 22093
refl 21994
law 22095
subst 22089 21994 22088 22094 22096
* 17782 1
= 22098 21953
imp 22099 89
all 22100
imp 22101 89
= 22083 22074
imp 22103 89
all 22104
imp 22105 89
* 22074 5
= 22083 22107
imp 22108 89
all 22109
imp 22110 89
imp 22106 22111
* 274 584
s 22113
* 22114 1
= 22115 17
imp 22116 89
all 22117
imp 22118 89
= 22115 69
imp 22120 89
all 22121
imp 22122 89
imp 22119 22123
all 22124
spec 698 17753 2988
spec 22125 21993 22126
spec 22112 19790 22127
* 17753 17
= 22129 21993
spec 22100 17 2988
mp 22130 22131 2988
intro 22132
mp 22102 22128 22133
subst 22087 22088 21994 22097 22134
subst 22079 127 1 22080 22135
mp 22030 2988 22136
intro 22137
mp 22025 22072 22138
intro 22139
dne 22140
subst 21992 21994 21998 22024 22141
intro 22142
gen 22143
mp 21984 21987 22144
intro 22145
mp 21974 2988 22146
intro 22147
gen 22148
mp 21883 2988 22149
intro 22150
dne 22151
mp 21962 2988 22152
intro 22153
gen 22154
mp 21886 21951 22155
intro 22156
dne 22157
mp 21879 2988 22158
intro 22159
gen 22160
mp 21826 21868 22161
intro 22162
dne 22163
intro 22164
intro 22165
gen 22166
mp 21841 21864 22167
mp 21829 21833 22168
intro 22169
intro 22170
gen 22171
gen 22172
mp 873 21822 22173
intro 22174
s 148
* 17 22176
+ 22177 5
* 112 22178
s 22179
= 22180 1
* 17 17
* 5 22182
* 1 22183
+ 14175 10762
+ 22184 22185
+ 51 22186
s 781
* 22188 22176
= 1 22189
= 22189 1
+ 51 10762
+ 51 14175
* 22192 22193
+ 51 10764
+ 51 13398
* 22195 22196
= 22197 1
+ 22184 10762
+ 22193 22199
* 5 20926
+ 22201 10764
+ 22196 22202
= 22203 1
+ 14175 22199
+ 51 22205
+ 13398 22202
+ 51 22207
= 22208 231
+ 22201 1
+ 13398 22210
+ 13398 1
+ 22201 22212
= 22211 22213
+ 13444 8
+ 13444 1
+ 5 22216
= 22215 22217
all 22218
spec 34 14175 2988
spec 22219 22184 22220
spec 22214 10762 22221
refl 22206
law 22223
subst 22209 22205 22186 22222 22224
+ 22196 1
+ 51 22212
= 22226 22227
spec 12479 14175 12480
spec 22228 22199 22229
subst 22204 22206 22187 22225 22230
* 51 22193
* 10762 22193
+ 22232 22233
* 51 22196
* 10764 22196
+ 22235 22236
= 22237 1
+ 22193 22233
+ 22196 22236
= 22240 22226
= 22236 1
+ 10762 22184
+ 10764 1
+ 1 10764
= 22244 22245
spec 15 10762 2988
spec 22246 22184 22247
* 10762 14175
+ 21219 22249
* 10764 51
* 10764 13398
+ 22251 22252
= 22253 1
+ 10762 22249
+ 10764 22252
= 22256 22244
= 22252 1
* 1 22182
* 5 22259
* 5 20925
* 17 22261
= 22262 1
* 64 22182
spec 14132 22182 14133
* 59 22182
* 69 20925
* 1 20925
= 22267 22268
refl 22266
law 22270
subst 22269 59 64 14178 22271
= 1 22267
spec 84 22182 14183
subst 22273 22266 22260 22274 22271
subst 22263 22266 22264 22272 22275
subst 22263 22264 22184 22265 22276
* 17 14175
* 5 22278
* 112 13398
* 17 22280
= 22281 70
= 22280 1
* 14175 17
* 13398 1
* 5 687
= 22285 22286
spec 85 17 13945
spec 22287 17 22288
* 70 17
* 148 112
= 22291 10796
spec 10819 1 10820
refl 22290
law 22294
subst 22292 70 14175 22293 22295
= 1 22291
spec 21159 1 21160
spec 10787 17 22298
subst 22297 22290 22278 22299 22295
subst 22283 22290 22284 22296 22300
subst 22283 22284 22259 22289 22301
refl 22279
law 22303
subst 22282 22278 22259 22302 22304
spec 10830 14175 10831
subst 22258 22279 22260 22305 22306
subst 22258 22260 22184 22277 22307
refl 22255
law 22309
subst 22257 22249 22184 22308 22310
+ 1 22252
= 22253 22312
spec 53 10762 2988
refl 22250
law 22315
subst 22313 21219 10762 22314 22316
subst 22254 22255 22243 22311 22317
* 10764 231
+ 22251 10828
= 22319 22320
* 20945 8
* 20945 5
+ 22323 21153
= 22322 22324
all 22325
spec 74 10762 2988
spec 22326 51 22327
spec 22321 14175 22328
subst 22242 22250 22243 22318 22329
subst 22242 22243 22199 22248 22330
refl 22239
law 22332
subst 22241 22233 22199 22331 22333
+ 1 22236
= 22237 22335
= 22235 1
* 51 51
* 51 14175
+ 22338 22339
* 51 13398
+ 22338 22341
= 22342 1
+ 51 22339
+ 51 22341
= 22345 231
spec 56 14175 2988
refl 22344
law 22348
subst 22346 22339 14175 22347 22349
+ 1 22341
= 22342 22351
spec 56 51 2988
refl 22340
law 22354
subst 22352 22338 51 22353 22355
subst 22343 22344 22193 22350 22356
* 51 231
+ 22338 55
= 22358 22359
spec 14066 51 14067
spec 22360 14175 22361
subst 22337 22340 22193 22357 22362
refl 22234
law 22364
subst 22336 22232 22193 22363 22365
subst 22238 22239 22200 22334 22366
* 22195 1
+ 55 10828
= 22368 22369
spec 12837 10762 12838
spec 22370 22193 22371
subst 22198 22234 22200 22367 22372
subst 22198 22200 22187 22231 22373
* 22192 834
* 22195 22176
= 22376 22368
= 22176 1
+ 14175 51
+ 1 13398
= 22212 22380
spec 15 14175 2988
spec 22381 51 22382
s 14175
+ 13398 51
= 1 22385
= 22385 1
+ 14175 0
s 22388
+ 13398 0
s 22390
= 22391 193
add0 14175
law 22393
refl 22389
law 22395
subst 22392 22388 14175 22394 22396
addS 14175 0
law 22398
subst 22387 22389 22384 22397 22399
refl 22379
law 22401
subst 22386 22379 22384 22400 22402
= 22176 193
refl 834
law 22405
subst 22404 70 14175 22293 22406
subst 22378 22384 22379 22403 22407
subst 22378 22379 22193 22383 22408
refl 22375
law 22410
subst 22377 834 22193 22409 22411
* 1 22176
= 22189 22413
= 22188 1
+ 10762 51
spec 22246 51 22247
s 10762
+ 10764 51
= 1 22419
= 22419 1
+ 10762 0
s 22422
+ 10764 0
s 22424
= 22425 193
add0 10762
law 22427
refl 22423
law 22429
subst 22426 22422 10762 22428 22430
addS 10762 0
law 22432
subst 22421 22423 22418 22431 22433
refl 22416
law 22435
subst 22420 22416 22418 22434 22436
= 22188 193
refl 839
law 22439
subst 22438 69 10762 10821 22440
subst 22415 22418 22416 22437 22441
subst 22415 22416 22192 22417 22442
refl 840
law 22444
subst 22414 839 22192 22443 22445
subst 22191 22375 22194 22412 22446
subst 22191 22194 22187 22374 22447
subst 22190 840 22187 22448 22445
+ 22186 51
+ 13398 10764
+ 22201 22451
+ 22452 51
= 22453 1
+ 51 22185
+ 22184 22455
+ 22201 231
+ 51 22210
= 22457 22458
* 17 20948
+ 22460 8
+ 22460 1
+ 5 22462
= 22461 22463
all 22464
spec 34 22184 2988
spec 22465 51 22466
spec 22459 22185 22467
+ 22185 51
+ 22184 22469
+ 22451 51
+ 22201 22471
= 22472 22210
= 22471 1
+ 14175 22192
+ 13398 231
= 22476 22227
spec 22219 51 22220
spec 22477 10762 22478
+ 14175 22416
+ 13398 22419
= 22481 22212
refl 22480
law 22483
subst 22482 22416 22192 22417 22484
+ 22451 1
+ 13398 22244
= 22486 22487
+ 13444 5
+ 22489 1
= 22490 22215
all 22491
spec 23 14175 2988
spec 22492 10762 22493
spec 22488 51 22494
subst 22474 22480 22475 22485 22495
subst 22474 22475 22455 22479 22496
refl 22470
law 22498
subst 22473 22469 22455 22497 22499
+ 22452 1
+ 22201 22486
= 22501 22502
+ 22460 5
+ 22504 1
= 22505 22461
all 22506
spec 23 22184 2988
spec 22507 22185 22508
spec 22503 51 22509
subst 22454 22470 22456 22500 22510
subst 22454 22456 22187 22468 22511
s 22186
= 1 22453
+ 22186 0
s 22515
+ 22452 0
s 22517
= 22518 193
add0 22186
law 22520
refl 22516
law 22522
subst 22519 22515 22186 22521 22523
addS 22186 0
law 22525
subst 22454 22516 22513 22524 22526
refl 22450
law 22528
subst 22514 22450 22513 22527 22529
= 22180 193
= 22179 1
* 1 10762
+ 22533 5
+ 1 22534
* 17 22535
* 5 10764
+ 22537 17
+ 5 22538
* 112 22539
= 22540 1
* 17 22534
+ 70 22542
* 112 22538
+ 148 22544
= 22545 1
+ 14175 22542
+ 13398 22544
= 22548 22212
= 22544 1
* 17 22533
+ 22551 69
* 112 22537
+ 22553 781
= 22554 1
+ 22184 69
+ 22201 781
= 22557 22210
refl 22556
law 22559
subst 22558 69 10762 10821 22560
+ 1 781
= 22554 22562
= 22553 1
* 17 10762
* 1 22565
* 5 21594
= 22567 59
= 21594 1
* 10762 17
spec 10830 17 10831
* 69 17
= 21600 10796
refl 22572
law 22574
subst 22573 69 10762 10821 22575
= 1 21600
* 781 1
* 112 70
= 22578 22579
spec 21159 5 21160
spec 22580 17 22581
subst 22577 22572 22565 22582 22575
subst 22569 22572 22570 22576 22583
subst 22569 22570 22183 22571 22584
refl 22566
law 22586
subst 22568 22565 22183 22585 22587
* 14175 10762
spec 22287 10762 22288
* 70 10762
* 148 10764
= 22592 20924
refl 22591
law 22594
subst 22593 70 14175 22293 22595
= 1 22592
spec 10787 10762 22298
subst 22597 22591 22551 22598 22595
subst 22564 22591 22589 22596 22599
subst 22564 22589 22566 22590 22600
subst 22564 22566 22184 22588 22601
refl 22552
law 22603
subst 22563 22551 22184 22602 22604
subst 22555 22556 22199 22561 22605
+ 22537 1
* 112 22607
+ 22553 687
= 22608 22609
spec 21126 22533 21127
spec 22610 5 22611
subst 22550 22552 22199 22606 22612
refl 22547
law 22614
subst 22549 22542 22199 22613 22615
+ 1 22544
= 22545 22617
refl 22543
law 22619
subst 22618 70 14175 22293 22620
subst 22546 22547 22205 22616 22621
spec 21126 1 21127
spec 14595 22534 22623
subst 22541 22543 22205 22622 22624
subst 22541 22205 22186 22222 22625
= 22179 687
= 22178 1
+ 22534 1
+ 22538 5
= 22630 1
+ 22533 13
+ 22537 8
+ 5 22607
= 22633 22634
* 17 20945
+ 22636 8
+ 22636 1
+ 5 22638
= 22637 22639
all 22640
spec 34 22533 2988
spec 22641 1 22642
spec 22635 5 22643
+ 22533 8
+ 22537 18
= 22646 22607
refl 22645
law 22648
subst 22647 8 13 4250 22649
+ 22538 1
+ 22537 25
= 22651 22652
+ 22636 5
+ 22654 1
= 22655 22637
all 22656
spec 23 22533 2988
spec 22657 5 22658
spec 22653 1 22659
subst 22631 22645 22632 22650 22660
subst 22631 22632 22535 22644 22661
= 22178 13
= 22177 1
* 5 22193
* 17 22196
= 22666 1
+ 5 22533
spec 4248 22533 4249
* 5 14175
+ 10594 22670
* 17 13398
+ 20342 22672
= 22673 1
+ 5 22670
+ 17 22672
= 22676 25
= 22672 1
* 64 17
spec 14132 17 14133
* 59 17
* 69 112
= 22682 10796
refl 22681
law 22684
subst 22683 59 64 14178 22685
= 1 22682
spec 84 17 14183
subst 22687 22681 22670 22688 22685
subst 22678 22681 22679 22686 22689
subst 22678 22679 22533 22680 22690
refl 22675
law 22692
subst 22677 22670 22533 22691 22693
+ 1 22672
= 22673 22695
refl 22671
law 22697
subst 22696 10594 5 20360 22698
subst 22674 22675 22668 22694 22699
spec 20367 14175 20368
subst 22667 22671 22668 22700 22701
subst 22667 22668 22534 22669 22702
= 22177 70
refl 835
law 22705
subst 22704 834 22193 22409 22706
subst 22664 22665 22534 22703 22707
refl 836
law 22709
subst 22663 835 22534 22708 22710
subst 22628 22629 22535 22662 22711
refl 837
law 22713
subst 22627 836 22535 22712 22714
subst 22532 22536 22186 22626 22715
refl 838
law 22717
subst 22531 837 22186 22716 22718
subst 22181 22513 22450 22530 22719
subst 22181 22450 22187 22512 22720
subst 22181 22187 840 22449 22721
gen 22722
gen 22723
gen 22724
mp 844 22175 22725
intro 22726
* 6323 5
* 17753 1
s 22729
= 22728 22730
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
= 58 263
imp 22738 89
all 22739
spec 18518 193 2988
spec 235 1 2988
mp 235 22741 22742
imp 1047 186
imp 18389 22744
spec 7640 17 7641
spec 22745 112 22746
+ 193 5
= 22748 17
spec 853 5 2988
+ 6 17
= 22751 1
+ 51 13
+ 168 5
= 1 22754
= 22754 1
+ 51 17
+ 22757 5
= 22758 1
+ 51 18
= 22760 231
refl 12477
law 22762
subst 22761 8 13 4250 22763
+ 22757 1
+ 51 25
= 22765 22766
spec 12479 5 12480
spec 22767 1 22768
subst 22759 12477 22753 22764 22769
= 22754 13
= 168 1
+ 5 51
spec 4248 51 4249
+ 17 51
= 1 22775
= 22775 1
s 10348
s 10350
= 22779 193
refl 22778
law 22781
subst 22780 10348 5 4769 22782
addS 5 0
law 22784
subst 22777 22778 6 22783 22785
refl 22773
law 22787
subst 22776 22773 6 22786 22788
subst 22772 22773 12475 22774 22789
refl 7
law 22791
subst 22771 6 12475 22790 22792
subst 22756 12476 22753 22770 22793
subst 22755 7 22753 22794 22792
+ 231 5
spec 12479 1 12480
spec 12478 5 22797
= 22751 42
= 6 1
+ 1 51
spec 15 1 2988
spec 14 51 22802
= 1 22773
= 22773 1
s 7605
= 22778 193
add0 1
law 22808
refl 22806
law 22810
subst 22807 7605 1 22809 22811
addS 1 0
law 22813
subst 22805 22806 193 22812 22814
refl 22801
law 22816
subst 22804 22801 193 22815 22817
subst 22800 22801 231 22803 22818
refl 22748
law 22820
subst 22799 193 231 22819 22821
subst 22752 22796 22753 22798 22822
subst 22752 22753 7 22795 22823
subst 22752 7 17 2988 22824
mp 22749 22750 22825
intro 22826
mp 855 22747 22827
mp 1878 22828 2988
mp 10131 22743 22829
* 6614 5
s 22098
= 22831 22832
imp 22833 89
all 22834
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
* 6323 1
* 6322 6322
* 6322 22841
s 22842
= 22840 22843
imp 22844 89
all 22845
= 231 6322
imp 22847 89
all 22848
imp 22849 89
spec 779 812 2988
spec 11682 263 11683
mp 11672 22852 11685
mp 18557 22853 2988
mp 22850 22851 22854
* 345 414
s 22856
* 22857 5
s 22083
= 22858 22859
imp 22860 89
all 22861
imp 22862 89
imp 22863 89
all 22864
imp 22865 89
* 384 17
* 384 6613
* 22867 22868
+ 22869 5
* 6614 22870
= 22871 22832
imp 22872 89
all 22873
imp 22874 89
* 256 6322
* 15520 22876
+ 22877 1
spec 22864 22878 2988
* 6323 22878
* 17753 22877
s 22881
= 22880 22882
spec 22873 22877 2988
= 22871 1
* 6323 22877
+ 22886 22840
* 6614 22869
+ 22888 22831
= 22889 1
+ 22886 22843
* 6613 6613
* 6613 22892
s 22893
+ 22888 22894
= 22895 1
* 929 22877
s 22897
+ 22886 22898
* 6367 22869
s 22900
+ 22888 22901
= 22902 1
+ 6323 929
* 22904 22877
s 22905
+ 6614 6367
* 22907 22869
s 22908
* 1 22869
s 22910
= 22909 22911
= 1 17782
= 17782 1
+ 256 168
* 22915 423
s 22916
+ 384 256
* 22918 273
s 22919
= 22920 1
+ 6322 929
s 22922
= 1 22907
+ 6614 1
+ 6613 1
s 22926
= 22925 22927
spec 11 6322 2988
spec 22928 929 22929
refl 22904
law 22931
subst 22924 22904 22923 22930 22932
= 22920 193
* 22918 1
+ 983 736
= 22935 22936
+ 345 5
* 22938 1
+ 11811 59
= 22939 22940
all 22941
spec 80 256 2988
spec 22942 168 22943
spec 22937 423 22944
refl 22917
law 22946
subst 22934 22916 22922 22945 22947
subst 22921 22923 22904 22933 22948
s 11499
= 17782 22950
s 1604
= 1 22918
addS 256 17
law 22954
refl 22915
law 22956
subst 22953 22915 22952 22955 22957
= 345 193
+ 384 112
= 1 22960
refl 1604
law 22962
subst 22961 1604 127 2988 22963
refl 384
law 22965
subst 22959 127 1604 22964 22966
subst 20496 22952 22915 22958 22967
refl 17753
law 22969
subst 22951 384 22915 22968 22970
subst 22914 22917 22904 22949 22971
subst 22913 17753 22904 22972 22970
refl 22906
law 22974
subst 22912 22904 17753 22973 22975
+ 22886 22897
s 22977
+ 22888 22900
s 22979
= 22980 193
= 1 22908
* 22907 1
* 6614 1
* 6367 1
+ 22984 22985
= 22983 22986
+ 22857 5
* 22988 1
* 22857 1
+ 22990 59
= 22989 22991
all 22992
spec 80 6323 2988
spec 22993 929 22994
spec 22987 22877 22995
refl 22905
law 22997
subst 22982 22905 22977 22996 22998
refl 22978
law 23000
subst 22981 22977 22905 22999 23001
addS 22886 22897
law 23003
subst 22903 22978 22906 23002 23004
subst 22903 22906 22882 22976 23005
+ 22888 193
= 22895 23007
= 1 22900
= 22900 1
* 168 15520
* 423 22876
* 23011 23012
* 273 22868
* 1 23014
= 23015 22893
* 256 22867
= 1 23017
= 23017 1
* 256 322
* 384 16996
= 23021 983
refl 23020
law 23023
subst 23022 322 423 2988 23024
+ 22537 13398
+ 10762 23026
+ 5 23027
= 1 23021
= 23021 1
+ 5 10762
* 21067 23031
* 20475 20928
= 23033 1
+ 23031 23026
+ 20928 1
+ 17 22244
= 23036 23037
spec 20248 10762 20249
spec 23038 23026 23039
* 51 23031
* 112 23031
+ 23041 23042
* 51 20928
* 127 20928
+ 23044 23045
= 23046 1
+ 23031 23042
+ 20928 23045
= 23049 23036
= 23045 1
+ 13398 22537
+ 1 13444
= 22216 23053
spec 15 13398 2988
spec 23054 22537 23055
* 112 10762
+ 148 23057
* 127 10764
+ 146 23059
= 23060 1
+ 13398 23057
+ 13444 23059
= 23063 22216
= 23059 1
* 5 781
* 17 15251
= 23067 70
refl 23066
law 23069
subst 23068 781 10764 21301 23070
* 13398 17
* 13444 1
* 17 13911
= 23073 23074
spec 10788 112 10789
spec 23075 17 23076
* 148 17
* 146 112
= 23079 10796
refl 23078
law 23081
subst 23080 148 13398 21633 23082
= 1 23079
* 146 1
* 127 70
= 23085 23086
spec 13896 5 13897
spec 23087 17 23088
subst 23084 23078 23057 23089 23082
subst 23065 23078 23072 23083 23090
subst 23065 23072 23066 23077 23091
subst 23065 23066 22537 23071 23092
refl 23062
law 23094
subst 23064 23057 22537 23093 23095
+ 1 23059
= 23060 23097
refl 23058
law 23099
subst 23098 148 13398 21633 23100
subst 23061 23062 23052 23096 23101
* 127 25
+ 146 13911
= 23103 23104
* 263 8
+ 10792 13948
= 23106 23107
all 23108
spec 74 112 2988
spec 23109 5 23110
spec 23105 10762 23111
subst 23051 23058 23052 23102 23112
subst 23051 23052 23026 23056 23113
refl 23048
law 23115
subst 23050 23042 23026 23114 23116
+ 1 23045
= 23046 23118
= 23044 1
* 51 10762
+ 237 23121
+ 6296 21678
= 23123 1
+ 5 23121
+ 17 21678
= 23126 25
spec 56 10762 2988
refl 23125
law 23129
subst 23127 23121 10762 23128 23130
+ 1 21678
= 23123 23132
refl 23122
law 23134
subst 23133 237 5 14233 23135
subst 23124 23125 23031 23131 23136
spec 21698 10762 21699
subst 23120 23122 23031 23137 23138
refl 23043
law 23140
subst 23119 23041 23031 23139 23141
subst 23047 23048 23035 23117 23142
spec 21793 23031 21794
subst 23034 23043 23035 23143 23144
subst 23034 23035 23028 23040 23145
* 21067 322
* 20475 16996
= 23148 21791
= 16996 1
* 22757 5
* 21067 17
= 23152 1
+ 237 69
+ 6296 781
= 23155 1
+ 5 69
+ 17 781
= 23158 25
refl 23157
law 23160
subst 23159 69 10762 10821 23161
= 23155 22562
refl 23154
law 23164
subst 23163 237 5 14233 23165
subst 23156 23157 23031 23162 23166
= 21772 21775
spec 12837 17 12838
spec 23168 5 23169
subst 23153 23154 23031 23167 23170
= 16996 14175
= 256 1
spec 18204 51 18205
= 1 21256
= 21256 1
= 21260 193
refl 22779
law 23178
subst 23177 10350 17 5191 23179
addS 17 0
law 23181
subst 23176 22779 168 23180 23182
refl 22775
law 23184
subst 23175 22775 168 23183 23185
subst 23173 22775 22757 23174 23186
refl 322
law 23188
subst 23172 168 22757 23187 23189
subst 23150 23151 23031 23171 23190
refl 23147
law 23192
subst 23149 322 23031 23191 23193
* 1 16996
= 23021 23195
subst 23196 256 21067 21273 23024
subst 23030 23147 23032 23194 23197
subst 23030 23032 23028 23146 23198
subst 23029 23020 23028 23199 23024
+ 5 13398
* 22757 23201
+ 17 13444
* 21067 23203
= 23204 1
+ 10762 22537
+ 23201 23206
+ 10764 22636
+ 23203 23208
= 23209 1
+ 13398 23206
+ 5 23211
+ 13444 23208
+ 17 23213
= 23214 25
= 23213 1
+ 10762 23052
+ 13444 22636
+ 10764 23218
= 23219 22244
refl 23217
law 23221
subst 23220 23052 23026 23056 23222
+ 13444 22244
+ 10764 22216
= 23224 23225
+ 13400 8
+ 13400 1
+ 5 23228
= 23227 23229
all 23230
spec 34 13398 2988
spec 23231 10762 23232
spec 23226 22537 23233
subst 23216 23217 23027 23223 23234
refl 23212
law 23236
subst 23215 23211 23027 23235 23237
+ 23203 1
+ 17 22216
= 23239 23240
spec 20248 13398 20249
spec 23241 23206 23242
subst 23210 23212 23028 23238 23243
* 51 23201
* 17 23201
+ 23245 23246
* 51 23203
* 112 23203
+ 23248 23249
= 23250 1
+ 23201 23246
+ 23203 23249
= 23253 23239
= 23249 1
+ 69 22672
* 112 13444
+ 781 23257
= 23258 1
+ 10762 22672
+ 10764 23257
= 23261 22244
= 23257 1
* 10762 112
spec 10830 112 10831
* 781 127
= 23266 13989
refl 22682
law 23268
subst 23267 69 10762 10821 23269
= 1 23266
spec 22580 112 22581
subst 23271 22682 22672 23272 23269
subst 23263 22682 23264 23270 23273
subst 23263 23264 22537 23265 23274
refl 23260
law 23276
subst 23262 22672 22537 23275 23277
+ 1 23257
= 23258 23279
refl 23256
law 23281
subst 23280 69 10762 10821 23282
subst 23259 23260 23206 23278 23283
* 112 25
+ 781 687
= 23285 23286
spec 21126 5 21127
spec 23287 13398 23288
subst 23255 23256 23206 23284 23289
refl 23252
law 23291
subst 23254 23246 23206 23290 23292
+ 1 23249
= 23250 23294
= 23248 1
+ 237 22341
* 51 13444
+ 6296 23298
= 23299 1
+ 5 22341
+ 17 23298
= 23302 25
spec 56 13398 2988
refl 23301
law 23305
subst 23303 22341 13398 23304 23306
+ 1 23298
= 23299 23308
refl 23297
law 23310
subst 23309 237 5 14233 23311
subst 23300 23301 23201 23307 23312
spec 21698 13398 21699
subst 23296 23297 23201 23313 23314
refl 23247
law 23316
subst 23295 23245 23201 23315 23317
subst 23251 23252 23207 23293 23318
spec 23168 23201 23169
subst 23205 23247 23207 23319 23320
subst 23205 23207 23028 23244 23321
* 22757 15520
* 21067 22867
= 23324 21772
= 22867 1
* 21067 5
* 20475 17
= 23328 1
+ 237 148
+ 6296 146
= 23331 1
+ 5 148
+ 17 146
= 23334 25
refl 23333
law 23336
subst 23335 148 13398 21633 23337
+ 1 146
= 23331 23339
refl 23330
law 23341
subst 23340 237 5 14233 23342
subst 23332 23333 23201 23338 23343
spec 21793 5 21794
subst 23329 23330 23201 23344 23345
= 22867 14175
refl 15520
law 23348
subst 23347 256 21067 21273 23349
subst 23326 23327 23201 23346 23350
refl 23323
law 23352
subst 23325 15520 23201 23351 23353
* 1 22867
= 23017 23355
refl 23011
law 23357
subst 23356 168 22757 23187 23358
subst 23019 23323 23202 23354 23359
subst 23019 23202 23028 23322 23360
subst 23019 23028 23020 23200 23361
subst 23019 23020 6322 23025 23362
subst 23018 23011 6322 23363 23358
* 6613 1
= 23365 22893
= 1 23014
= 23014 1
* 423 256
* 23369 6322
* 273 384
* 23371 6613
* 1 6613
= 23372 23373
spec 11513 256 11514
refl 23370
law 23376
subst 23374 23369 6322 23375 23377
= 1 23372
* 23371 1
* 273 983
= 23380 23381
spec 11544 256 11545
spec 23382 6322 23383
subst 23379 23370 23012 23384 23377
subst 23368 23370 22841 23378 23385
refl 23012
law 23387
subst 23367 23012 22841 23386 23388
refl 22842
law 23390
subst 23366 22841 23012 23389 23391
subst 23016 6322 23011 23364 23392
* 22867 1
* 6367 23394
* 23017 10745
= 23395 23396
* 17737 59
* 980 14448
= 23398 23399
all 23400
* 12750 59
* 1525 70
= 23402 23403
all 23404
all 23405
spec 787 168 2988
spec 23406 423 23407
spec 23401 15520 23408
spec 23397 22876 23409
subst 23010 23013 22842 23393 23410
refl 22897
law 23412
subst 23009 22897 22842 23411 23413
refl 22891
law 23415
subst 23008 22842 22897 23414 23416
subst 22896 22899 22882 23006 23417
+ 22888 1
= 22889 23419
refl 22887
law 23421
subst 23420 22840 22843 2988 23422
subst 22890 22891 22882 23418 23423
+ 22869 1
* 6614 23425
+ 22888 22984
= 23426 23427
* 22857 8
+ 22858 22990
= 23429 23430
all 23431
spec 74 6323 2988
spec 23432 22877 23433
spec 23428 1 23434
subst 22885 22887 22882 23424 23435
mp 22883 22884 23436
intro 23437
mp 22875 22879 23438
intro 23439
mp 22866 2988 23440
intro 23441
gen 23442
mp 22846 22855 23443
intro 23444
dne 23445
mp 22839 2988 23446
intro 23447
gen 23448
mp 22740 22830 23449
intro 23450
dne 23451
mp 22737 2988 23452
intro 23453
gen 23454
mp 810 2988 23455
intro 23456
dne 23457
intro 23458
intro 23459
intro 23460
intro 23461
gen 23462
gen 23463
gen 23464
gen 23465
mp 833 22727 23466
intro 23467
* 15251 69
= 23469 1
* 112 83
* 112 69
* 127 23472
= 23473 1
* 112 14131
* 146 148
= 1 23476
spec 23087 70 23088
refl 783
law 23479
subst 23477 783 23475 23478 23480
= 23473 13911
= 23472 1
* 17 148
= 1 23484
= 23484 1
= 23484 70
refl 14131
law 23488
subst 23487 70 14175 22293 23489
subst 23486 22670 22533 22691 23490
subst 23485 14131 22533 23491 23489
* 17 64
= 23057 1
* 1 69
= 23066 59
refl 23495
law 23497
subst 23496 69 10762 10821 23498
* 14175 5
spec 22287 5 22288
* 70 5
= 23078 14175
refl 23502
law 23504
subst 23503 70 14175 22293 23505
= 1 23078
spec 10787 5 22298
subst 23507 23502 23493 23508 23505
subst 23494 23502 23500 23506 23509
subst 23494 23500 23495 23501 23510
subst 23494 23495 22533 23499 23511
= 23472 687
refl 83
law 23514
subst 23513 59 64 14178 23515
subst 23483 23493 22533 23512 23516
subst 23483 22533 14131 23492 23517
refl 23471
law 23519
subst 23482 83 14131 23518 23520
subst 23474 23475 783 23481 23521
spec 21609 59 21610
subst 23470 23471 783 23522 23523
gen 23524
gen 23525
gen 23526
gen 23527
mp 788 23468 23528
intro 23529
spec 770 1 2988
mp 678 23531 2988
* 17 22182
s 23533
= 1552 23534
imp 23535 89
all 23536
imp 23537 89
s 59
* 6 23539
= 23540 774
spec 23536 23539 2988
s 64
* 193 23543
* 1 1
* 1 23545
s 23546
= 23544 23547
subst 9931 5 193 2988 10160
* 6 5
s 23550
* 17415 23551
= 23552 1
+ 23545 23546
+ 23545 23554
+ 23545 23555
+ 1 23556
+ 1 23557
+ 1 23558
+ 51 23559
+ 51 23560
* 193 193
* 193 23562
s 23563
* 6 6
* 6 23565
s 23566
= 1 23567
= 23567 1
+ 23560 51
+ 772 773
+ 772 23571
+ 772 23572
+ 5 23573
+ 5 23574
+ 5 23575
+ 51 23576
+ 23577 51
= 23578 1
+ 23559 51
+ 51 23580
+ 23576 51
+ 51 23582
= 23583 231
= 23582 1
+ 51 23558
+ 1 23586
spec 21728 23558 21730
+ 23558 51
+ 1 23589
+ 23575 51
+ 5 23591
= 23592 8
= 23591 1
+ 51 23557
+ 1 23595
spec 21728 23557 21730
+ 23557 51
+ 1 23598
+ 23574 51
+ 5 23600
= 23601 8
= 23600 1
+ 51 23556
+ 1 23604
spec 21728 23556 21730
+ 23556 51
+ 1 23607
+ 23573 51
+ 5 23609
= 23610 8
= 23609 1
+ 51 23555
+ 23545 23613
+ 772 231
+ 772 1
+ 51 23616
= 23615 23617
+ 22182 8
+ 22182 1
+ 5 23620
= 23619 23621
all 23622
spec 34 23545 2988
spec 23623 51 23624
spec 23618 23555 23625
+ 23555 51
+ 23545 23627
+ 23572 51
+ 772 23629
= 23630 23616
= 23629 1
+ 51 23554
+ 23545 23633
spec 23618 23554 23625
+ 23554 51
+ 23545 23636
+ 23571 51
+ 772 23638
= 23639 23616
= 23638 1
+ 51 23546
+ 23545 23642
spec 23618 23546 23625
+ 23546 51
+ 23545 23645
+ 773 51
+ 772 23647
= 23648 23616
+ 773 1
+ 1 773
= 23650 23651
spec 15 23546 2988
spec 23652 51 23653
refl 23646
law 23655
subst 23649 23645 23642 23654 23656
+ 23571 1
+ 772 23650
= 23658 23659
+ 22182 5
+ 23661 1
= 23662 23619
all 23663
spec 23 23545 2988
spec 23664 23546 23665
spec 23660 51 23666
subst 23641 23646 23643 23657 23667
subst 23641 23643 23633 23644 23668
refl 23637
law 23670
subst 23640 23636 23633 23669 23671
+ 23572 1
+ 772 23658
= 23673 23674
spec 23664 23554 23665
spec 23675 51 23676
subst 23632 23637 23634 23672 23677
subst 23632 23634 23613 23635 23678
refl 23628
law 23680
subst 23631 23627 23613 23679 23681
+ 23573 1
+ 772 23673
= 23683 23684
spec 23664 23555 23665
spec 23685 51 23686
subst 23612 23628 23614 23682 23687
subst 23612 23614 23604 23626 23688
refl 23608
law 23690
subst 23611 23607 23604 23689 23691
+ 23574 1
+ 5 23683
= 23693 23694
spec 22 23556 20289
spec 23695 51 23696
subst 23603 23608 23605 23692 23697
subst 23603 23605 23595 23606 23698
refl 23599
law 23700
subst 23602 23598 23595 23699 23701
+ 23575 1
+ 5 23693
= 23703 23704
spec 22 23557 20289
spec 23705 51 23706
subst 23594 23599 23596 23702 23707
subst 23594 23596 23586 23597 23708
refl 23590
law 23710
subst 23593 23589 23586 23709 23711
+ 23576 1
+ 5 23703
= 23713 23714
spec 22 23558 20289
spec 23715 51 23716
subst 23585 23590 23587 23712 23717
subst 23585 23587 23560 23588 23718
refl 23581
law 23720
subst 23584 23580 23560 23719 23721
+ 23577 1
+ 51 23713
= 23723 23724
spec 12479 23559 12480
spec 23725 51 23726
subst 23579 23581 23561 23722 23727
s 23560
= 1 23578
+ 23560 0
s 23731
+ 23577 0
s 23733
= 23734 193
add0 23560
law 23736
refl 23732
law 23738
subst 23735 23731 23560 23737 23739
addS 23560 0
law 23741
subst 23579 23732 23729 23740 23742
refl 23570
law 23744
subst 23730 23570 23729 23743 23745
= 23567 193
= 23566 1
+ 1 23545
+ 1 23749
+ 51 23750
* 231 23751
+ 5 772
+ 5 23753
+ 51 23754
* 12475 23755
= 23756 1
+ 1 23555
+ 23751 23758
+ 5 23572
+ 23755 23760
= 23761 1
+ 23750 23758
+ 51 23763
+ 23754 23760
+ 51 23765
= 23766 231
= 23765 1
+ 23749 23758
+ 1 23769
+ 23753 23760
+ 5 23771
= 23772 8
= 23771 1
+ 23545 23758
+ 1 23775
+ 772 23760
+ 5 23777
= 23778 8
+ 772 8
+ 5 23616
= 23780 23781
spec 23623 1 23624
spec 23782 23555 23783
refl 23776
law 23785
subst 23779 23775 23557 23784 23786
+ 23753 1
= 23788 23781
spec 22 23545 20289
spec 23789 23758 23790
subst 23774 23776 23558 23787 23791
refl 23770
law 23793
subst 23773 23769 23558 23792 23794
+ 23754 1
+ 5 23788
= 23796 23797
spec 22 23749 20289
spec 23798 23758 23799
subst 23768 23770 23559 23795 23800
refl 23764
law 23802
subst 23767 23763 23559 23801 23803
+ 23755 1
+ 51 23796
= 23805 23806
spec 12479 23750 12480
spec 23807 23758 23808
subst 23762 23764 23560 23804 23809
* 51 23751
* 1 23751
+ 23811 23812
* 51 23755
* 5 23755
+ 23814 23815
= 23816 1
+ 23751 23812
+ 23755 23815
= 23819 23805
= 23815 1
* 1 23750
+ 52 23822
* 5 23754
+ 10594 23824
= 23825 1
+ 1 23822
+ 5 23824
= 23828 8
= 23824 1
* 1 23749
+ 23545 23831
* 5 23753
+ 772 23833
= 23834 23616
* 5 8
+ 772 59
= 23836 23837
spec 73 1 20388
spec 23838 23545 23839
refl 23832
law 23841
subst 23835 23831 23554 23840 23842
spec 23838 23749 23839
subst 23830 23832 23555 23843 23844
refl 23827
law 23846
subst 23829 23822 23555 23845 23847
+ 1 23824
= 23825 23849
refl 23823
law 23851
subst 23850 52 1 10597 23852
subst 23826 23827 23758 23848 23853
spec 20402 23750 20403
subst 23821 23823 23758 23854 23855
refl 23818
law 23857
subst 23820 23812 23758 23856 23858
+ 1 23815
= 23816 23860
= 23814 1
* 51 23750
+ 22338 23863
* 51 23754
+ 22338 23865
= 23866 1
+ 51 23863
+ 51 23865
= 23869 231
= 23865 1
* 51 23749
+ 55 23872
* 51 23753
+ 237 23874
= 23875 1
+ 1 23872
+ 5 23874
= 23878 8
= 23874 1
* 51 23545
+ 55 23881
* 51 772
+ 237 23883
= 23884 1
+ 1 23881
+ 5 23883
= 23887 8
spec 56 23545 2988
refl 23886
law 23890
subst 23888 23881 23545 23889 23891
+ 1 23883
= 23884 23893
refl 23882
law 23895
subst 23894 55 1 14614 23896
subst 23885 23886 23749 23892 23897
spec 14066 1 14067
spec 14065 23545 23899
subst 23880 23882 23749 23898 23900
refl 23877
law 23902
subst 23879 23872 23749 23901 23903
+ 1 23874
= 23875 23905
refl 23873
law 23907
subst 23906 55 1 14614 23908
subst 23876 23877 23750 23904 23909
spec 14065 23749 23899
subst 23871 23873 23750 23910 23911
refl 23868
law 23913
subst 23870 23863 23750 23912 23914
+ 1 23865
= 23866 23916
refl 23864
law 23918
subst 23917 22338 51 22353 23919
subst 23867 23868 23751 23915 23920
spec 22360 23750 22361
subst 23862 23864 23751 23921 23922
refl 23813
law 23924
subst 23861 23811 23751 23923 23925
subst 23817 23818 23759 23859 23926
spec 12837 1 12838
spec 12836 23751 23928
subst 23757 23813 23759 23927 23929
subst 23757 23759 23560 23810 23930
* 231 23562
* 12475 23565
= 23933 12834
= 23565 1
* 231 231
* 12475 12475
= 23937 1
+ 231 23749
spec 12478 23749 22797
* 1 231
+ 22358 23941
* 51 12475
* 5 12475
+ 23943 23944
= 23945 1
+ 231 23941
+ 12475 23944
= 23948 12476
= 23944 1
+ 52 23545
+ 10594 772
+ 1 772
= 23952 23953
refl 23951
law 23955
subst 23954 52 1 10597 23956
spec 20402 1 20403
subst 23950 23951 23749 23957 23958
refl 23947
law 23960
subst 23949 23941 23749 23959 23961
+ 1 23944
= 23945 23963
= 23943 1
+ 22338 237
= 23966 1
+ 51 55
+ 51 237
= 23969 231
refl 23968
law 23971
subst 23970 55 1 14614 23972
+ 1 237
= 23966 23974
refl 22359
law 23976
subst 23975 22338 51 22353 23977
subst 23967 23968 231 23973 23978
spec 22360 1 22361
subst 23965 22359 231 23979 23980
refl 23942
law 23982
subst 23964 22358 231 23981 23983
subst 23946 23947 23939 23962 23984
spec 12836 231 23928
subst 23938 23942 23939 23985 23986
subst 23938 23939 23751 23940 23987
* 231 193
* 12475 6
= 23990 12834
refl 23989
law 23992
subst 23991 193 231 22819 23993
* 1 6
= 23565 23995
refl 23562
law 23997
subst 23996 193 231 22819 23998
subst 23935 23989 23936 23994 23999
subst 23935 23936 23751 23988 24000
refl 23932
law 24002
subst 23934 23562 23751 24001 24003
* 1 23565
= 23566 24005
refl 23563
law 24007
subst 24006 193 231 22819 24008
subst 23748 23932 23752 24004 24009
subst 23748 23752 23560 23931 24010
refl 23564
law 24012
subst 23747 23563 23560 24011 24013
subst 23569 23729 23570 23746 24014
subst 23569 23570 23561 23728 24015
subst 23568 23564 23561 24016 24013
+ 51 231
+ 51 23749
* 24018 24019
+ 51 12475
+ 51 23753
* 24021 24022
= 24023 1
+ 1 23758
+ 51 24025
+ 24019 24026
+ 5 23760
+ 51 24028
+ 24022 24029
= 24030 1
+ 23749 24026
+ 51 24032
+ 23753 24029
+ 51 24034
= 24035 231
= 24034 1
+ 23545 24026
+ 1 24038
+ 772 24029
+ 5 24040
= 24041 8
= 24040 1
+ 23545 24025
+ 51 24044
+ 772 24028
+ 51 24046
= 24047 231
= 24046 1
spec 23782 23758 23783
subst 24049 23776 23558 23787 24050
refl 24045
law 24052
subst 24048 24044 23558 24051 24053
spec 23618 24025 23625
subst 24043 24045 23586 24054 24055
refl 24039
law 24057
subst 24042 24038 23586 24056 24058
spec 23789 24026 23790
subst 24037 24039 23587 24059 24060
subst 24037 23587 23560 23588 24061
refl 24033
law 24063
subst 24036 24032 23560 24062 24064
+ 24022 1
+ 51 23788
= 24066 24067
spec 12479 23749 12480
spec 24068 24026 24069
subst 24031 24033 23561 24065 24070
* 51 24019
* 231 24019
+ 24072 24073
* 51 24022
* 12475 24022
+ 24075 24076
= 24077 1
+ 24019 24073
+ 24022 24076
= 24080 24066
= 24076 1
+ 1 23554
+ 24019 24083
+ 5 23571
+ 24022 24085
= 24086 1
+ 23749 24083
+ 51 24088
+ 23753 24085
+ 51 24090
= 24091 231
= 24090 1
+ 23545 24083
+ 1 24094
+ 772 24085
+ 5 24096
= 24097 8
spec 23782 23554 23783
refl 24095
law 24100
subst 24098 24094 23758 24099 24101
spec 23789 24083 23790
subst 24093 24095 24025 24102 24103
refl 24089
law 24105
subst 24092 24088 24025 24104 24106
spec 24068 24083 24069
subst 24087 24089 24026 24107 24108
* 1 24019
+ 24072 24110
* 5 24022
+ 24075 24112
= 24113 1
+ 24019 24110
+ 24022 24112
= 24116 24066
= 24112 1
+ 52 23831
+ 10594 23833
= 24120 1
+ 1 23831
+ 5 23833
= 24123 8
refl 24122
law 24125
subst 24124 23831 23554 23840 24126
+ 1 23833
= 24120 24128
refl 24119
law 24130
subst 24129 52 1 10597 24131
subst 24121 24122 24083 24127 24132
spec 20402 23749 20403
subst 24118 24119 24083 24133 24134
refl 24115
law 24136
subst 24117 24110 24083 24135 24137
+ 1 24112
= 24113 24139
= 24075 1
+ 22338 23872
+ 22338 23874
= 24143 1
+ 51 23872
+ 51 23874
= 24146 231
refl 24145
law 24148
subst 24147 23872 23749 23901 24149
= 24143 23905
refl 24142
law 24152
subst 24151 22338 51 22353 24153
subst 24144 24145 24019 24150 24154
spec 22360 23749 22361
subst 24141 24142 24019 24155 24156
refl 24111
law 24158
subst 24140 24072 24019 24157 24159
subst 24114 24115 24084 24138 24160
spec 12836 24019 23928
subst 24082 24111 24084 24161 24162
subst 24082 24084 24026 24109 24163
refl 24079
law 24165
subst 24081 24073 24026 24164 24166
+ 1 24076
= 24077 24168
refl 24074
law 24170
subst 24169 24072 24019 24157 24171
subst 24078 24079 24027 24167 24172
* 24021 1
+ 55 12834
= 24174 24175
spec 12837 231 12838
spec 24176 24019 24177
subst 24024 24074 24027 24173 24178
subst 24024 24027 23561 24071 24179
* 193 1
s 24181
* 24018 24182
* 24021 23551
= 24184 24174
= 23551 1
+ 23749 51
+ 23753 51
= 24188 1
+ 51 23545
+ 1 24190
spec 21728 23545 21730
+ 23545 51
+ 1 24193
+ 772 51
+ 5 24195
= 24196 8
= 23616 23953
spec 15 23545 2988
spec 24198 51 24199
refl 24194
law 24201
subst 24197 24193 24190 24200 24202
spec 23789 51 23790
subst 24189 24194 24191 24203 24204
subst 24189 24191 24019 24192 24205
s 23749
= 1 24188
+ 23749 0
s 24209
+ 23753 0
s 24211
= 24212 193
add0 23749
law 24214
refl 24210
law 24216
subst 24213 24209 23749 24215 24217
addS 23749 0
law 24219
subst 24189 24210 24207 24218 24220
refl 24187
law 24222
subst 24208 24187 24207 24221 24223
= 23551 193
= 23550 1
* 231 1
* 12475 5
= 24228 1
+ 55 23545
+ 237 772
= 24231 23953
refl 24230
law 24233
subst 24232 55 1 14614 24234
spec 12836 1 23928
subst 24229 24230 23749 24235 24236
= 23550 64
refl 24181
law 24239
subst 24238 193 231 22819 24240
subst 24226 24227 23749 24237 24241
refl 24182
law 24243
subst 24225 24181 23749 24242 24244
subst 24186 24207 24187 24224 24245
subst 24186 24187 24019 24206 24246
refl 24183
law 24248
subst 24185 24182 24019 24247 24249
* 1 23551
= 23552 24251
s 193
= 17415 1
+ 231 51
+ 12475 51
= 24256 1
+ 51 22801
+ 51 22773
= 24259 231
refl 24258
law 24261
subst 24260 22801 231 22803 24262
spec 12478 51 22797
subst 24257 24258 24018 24263 24264
s 231
= 1 24256
+ 231 0
s 24268
+ 12475 0
s 24270
= 24271 193
add0 231
law 24273
refl 24269
law 24275
subst 24272 24268 231 24274 24276
addS 231 0
law 24278
subst 24257 24269 24266 24277 24279
refl 24255
law 24281
subst 24267 24255 24266 24280 24282
= 17415 193
refl 24253
law 24285
subst 24284 193 231 22819 24286
subst 24254 24266 24255 24283 24287
subst 24254 24255 24018 24265 24288
* 24253 24182
refl 24290
law 24291
subst 24252 24253 24018 24289 24292
subst 23553 24183 24020 24250 24293
subst 23553 24020 23561 24180 24294
subst 23553 23561 23564 24017 24295
subst 23548 193 5 23549 24296
mp 23541 23542 24297
intro 24298
mp 23538 2988 24299
intro 24300
gen 24301
mp 196 23532 24302
intro 24303
dne 24304
intro 24305
gen 24306
mp 780 23530 24307
intro 24308
spec 10652 1 10653
mp 678 24310 2988
mp 7398 24311 4767
intro 24312
mp 192 8499 24313
intro 24314
gen 24315
mp 771 24309 24316
intro 24317
imp 758 89
all 24319
= 19023 17
imp 24321 89
all 24322
imp 24323 89
imp 24324 89
imp 1028 24325
imp 24326 89
imp 24327 89
all 24328
imp 24329 89
* 193 5
spec 748 24331 2988
spec 24330 17 24332
imp 1036 89
all 24334
imp 24335 89
spec 24334 1 2988
imp 19030 1036
* 813 1
+ 24339 5
= 24340 423
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 6081 24345
imp 24346 89
imp 24347 6090
all 24348
= 751 273
imp 24350 89
all 24351
imp 24352 89
imp 24353 89
imp 312 24354
imp 24355 89
= 273 314
imp 24357 89
all 24358
imp 24359 89
imp 24360 89
imp 312 24361
imp 24362 89
imp 24356 24363
all 24364
all 24365
spec 762 112 2988
spec 24366 17 24367
spec 24349 5 24368
spec 24338 1 24369
mp 758 24370 2988
mp 321 24337 24371
intro 24372
mp 24336 2988 24373
intro 24374
gen 24375
mp 24320 24333 24376
intro 24377
dne 24378
gen 24379
gen 24380
gen 24381
mp 769 24318 24382
intro 24383
mp 757 2988 19153
intro 24385
dne 24386
mp 312 2988 24387
mp 755 2988 2988
intro 24389
intro 24390
mp 757 2988 24391
intro 24392
dne 24393
spec 267 1 2988
= 1 19166
subst 24396 751 127 2988 19174
subst 15483 751 314 19175 24397
mp 315 24395 24398
intro 24399
mp 269 2988 24400
intro 24401
gen 24402
mp 754 24394 24403
intro 24404
dne 24405
mp 318 24388 24406
intro 24407
intro 24408
gen 24409
gen 24410
gen 24411
gen 24412
mp 763 24384 24413
intro 24414
= 737 168
imp 24416 89
all 24417
imp 24418 89
imp 24419 89
imp 735 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
imp 747 24425
all 24426
= 7 168
imp 24428 89
all 24429
imp 24430 89
+ 1552 5
= 24432 0
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
imp 24431 24437
imp 24438 89
imp 24439 89
all 24440
imp 24441 89
ind 747
+ 58 0
= 24444 0
imp 24445 89
all 24446
imp 24447 89
imp 24448 89
imp 235 24449
imp 24450 89
spec 24440 0 2988
mp 235 2988 22742
* 193 0
+ 24454 0
= 24455 0
spec 24446 0 2988
* 6 0
+ 24458 0
= 24459 1
mul0 193
law 24461
add0 24454
law 24463
subst 24460 24454 0 24462 24464
mp 24456 24457 24465
intro 24466
mp 24448 24453 24467
intro 24468
mp 24451 24452 24469
intro 24470
mp 24442 24443 24471
+ 983 5
= 24473 256
imp 24474 89
all 24475
imp 24476 89
imp 24477 89
imp 10170 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
mp 741 2988 2988
intro 24484
intro 24485
mp 743 2988 24486
intro 24487
dne 24488
+ 11811 5
= 24490 384
imp 24491 89
all 24492
imp 24493 89
imp 24494 89
imp 5579 24495
imp 24496 89
imp 24497 89
all 24498
imp 24499 89
= 6 256
imp 24501 89
= 9215 384
imp 24503 89
all 24504
imp 24505 89
+ 983 168
= 24507 256
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
imp 24506 24512
imp 24513 89
spec 24498 6 2988
imp 22772 89
imp 24516 9266
imp 7637 24517
spec 210 6 2988
spec 24518 256 24519
mp 18406 24520 2988
mp 24502 24521 2988
mp 24506 2988 24522
+ 736 6
= 24524 168
spec 24509 1 2988
+ 980 168
= 24527 1
s 737
s 19196
= 24530 193
refl 24529
law 24532
subst 24531 737 17 2988 24533
addS 736 5
law 24535
subst 24528 24529 168 24534 24536
mp 24525 24526 24537
intro 24538
mp 24511 24523 24539
intro 24540
mp 24514 24515 24541
intro 24542
mp 24500 2988 24543
intro 24544
+ 983 0
= 24546 256
imp 24547 89
all 24548
imp 24549 89
imp 24550 89
imp 11676 24551
imp 24552 89
spec 24498 0 2988
spec 235 112 2988
mp 11676 2988 24555
* 256 193
+ 24557 0
= 24558 168
spec 24548 193 2988
+ 19599 0
= 24561 1
+ 736 256
= 19444 1
+ 64 1
+ 64 168
= 24565 24566
= 1 384
= 1 168
refl 6
law 24570
subst 24569 6 256 2988 24571
refl 256
law 24573
subst 24568 256 6 24572 24574
+ 58 6
refl 24576
law 24577
subst 24567 6 256 24575 24578
subst 24564 24524 168 24537 24579
mulS 256 1
law 24581
add0 24557
law 24583
subst 24562 24557 24563 24582 24584
subst 24562 24563 168 24580 24585
mp 24559 24560 24586
intro 24587
mp 24550 24556 24588
intro 24589
mp 24553 24554 24590
intro 24591
mp 24500 2988 24592
intro 24593
mp 24502 24545 24594
intro 24595
dne 24596
mp 24500 2988 24597
intro 24598
gen 24599
mp 740 24489 24600
intro 24601
dne 24602
intro 24603
mp 743 2988 19335
intro 24605
dne 24606
mp 735 24604 24607
mp 24483 2988 24608
intro 24609
gen 24610
mp 746 2988 24611
intro 24612
dne 24613
intro 24614
gen 24615
mp 24427 24472 24616
gen 24617
mp 749 24415 24618
intro 24619
imp 9271 717
imp 678 24621
all 24622
imp 24623 721
imp 24624 89
imp 24625 89
imp 678 24626
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
imp 729 24631
all 24632
imp 8423 717
imp 678 24634
all 24635
imp 24636 200
imp 24637 89
imp 24638 89
imp 678 24639
imp 24640 89
imp 24641 89
all 24642
imp 24643 89
ind 729
= 59 168
imp 24646 89
all 24647
imp 24648 89
imp 8423 24649
imp 678 24650
all 24651
imp 102 89
imp 24652 24653
imp 24654 89
imp 24655 89
imp 235 24656
imp 24657 89
spec 24642 193 2988
= 231 0
imp 24660 89
all 24661
imp 24662 89
spec 181 0 2988
imp 108 678
imp 674 24665
all 24666
spec 125 51 2988
spec 24667 1 24668
spec 24666 0 24669
mp 678 24670 2988
mp 8423 24671 2988
mp 24663 24664 24672
intro 24673
dne 24674
intro 24675
intro 24676
gen 24677
mp 24652 2988 24678
mp 102 24679 19005
intro 24680
mp 24655 24453 24681
intro 24682
mp 24658 24659 24683
intro 24684
mp 24644 24645 24685
= 8 384
imp 24687 89
all 24688
imp 24689 89
imp 24690 717
imp 678 24691
all 24692
imp 1047 89
imp 24693 24694
imp 24695 89
imp 24696 89
imp 678 24697
imp 24698 89
imp 24699 89
all 24700
imp 24701 89
* 5 168
= 231 24703
imp 24704 89
all 24705
imp 24706 89
* 17 256
= 59 24708
imp 24709 89
all 24710
imp 24711 89
imp 9271 24712
imp 678 24713
all 24714
= 113 24703
imp 24716 89
all 24717
imp 24718 89
imp 24719 89
imp 24715 24720
imp 24721 89
imp 24722 89
imp 24707 24723
imp 24724 89
spec 24700 23995 2988
= 231 168
imp 24727 89
all 24728
imp 24729 89
spec 685 1 2988
spec 684 6 24731
mp 678 24732 2988
spec 235 5 2988
mp 24730 24733 24734
mp 24707 2988 24735
imp 24569 89
= 70 112
imp 24738 89
all 24739
imp 24740 89
= 70 148
imp 24742 89
all 24743
imp 24744 89
imp 24741 24745
spec 698 1 2988
spec 697 5 24747
spec 24746 168 24748
imp 796 848
imp 678 24750
spec 24751 1 2988
mp 678 24752 2988
spec 700 17 6768
spec 209 168 6766
mp 9271 24755 2988
mp 24737 24756 2988
mp 735 24754 24757
mp 713 24753 24758
mp 717 24749 24759
mp 24712 2988 24760
intro 24761
= 64 24703
spec 24710 5 2988
= 14175 24708
subst 4764 1 168 2988 4766
* 1 256
= 736 24767
spec 66 168 2988
spec 24768 5 24769
subst 24765 168 1 24766 24770
mp 24763 24764 24771
intro 24772
mp 24712 2988 24773
intro 24774
mp 24737 24762 24775
intro 24776
dne 24777
intro 24778
intro 24779
gen 24780
mp 24715 2988 24781
= 8 24703
imp 24783 89
all 24784
imp 24785 89
spec 18196 1 18197
spec 19833 23995 24787
mp 121 24788 2988
spec 708 1 2988
spec 707 6 24790
mp 24730 24791 24734
mp 24786 24789 24792
mp 24719 24782 24793
intro 24794
mp 24722 24736 24795
intro 24796
mp 24725 24726 24797
intro 24798
intro 24799
mp 121 2988 2988
intro 24801
intro 24802
mp 722 2988 24803
intro 24804
dne 24805
mp 121 24800 24806
intro 24807
mp 720 2988 2988
intro 24809
intro 24810
mp 722 2988 24811
intro 24812
dne 24813
mp 720 24808 24814
intro 24815
mp 723 2988 2988
intro 24817
intro 24818
mp 725 2988 24819
intro 24820
dne 24821
mp 723 24816 24822
intro 24823
mp 725 2988 18367
intro 24825
dne 24826
mp 678 24824 24827
intro 24828
mp 726 24829 2988
mp 24702 2988 24830
intro 24831
gen 24832
mp 728 2988 24833
intro 24834
dne 24835
intro 24836
gen 24837
mp 24633 24686 24838
gen 24839
mp 731 24620 24840
intro 24841
+ 20342 1
= 24843 69
imp 24844 89
all 24845
imp 24846 89
= 25 20342
imp 24848 89
all 24849
imp 24850 89
= 113 21112
imp 24852 89
all 24853
imp 24854 89
+ 21112 1
= 24856 5
imp 24857 89
all 24858
imp 24859 89
imp 24860 121
imp 24855 24861
spec 19834 10594 19835
spec 24862 59 24863
= 5 10594
spec 19688 10594 19689
= 1 20342
refl 10594
law 24868
subst 24867 10594 5 20360 24869
mp 24865 24866 24870
mp 24851 24864 24871
= 24856 148
imp 24873 89
all 24874
imp 24875 89
imp 678 24876
imp 9939 24877
= 147 21123
imp 24879 89
all 24880
imp 24881 89
imp 108 24882
imp 9995 24883
all 24884
= 5781 112
imp 24886 89
all 24887
imp 24888 89
+ 10767 1
= 24890 148
imp 24891 89
all 24892
imp 24893 89
imp 108 24894
imp 24889 24895
all 24896
all 24897
spec 157 5 2988
spec 24898 5 24899
spec 24885 51 24900
spec 24878 1 24901
mp 10320 24902 18400
mp 678 24903 2988
mp 24847 24872 24904
intro 24905
gen 24906
gen 24907
mp 709 24842 24908
intro 24909
+ 22775 1
= 24911 22773
imp 24912 89
all 24913
imp 24914 89
= 12909 18
imp 24916 89
all 24917
imp 24918 89
imp 24919 19831
all 24920
spec 166 5 2988
spec 24921 1 24922
spec 164 51 24923
= 169 22773
imp 24925 89
all 24926
imp 24927 89
= 24911 168
imp 24929 89
all 24930
imp 24931 89
+ 21256 1
= 24933 256
imp 24934 89
all 24935
imp 24936 89
= 24933 5
imp 24938 89
all 24939
imp 24940 89
imp 7637 24941
imp 24937 24942
+ 20497 1
= 24944 17
imp 24945 89
all 24946
imp 24947 89
= 24944 5
imp 24949 89
all 24950
imp 24951 89
imp 108 24952
imp 24948 24953
all 24954
spec 125 22773 2988
spec 24955 6 24956
spec 24943 22801 24957
= 22773 6
imp 22777 24941
spec 110 22773 2988
spec 24960 6 24961
subst 24569 6 12475 22790 24571
subst 22777 12475 6 24963 22774
mp 24959 24962 24964
mp 24932 24958 24965
= 7 22773
imp 24967 89
all 24968
imp 24969 89
= 422 168
imp 24971 89
all 24972
imp 24973 89
imp 186 7637
imp 24974 24975
spec 16060 193 16061
spec 24976 22801 24977
mp 173 24978 2988
= 193 22801
imp 22800 186
spec 110 193 2988
spec 24981 22801 24982
subst 22804 22801 231 22803 22817
subst 22800 231 22801 24984 22819
mp 24980 24983 24985
mp 24970 24979 24986
mp 24928 24966 24987
mp 24915 24924 24988
intro 24989
gen 24990
gen 24991
mp 702 24910 24992
intro 24993
= 13911 781
imp 24995 89
all 24996
imp 24997 89
* 112 64
= 24999 69
spec 24996 64 2988
* 127 10762
= 25002 1
* 687 5
* 21123 17
= 25005 14175
refl 25004
law 25007
subst 25006 687 17 2988 25008
= 1 25005
spec 13896 1 13897
spec 21158 5 25011
subst 25010 25004 24999 25012 25008
subst 25003 25004 69 25009 25013
mp 25000 25001 25014
intro 25015
mp 24998 2988 25016
intro 25017
gen 25018
mp 690 2988 25019
intro 25020
dne 25021
intro 25022
gen 25023
gen 25024
gen 25025
mp 699 24994 25026
intro 25027
+ 22338 1
= 25029 69
imp 25030 89
all 25031
imp 25032 89
= 231 22338
imp 25034 89
all 25035
imp 25036 89
= 25029 5
imp 25038 89
all 25039
imp 25040 89
imp 25041 678
imp 25037 25042
spec 24667 22338 24668
spec 25043 59 25044
= 51 22338
= 51 1
imp 25047 678
spec 110 51 2988
spec 25048 22338 25049
= 1 22338
refl 22338
law 25052
subst 25051 22338 51 22353 25053
mp 25046 25050 25054
mp 25037 25045 25055
= 25029 148
imp 25057 89
all 25058
imp 25059 89
imp 678 25060
imp 910 25061
= 19891 21123
imp 25063 89
all 25064
imp 25065 89
imp 108 25066
imp 792 25067
all 25068
spec 19906 5 19907
spec 25069 51 25070
spec 25062 1 25071
mp 674 25072 2988
mp 678 25073 2988
mp 25033 25056 25074
intro 25075
intro 25076
gen 25077
gen 25078
mp 686 25028 25079
intro 25080
= 51 294
imp 25082 89
all 25083
imp 25084 89
imp 25085 89
imp 293 25086
imp 25087 89
= 51 314
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
imp 312 25093
imp 25094 89
= 51 333
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
imp 331 25100
imp 25101 89
imp 25095 25102
imp 655 25103
all 25104
all 25105
imp 25088 89
imp 25106 25107
imp 25108 89
imp 25109 89
imp 25088 25110
imp 25111 89
imp 25112 89
all 25113
imp 25114 89
spec 668 51 2988
s 22338
= 289 25117
imp 25118 89
all 25119
imp 25120 89
* 1 25117
+ 25122 51
= 51 25123
imp 25124 89
all 25125
imp 25126 89
imp 25127 89
imp 25121 25128
imp 25129 89
* 168 51
s 25131
= 7 25132
imp 25133 89
all 25134
imp 25135 89
* 1 25132
+ 25137 5
= 51 25138
imp 25139 89
all 25140
imp 25141 89
imp 25142 89
imp 25136 25143
imp 25144 89
* 325 51
s 25146
= 324 25147
imp 25148 89
all 25149
imp 25150 89
* 1 25147
+ 25152 322
= 51 25153
imp 25154 89
all 25155
imp 25156 89
imp 25157 89
imp 25151 25158
imp 25159 89
imp 25145 25160
imp 655 25161
all 25162
all 25163
imp 25130 89
imp 25164 25165
imp 25166 89
imp 25167 89
imp 25130 25168
imp 25169 89
spec 25113 51 2988
+ 288 0
= 25172 25117
spec 25119 0 2988
= 25172 1
+ 51 51
= 1 25117
= 25117 1
= 1 25176
= 25176 1
+ 51 0
s 25181
= 25182 193
refl 25182
law 25184
subst 25183 25181 51 10178 25185
addS 51 0
law 25187
subst 25180 25182 288 25186 25188
refl 25176
law 25190
subst 25179 25176 288 25189 25191
= 25117 193
refl 25117
law 25194
subst 25193 22338 51 22353 25195
subst 25178 288 25176 25192 25196
subst 25177 25117 25176 25197 25195
+ 25176 0
add0 25176
law 25200
= 25172 7605
refl 25172
law 25203
subst 25202 288 25176 25192 25204
subst 25175 25199 25176 25201 25205
subst 25175 25176 25117 25198 25206
mp 25173 25174 25207
intro 25208
mp 25121 2988 25209
* 0 25117
+ 25211 51
= 51 25212
spec 25125 0 2988
= 1 25212
= 25212 1
+ 0 51
spec 3 51 2988
= 25212 22801
= 25211 1
* 0 25176
spec 49 25176 2988
= 25211 48
refl 25211
law 25224
subst 25223 25117 25176 25197 25225
subst 25220 25221 0 25222 25226
refl 25212
law 25228
subst 25219 25211 0 25227 25229
subst 25216 25217 51 25218 25230
subst 25215 25212 51 25231 25229
mp 25213 25214 25232
intro 25233
mp 25127 25210 25234
intro 25235
mp 25130 2988 25236
mp 25164 2988 18450
mp 25130 25238 25236
intro 25239
mp 25167 25237 25240
intro 25241
mp 25170 25171 25242
intro 25243
mp 25115 25116 25244
intro 25245
mp 670 25081 25246
intro 25247
mp 546 2988 7423
spec 16060 1 16061
spec 7639 5 25250
mp 186 25251 2988
mp 204 25252 2988
mp 10316 18436 25253
intro 25254
dne 25255
intro 25256
mp 645 25249 25257
intro 25258
intro 25259
gen 25260
gen 25261
mp 651 25248 25262
intro 25263
imp 7491 494
imp 25265 89
imp 25266 89
all 25267
imp 25268 89
imp 25269 7504
imp 25270 89
imp 25271 89
imp 7460 25272
imp 25273 89
imp 25274 89
all 25275
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
imp 255 25280
all 25281
imp 25282 89
imp 7453 25283
imp 25284 89
imp 25285 89
imp 7453 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
spec 541 0 2988
imp 2301 7573
imp 25293 89
imp 25294 89
imp 7557 25295
imp 25296 89
imp 25297 89
all 25298
imp 25299 89
imp 25300 89
all 25301
imp 25302 89
imp 255 25303
all 25304
imp 25305 89
imp 7542 25306
imp 25307 89
imp 25308 89
imp 7542 25309
imp 25310 89
spec 25289 0 2988
mp 25305 7630 7651
intro 25313
mp 25308 7630 25314
intro 25315
mp 25311 25312 25316
intro 25317
mp 25291 25292 25318
intro 25319
gen 25320
mp 544 25264 25321
intro 25322
imp 97 235
spec 175 0 2988
spec 25324 1 25325
mp 97 25326 7645
gen 25327
mp 236 25323 25328
intro 25329
imp 117 89
= 221 220
* 112 193
= 220 25333
imp 25334 9311
imp 1878 25335
= 25333 221
= 112 5
imp 25337 25338
imp 19831 25339
all 25340
spec 226 5 2988
spec 25341 17 25342
spec 25336 1 25343
imp 24694 796
spec 206 17 2988
spec 25345 5 25346
mp 25331 25347 2988
mp 807 25344 25348
* 112 6
= 1 25350
refl 220
law 25352
subst 25351 220 221 2988 25353
mp 25332 25349 25354
subst 9931 5 17 25355 10160
mp 37 2988 25356
intro 25357
= 25333 220
imp 25359 3130
imp 132 25360
* 127 193
= 25362 221
= 127 5
imp 25363 25364
imp 18193 25365
all 25366
spec 226 17 2988
spec 25367 5 25368
spec 25361 1 25369
mp 117 25370 2988
mp 222 25371 2988
mp 37 2988 25372
intro 25373
mp 25331 25358 25374
intro 25375
dne 25376
intro 25377
gen 25378
gen 25379
gen 25380
mp 230 25330 25381
intro 25382
= 23995 0
= 127 128
= 1 10427
refl 10358
law 25387
subst 25386 10358 112 21263 25388
subst 25385 0 1 4767 25389
subst 3192 113 17 2988 25390
intro 25391
= 24565 0
= 14164 0
imp 25394 191
spec 218 64 2988
spec 25395 1 25396
+ 10762 5
= 25398 1
= 1 24703
mulS 1 5
law 25401
refl 23995
law 25403
subst 25400 23995 24565 25402 25404
subst 25399 23995 0 2988 25405
mp 25393 25397 25406
mp 191 25392 25407
intro 25408
+ 25350 23995
+ 25350 0
= 25410 25411
+ 1 24703
= 25413 7605
= 24703 0
imp 25414 25415
+ 1 24708
= 25417 13
= 24708 5
imp 25418 25419
all 25420
spec 46 23995 2988
spec 25421 0 25422
spec 25416 25350 25423
* 127 168
+ 25425 24703
= 25426 1
* 113 6
* 12908 168
= 25429 1
* 17 6
* 112 168
= 25432 1
+ 25425 0
= 1 25434
add0 25350
law 25436
refl 25411
law 25438
subst 25435 25411 25350 25437 25439
= 1 25425
refl 25350
law 25442
subst 25441 25350 25431 2988 25443
subst 25433 25350 25411 25440 25444
* 1 168
= 25429 25446
refl 25428
law 25448
subst 25447 113 17 2988 25449
subst 25430 25431 25411 25445 25450
+ 13398 112
+ 64 25452
+ 1 25453
= 1 25429
* 18203 12475
+ 5 127
* 25457 22757
= 25458 1
+ 1 64
+ 25460 25452
+ 23031 1
+ 5 14164
= 25462 25463
spec 22 64 20289
spec 25464 25452 25465
* 1 12475
* 112 12475
+ 25467 25468
* 5 22757
* 127 22757
+ 25470 25471
= 25472 1
+ 25460 25468
+ 23031 25471
= 25475 25462
= 25471 1
+ 112 13398
spec 20714 13398 20715
+ 21112 148
* 127 51
+ 25481 146
= 25482 1
+ 112 148
+ 127 146
= 25485 128
refl 25484
law 25487
subst 25486 148 13398 21633 25488
= 25482 23339
spec 53 112 2988
refl 25480
law 25492
subst 25490 21112 112 25491 25493
subst 25483 25484 25478 25489 25494
* 127 231
+ 25481 13911
= 25496 25497
spec 23109 51 23110
spec 25498 5 25499
subst 25477 25480 25478 25495 25500
subst 25477 25478 25452 25479 25501
refl 25474
law 25503
subst 25476 25468 25452 25502 25504
+ 1 25471
= 25472 25506
= 25470 1
+ 52 64
+ 10594 10762
+ 1 10762
= 25510 25511
refl 25509
law 25513
subst 25512 52 1 10597 25514
spec 20402 5 20403
subst 25508 25509 25460 25515 25516
refl 25469
law 25518
subst 25507 25467 25460 25517 25519
subst 25473 25474 25461 25505 25520
* 25457 1
+ 59 13911
= 25522 25523
spec 79 112 20413
spec 25524 12475 25525
subst 25459 25469 25461 25521 25526
subst 25459 25461 25454 25466 25527
* 18203 6
* 25457 168
= 25530 25522
refl 25529
law 25532
subst 25531 6 12475 22790 25533
spec 20714 1 20715
subst 25447 113 18203 25535 25449
subst 25430 25529 25456 25534 25536
subst 25430 25456 25454 25528 25537
subst 25455 25428 25454 25538 25449
+ 25452 25460
+ 13444 127
+ 25541 23031
= 25542 1
+ 64 112
+ 1 25544
+ 13398 25545
+ 10762 127
+ 5 25547
+ 13444 25548
= 25549 1
+ 13398 25544
+ 1 25551
+ 13444 25547
+ 5 25553
= 25554 8
+ 13444 14164
+ 10762 22216
= 25556 25557
spec 23231 64 23232
spec 25558 112 25559
refl 25552
law 25561
subst 25555 25551 25453 25560 25562
spec 23231 1 23232
spec 22218 25544 25564
subst 25550 25552 25454 25563 25565
+ 112 25460
+ 13398 25567
+ 127 23031
+ 13444 25569
= 25570 22216
= 25569 1
+ 112 64
+ 1 25573
+ 127 10762
+ 5 25575
= 25576 8
spec 20714 64 20715
refl 25574
law 25579
subst 25577 25573 25544 25578 25580
spec 20735 64 20736
subst 25572 25574 25545 25581 25582
refl 25568
law 25584
subst 25571 25567 25545 25583 25585
+ 25541 1
+ 13444 128
= 25587 25588
+ 13400 5
+ 25590 1
= 25591 23227
all 25592
spec 23 13398 2988
spec 25593 112 25594
spec 25589 25460 25595
subst 25543 25568 25546 25586 25596
subst 25543 25546 25454 25566 25597
+ 25452 23995
+ 25541 24703
= 25600 25587
= 24703 1
= 24703 59
subst 25603 6 12475 22790 25404
subst 25602 25467 25460 25517 25604
refl 25599
law 25606
subst 25601 23995 25460 25605 25607
= 25426 25413
= 25425 1
= 25425 13911
subst 25611 6 12475 22790 25443
subst 25610 25468 25452 25502 25612
refl 25410
law 25614
subst 25609 25350 25452 25613 25615
subst 25427 25599 25540 25608 25616
subst 25427 25540 25454 25598 25617
subst 25427 25454 25428 25539 25618
subst 25427 25428 25411 25451 25619
mp 25412 25424 25620
mp 25384 25409 25621
mp 3130 2988 25622
intro 25623
gen 25624
mp 116 2988 25625
intro 25626
dne 25627
intro 25628
intro 25629
gen 25630
gen 25631
gen 25632
mp 227 25383 25633
intro 25634
+ 5 193
= 25636 0
= 193 0
imp 25637 25638
imp 217 25639
all 25640
= 7605 0
imp 25642 545
ind 217
mp 25643 25644 7423
= 9 0
nz 8
law 25647
= 500 1
+ 17 6
= 1 25650
addS 5 1
law 25652
refl 25636
law 25654
subst 25651 25636 9 25653 25655
subst 25649 25636 0 2988 25656
mp 25646 25648 25657
intro 25658
dne 25659
intro 25660
intro 25661
gen 25662
mp 25641 25645 25663
gen 25664
mp 219 25635 25665
intro 25666
spec 17396 1 17397
mp 108 25668 2988
mp 187 25669 2988
mp 186 25251 25670
mp 204 25671 2988
mp 10316 18436 25672
intro 25673
dne 25674
intro 25675
intro 25676
gen 25677
gen 25678
mp 215 25667 25679
intro 25680
spec 1871 1 2988
= 9409 1
= 1 133
refl 135
law 25685
subst 25684 135 17 2988 25686
subst 3194 17 135 25687 4246
= 9409 128
+ 51 18203
+ 112 193
+ 127 6
= 1 25692
= 25692 1
+ 112 231
+ 127 12475
= 25696 1
+ 51 113
+ 51 12908
= 25699 231
refl 25698
law 25701
subst 25700 113 18203 25535 25702
+ 127 231
+ 51 128
= 25704 25705
spec 20726 51 20727
spec 25706 1 25707
subst 25697 25698 25690 25703 25708
= 25692 128
refl 25691
law 25711
subst 25710 193 231 22819 25712
subst 25694 25695 25690 25709 25713
subst 25693 25691 25690 25714 25712
+ 21067 1
+ 20475 5
= 25717 1
+ 20475 1
= 25719 25705
spec 12479 112 12480
spec 25720 1 25721
subst 25718 25698 25690 25703 25722
= 9409 13
refl 422
law 25725
subst 25724 256 21067 21273 25726
subst 25683 25716 25690 25723 25727
subst 25683 25690 25691 25715 25728
subst 25689 193 5 23549 25729
subst 25683 135 17 25688 25730
mp 1836 25682 25731
intro 25732
mp 1873 2988 25733
intro 25734
gen 25735
mp 196 8500 25736
intro 25737
dne 25738
mp 1839 2988 25739
intro 25740
= 112 113
= 1 10358
refl 10350
law 25744
subst 25743 10350 17 5191 25745
subst 25742 0 1 4767 25746
subst 9313 25 5 2988 25747
mp 37 2988 25748
intro 25749
dne 25750
mp 1839 2988 25751
intro 25752
mp 192 25741 25753
intro 25754
dne 25755
mp 1839 2988 25756
intro 25757
gen 25758
mp 107 2988 25759
intro 25760
dne 25761
intro 25762
intro 25763
gen 25764
gen 25765
mp 211 25681 25766
intro 25767
imp 1463 9224
all 25769
imp 206 25770
all 25771
imp 97 89
imp 25773 8423
all 25774
ind 206
mp 97 2988 7645
intro 25777
dne 25778
intro 25779
gen 25780
mp 25775 25776 25781
spec 175 1 2988
spec 174 17 25783
spec 25345 1 2988
= 385 6
imp 25786 89
all 25787
imp 25788 89
imp 1047 25789
spec 175 17 2988
spec 25790 1 25791
mp 121 25792 2988
subst 6697 193 5 23549 25793
mp 1839 2988 25794
intro 25795
mp 721 25785 25796
mp 713 25784 25797
subst 24690 193 5 23549 25798
mp 8323 2988 25799
intro 25800
gen 25801
mp 196 8500 25802
intro 25803
dne 25804
mp 9224 2988 25805
intro 25806
spec 97 6 2988
subst 9271 0 1 4767 25808
mp 9224 2988 25809
intro 25810
mp 192 25807 25811
intro 25812
dne 25813
intro 25814
gen 25815
intro 25816
gen 25817
mp 25772 25782 25818
mp 207 25768 25819
intro 25820
imp 25638 89
= 6 193
imp 25823 89
all 25824
imp 25825 89
imp 25822 25826
imp 198 25827
all 25828
imp 545 89
= 0 193
imp 25831 89
all 25832
imp 25833 89
imp 25830 25834
ind 198
mp 545 2988 7422
intro 25837
dne 25838
intro 25839
mp 25835 25836 25840
= 193 193
spec 25824 1 2988
refl 193
law 25844
mp 25842 25843 25845
intro 25846
intro 25847
intro 25848
gen 25849
mp 25829 25841 25850
mp 199 25821 25851
intro 25852
spec 110 1 2988
spec 109 5 25854
subst 9931 5 1 2988 10160
mp 4764 25855 25856
mp 204 25252 25857
mp 10316 18436 25858
intro 25859
intro 25860
gen 25861
gen 25862
mp 190 25853 25863
intro 25864
nz 1
law 25866
= 25636 10348
+ 1 6
= 25869 7605
= 6 0
imp 25870 25871
+ 1 168
= 25873 13
= 168 5
imp 25874 25875
all 25876
spec 46 193 2988
spec 25877 0 25878
spec 25872 5 25879
= 25650 1
= 1 10350
refl 10348
law 25883
subst 25882 10348 5 4769 25884
subst 22756 5 10348 25885 2988
+ 17 12475
= 25887 1
+ 17 231
= 25889 22766
spec 20569 51 20570
spec 25890 1 25891
subst 25888 12477 22753 22764 25892
= 25650 25
subst 25894 193 231 22819 25655
subst 25881 21727 22753 25893 25895
subst 25881 22753 7 22795 25896
subst 25881 7 10348 25886 25897
mp 25868 25880 25898
mp 25638 25867 25899
mp 89 2988 25900
intro 25901
gen 25902
mp 179 2988 25903
intro 25904
dne 25905
intro 25906
gen 25907
mp 182 25865 25908
intro 25909
spec 24972 1 2988
+ 256 5
= 25912 193
= 1 135
refl 25
law 25915
subst 25914 25 5 2988 25916
subst 9931 5 25 25917 10160
= 25912 1
+ 51 42
s 25
= 1 6580
= 6580 1
+ 42 51
+ 5 112
+ 25925 51
= 25926 1
+ 1 22757
spec 21728 17 21730
+ 1 22775
+ 5 21256
= 25931 8
refl 25930
law 25933
subst 25932 22775 22757 23174 25934
+ 25925 1
= 25936 20567
spec 22 17 20289
spec 25937 51 25938
subst 25927 25930 25928 25935 25939
subst 25927 25928 25920 25929 25940
s 42
= 1 25926
+ 42 0
s 25944
+ 25925 0
s 25946
= 25947 193
add0 42
law 25949
refl 25945
law 25951
subst 25948 25944 42 25950 25952
addS 42 0
law 25954
subst 25927 25945 25942 25953 25955
refl 25924
law 25957
subst 25943 25924 25942 25956 25958
= 6580 193
spec 18204 1 18205
refl 25921
law 25962
subst 25960 25 42 25961 25963
subst 25923 25942 25924 25959 25964
subst 25923 25924 25920 25941 25965
subst 25922 25921 25920 25966 25963
+ 21067 5
= 25968 1
+ 51 135
= 25970 231
refl 22766
law 25972
subst 25971 25 42 25961 25973
= 25716 25698
spec 12479 17 12480
spec 25975 1 25976
subst 25969 22766 25920 25974 25977
= 25912 13
refl 169
law 25980
subst 25979 168 22757 23187 25981
subst 25919 22765 25920 25978 25982
subst 25919 25920 25921 25967 25983
subst 25913 25 5 25918 25984
mp 170 25911 25985
intro 25986
mp 24974 2988 25987
intro 25988
gen 25989
mp 107 2988 25990
intro 25991
dne 25992
intro 25993
gen 25994
gen 25995
mp 176 25910 25996
intro 25997
spec 130 1 2988
+ 113 5
= 26000 18
= 12909 113
= 12908 112
imp 26002 26003
= 17899 8
= 17898 5
imp 26005 26006
all 26007
spec 40 113 2988
spec 26008 17 26009
spec 26004 5 26010
+ 12908 17
= 26012 1
+ 1 25925
+ 133 5
= 1 26015
= 26015 1
+ 17 127
+ 26018 5
= 26019 1
+ 5 18203
spec 32 112 20585
+ 17 12908
= 26023 25
refl 20567
law 26025
subst 26024 113 18203 25535 26026
+ 26018 1
+ 17 128
= 26028 26029
spec 20248 112 20249
spec 26030 1 26031
subst 26020 20567 26021 26027 26032
subst 26020 26021 26014 26022 26033
= 26015 13
spec 20714 5 20715
refl 159
law 26037
subst 26035 135 25925 26036 26038
subst 26017 25936 26014 26034 26039
subst 26016 159 26014 26040 26038
+ 18203 5
+ 25457 17
= 26043 1
+ 1 135
+ 5 133
= 26046 8
refl 26045
law 26048
subst 26047 135 25925 26036 26049
+ 25457 1
= 26051 20734
spec 22 112 20289
spec 26052 5 26053
subst 26044 26045 26014 26050 26054
= 26012 42
refl 26000
law 26057
subst 26056 113 18203 25535 26058
subst 26013 26042 26014 26055 26059
subst 26013 26014 159 26041 26060
subst 26013 159 18 2988 26061
mp 26001 26011 26062
mp 114 25999 26063
intro 26064
mp 132 2988 26065
intro 26066
gen 26067
mp 162 2988 26068
intro 26069
dne 26070
intro 26071
gen 26072
gen 26073
gen 26074
mp 167 25998 26075
intro 26076
+ 13900 1
= 26078 146
imp 26079 89
all 26080
imp 26081 89
+ 13902 1
= 26083 13900
imp 26084 89
all 26085
imp 26086 89
+ 13398 13911
+ 13900 26088
= 26089 146
spec 26085 26088 2988
+ 13444 64
+ 13902 26092
= 26093 10796
= 1 20146
refl 892
law 26096
subst 26095 892 127 2988 26097
subst 15434 127 892 26098 15573
* 20146 5
+ 13444 26100
+ 13902 26101
* 20146 1
= 26102 26103
= 1 12908
refl 113
law 26106
subst 26105 113 17 2988 26107
subst 3194 17 113 26108 4246
= 26102 1
+ 13398 13400
+ 13940 26111
+ 64 26112
* 892 113
* 20146 12908
= 1 26115
= 26115 1
+ 5 263
* 26118 18203
+ 17 423
* 26120 25457
= 26121 1
+ 64 13398
+ 13940 13400
+ 26123 26124
+ 10762 13444
+ 11519 13417
+ 26126 26127
= 26128 1
+ 13398 26124
+ 64 26130
+ 13444 26127
+ 10762 26132
= 26133 14164
+ 13444 20220
+ 11519 22216
= 26135 26136
spec 23231 13940 23232
spec 26137 13400 26138
refl 26131
law 26140
subst 26134 26130 26112 26139 26141
+ 26126 1
= 26143 25557
spec 15077 13398 15078
spec 26144 26124 26145
subst 26129 26131 26113 26142 26146
* 5 18203
* 263 18203
+ 26148 26149
* 17 25457
* 423 25457
+ 26151 26152
= 26153 1
+ 26123 26149
+ 26126 26152
= 26156 26143
= 26152 1
+ 13948 13900
+ 11527 13902
= 26160 1
+ 13940 13900
+ 11519 13902
= 26163 20220
refl 26162
law 26165
subst 26164 13900 13400 13905 26166
+ 1 13902
= 26160 26168
refl 26159
law 26170
subst 26169 13948 13940 13953 26171
subst 26161 26162 26124 26167 26172
* 423 8
+ 11527 10746
= 26174 26175
spec 14028 1 14029
spec 26176 112 26177
subst 26158 26159 26124 26173 26178
refl 26155
law 26180
subst 26157 26149 26124 26179 26181
+ 1 26152
= 26153 26183
= 26151 1
+ 59 13398
+ 69 13444
= 26187 23053
refl 26186
law 26189
subst 26188 59 64 14178 26190
spec 72 112 14598
subst 26185 26186 26123 26191 26192
refl 26150
law 26194
subst 26184 26148 26123 26193 26195
subst 26154 26155 26125 26182 26196
* 26120 1
+ 70 10746
= 26198 26199
spec 14212 263 14213
spec 26200 18203 26201
subst 26122 26150 26125 26197 26202
subst 26122 26125 26113 26147 26203
* 26118 113
* 26120 12908
= 26206 26198
refl 26205
law 26208
subst 26207 113 18203 25535 26209
* 1 12908
= 26115 26211
spec 12580 5 12581
refl 26114
law 26214
subst 26212 892 26118 26213 26215
subst 26117 26205 26119 26210 26216
subst 26117 26119 26113 26204 26217
subst 26116 26114 26113 26218 26215
+ 13940 13398
+ 64 26220
+ 13400 26221
+ 11519 13444
+ 10762 26223
+ 13417 26224
= 26225 1
+ 13400 26220
+ 64 26227
+ 13417 26223
+ 10762 26229
= 26230 14164
= 26229 1
+ 13400 13398
+ 13940 26233
+ 13417 13444
+ 11519 26235
= 26236 20220
+ 13417 1
+ 1 13417
= 26238 26239
spec 15 13400 2988
spec 26240 13398 26241
refl 26234
law 26243
subst 26237 26233 26111 26242 26244
+ 13417 20220
+ 11519 26238
= 26246 26247
+ 13438 8
+ 13438 1
+ 5 26250
= 26249 26251
all 26252
spec 34 13400 2988
spec 26253 13940 26254
spec 26248 13398 26255
subst 26232 26234 26112 26245 26256
refl 26228
law 26258
subst 26231 26227 26112 26257 26259
+ 13417 14164
+ 10762 26238
= 26261 26262
spec 26253 64 26254
spec 26263 26220 26264
subst 26226 26228 26113 26260 26265
* 892 1
+ 13398 26267
+ 13400 26268
+ 13417 26101
= 26270 26238
= 26101 1
+ 64 13940
+ 13398 26273
+ 10762 11519
+ 13444 26275
= 26276 1
+ 13398 13940
+ 64 26278
+ 13444 11519
+ 10762 26280
= 26281 14164
spec 23054 13940 23055
refl 26279
law 26284
subst 26282 26278 26220 26283 26285
spec 25558 13940 25559
subst 26277 26279 26221 26286 26287
= 26101 22216
= 26100 1
* 26118 1
* 26120 5
= 26292 1
+ 59 13948
+ 69 11527
= 26295 1
+ 64 13948
+ 10762 11527
= 26298 14164
refl 26297
law 26300
subst 26299 13948 13940 13953 26301
= 26295 14612
refl 26294
law 26304
subst 26303 59 64 14178 26305
subst 26296 26297 26273 26302 26306
spec 26200 1 26201
subst 26293 26294 26273 26307 26308
= 26100 64
refl 26267
law 26311
subst 26310 892 26118 26213 26312
subst 26290 26291 26273 26309 26313
refl 26268
law 26315
subst 26289 26267 26273 26314 26316
subst 26272 26274 26221 26288 26317
refl 26269
law 26319
subst 26271 26268 26221 26318 26320
+ 1 26101
= 26102 26322
+ 13900 26268
refl 26324
law 26325
subst 26323 13900 13400 13905 26326
subst 26110 26269 26222 26321 26327
subst 26110 26222 26113 26266 26328
subst 26110 26113 26114 26219 26329
subst 26104 113 17 26109 26330
subst 26094 892 127 26099 26331
mp 26090 26091 26332
intro 26333
mp 26087 2988 26334
intro 26335
gen 26336
mp 116 2988 26337
intro 26338
dne 26339
mp 26082 2988 26340
intro 26341
gen 26342
mp 131 2988 26343
intro 26344
dne 26345
intro 26346
intro 26347
gen 26348
gen 26349
gen 26350
gen 26351
mp 158 26077 26352
intro 26353
+ 1227 1
= 26355 133
imp 26356 89
all 26357
imp 26358 89
+ 8885 1
= 26360 1227
imp 26361 89
all 26362
imp 26363 89
+ 1227 8
= 26365 133
spec 26362 8 2988
+ 8885 18
= 26368 18203
+ 20146 1
= 26368 26370
= 26368 1
+ 112 263
+ 5 26373
+ 1 26374
+ 892 113
+ 20146 12908
= 1 26377
= 26377 1
+ 26118 18203
+ 26120 25457
= 26381 1
+ 1 26373
+ 5 26383
spec 32 26373 20585
+ 263 18203
+ 5 26386
+ 423 25457
+ 17 26388
= 26389 25
= 26388 1
+ 1 1227
+ 5 8885
= 26393 8
spec 12580 112 12581
refl 26392
law 26396
subst 26394 1227 26373 26395 26397
+ 423 8
+ 5 1295
= 26399 26400
spec 12441 1 12442
spec 26401 112 26402
subst 26391 26392 26383 26398 26403
refl 26387
law 26405
subst 26390 26386 26383 26404 26406
+ 26120 1
+ 17 1295
= 26408 26409
spec 20248 263 20249
spec 26410 18203 26411
subst 26382 26387 26384 26407 26412
subst 26382 26384 26375 26385 26413
+ 26118 113
+ 26120 12908
= 26416 26408
refl 26415
law 26418
subst 26417 113 18203 25535 26419
+ 1 12908
= 26377 26421
refl 26376
law 26423
subst 26422 892 26118 26213 26424
subst 26379 26415 26380 26420 26425
subst 26379 26380 26375 26414 26426
subst 26378 26376 26375 26427 26424
+ 26373 13
+ 127 423
+ 26430 20298
= 26431 1
+ 1 26118
+ 112 26433
+ 5 26120
+ 127 26435
= 26436 1
+ 112 26118
+ 1 26438
+ 127 26120
+ 5 26440
= 26441 8
+ 127 25
= 26443 26029
spec 20726 5 20727
spec 26444 263 26445
refl 26439
law 26447
subst 26442 26438 26374 26446 26448
spec 20735 26118 20736
subst 26437 26439 26375 26449 26450
+ 263 13
+ 112 26452
+ 423 20298
+ 127 26454
= 26455 128
= 26454 1
+ 1 892
+ 5 20146
= 26459 8
refl 26458
law 26461
subst 26460 892 26118 26213 26462
spec 26401 5 26402
subst 26457 26458 26433 26463 26464
refl 26453
law 26466
subst 26456 26452 26433 26465 26467
+ 26430 1
+ 127 1295
= 26469 26470
+ 892 1
= 26472 20723
all 26473
spec 23 112 2988
spec 26474 263 26475
spec 26471 13 26476
subst 26432 26453 26434 26468 26477
subst 26432 26434 26375 26451 26478
+ 26373 8
+ 26430 18
= 26481 26469
refl 26480
law 26483
subst 26482 8 13 4250 26484
+ 1 18
= 26368 26486
refl 26365
law 26488
subst 26487 1227 26373 26395 26489
subst 26372 26480 26429 26485 26490
subst 26372 26429 26375 26479 26491
subst 26372 26375 26376 26428 26492
subst 26371 113 17 26109 26493
subst 26369 892 127 26099 26494
mp 26366 26367 26495
intro 26496
mp 26364 2988 26497
intro 26498
gen 26499
mp 116 2988 26500
intro 26501
dne 26502
mp 26359 2988 26503
intro 26504
gen 26505
mp 131 2988 26506
intro 26507
dne 26508
intro 26509
intro 26510
gen 26511
gen 26512
gen 26513
gen 26514
mp 145 26354 26515
intro 26516
= 12910 17
spec 24887 8 2988
+ 263 18
= 26520 1
= 26520 13
= 1 17898
subst 26523 12908 112 2988 18027
subst 8777 112 12908 26524 8779
+ 1 25457
+ 17898 5
= 1 26527
= 26527 1
+ 18200 5
= 26530 1
+ 5 15549
spec 32 127 20585
+ 17 892
= 26534 25
spec 15057 1 15058
refl 20734
law 26537
subst 26535 128 15549 26536 26538
+ 18200 1
+ 17 5781
= 26540 26541
spec 20248 127 20249
spec 26542 1 26543
subst 26531 20734 26532 26539 26544
subst 26531 26532 26526 26533 26545
= 26527 13
spec 15057 5 15058
refl 12909
law 26549
subst 26547 12908 25457 26548 26550
subst 26529 26051 26526 26546 26551
subst 26528 12909 26526 26552 26550
+ 127 13
+ 263 20298
= 26555 1
+ 5 17898
= 26557 8
refl 26421
law 26559
subst 26558 12908 25457 26548 26560
all 26401
spec 34 127 2988
spec 26562 1 26563
spec 20725 5 26564
subst 26556 26421 26526 26561 26565
= 26520 5781
refl 12910
law 26568
subst 26567 8 13 4250 26569
subst 26521 26554 26526 26566 26570
subst 26521 26526 12909 26553 26571
subst 26522 12908 112 26525 26572
subst 26521 113 17 26109 26573
mp 26518 26519 26574
intro 26575
mp 24889 2988 26576
intro 26577
gen 26578
mp 116 2988 26579
intro 26580
dne 26581
mp 19831 2988 26582
intro 26583
gen 26584
mp 116 2988 26585
intro 26586
dne 26587
intro 26588
intro 26589
gen 26590
gen 26591
gen 26592
mp 126 26517 26593
intro 26594
= 10348 1
spec 106 0 2988
= 10350 1
subst 26598 5 1 2988 4769
mp 26596 26597 26599
intro 26600
intro 26601
gen 26602
gen 26603
mp 111 26595 26604
intro 26605
= 22801 193
spec 100 51 2988
= 1 6
subst 26609 193 231 22819 25845
subst 22805 231 193 26610 22803
mp 26607 26608 26611
intro 26612
gen 26613
mp 103 26606 26614
intro 26615
spec 95 1 2988
spec 3 1 2988
mp 3 26617 26618
intro 26619
gen 26620
mp 98 26616 26621
intro 26622
= 7605 1
spec 90 0 2988
mp 26624 26625 22809
intro 26626
gen 26627
mp 93 26623 26628
intro 26629
* 69 193
* 17 221
= 26631 26632
imp 84 26633
all 26634
* 1 0
* 5 26636
= 619 26637
ind 84
* 69 0
= 26640 1
* 5 0
* 17 0
= 26643 70
= 1 26642
mul0 1
law 26646
refl 26636
law 26648
subst 26645 26636 0 26647 26649
refl 26642
law 26651
subst 26644 0 26636 26650 26652
= 1 26643
mul0 5
law 26655
subst 26654 26642 0 26656 26652
subst 7398 26642 26637 26653 26657
mul0 59
law 26659
subst 26641 0 26637 26658 26660
mp 26638 26639 26661
* 781 6
= 26663 1
+ 82 69
* 781 5
+ 26666 781
= 26667 1
+ 83 69
+ 23472 781
= 26670 1
+ 59 5
* 17 26672
+ 69 17
* 112 26674
= 26675 687
= 1 25431
mulS 5 1
law 26678
refl 221
law 26680
subst 26677 221 26672 26679 26681
refl 26673
law 26683
subst 26676 26672 221 26682 26684
= 1 26675
+ 69 1
* 112 26687
+ 23472 687
= 26688 26689
spec 21126 59 21127
spec 26690 5 26691
subst 26686 26673 26669 26692 26684
subst 26671 26673 26632 26685 26693
= 26667 22562
refl 26665
law 26696
subst 26695 82 83 2988 26697
subst 26668 26669 26632 26694 26698
mulS 69 1
law 26700
subst 26664 26665 26632 26699 26701
intro 26702
gen 26703
mp 26635 26662 26704
gen 26705
gen 26706
mp 87 26630 26707
intro 26708
* 6120 5
= 26710 1
* 1 18
* 5 6120
= 26713 1
+ 14175 64
+ 13398 10762
= 26716 1
+ 70 64
+ 148 10762
+ 148 1
= 26719 26720
spec 66 1 2988
spec 65 5 26722
refl 26718
law 26724
subst 26721 64 59 26723 26725
= 26716 25511
spec 65 17 26722
refl 26715
law 26729
subst 26727 14175 70 26728 26730
subst 26717 26718 77 26726 26731
* 5 113
+ 13398 59
= 26733 26734
spec 73 17 20388
spec 26735 5 26736
subst 26714 26715 77 26732 26737
* 6120 1
* 1 6120
= 26739 26740
spec 66 18 2988
spec 26741 1 26742
subst 26711 26712 77 26738 26743
gen 26744
gen 26745
gen 26746
mp 81 26709 26747
intro 26748
* 17 25636
+ 69 220
= 26750 26751
imp 72 26752
all 26753
* 5 7605
+ 59 26642
= 26755 26756
ind 72
* 17 10348
= 26759 1
= 69 1
+ 59 0
+ 69 0
= 26763 26687
refl 26762
law 26765
subst 26764 0 26642 26657 26766
= 1 26763
add0 59
law 26769
subst 26768 26762 59 26770 26766
subst 26761 26762 26756 26767 26771
= 26759 70
refl 26755
law 26774
subst 26773 7605 1 22809 26775
subst 26760 59 26756 26772 26776
mp 26757 26758 26777
* 112 25650
= 26779 1
* 17 9
* 112 500
= 26782 1
+ 68 17
* 112 18
+ 26785 112
= 26786 1
+ 71 17
+ 781 148
+ 26789 112
= 26790 1
+ 70 17
+ 69 26792
+ 148 112
+ 781 26794
+ 781 1
= 26795 26796
mulS 17 1
law 26798
subst 25351 220 26792 26799 25353
refl 26793
law 26801
subst 26797 26792 220 26800 26802
+ 26789 1
+ 781 26720
= 26804 26805
+ 15251 5
+ 26807 1
+ 15251 8
= 26808 26809
all 26810
spec 23 69 2988
spec 26811 70 26812
spec 26806 17 26813
subst 26791 26793 26751 26803 26814
= 26786 18203
refl 26784
law 26817
subst 26816 68 71 2988 26818
subst 26787 26788 26751 26815 26819
mulS 17 8
law 26821
subst 26783 26784 26751 26820 26822
= 26779 687
refl 26750
law 26825
subst 26824 25636 9 25653 26826
subst 26780 26781 26751 26823 26827
intro 26828
gen 26829
mp 26754 26778 26830
gen 26831
gen 26832
mp 75 26749 26833
intro 26834
= 221 24331
imp 65 26836
all 26837
= 26636 48
ind 65
= 26642 1
* 0 5
= 1 26842
spec 49 1 2988
refl 48
law 26845
subst 26843 48 0 26844 26846
subst 26841 0 48 26847 26647
mp 26839 26840 26848
= 25431 1
= 26674 1
+ 64 5
= 1 17412
spec 62 1 2988
spec 61 5 26854
refl 24331
law 26856
subst 26853 24331 26852 26855 26857
= 26674 42
refl 26672
law 26860
subst 26859 59 64 2988 26861
subst 26851 26852 24331 26858 26862
subst 26850 26672 24331 26863 26679
intro 26864
gen 26865
mp 26838 26849 26866
gen 26867
mp 67 26835 26868
intro 26869
* 6 193
+ 221 193
= 26871 26872
imp 61 26873
all 26874
+ 26636 0
= 24454 26876
ind 61
= 24458 1
+ 26642 0
= 1 26880
add0 26636
law 26882
refl 26876
law 26884
subst 26881 26876 26636 26883 26885
subst 7398 26636 26876 26886 26650
subst 26879 0 26876 26887 24462
mp 26877 26878 26888
* 168 6
= 26890 1
+ 322 168
= 26892 1
+ 60 6
+ 69 5
+ 26895 168
= 26896 1
+ 60 5
s 26898
+ 26895 17
s 26900
= 26901 1
+ 26672 1
s 26903
+ 26674 5
s 26905
= 26906 1
+ 26672 193
+ 26674 6
= 26909 25869
refl 26908
law 26911
subst 26910 26672 221 26682 26912
= 1 26909
addS 26672 1
law 26915
subst 26914 26908 26904 26916 26912
subst 26907 26908 26872 26913 26917
= 26901 193
+ 26895 1
+ 26687 5
= 26920 26921
+ 875 1
+ 26796 5
= 26923 26924
all 26925
spec 29 59 2988
spec 26926 1 26927
spec 26922 5 26928
refl 26899
law 26930
subst 26919 26898 26903 26929 26931
subst 26902 26904 26872 26918 26932
addS 60 5
law 26934
subst 26897 26899 26872 26933 26935
= 26892 25873
subst 26937 58 60 2988 24578
subst 26893 26894 26872 26936 26938
mulS 6 1
law 26940
subst 26891 24576 26872 26939 26941
intro 26942
gen 26943
mp 26875 26889 26944
gen 26945
mp 63 26870 26946
intro 26947
* 51 193
= 26949 193
imp 56 26950
all 26951
= 7528 0
ind 56
mp 26953 26954 7613
* 51 6
= 26956 1
+ 55 51
+ 237 51
= 26959 1
+ 55 0
s 26961
+ 237 0
s 26963
= 26964 1
s 55
= 238 193
refl 26966
law 26968
subst 26967 55 1 2988 26969
= 26964 193
add0 55
law 26972
refl 26962
law 26974
subst 26971 26961 55 26973 26975
subst 26965 26966 193 26970 26976
addS 55 0
law 26978
subst 26960 26962 193 26977 26979
mulS 51 1
law 26981
subst 26957 26958 193 26980 26982
intro 26983
gen 26984
mp 26952 26955 26985
mp 57 26948 26986
intro 26987
= 10594 1
+ 26636 1
+ 26642 5
= 26991 1
= 26991 13
refl 26990
law 26994
subst 26993 26636 0 26647 26995
subst 26992 2 1 26618 26996
mulS 1 0
law 26998
subst 26989 26990 1 26997 26999
gen 27000
mp 54 26988 27001
intro 27002
* 0 193
= 27004 0
imp 49 27005
all 27006
* 0 0
= 27008 0
ind 49
mul0 0
law 27011
mp 27009 27010 27012
* 0 6
= 27014 1
+ 48 0
+ 26842 0
= 27017 1
add0 48
law 27019
subst 27018 48 0 2988 27020
mulS 0 1
law 27022
subst 27015 27016 0 27021 27023
intro 27024
gen 27025
mp 27007 27013 27026
mp 50 27003 27027
intro 27028
= 113 25
imp 27030 3130
= 128 8
imp 27032 25364
all 27033
spec 40 17 2988
spec 27034 5 27035
spec 27031 1 27036
= 135 1
= 25925 1
spec 14 5 22802
subst 27039 13 8 27040 2988
subst 27038 42 8 27041 25961
mp 36 27037 27042
intro 27043
gen 27044
gen 27045
gen 27046
mp 47 27029 27047
intro 27048
+ 17 193
= 27050 25636
imp 27051 37
imp 38 27052
all 27053
= 10348 7605
imp 27055 104
ind 38
subst 26598 7605 1 22809 2988
subst 5401 10348 1 27058 25885
intro 27059
mp 27056 27057 27060
= 25921 9
inj 25 8
law 27063
+ 112 6
= 27065 1
subst 27066 25636 9 25653 2988
= 1 27065
addS 17 1
law 27069
refl 27050
law 27071
subst 27068 27050 25921 27070 27072
subst 25923 27050 9 27067 27073
mp 27062 27064 27074
mp 36 2988 27075
intro 27076
intro 27077
gen 27078
mp 27054 27061 27079
gen 27080
gen 27081
mp 41 27049 27082
intro 27083
+ 112 18
= 27085 1
+ 6120 5
= 27087 1
+ 20298 1
+ 17 112
+ 27090 1
= 27091 20986
spec 20248 17 20249
spec 27092 1 27093
= 27087 13
spec 18204 5 18205
refl 19
law 27097
subst 27095 18 20298 27096 27098
subst 27088 27089 31 27094 27099
= 1 27087
+ 6120 1
= 27102 20985
spec 12912 5 12913
spec 27103 1 27104
subst 27101 19 20 27105 27098
subst 27086 19 31 27100 27106
gen 27107
gen 27108
gen 27109
mp 35 27084 27110
intro 27111
+ 17 13
+ 135 17
= 1 27114
spec 12912 1 12913
spec 20247 5 27116
refl 26
law 27118
subst 27115 26 27113 27117 27119
= 27085 113
refl 20
law 27122
subst 27121 8 13 4250 27123
subst 27086 27113 26 27120 27124
subst 27088 20 26 27125 27105
gen 27126
gen 27127
gen 27128
mp 30 27112 27129
intro 27130
+ 18 193
+ 17 25636
= 27132 27133
imp 21 27134
all 27135
+ 8 0
+ 5 7605
= 27137 27138
ind 21
+ 18 0
= 27141 1
= 18 25
= 1 10348
refl 7605
law 27145
subst 27144 7605 1 22809 27146
subst 27143 1 7605 27147 10182
add0 8
law 27149
subst 27142 8 27138 27148 27150
mp 27139 27140 27151
+ 6120 6
= 27153 1
s 19
s 27087
= 27156 1
s 20
s 27085
= 27159 1
+ 17 9
+ 112 500
= 27162 113
refl 27161
law 27164
subst 27163 9 25636 25656 27165
= 1 27162
addS 17 8
law 27168
subst 27167 27161 27158 27169 27165
subst 27160 27161 27133 27166 27170
= 27156 193
refl 27155
law 27173
subst 27172 19 20 2988 27174
subst 27157 27158 27133 27171 27175
addS 18 1
law 27177
subst 27154 27155 27133 27176 27178
intro 27179
gen 27180
mp 27136 27152 27181
gen 27182
gen 27183
mp 24 27131 27184
intro 27185
= 25636 22748
imp 14 27187
all 27188
= 7605 2
ind 14
= 1 16451
refl 2
law 27193
subst 27192 2 1 26618 27194
subst 26596 1 2 27195 22809
mp 27190 27191 27196
s 13
= 1 22751
spec 11 1 2988
spec 10 5 27200
subst 27199 22748 27198 27201 22821
= 500 193
refl 9
law 27204
subst 27203 8 13 2988 27205
subst 25649 27198 22748 27202 27206
subst 25881 9 22748 27207 25653
intro 27208
gen 27209
mp 27189 27197 27210
gen 27211
mp 16 27186 27212
intro 27213
+ 6 193
s 25636
= 27215 27216
imp 10 27217
all 27218
+ 193 0
= 27220 22806
ind 10
+ 6 0
= 27223 1
subst 25823 1 7605 27147 25845
add0 193
law 27226
subst 27224 193 22806 27225 27227
mp 27221 27222 27228
+ 168 6
= 27230 1
s 7
s 22754
= 27233 1
s 9
s 500
= 27236 193
refl 27235
law 27238
subst 27237 9 25636 25656 27239
= 27233 193
refl 27232
law 27242
subst 27241 7 9 2988 27243
subst 27234 27235 27216 27240 27244
addS 6 1
law 27246
subst 27231 27232 27216 27245 27247
intro 27248
gen 27249
mp 27219 27229 27250
gen 27251
mp 12 27214 27252
intro 27253
+ 0 193
= 27255 193
imp 3 27256
all 27257
= 7602 0
ind 3
mp 27259 27260 7604
+ 0 6
= 27262 1
s 2
s 16451
= 27265 193
refl 27264
law 27267
subst 27266 2 1 2988 27268
addS 0 1
law 27270
subst 27263 27264 193 27269 27271
intro 27272
gen 27273
mp 27258 27261 27274
mp 4 27254 27275"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 5 result13 bodyOk))))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n1)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n0)) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = (Nat.succ n0)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = (Nat.succ n0)) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = n10)) → (((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n1)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = n10)) → (((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = n10)) → ((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + n4)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n1)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n0)) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = (Nat.succ n0)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = (Nat.succ n0)) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = n10)) → ((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n1)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = n10)) → ((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = n10)) → (((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + n1)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n0)) + n9) = n5) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n5 + n9) = (Nat.succ n0)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n5 + n9) = (Nat.succ n0)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((n5 = (n9 + n9)) → False)) → False) → (n7 = n8)) → (((((∀ n9 : Nat, ((n5 = (n9 + n9)) → False)) → False) → False) → (n7 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n0)) + n9) = n5) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n5 + n9) = (Nat.succ n0)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n5 + n9) = (Nat.succ n0)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n9 : Nat, ((n5 = (n9 + n9)) → False)) → False) → False) → (n7 = n8)) → ((((∀ n9 : Nat, ((n5 = (n9 + n9)) → False)) → False) → (n7 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n1))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ (Nat.succ n0)) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = (Nat.succ n0))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = (Nat.succ n0)) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n0))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = n10)) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n1))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = n10)) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ ((((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = n10)) ∧ ((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (n2 = (n3 + n4)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n1))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ (Nat.succ n0)) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = (Nat.succ n0))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = (Nat.succ n0)) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n0))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ ((((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = n10)) ∧ ((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n1))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ ((((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = n10)) ∧ ((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = n10)) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (n2 = (n3 + n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + n1)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ n0)))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ (Nat.succ n0)) + n9) = n5)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n5 + n9) = (Nat.succ n0))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n5 + n9) = (Nat.succ n0)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n0))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (((∃ n9 : Nat, (n5 = (n9 + n9))) → (n7 = n8)) ∧ (((∃ n9 : Nat, (n5 = (n9 + n9))) → False) → (n7 = 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))))))))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ n0)))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ (Nat.succ n0)) + n9) = n5)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n5 + n9) = (Nat.succ n0))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n5 + n9) = (Nat.succ n0)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n0))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ ((((∃ n9 : Nat, (n5 = (n9 + n9))) → False) → (n7 = n8)) ∧ ((∃ n9 : Nat, (n5 = (n9 + n9))) → (n7 = 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))))))))))))))) → (n1 = n2)))))))) :=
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
