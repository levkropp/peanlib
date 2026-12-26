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
s 1
v n0
+ 2 3
v n5
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
z
= 3 12
imp 11 13
+ 6 3
= 15 1
imp 16 8
all 17
imp 18 8
v n8
s 20
v n3
+ 21 22
v n9
s 24
= 23 25
s 12
s 27
+ 28 3
v n1
* 27 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
v n2
* 3 32
+ 38 27
= 37 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 36 44
imp 45 8
s 37
+ 47 3
v n14
s 49
= 48 50
imp 51 8
all 52
imp 53 8
s 30
+ 55 3
* 47 22
s 57
= 56 58
imp 59 8
all 60
imp 61 8
v n4
* 3 58
+ 64 30
= 63 65
imp 66 8
all 67
imp 68 8
imp 69 8
imp 62 70
imp 71 8
* 47 30
s 73
+ 74 3
s 47
* 76 22
s 77
= 75 78
imp 79 8
all 80
imp 81 8
* 3 78
+ 83 73
= 63 84
imp 85 8
all 86
imp 87 8
imp 88 8
imp 82 89
imp 90 8
imp 72 91
imp 54 92
all 93
all 94
v n12
s 96
s 97
* 98 30
s 99
= 15 100
imp 101 8
all 102
imp 103 8
* 3 100
+ 105 5
= 37 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 104 111
imp 112 8
imp 113 8
imp 95 114
imp 115 8
imp 116 8
imp 46 117
imp 118 8
imp 119 8
all 120
imp 121 8
imp 122 8
all 123
imp 124 8
v n13
s 126
= 48 127
imp 128 8
all 129
imp 130 8
imp 131 92
all 132
all 133
s 63
+ 135 3
v n11
s 137
s 138
* 139 30
s 140
= 136 141
imp 142 8
all 143
imp 144 8
* 3 141
+ 146 63
= 37 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 145 152
imp 153 8
imp 154 8
imp 134 155
imp 156 8
imp 157 8
imp 46 158
imp 159 8
imp 160 8
all 161
imp 162 8
imp 163 8
all 164
imp 165 8
= 48 20
imp 167 8
all 168
imp 169 8
imp 170 92
all 171
all 172
s 22
+ 174 3
* 1 30
s 176
= 175 177
imp 178 8
all 179
imp 180 8
* 3 177
+ 182 22
= 37 183
imp 184 8
all 185
imp 186 8
imp 187 8
imp 181 188
imp 189 8
imp 190 8
imp 173 191
imp 192 8
imp 193 8
imp 46 194
imp 195 8
imp 196 8
all 197
imp 198 8
imp 199 8
all 200
imp 201 8
* 30 3
* 203 63
= 204 37
imp 205 8
imp 202 206
imp 207 8
imp 208 8
imp 166 209
imp 210 8
imp 211 8
imp 125 212
imp 213 8
imp 214 8
imp 26 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
imp 223 8
all 224
imp 225 8
imp 226 8
all 227
imp 228 8
imp 19 229
imp 230 8
imp 14 231
imp 232 8
+ 3 3
= 6 234
imp 235 8
all 236
imp 237 8
= 22 3
imp 238 239
imp 238 8
= 22 12
imp 241 242
imp 243 8
imp 240 244
imp 245 8
imp 246 8
imp 233 247
imp 248 8
imp 249 8
all 250
imp 251 8
+ 1 3
= 253 6
imp 254 8
all 255
imp 256 8
imp 257 13
= 15 0
imp 259 8
all 260
imp 261 8
= 23 24
= 48 49
imp 264 8
all 265
imp 266 8
imp 267 92
all 268
all 269
* 97 30
s 271
= 15 272
imp 273 8
all 274
imp 275 8
* 3 272
+ 277 5
= 37 278
imp 279 8
all 280
imp 281 8
imp 282 8
imp 276 283
imp 284 8
imp 285 8
imp 270 286
imp 287 8
imp 288 8
imp 46 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 294 8
all 295
imp 296 8
imp 297 212
imp 298 8
imp 299 8
imp 263 300
imp 301 8
imp 302 8
all 303
imp 304 8
imp 305 8
all 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
imp 262 314
imp 315 8
imp 258 316
imp 317 8
= 37 3
imp 238 319
= 37 12
imp 241 321
imp 322 8
imp 320 323
imp 324 8
imp 325 8
imp 318 326
imp 327 8
imp 328 8
all 329
imp 330 8
= 253 5
imp 332 8
all 333
imp 334 8
imp 335 13
+ 5 3
= 337 0
imp 338 8
all 339
imp 340 8
+ 20 22
= 342 24
= 48 126
imp 344 8
all 345
imp 346 8
imp 347 92
all 348
all 349
* 138 30
s 351
= 136 352
imp 353 8
all 354
imp 355 8
* 3 352
+ 357 63
= 37 358
imp 359 8
all 360
imp 361 8
imp 362 8
imp 356 363
imp 364 8
imp 365 8
imp 350 366
imp 367 8
imp 368 8
imp 46 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 377 209
imp 378 8
imp 379 8
imp 297 380
imp 381 8
imp 382 8
imp 343 383
imp 384 8
imp 385 8
all 386
imp 387 8
imp 388 8
all 389
imp 390 8
imp 391 8
all 392
imp 393 8
imp 394 8
all 395
imp 396 8
imp 341 397
imp 398 8
imp 336 399
imp 400 8
= 5 234
imp 402 8
all 403
imp 404 8
imp 405 8
= 30 3
imp 406 407
= 30 12
imp 405 409
imp 410 8
imp 408 411
imp 412 8
imp 413 8
imp 401 414
imp 415 8
imp 416 8
all 417
imp 418 8
+ 30 3
= 37 420
imp 419 421
imp 331 422
imp 252 423
all 424
all 425
all 426
all 427
all 428"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
imp 178 113
all 236
all 237
+ 51 1
= 239 6
imp 240 89
all 241
imp 242 89
all 243
s 51
= 245 0
= 1 5
imp 246 247
= 239 245
imp 249 89
all 250
imp 251 89
= 7 245
imp 253 89
all 254
imp 255 89
* 245 1
+ 257 5
= 258 17
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
imp 252 265
imp 266 89
imp 248 267
imp 268 89
= 1 51
imp 197 270
imp 269 271
all 272
all 273
+ 1 1
= 5 275
imp 276 89
all 277
imp 278 89
= 257 5
imp 280 89
all 281
imp 282 89
imp 279 283
imp 283 279
imp 285 89
imp 284 286
imp 287 89
all 288
imp 221 89
all 290
imp 291 89
imp 292 196
all 293
* 117 1
= 295 17
imp 296 89
all 297
imp 298 89
= 295 18
imp 300 89
all 301
imp 302 89
= 295 5
imp 304 89
all 305
imp 306 89
imp 303 307
imp 299 308
all 309
all 310
all 311
imp 303 299
imp 307 313
all 314
all 315
all 316
+ 17 153
+ 0 295
= 318 319
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
= 70 5
imp 327 89
all 328
imp 329 89
imp 326 330
all 331
all 332
* 132 5
+ 117 334
* 132 1
+ 17 336
= 335 337
imp 338 89
all 339
imp 340 89
imp 341 89
all 342
imp 343 89
+ 17 334
+ 117 336
= 345 346
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 344 353
all 354
all 355
all 356
= 239 5
imp 358 89
all 359
imp 360 89
imp 361 202
all 362
s 117
= 7 364
imp 365 89
all 366
imp 367 89
* 364 1
+ 369 5
= 370 17
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
imp 377 89
all 378
imp 379 89
all 380
all 381
= 7 117
imp 383 89
all 384
imp 385 89
+ 69 1
= 387 117
imp 388 89
imp 386 389
imp 390 89
imp 391 89
all 392
imp 393 89
imp 394 89
all 395
imp 396 89
imp 361 397
all 398
all 399
= 17 0
= 5 0
imp 401 402
= 239 117
imp 404 89
all 405
imp 406 89
= 7 132
imp 408 89
all 409
imp 410 89
* 117 17
+ 412 1
= 413 132
imp 414 89
imp 411 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 407 420
imp 421 89
imp 403 422
imp 423 89
imp 391 424
all 425
all 426
all 427
all 428
imp 402 196
= 239 17
imp 431 89
all 432
imp 433 89
imp 434 394
imp 435 89
imp 430 436
imp 437 89
imp 438 89
all 439
imp 440 89
all 441
all 442
= 7 17
imp 444 89
all 445
imp 446 89
imp 205 447
all 448
all 449
s 132
+ 451 1
v n5
s 453
= 452 454
imp 455 89
all 456
imp 457 89
* 451 5
+ 459 117
= 460 453
* 451 1
+ 462 17
= 463 453
imp 464 209
imp 461 465
imp 458 466
all 467
all 468
all 469
all 470
all 471
all 472
+ 364 1
= 474 453
imp 475 89
all 476
imp 477 89
* 132 117
+ 479 17
= 480 453
imp 481 89
imp 478 482
imp 483 89
= 7 453
imp 485 89
all 486
imp 487 89
+ 334 1
= 489 453
imp 490 89
imp 488 491
imp 492 89
= 117 5
= 17 1
imp 495 89
imp 494 496
imp 497 89
imp 493 498
imp 484 499
all 500
all 501
all 502
all 503
all 504
all 505
= 1 117
imp 401 507
+ 295 5
= 509 132
imp 510 89
all 511
imp 512 89
imp 513 89
imp 386 514
imp 515 89
imp 407 516
imp 517 89
imp 508 518
imp 519 89
imp 520 391
imp 424 521
imp 407 522
all 523
all 524
all 525
all 526
imp 520 388
imp 424 528
all 529
all 530
all 531
all 532
= 1 17
imp 402 534
+ 70 5
= 536 117
imp 537 89
all 538
imp 539 89
imp 540 89
imp 447 541
imp 542 89
imp 434 543
imp 544 89
imp 535 545
imp 546 89
+ 132 295
= 318 548
imp 549 89
all 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 547 555
all 556
all 557
all 558
imp 391 520
all 560
all 561
all 562
all 563
imp 547 89
all 565
imp 566 89
all 567
all 568
= 25 69
imp 570 89
all 571
imp 572 89
imp 361 573
all 574
all 575
imp 197 113
imp 330 577
all 578
all 579
+ 17 132
* 453 5
+ 581 582
+ 17 117
* 453 1
+ 584 585
= 583 586
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
+ 132 582
+ 117 585
= 594 595
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 593 602
all 603
all 604
all 605
all 606
imp 602 593
all 608
all 609
all 610
all 611
imp 330 326
all 613
all 614
+ 117 17
+ 616 336
= 335 617
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 624 307
imp 307 624
imp 626 89
imp 625 627
imp 628 89
all 629
all 630
all 631
+ 584 1
= 633 5
imp 634 89
all 635
imp 636 89
imp 191 637
imp 344 638
all 639
all 640
all 641
+ 5 117
= 174 643
imp 644 89
all 645
imp 646 89
imp 647 113
imp 344 648
all 649
all 650
all 651
= 174 117
imp 653 89
all 654
imp 655 89
imp 386 109
imp 656 657
imp 344 658
all 659
all 660
all 661
+ 117 582
+ 17 585
= 663 664
imp 665 89
all 666
imp 667 89
imp 668 89
all 669
imp 670 89
= 594 664
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 671 678
imp 602 679
all 680
all 681
all 682
all 683
+ 17 295
= 318 685
imp 686 89
all 687
imp 688 89
imp 689 89
all 690
imp 691 89
all 692
all 693
* 0 5
+ 117 695
+ 17 48
= 696 697
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 704 109
imp 109 704
imp 706 89
imp 705 707
imp 708 89
all 709
all 710
= 132 0
= 5 117
imp 712 713
= 239 453
imp 715 89
all 716
imp 717 89
= 174 453
imp 719 89
all 720
imp 721 89
+ 585 17
= 723 132
imp 724 89
all 725
imp 726 89
imp 727 89
imp 722 728
imp 729 89
imp 718 730
imp 731 89
imp 714 732
imp 733 89
imp 712 534
+ 585 5
= 736 117
imp 737 89
all 738
imp 739 89
imp 740 89
imp 488 741
imp 742 89
imp 718 743
imp 744 89
imp 735 745
imp 746 89
v n6
* 748 5
+ 453 749
* 748 1
+ 132 751
= 750 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 109
imp 109 759
imp 761 89
imp 760 762
imp 763 89
imp 747 764
imp 734 765
all 766
all 767
all 768
all 769
all 770
imp 401 713
+ 295 17
= 773 132
imp 774 89
all 775
imp 776 89
imp 777 89
imp 656 778
imp 779 89
imp 407 780
imp 781 89
imp 772 782
imp 783 89
imp 520 109
imp 784 785
all 786
all 787
all 788
all 789
= 536 0
imp 791 89
all 792
imp 793 89
imp 794 89
imp 447 795
imp 796 89
imp 434 797
imp 798 89
imp 430 799
imp 800 89
imp 801 196
all 802
all 803
= 70 117
imp 805 89
all 806
imp 807 89
imp 196 808
imp 808 196
imp 810 89
imp 809 811
imp 812 89
imp 547 813
all 814
all 815
all 816
+ 132 69
+ 117 70
= 818 819
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 402 507
= 536 132
imp 828 89
all 829
imp 830 89
imp 831 89
imp 447 832
imp 833 89
imp 434 834
imp 835 89
imp 827 836
imp 837 89
imp 838 534
all 839
imp 191 840
imp 826 841
all 842
all 843
all 844
imp 269 196
all 846
imp 279 847
imp 847 279
imp 849 89
imp 848 850
imp 851 89
all 852
imp 279 89
imp 269 270
all 855
imp 854 856
imp 856 854
imp 858 89
imp 857 859
imp 860 89
all 861
= 51 275
imp 863 89
all 864
imp 865 89
imp 866 89
* 245 5
+ 117 868
+ 17 257
= 869 870
imp 871 89
all 872
imp 873 89
imp 874 89
all 875
imp 876 89
= 17 275
imp 878 89
all 879
imp 880 89
imp 881 279
imp 279 881
imp 883 89
imp 882 884
imp 885 89
imp 877 886
imp 886 877
imp 888 89
imp 887 889
imp 890 89
all 891
all 892
+ 138 582
+ 616 585
= 894 895
imp 896 89
all 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 602
all 903
all 904
all 905
all 906
imp 602 902
all 908
all 909
all 910
all 911
= 18 275
imp 913 89
all 914
imp 915 89
imp 916 886
imp 886 916
imp 918 89
imp 917 919
imp 920 89
all 921
all 922
+ 5 51
= 924 275
imp 925 89
all 926
imp 927 89
imp 928 854
imp 854 928
imp 930 89
imp 929 931
imp 932 89
all 933
imp 191 89
imp 935 209
all 936
all 937
+ 245 1
* 51 5
s 940
= 939 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 51
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
= 174 0
imp 955 89
all 956
imp 957 89
* 173 117
s 959
= 7 960
imp 961 89
all 962
imp 963 89
* 1 960
+ 965 5
= 132 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
* 173 5
s 974
+ 975 1
s 173
* 977 117
s 978
= 976 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 974
= 132 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
imp 973 992
imp 958 993
all 994
all 995
imp 954 89
imp 996 997
imp 998 89
imp 999 89
imp 954 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
= 239 69
imp 1009 89
all 1010
imp 1011 89
imp 361 1012
imp 434 1013
all 1014
all 1015
= 295 69
imp 1017 89
all 1018
imp 1019 89
imp 299 1020
all 1021
all 1022
all 1023
= 8 117
imp 1025 89
all 1026
imp 1027 89
= 59 17
imp 1029 89
all 1030
imp 1031 89
imp 1028 1032
imp 361 1033
all 1034
imp 126 89
imp 1035 1036
imp 1037 89
imp 1038 89
imp 361 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
all 1044
all 1045
* 960 1
+ 1047 5
= 1048 132
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 964 1053
imp 1054 89
imp 1055 973
all 1056
all 1057
all 1058
all 1059
imp 973 89
all 1061
imp 1062 89
all 1063
all 1064
all 1065
* 5 5
* 5 1067
s 1068
= 58 1069
imp 1070 89
all 1071
imp 1072 89
imp 361 1073
all 1074
* 412 59
* 153 70
= 1076 1077
all 1078
all 1079
all 1080
all 1081
= 239 132
imp 1083 89
all 1084
imp 1085 89
= 8 132
imp 1087 89
all 1088
imp 1089 89
= 59 453
imp 1091 89
all 1092
imp 1093 89
imp 1090 1094
imp 361 1095
all 1096
= 25 117
imp 1098 89
all 1099
imp 1100 89
* 173 453
s 1102
* 1103 5
* 364 453
s 1105
* 1106 1
s 1107
= 1104 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 447 1115
imp 1101 1116
imp 1097 1117
imp 1086 1118
all 1119
all 1120
all 1121
all 1122
s 70
* 5 1124
+ 1125 1
* 17 1126
s 1127
s 69
* 1129 1124
= 1128 1130
all 1131
all 1132
all 1133
= 59 117
imp 1135 89
all 1136
imp 1137 89
imp 209 1138
imp 361 1139
all 1140
* 6 132
s 1142
* 1143 1
* 364 132
s 1145
* 1146 17
s 1147
= 1144 1148
imp 1149 89
all 1150
imp 1151 89
imp 386 1152
all 1153
imp 1154 89
all 1155
imp 1156 89
imp 1141 1157
imp 434 1158
all 1159
all 1160
s 369
+ 412 5
* 1162 1163
+ 17 1164
* 1 1163
+ 1166 17
* 1167 364
+ 1168 5
= 1165 1169
all 1170
all 1171
all 1172
all 1173
= 174 1146
imp 1175 89
all 1176
imp 1177 89
* 1 1146
+ 1179 17
= 453 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
* 1146 1
= 1188 5
imp 1189 89
all 1190
imp 1191 89
+ 453 5
= 1193 1180
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1178 1198
imp 1199 89
imp 1192 1200
imp 1187 1201
all 1202
all 1203
all 1204
all 1205
all 1206
= 59 132
imp 1208 89
all 1209
imp 1210 89
imp 1028 1211
imp 361 1212
all 1213
= 5 1180
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1178 1219
imp 1220 89
* 173 748
s 1222
= 7 1223
imp 1224 89
all 1225
imp 1226 89
v n7
* 1 1223
+ 1229 5
= 1228 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1227 1235
imp 1236 89
= 117 1230
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1227 1242
imp 1243 89
imp 1237 1244
imp 722 1245
all 1246
all 1247
imp 1248 89
imp 1221 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1028 1254
imp 1214 1255
imp 407 1256
all 1257
all 1258
all 1259
all 1260
imp 973 1090
all 1262
all 1263
all 1264
all 1265
= 174 364
imp 1267 89
all 1268
imp 1269 89
+ 369 17
= 1271 132
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
= 370 132
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 368 1283
imp 1284 89
imp 1285 109
imp 1278 1286
all 1287
all 1288
all 1289
all 1290
imp 973 1055
all 1292
all 1293
all 1294
all 1295
= 7 1146
imp 1297 89
all 1298
imp 1299 89
+ 1179 5
= 453 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 1308 109
imp 1187 1309
all 1310
all 1311
all 1312
all 1313
all 1314
= 133 5
imp 1316 89
all 1317
imp 1318 89
* 173 132
s 1320
= 7 1321
imp 1322 89
all 1323
imp 1324 89
* 1 1321
+ 1326 5
= 117 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1325 1332
imp 1333 89
imp 1237 1334
imp 722 1335
all 1336
all 1337
imp 1338 89
all 1339
imp 1340 89
imp 1319 1341
imp 1035 1342
imp 361 1343
all 1344
all 1345
all 1346
all 1347
s 459
= 474 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 117
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
= 174 748
imp 1363 89
all 1364
imp 1365 89
* 173 1228
s 1367
= 7 1368
imp 1369 89
all 1370
imp 1371 89
v n8
* 1 1368
+ 1374 5
= 1373 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1372 1380
imp 1381 89
imp 1382 973
imp 1366 1383
all 1384
all 1385
imp 1386 89
imp 1362 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
all 1395
all 1396
all 1397
all 1398
* 173 1373
s 1400
= 7 1401
imp 1402 89
all 1403
imp 1404 89
v n9
* 1 1401
+ 1407 5
= 1406 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1405 1413
imp 1414 89
imp 1415 1237
imp 722 1416
all 1417
all 1418
= 453 1327
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1325 1424
imp 1425 89
imp 1426 1237
imp 656 1427
imp 1419 1428
all 1429
all 1430
all 1431
all 1432
all 1433
all 1434
all 1435
imp 1366 993
all 1437
all 1438
imp 1362 89
imp 1439 1440
imp 1441 89
imp 1442 89
imp 954 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
s 748
= 174 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 993
all 1457
all 1458
* 451 117
s 1460
+ 1461 1
s 451
* 1463 5
s 1464
= 1462 1465
imp 1466 89
all 1467
imp 1468 89
* 1 1465
+ 1470 1460
= 17 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1469 1476
imp 1477 89
imp 1478 89
imp 1459 1479
imp 1480 89
imp 1481 89
imp 954 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1451 1490
all 1491
all 1492
imp 1451 89
all 1494
imp 1495 89
all 1496
= 474 941
imp 1498 89
all 1499
imp 1500 89
+ 946 117
= 17 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1501 1507
imp 1508 89
imp 1509 89
imp 996 1510
imp 1511 89
imp 1512 89
imp 954 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 270
all 1522
= 474 1465
imp 1524 89
all 1525
imp 1526 89
+ 1470 117
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1527 1533
imp 1534 89
imp 1535 89
imp 1459 1536
imp 1537 89
imp 1538 89
imp 954 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
= 174 1228
imp 1548 89
all 1549
imp 1550 89
imp 1551 993
all 1552
all 1553
* 454 5
s 1555
= 474 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 117
= 17 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
imp 1569 89
imp 1554 1570
imp 1571 89
imp 1572 89
imp 954 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
* 173 1
= 5 1582
imp 1583 89
imp 1581 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1547 1589
all 1590
all 1591
imp 1451 361
all 1593
all 1594
= 452 1556
imp 1596 89
all 1597
imp 1598 89
+ 1561 132
= 17 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
imp 1607 89
imp 1554 1608
imp 1609 89
imp 1610 89
imp 954 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1581 109
imp 1619 1620
all 1621
all 1622
all 1623
s 1228
+ 1625 1
= 1626 748
imp 1627 89
all 1628
imp 1629 89
imp 1630 712
+ 748 1
= 1632 1228
imp 1633 89
all 1634
imp 1635 89
+ 1406 117
v n10
= 1637 1638
v n15
= 174 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 993
all 1645
all 1646
+ 454 1
v n13
s 1649
* 1650 5
s 1651
= 1648 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 453
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1647 1666
imp 1667 89
imp 1668 89
imp 954 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
v n14
= 174 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 993
all 1683
all 1684
v n12
s 1686
* 1687 5
s 1688
= 452 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 132
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1685 1703
imp 1704 89
imp 1705 89
imp 954 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 174 1373
imp 1715 89
all 1716
imp 1717 89
imp 1718 993
all 1719
all 1720
* 1452 5
s 1722
= 474 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 117
= 17 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1736 89
imp 1721 1737
imp 1738 89
imp 1739 89
imp 954 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
* 59 1373
= 1749 17
imp 1750 89
imp 1748 1751
imp 1752 89
imp 1753 89
imp 1714 1754
imp 1755 89
imp 1756 89
imp 1677 1757
imp 1758 89
imp 1759 89
imp 1639 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1636 1774
imp 1775 89
imp 1631 1776
imp 1777 89
+ 453 117
= 1779 748
v n11
= 174 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 993
all 1786
all 1787
s 1406
* 1789 5
s 1790
= 1648 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 453
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
imp 1804 89
imp 1788 1805
imp 1806 89
imp 1807 89
imp 954 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
= 174 1638
imp 1817 89
all 1818
imp 1819 89
imp 1820 993
all 1821
all 1822
s 1373
* 1824 5
s 1825
= 452 1826
imp 1827 89
all 1828
imp 1829 89
* 1 1826
+ 1831 132
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1830 1837
imp 1838 89
imp 1839 89
imp 1823 1840
imp 1841 89
imp 1842 89
imp 954 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
* 59 132
= 1852 17
imp 1748 1853
imp 1851 1854
imp 1816 1855
imp 1780 1856
imp 1778 1857
all 1858
all 1859
all 1860
all 1861
all 1862
all 1863
all 1864
= 474 17
imp 1866 89
all 1867
imp 1868 89
imp 1869 196
imp 1853 89
imp 1748 1871
imp 1872 89
imp 1873 89
imp 1851 1874
imp 1875 89
imp 1876 89
imp 1816 1877
imp 1878 89
imp 1879 89
imp 1780 1880
imp 1881 89
imp 1882 89
all 1883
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
imp 1101 1894
imp 1895 89
imp 1870 1896
imp 1897 89
imp 1898 196
imp 1869 1899
all 1900
all 1901
all 1902
= 452 117
imp 1904 89
all 1905
imp 1906 89
imp 1907 402
= 118 132
imp 1909 89
all 1910
imp 1911 89
+ 748 117
= 1913 1228
= 174 1686
imp 1915 89
all 1916
imp 1917 89
imp 1918 993
all 1919
all 1920
s 1638
* 1922 5
s 1923
= 1648 1924
imp 1925 89
all 1926
imp 1927 89
* 1 1924
+ 1929 453
= 17 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1928 1935
imp 1936 89
imp 1937 89
imp 1921 1938
imp 1939 89
imp 1940 89
imp 954 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
= 452 1791
imp 1950 89
all 1951
imp 1952 89
+ 1796 132
= 17 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1953 1959
imp 1960 89
imp 1961 89
imp 1788 1962
imp 1963 89
imp 1964 89
imp 954 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
* 59 453
= 1974 17
imp 1975 89
imp 1748 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
imp 1981 89
imp 1949 1982
imp 1983 89
imp 1984 89
imp 1914 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1912 1999
imp 2000 89
imp 1908 2001
imp 2002 89
imp 1907 196
imp 1973 1874
imp 2005 89
imp 2006 89
imp 1949 2007
imp 2008 89
imp 2009 89
imp 1914 2010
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
imp 1912 2024
imp 2025 89
imp 2004 2026
imp 2027 89
imp 2028 109
imp 2003 2029
all 2030
all 2031
all 2032
all 2033
imp 1853 1778
imp 1748 2035
imp 1851 2036
imp 1816 2037
imp 1780 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
+ 364 17
= 2047 132
= 1648 132
imp 2049 89
all 2050
imp 2051 89
imp 2052 402
= 133 453
imp 2054 89
all 2055
imp 2056 89
+ 1228 117
= 2058 1373
= 174 1649
imp 2060 89
all 2061
imp 2062 89
imp 2063 993
all 2064
all 2065
s 1781
* 2067 5
s 2068
= 1648 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 453
= 17 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
imp 2082 89
imp 2066 2083
imp 2084 89
imp 2085 89
imp 954 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
= 452 1924
imp 2095 89
all 2096
imp 2097 89
+ 1929 132
= 17 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2098 2104
imp 2105 89
imp 2106 89
imp 1921 2107
imp 2108 89
imp 2109 89
imp 954 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 1979
imp 2119 89
imp 2120 89
imp 2094 2121
imp 2122 89
imp 2123 89
imp 2059 2124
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
imp 2135 89
all 2136
imp 2137 89
imp 2057 2138
imp 2139 89
imp 2053 2140
imp 2141 89
= 1648 451
imp 2143 89
all 2144
imp 2145 89
imp 2146 196
= 452 453
imp 2148 89
all 2149
imp 2150 89
+ 1625 117
= 2152 1373
= 174 1687
imp 2154 89
all 2155
imp 2156 89
imp 2157 993
all 2158
all 2159
s 1922
* 2161 5
s 2162
= 452 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 132
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
imp 2176 89
imp 2160 2177
imp 2178 89
imp 2179 89
imp 954 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 1874
imp 2189 89
imp 2190 89
imp 2094 2191
imp 2192 89
imp 2193 89
imp 2153 2194
imp 2195 89
imp 2196 89
all 2197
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
imp 2151 2208
imp 2209 89
imp 2147 2210
imp 2211 89
s 454
+ 2213 1
= 2214 451
imp 2215 89
all 2216
imp 2217 89
imp 2218 221
= 2152 1824
= 174 1650
imp 2221 89
all 2222
imp 2223 89
imp 2224 993
all 2225
all 2226
s 2067
* 2228 5
s 2229
= 1648 2230
imp 2231 89
all 2232
imp 2233 89
* 1 2230
+ 2235 453
= 17 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2234 2241
imp 2242 89
imp 2243 89
imp 2227 2244
imp 2245 89
imp 2246 89
imp 954 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
+ 453 132
* 59 2256
= 2257 17
imp 2258 89
imp 1748 2259
imp 2260 89
imp 2261 89
imp 2188 2262
imp 2263 89
imp 2264 89
imp 2255 2265
imp 2266 89
imp 2267 89
imp 2220 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 458 2282
imp 2283 89
imp 2219 2284
imp 2285 89
imp 2212 2286
imp 2142 2287
imp 2048 2288
all 2289
all 2290
all 2291
all 2292
all 2293
= 51 0
imp 185 2295
+ 132 117
= 2297 132
= 174 1406
imp 2299 89
all 2300
imp 2301 89
imp 2302 993
all 2303
all 2304
* 1625 5
s 2306
= 1648 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 453
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
imp 2320 89
imp 2305 2321
imp 2322 89
imp 2323 89
imp 954 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
= 452 2307
imp 2333 89
all 2334
imp 2335 89
+ 2312 132
= 17 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2336 2342
imp 2343 89
imp 2344 89
imp 2305 2345
imp 2346 89
imp 2347 89
imp 954 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
* 59 51
= 2357 17
imp 2358 89
imp 1748 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
imp 2364 89
imp 2332 2365
imp 2366 89
imp 2367 89
imp 2298 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 97 2382
imp 2383 89
imp 2296 2384
imp 2385 89
all 2386
= 0 0
imp 191 2388
= 2297 453
= 1648 1826
imp 2391 89
all 2392
imp 2393 89
+ 1831 453
= 17 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2401 89
imp 2402 89
imp 1823 2403
imp 2404 89
imp 2405 89
imp 954 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
* 59 0
= 2415 17
imp 2416 89
imp 1748 2417
imp 2418 89
imp 2419 89
imp 2356 2420
imp 2421 89
imp 2422 89
imp 2414 2423
imp 2424 89
imp 2425 89
imp 2390 2426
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
imp 209 2440
imp 2441 89
imp 2389 2442
imp 2443 89
imp 191 2444
all 2445
all 2446
= 452 364
imp 2448 89
all 2449
imp 2450 89
imp 2451 196
= 474 132
imp 2453 89
all 2454
imp 2455 89
+ 1452 117
= 2457 1228
= 174 2067
imp 2459 89
all 2460
imp 2461 89
imp 2462 993
all 2463
all 2464
s 1789
* 2466 5
s 2467
= 452 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 132
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 89
imp 2465 2482
imp 2483 89
imp 2484 89
imp 954 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 1874
imp 2494 89
imp 2495 89
imp 1949 2496
imp 2497 89
imp 2498 89
imp 2458 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2456 2513
imp 2514 89
imp 2452 2515
imp 2516 89
+ 1463 1
= 2518 364
imp 2519 89
all 2520
imp 2521 89
imp 2522 221
= 474 451
imp 2524 89
all 2525
imp 2526 89
= 2457 1625
= 1648 2163
imp 2529 89
all 2530
imp 2531 89
+ 2168 453
= 17 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2532 2538
imp 2539 89
imp 2540 89
imp 2160 2541
imp 2542 89
imp 2543 89
imp 954 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2493 2262
imp 2553 89
imp 2554 89
imp 2552 2555
imp 2556 89
imp 2557 89
imp 2528 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2527 2572
imp 2573 89
imp 2523 2574
imp 2575 89
imp 2517 2576
imp 2003 2577
all 2578
all 2579
all 2580
all 2581
imp 2218 401
* 59 748
= 2584 17
imp 2585 89
imp 1748 2586
imp 2587 89
imp 2588 89
imp 2188 2589
imp 2590 89
imp 2591 89
imp 2255 2592
imp 2593 89
imp 2594 89
imp 2220 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 458 2609
imp 2610 89
imp 2583 2611
imp 2612 89
= 17 8
imp 2212 2614
imp 2142 2615
imp 2613 2616
all 2617
all 2618
all 2619
all 2620
all 2621
s 1452
+ 2623 1
= 2624 454
imp 2625 89
all 2626
imp 2627 89
imp 2628 196
= 1648 1452
imp 2630 89
all 2631
imp 2632 89
+ 1824 117
= 2634 1789
s 1678
= 174 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 993
all 2641
all 2642
s 1687
* 2644 5
s 2645
= 1648 2646
imp 2647 89
all 2648
imp 2649 89
* 1 2646
+ 2651 453
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2650 2657
imp 2658 89
imp 2659 89
imp 2643 2660
imp 2661 89
imp 2662 89
imp 954 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
= 452 2230
imp 2672 89
all 2673
imp 2674 89
+ 2235 132
= 17 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2675 2681
imp 2682 89
imp 2683 89
imp 2227 2684
imp 2685 89
imp 2686 89
imp 954 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 1874
imp 2696 89
imp 2697 89
imp 2671 2698
imp 2699 89
imp 2700 89
imp 2635 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2633 2715
imp 2716 89
imp 2629 2717
imp 2718 89
= 454 275
imp 2720 89
all 2721
imp 2722 89
= 117 1
imp 2723 2724
imp 2723 89
= 117 0
imp 2726 2727
imp 2728 89
imp 2725 2729
imp 2730 89
imp 2731 89
imp 2719 2732
imp 2733 89
imp 2734 89
all 2735
hyp
= 117 18
= 1626 1452
imp 2739 89
all 2740
imp 2741 89
imp 2742 196
+ 1452 1
= 2744 1228
imp 2745 89
all 2746
imp 2747 89
+ 1789 117
= 2749 1638
= 452 2646
imp 2751 89
all 2752
imp 2753 89
+ 2651 132
= 17 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2754 2760
imp 2761 89
imp 2762 89
imp 2643 2763
imp 2764 89
imp 2765 89
imp 954 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 1874
imp 2775 89
imp 2776 89
imp 1677 2777
imp 2778 89
imp 2779 89
imp 2750 2780
imp 2781 89
imp 2782 89
all 2783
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
imp 2748 2794
imp 2795 89
imp 2743 2796
imp 2797 89
= 1452 275
imp 2799 89
all 2800
imp 2801 89
imp 2802 2724
imp 2802 89
imp 2804 2727
imp 2805 89
imp 2803 2806
imp 2807 89
imp 2808 89
imp 2798 2809
imp 2810 89
imp 2811 89
all 2812
= 132 616
+ 1824 1
= 2815 1228
imp 2816 89
all 2817
imp 2818 89
imp 2819 196
+ 1228 1
= 2821 1373
imp 2822 89
all 2823
imp 2824 89
+ 1638 117
= 2826 1781
v n16
= 174 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 993
all 2833
all 2834
* 2636 5
s 2836
= 1648 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 453
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2850 89
imp 2835 2851
imp 2852 89
imp 2853 89
imp 954 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
= 452 1652
imp 2863 89
all 2864
imp 2865 89
+ 1657 132
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 89
imp 1647 2875
imp 2876 89
imp 2877 89
imp 954 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 1874
imp 2887 89
imp 2888 89
imp 2862 2889
imp 2890 89
imp 2891 89
imp 2827 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2825 2906
imp 2907 89
imp 2820 2908
imp 2909 89
= 1228 275
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2915 2724
imp 2914 2727
imp 2917 89
imp 2916 2918
imp 2919 89
imp 2920 89
imp 2910 2921
imp 2922 89
imp 2923 89
all 2924
= 453 2297
= 748 1
= 13 2256
= 1 453
= 1625 275
imp 2930 89
all 2931
imp 2932 89
+ 748 51
+ 1228 51
= 2935 1
+ 51 748
= 1 1625
= 1625 1
+ 1 1228
= 2821 2940
spec 15 748 2737
spec 2941 51 2942
= 1 2935
+ 748 0
s 2945
+ 1228 0
s 2947
= 2948 198
add0 748
law 2950
refl 2946
law 2952
subst 2949 2945 748 2951 2953
addS 748 0
law 2955
subst 2936 2946 1452 2954 2956
refl 2934
law 2958
subst 2944 2934 1452 2957 2959
subst 2939 2934 2937 2943 2960
refl 1452
law 2962
subst 2938 1452 2937 2961 2963
subst 2936 2937 1452 2964 2943
= 2935 275
imp 2966 89
all 2967
imp 2968 89
imp 2969 2915
imp 2915 2969
imp 2971 89
imp 2970 2972
spec 933 748 2737
mp 2971 2737 2737
intro 2975
intro 2976
mp 2973 2974 2977
intro 2978
dne 2979
mp 2915 2980 2737
subst 279 2934 1452 2965 2981
mp 2933 2737 2982
refl 132
law 2984
subst 2929 132 5 2983 2985
refl 5
law 2987
subst 534 5 132 2986 2988
+ 453 1
= 2990 2256
= 1 132
mp 2915 2737 2737
refl 117
law 2994
subst 2992 117 1 2993 2995
refl 1
law 2997
subst 247 1 117 2996 2998
refl 2297
law 3000
subst 2991 117 1 2999 3001
subst 2928 132 5 2989 3002
= 1 18
= 25 42
spec 15 5 2737
spec 3005 1 3006
refl 8
law 3008
subst 3004 8 13 3007 3009
= 2815 1625
imp 3011 89
all 3012
imp 3013 89
imp 3014 402
= 1626 1373
imp 3016 89
all 3017
imp 3018 89
+ 1922 117
= 3020 1781
s 1640
= 174 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 993
all 3027
all 3028
s 1650
* 3030 5
s 3031
= 452 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 132
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 89
imp 3029 3046
imp 3047 89
imp 3048 89
imp 954 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 1979
imp 3058 89
imp 3059 89
imp 2862 3060
imp 3061 89
imp 3062 89
imp 3021 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3019 3077
imp 3078 89
imp 3015 3079
imp 3080 89
s 1824
+ 3082 1
= 3083 1625
imp 3084 89
all 3085
imp 3086 89
imp 3087 401
= 1626 1824
imp 3089 89
all 3090
imp 3091 89
= 3020 2067
s 2828
= 174 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 993
all 3099
all 3100
s 2636
* 3102 5
s 3103
= 1648 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 453
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3101 3118
imp 3119 89
imp 3120 89
imp 954 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3057 2589
imp 3130 89
imp 3131 89
imp 3129 3132
imp 3133 89
imp 3134 89
imp 3093 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3092 3149
imp 3150 89
imp 3088 3151
imp 3152 89
+ 2466 1
= 3154 1824
imp 3155 89
all 3156
imp 3157 89
imp 3158 2727
= 2815 1789
imp 3160 89
all 3161
imp 3162 89
+ 2067 117
= 3164 1687
v n17
s 3166
= 174 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 993
all 3172
all 3173
s 3022
* 3175 5
s 3176
= 1648 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 453
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
imp 3190 89
imp 3174 3191
imp 3192 89
imp 3193 89
imp 954 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
= 452 3104
imp 3203 89
all 3204
imp 3205 89
+ 3109 132
= 17 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
imp 3214 89
imp 3101 3215
imp 3216 89
imp 3217 89
imp 954 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
* 59 1228
= 3227 17
imp 3228 89
imp 1748 3229
imp 3230 89
imp 3231 89
imp 3226 3232
imp 3233 89
imp 3234 89
imp 3202 3235
imp 3236 89
imp 3237 89
imp 3165 3238
imp 3239 89
imp 3240 89
all 3241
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
imp 3163 3252
imp 3253 89
imp 3159 3254
imp 3255 89
+ 1789 1
= 3257 1373
imp 3258 89
all 3259
imp 3260 89
imp 3261 402
+ 1373 1
= 3263 1406
imp 3264 89
all 3265
imp 3266 89
+ 1781 117
= 3268 1686
= 174 3166
imp 3270 89
all 3271
imp 3272 89
imp 3273 993
all 3274
all 3275
* 3022 5
s 3277
= 1648 3278
imp 3279 89
all 3280
imp 3281 89
* 1 3278
+ 3283 453
= 17 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3282 3289
imp 3290 89
imp 3291 89
imp 3276 3292
imp 3293 89
imp 3294 89
imp 954 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
= 452 2837
imp 3304 89
all 3305
imp 3306 89
+ 2842 132
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
imp 3315 89
imp 2835 3316
imp 3317 89
imp 3318 89
imp 954 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 1979
imp 3328 89
imp 3329 89
imp 3303 3330
imp 3331 89
imp 3332 89
imp 3269 3333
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
imp 3344 89
all 3345
imp 3346 89
imp 3267 3347
imp 3348 89
imp 3262 3349
imp 3350 89
= 3257 1824
imp 3352 89
all 3353
imp 3354 89
imp 3355 196
= 2815 1406
imp 3357 89
all 3358
imp 3359 89
= 3164 1686
imp 3226 1874
imp 3362 89
imp 3363 89
imp 3303 3364
imp 3365 89
imp 3366 89
imp 3361 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3360 3381
imp 3382 89
imp 3356 3383
imp 3384 89
= 117 8
imp 3385 3386
imp 3351 3387
imp 3256 3388
+ 2161 1
= 3390 1789
imp 3391 89
all 3392
imp 3393 89
imp 3394 712
= 3257 1922
imp 3396 89
all 3397
imp 3398 89
+ 1687 117
= 3400 1650
v n18
s 3402
= 174 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 993
all 3408
all 3409
s 3094
* 3411 5
s 3412
= 1648 3413
imp 3414 89
all 3415
imp 3416 89
* 1 3413
+ 3418 453
= 17 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3417 3424
imp 3425 89
imp 3426 89
imp 3410 3427
imp 3428 89
imp 3429 89
imp 954 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
= 452 3177
imp 3439 89
all 3440
imp 3441 89
+ 3182 132
= 17 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3442 3448
imp 3449 89
imp 3450 89
imp 3174 3451
imp 3452 89
imp 3453 89
imp 954 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 1754
imp 3463 89
imp 3464 89
imp 3438 3465
imp 3466 89
imp 3467 89
imp 3401 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3399 3482
imp 3483 89
imp 3395 3484
imp 3485 89
+ 1922 1
= 3487 1406
imp 3488 89
all 3489
imp 3490 89
imp 3491 402
+ 1406 1
= 3493 1638
imp 3494 89
all 3495
imp 3496 89
+ 1686 117
= 3498 1649
= 174 3402
imp 3500 89
all 3501
imp 3502 89
imp 3503 993
all 3504
all 3505
* 3094 5
s 3507
= 1648 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 453
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 89
imp 3506 3522
imp 3523 89
imp 3524 89
imp 954 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
= 452 3278
imp 3534 89
all 3535
imp 3536 89
+ 3283 132
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3537 3543
imp 3544 89
imp 3545 89
imp 3276 3546
imp 3547 89
imp 3548 89
imp 954 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 1979
imp 3558 89
imp 3559 89
imp 3533 3560
imp 3561 89
imp 3562 89
imp 3499 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3497 3577
imp 3578 89
imp 3492 3579
imp 3580 89
= 3487 1789
imp 3582 89
all 3583
imp 3584 89
imp 3585 196
= 3257 1638
imp 3587 89
all 3588
imp 3589 89
= 3400 1649
imp 3462 1874
imp 3592 89
imp 3593 89
imp 3533 3594
imp 3595 89
imp 3596 89
imp 3591 3597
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
imp 3608 89
all 3609
imp 3610 89
imp 3590 3611
imp 3612 89
imp 3586 3613
imp 3614 89
= 132 8
imp 3615 3616
imp 3581 3617
imp 3486 3618
all 3619
+ 2228 1
= 3621 1922
imp 3622 89
all 3623
imp 3624 89
imp 3625 401
= 3487 2067
imp 3627 89
all 3628
imp 3629 89
+ 1650 117
= 3631 2636
v n19
s 3633
= 174 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 993
all 3639
all 3640
s 3167
* 3642 5
s 3643
= 1648 3644
imp 3645 89
all 3646
imp 3647 89
* 1 3644
+ 3649 453
= 17 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3648 3655
imp 3656 89
imp 3657 89
imp 3641 3658
imp 3659 89
imp 3660 89
imp 954 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
= 452 3413
imp 3670 89
all 3671
imp 3672 89
+ 3418 132
= 17 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 3681 89
imp 3410 3682
imp 3683 89
imp 3684 89
imp 954 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 2589
imp 3694 89
imp 3695 89
imp 3669 3696
imp 3697 89
imp 3698 89
imp 3632 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3630 3713
imp 3714 89
imp 3626 3715
imp 3716 89
+ 2067 1
= 3718 1638
imp 3719 89
all 3720
imp 3721 89
imp 3722 402
+ 1638 1
= 3724 1781
imp 3725 89
all 3726
imp 3727 89
+ 1649 117
= 3729 1678
= 174 3633
imp 3731 89
all 3732
imp 3733 89
imp 3734 993
all 3735
all 3736
* 3167 5
s 3738
= 1648 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 453
= 17 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3752 89
imp 3737 3753
imp 3754 89
imp 3755 89
imp 954 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
= 452 3508
imp 3765 89
all 3766
imp 3767 89
+ 3513 132
= 17 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3768 3774
imp 3775 89
imp 3776 89
imp 3506 3777
imp 3778 89
imp 3779 89
imp 954 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 1979
imp 3789 89
imp 3790 89
imp 3764 3791
imp 3792 89
imp 3793 89
imp 3730 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3728 3808
imp 3809 89
imp 3723 3810
imp 3811 89
= 3718 1922
imp 3813 89
all 3814
imp 3815 89
imp 3816 196
= 3487 1781
imp 3818 89
all 3819
imp 3820 89
= 3631 1678
imp 3693 1874
imp 3823 89
imp 3824 89
imp 3764 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3821 3842
imp 3843 89
imp 3817 3844
imp 3845 89
imp 3846 2614
imp 3812 3847
imp 3717 3848
all 3849
all 3850
+ 2644 1
= 3852 451
imp 3853 89
all 3854
imp 3855 89
imp 3856 401
= 452 1687
imp 3858 89
all 3859
imp 3860 89
= 2152 3022
v n20
s 3863
= 174 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 993
all 3869
all 3870
s 3403
* 3872 5
s 3873
= 1648 3874
imp 3875 89
all 3876
imp 3877 89
* 1 3874
+ 3879 453
= 17 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3878 3885
imp 3886 89
imp 3887 89
imp 3871 3888
imp 3889 89
imp 3890 89
imp 954 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 2592
imp 3900 89
imp 3901 89
imp 3862 3902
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
imp 3861 3916
imp 3917 89
imp 3857 3918
imp 3919 89
+ 1687 1
= 3921 132
imp 3922 89
all 3923
imp 3924 89
imp 3925 402
= 133 1686
imp 3927 89
all 3928
imp 3929 89
= 2058 1640
= 174 3863
imp 3932 89
all 3933
imp 3934 89
imp 3935 993
all 3936
all 3937
* 3403 5
s 3939
= 1648 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 453
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 89
imp 3938 3954
imp 3955 89
imp 3956 89
imp 954 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 2121
imp 3966 89
imp 3967 89
imp 3931 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3930 3982
imp 3983 89
imp 3926 3984
imp 3985 89
= 3921 451
imp 3987 89
all 3988
imp 3989 89
imp 3990 196
= 452 1686
imp 3992 89
all 3993
imp 3994 89
= 2152 1640
imp 3965 2191
imp 3997 89
imp 3998 89
imp 3996 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 3995 4013
imp 4014 89
imp 3991 4015
imp 4016 89
imp 4017 2614
imp 3986 4018
imp 3920 4019
all 4020
all 4021
all 4022
spec 2621 1228 2737
spec 4023 748 4024
spec 3851 17 4025
spec 3620 1 4026
spec 3389 5 4027
mp 3153 4028 2737
mp 2910 4029 2737
mp 3081 4030 2737
subst 2724 13 8 3010 4031
subst 2724 8 2297 3003 4032
subst 2927 17 2297 4033 2983
mp 2926 2737 4034
intro 4035
+ 1 132
= 0 4037
imp 2933 89
mp 2970 2737 2737
intro 4040
intro 4041
mp 2973 2974 4042
intro 4043
dne 4044
subst 2944 2934 2937 2943 2959
subst 2939 2937 2934 4046 2961
subst 279 1452 2934 4047 2737
mp 2969 4045 4048
mp 2914 4049 2737
intro 4050
mp 4039 2737 4051
subst 2929 132 0 4052 2985
= 0 2
mp 2914 2737 2737
subst 2992 117 0 4055 2995
+ 0 0
= 1 4057
add0 0
law 4059
refl 4057
law 4061
subst 4058 4057 0 4060 4062
subst 4054 0 117 4056 4063
subst 4038 0 132 4053 4064
subst 2927 0 2297 4065 4052
mp 2926 2737 4066
intro 4067
mp 2915 4036 4068
intro 4069
dne 4070
intro 4071
mp 2917 2737 2737
intro 4073
intro 4074
mp 2919 2737 4075
intro 4076
dne 4077
mp 2917 4072 4078
intro 4079
mp 2916 2737 2737
intro 4081
intro 4082
mp 2919 2737 4083
intro 4084
dne 4085
mp 2916 4080 4086
intro 4087
mp 2920 2737 2737
intro 4089
intro 4090
mp 2922 2737 4091
intro 4092
dne 4093
mp 2920 4088 4094
intro 4095
mp 2910 2737 2737
intro 4097
intro 4098
mp 2922 2737 4099
intro 4100
dne 4101
mp 2910 4096 4102
intro 4103
mp 2923 4104 2737
mp 2926 2737 4105
intro 4106
gen 4107
mp 2925 2737 4108
intro 4109
dne 4110
intro 4111
mp 2805 2737 2737
intro 4113
intro 4114
mp 2807 2737 4115
intro 4116
dne 4117
mp 2805 4112 4118
intro 4119
mp 2803 2737 2737
intro 4121
intro 4122
mp 2807 2737 4123
intro 4124
dne 4125
mp 2803 4120 4126
intro 4127
mp 2808 2737 2737
intro 4129
intro 4130
mp 2810 2737 4131
intro 4132
dne 4133
mp 2808 4128 4134
intro 4135
mp 2798 2737 2737
intro 4137
intro 4138
mp 2810 2737 4139
intro 4140
dne 4141
mp 2798 4136 4142
intro 4143
mp 2811 4144 2737
mp 2814 2737 4145
intro 4146
gen 4147
mp 2813 2737 4148
intro 4149
dne 4150
intro 4151
mp 2728 2737 2737
intro 4153
intro 4154
mp 2730 2737 4155
intro 4156
dne 4157
mp 2728 4152 4158
intro 4159
mp 2725 2737 2737
intro 4161
intro 4162
mp 2730 2737 4163
intro 4164
dne 4165
mp 2725 4160 4166
intro 4167
mp 2731 2737 2737
intro 4169
intro 4170
mp 2733 2737 4171
intro 4172
dne 4173
mp 2731 4168 4174
intro 4175
mp 2719 2737 2737
intro 4177
intro 4178
mp 2733 2737 4179
intro 4180
dne 4181
mp 2719 4176 4182
intro 4183
mp 2734 4184 2737
mp 2738 2737 4185
intro 4186
gen 4187
mp 2736 2737 4188
intro 4189
dne 4190
intro 4191
intro 4192
intro 4193
gen 4194
gen 4195
gen 4196
gen 4197
gen 4198
intro 4199
imp 2628 2727
imp 2695 3232
imp 4202 89
imp 4203 89
imp 2671 4204
imp 4205 89
imp 4206 89
imp 2635 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 2633 4221
imp 4222 89
imp 4201 4223
imp 4224 89
imp 2719 2724
imp 4225 4226
s 1625
+ 4228 1
= 4229 1452
imp 4230 89
all 4231
imp 4232 89
imp 4233 402
= 2744 1625
imp 4235 89
all 4236
imp 4237 89
= 2749 1922
= 1648 3032
imp 4240 89
all 4241
imp 4242 89
+ 3037 453
= 17 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 3029 4252
imp 4253 89
imp 4254 89
imp 954 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 2774 1979
imp 4264 89
imp 4265 89
imp 4263 4266
imp 4267 89
imp 4268 89
imp 4239 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4238 4283
imp 4284 89
imp 4234 4285
imp 4286 89
imp 4233 196
imp 4263 2777
imp 4289 89
imp 4290 89
imp 4239 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4238 4305
imp 4306 89
imp 4288 4307
imp 4308 89
imp 4309 109
imp 4287 4310
all 4311
= 3083 117
imp 4313 89
all 4314
imp 4315 89
imp 4316 402
= 118 1824
imp 4318 89
all 4319
imp 4320 89
= 1913 2067
imp 3129 1982
imp 4323 89
imp 4324 89
imp 4322 4325
imp 4326 89
imp 4327 89
all 4328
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
imp 4321 4339
imp 4340 89
imp 4317 4341
imp 4342 89
imp 4316 196
imp 3129 2007
imp 4345 89
imp 4346 89
imp 4322 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4321 4361
imp 4362 89
imp 4344 4363
imp 4364 89
imp 4365 109
imp 4343 4366
all 4367
all 4368
spec 2033 451 2737
spec 4369 364 4370
spec 4312 17 4371
spec 4227 8 4372
mp 2613 4373 2737
= 2744 453
imp 4375 89
all 4376
imp 4377 89
imp 4378 401
= 2990 748
imp 4380 89
all 4381
imp 4382 89
+ 1373 117
= 4384 1406
= 1648 1689
imp 4386 89
all 4387
imp 4388 89
+ 1694 453
= 17 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
imp 1685 4398
imp 4399 89
imp 4400 89
imp 954 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
= 452 2069
imp 4410 89
all 4411
imp 4412 89
+ 2074 132
= 17 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4413 4419
imp 4420 89
imp 4421 89
imp 2066 4422
imp 4423 89
imp 4424 89
imp 954 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 2589
imp 4434 89
imp 4435 89
imp 4409 4436
imp 4437 89
imp 4438 89
imp 4385 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4383 4453
imp 4454 89
imp 4379 4455
imp 4456 89
= 2744 454
imp 4458 89
all 4459
imp 4460 89
imp 4461 196
= 1648 748
imp 4463 89
all 4464
imp 4465 89
= 2634 1406
imp 4409 2698
imp 4468 89
imp 4469 89
imp 4467 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4466 4484
imp 4485 89
imp 4462 4486
imp 4487 89
= 25 0
imp 2628 4489
+ 748 132
* 59 4491
= 4492 17
imp 4493 89
imp 1748 4494
imp 4495 89
imp 4496 89
imp 2695 4497
imp 4498 89
imp 4499 89
imp 2671 4500
imp 4501 89
imp 4502 89
imp 2635 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 2633 4517
imp 4518 89
imp 4490 4519
imp 4520 89
imp 4488 4521
imp 4457 4522
imp 1630 402
imp 1714 1979
imp 4525 89
imp 4526 89
imp 1677 4527
imp 4528 89
imp 4529 89
imp 1639 4530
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
imp 4541 89
all 4542
imp 4543 89
imp 1636 4544
imp 4545 89
imp 4524 4546
imp 4547 89
imp 4233 221
imp 2774 2262
imp 4550 89
imp 4551 89
imp 4263 4552
imp 4553 89
imp 4554 89
imp 4239 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4238 4569
imp 4570 89
imp 4549 4571
imp 4572 89
imp 2798 4573
imp 4548 4574
all 4575
= 2815 117
imp 4577 89
all 4578
imp 4579 89
imp 4580 402
= 118 1373
imp 4582 89
all 4583
imp 4584 89
= 1913 1781
imp 2862 1982
imp 4587 89
imp 4588 89
imp 4586 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4585 4603
imp 4604 89
imp 4581 4605
imp 4606 89
= 2815 364
imp 4608 89
all 4609
imp 4610 89
imp 4611 196
= 474 1373
imp 4613 89
all 4614
imp 4615 89
= 2457 1781
imp 2862 2496
imp 4618 89
imp 4619 89
imp 4617 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4616 4634
imp 4635 89
imp 4612 4636
imp 4637 89
= 3083 364
imp 4639 89
all 4640
imp 4641 89
imp 4642 221
= 474 1824
imp 4644 89
all 4645
imp 4646 89
= 2457 2067
imp 3129 2555
imp 4649 89
imp 4650 89
imp 4648 4651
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
imp 4662 89
all 4663
imp 4664 89
imp 4647 4665
imp 4666 89
imp 4643 4667
imp 4668 89
imp 4638 4669
imp 4607 4670
all 4671
all 4672
spec 2581 132 2737
spec 4673 117 4674
spec 4576 5 4675
spec 4523 1 4676
mp 2142 4677 2737
mp 2212 4678 2737
mp 2286 4374 4679
intro 4680
intro 4681
intro 4682
gen 4683
gen 4684
gen 4685
gen 4686
gen 4687
mp 2622 4200 4688
intro 4689
imp 1907 89
= 117 17
imp 4692 89
= 17 117
imp 4694 89
imp 2724 89
= 452 5
imp 4697 89
all 4698
imp 4699 89
imp 4696 4700
imp 1319 4701
spec 215 17 2737
spec 4702 117 4703
= 1648 5
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
= 8 453
imp 4710 89
all 4711
imp 4712 89
imp 4709 4713
spec 937 117 2737
spec 4714 17 4715
mp 4691 4716 2737
mp 1912 4704 4717
refl 17
law 4719
subst 507 17 117 2737 4720
mp 4692 2737 4721
intro 4722
mp 4695 4718 4723
= 18 0
imp 2218 4725
+ 748 453
* 59 4727
= 4728 17
imp 4729 89
imp 1748 4730
imp 4731 89
imp 4732 89
imp 2188 4733
imp 4734 89
imp 4735 89
imp 2255 4736
imp 4737 89
imp 4738 89
imp 2220 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 458 4753
imp 4754 89
imp 4726 4755
imp 4756 89
imp 2146 402
imp 2188 1979
imp 4759 89
imp 4760 89
imp 2094 4761
imp 4762 89
imp 4763 89
imp 2153 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 2151 4778
imp 4779 89
imp 4758 4780
imp 4781 89
imp 2052 401
imp 2118 2589
imp 4784 89
imp 4785 89
imp 2094 4786
imp 4787 89
imp 4788 89
imp 2059 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 2057 4803
imp 4804 89
imp 4783 4805
imp 4806 89
+ 451 5
= 4808 453
imp 4378 2727
imp 4433 3232
imp 4811 89
imp 4812 89
imp 4409 4813
imp 4814 89
imp 4815 89
imp 4385 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4383 4830
imp 4831 89
imp 4810 4832
imp 4833 89
= 118 0
imp 2628 4835
+ 1228 132
* 59 4837
= 4838 17
imp 4839 89
imp 1748 4840
imp 4841 89
imp 4842 89
imp 2695 4843
imp 4844 89
imp 4845 89
imp 2671 4846
imp 4847 89
imp 4848 89
imp 2635 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 2633 4863
imp 4864 89
imp 4836 4865
imp 4866 89
imp 4488 4867
imp 4834 4868
imp 4809 4869
+ 454 17
= 4871 748
imp 4872 4575
all 4873
+ 1452 17
= 4875 1228
imp 2819 402
imp 2886 1979
imp 4878 89
imp 4879 89
imp 2862 4880
imp 4881 89
imp 4882 89
imp 2827 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 2825 4897
imp 4898 89
imp 4877 4899
imp 4900 89
imp 3014 196
imp 3057 1874
imp 4903 89
imp 4904 89
imp 2862 4905
imp 4906 89
imp 4907 89
imp 3021 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 3019 4922
imp 4923 89
imp 4902 4924
imp 4925 89
imp 3087 221
imp 3057 2262
imp 4928 89
imp 4929 89
imp 3129 4930
imp 4931 89
imp 4932 89
imp 3093 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 3092 4947
imp 4948 89
imp 4927 4949
imp 4950 89
imp 4926 4951
imp 4901 4952
imp 4876 4953
all 4954
all 4955
= 2047 1373
= 3257 132
imp 4958 89
all 4959
imp 4960 89
imp 4961 402
= 133 1406
imp 4963 89
all 4964
imp 4965 89
= 2058 1686
imp 3303 2121
imp 4968 89
imp 4969 89
imp 4967 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4966 4984
imp 4985 89
imp 4962 4986
imp 4987 89
= 3257 451
imp 4989 89
all 4990
imp 4991 89
imp 4992 196
= 452 1406
imp 4994 89
all 4995
imp 4996 89
= 2152 1686
imp 3303 2191
imp 4999 89
imp 5000 89
imp 4998 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 4997 5015
imp 5016 89
imp 4993 5017
imp 5018 89
= 3154 451
imp 5020 89
all 5021
imp 5022 89
imp 5023 221
= 452 1789
imp 5025 89
all 5026
imp 5027 89
= 2152 1687
imp 3202 2265
imp 5030 89
imp 5031 89
imp 5029 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5028 5046
imp 5047 89
imp 5024 5048
imp 5049 89
imp 5019 5050
imp 4988 5051
imp 4957 5052
all 5053
all 5054
all 5055
spec 2293 132 2737
spec 5056 117 5057
spec 4956 1 5058
spec 4874 17 5059
spec 4870 5 5060
mp 2453 5061 2737
mp 4807 5062 2737
mp 4782 5063 2737
mp 4757 2737 5064
intro 5065
gen 5066
mp 2455 4724 5067
intro 5068
dne 5069
mp 2576 2737 5070
intro 5071
imp 2218 196
imp 2255 2191
imp 5074 89
imp 5075 89
imp 2220 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 458 5090
imp 5091 89
imp 5073 5092
imp 5093 89
= 13 51
= 474 117
imp 5096 89
all 5097
imp 5098 89
imp 5099 2295
= 118 117
imp 5101 89
all 5102
imp 5103 89
= 1913 748
imp 1973 2362
imp 5106 89
imp 5107 89
imp 1816 5108
imp 5109 89
imp 5110 89
imp 5105 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5104 5125
imp 5126 89
imp 5100 5127
imp 5128 89
imp 5099 402
imp 1816 1982
imp 5131 89
imp 5132 89
imp 5105 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5104 5147
imp 5148 89
imp 5130 5149
imp 5150 89
= 452 132
imp 5152 89
all 5153
imp 5154 89
imp 5155 401
= 133 132
imp 5157 89
all 5158
imp 5159 89
= 2058 1228
imp 1949 4786
imp 5162 89
imp 5163 89
imp 5161 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5160 5178
imp 5179 89
imp 5156 5180
imp 5181 89
imp 5155 196
imp 2118 1874
imp 5184 89
imp 5185 89
imp 1949 5186
imp 5187 89
imp 5188 89
imp 5161 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5160 5203
imp 5204 89
imp 5183 5205
imp 5206 89
imp 5207 495
imp 5182 5208
= 1648 453
imp 5210 89
all 5211
imp 5212 89
imp 5213 402
= 2990 453
imp 5215 89
all 5216
imp 5217 89
= 4384 1373
imp 4433 1979
imp 5220 89
imp 5221 89
imp 2094 5222
imp 5223 89
imp 5224 89
imp 5219 5225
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
imp 5218 5239
imp 5240 89
imp 5214 5241
imp 5242 89
imp 5213 196
imp 4433 1874
imp 5245 89
imp 5246 89
imp 2094 5247
imp 5248 89
imp 5249 89
imp 5219 5250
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
imp 5261 89
all 5262
imp 5263 89
imp 5218 5264
imp 5265 89
imp 5244 5266
imp 5267 89
imp 5268 109
imp 5243 5269
all 5270
= 2744 117
imp 5272 89
all 5273
imp 5274 89
imp 5275 402
= 118 748
imp 5277 89
all 5278
imp 5279 89
= 1913 1406
imp 4409 1982
imp 5282 89
imp 5283 89
imp 5281 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5280 5298
imp 5299 89
imp 5276 5300
imp 5301 89
imp 5275 196
imp 4409 2007
imp 5304 89
imp 5305 89
imp 5281 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5280 5320
imp 5321 89
imp 5303 5322
imp 5323 89
imp 5324 109
imp 5302 5325
all 5326
all 5327
spec 2033 17 2737
spec 5328 17 5329
spec 5271 5 5330
spec 5209 51 5331
imp 411 401
= 2058 132
imp 2332 4786
imp 5335 89
imp 5336 89
imp 5334 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 1319 5351
imp 5352 89
imp 5333 5353
imp 5354 89
subst 5355 117 17 2737 2737
mp 5151 5332 5356
spec 2386 17 2737
mp 5129 5357 5358
subst 534 5 51 5359 2988
= 239 51
imp 2212 196
imp 2146 5362
= 2744 17
imp 5364 89
all 5365
imp 5366 89
imp 5367 196
= 25 748
imp 5369 89
all 5370
imp 5371 89
= 1779 1406
imp 4409 1877
imp 5374 89
imp 5375 89
imp 5373 5376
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
imp 5372 5390
imp 5391 89
imp 5368 5392
imp 5393 89
imp 5394 196
imp 5367 5395
all 5396
spec 1902 117 2737
spec 5397 173 5398
spec 5363 1 5399
= 7 451
imp 5401 89
all 5402
imp 5403 89
subst 2992 117 17 2737 2995
spec 97 173 2737
subst 5404 17 117 5405 5406
mp 2451 5400 5407
mp 2517 5408 2737
subst 247 1 0 5409 2998
add0 51
law 5411
subst 5361 0 1 5410 5412
subst 5095 51 5 5360 5413
subst 3004 8 51 5414 3009
imp 5404 2295
= 2152 132
imp 2188 2362
imp 5418 89
imp 5419 89
imp 2332 5420
imp 5421 89
imp 5422 89
imp 5417 5423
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
imp 4700 5437
imp 5438 89
imp 5416 5439
imp 5440 89
= 364 198
refl 173
law 5443
subst 5442 17 117 5405 5444
spec 2386 173 2737
subst 5441 173 364 5445 5446
subst 5094 51 8 5415 5447
mp 2576 2737 5448
intro 5449
mp 4693 5072 5450
intro 5451
dne 5452
mp 2576 2737 5453
intro 5454
= 13 0
imp 2052 196
imp 2094 5186
imp 5458 89
imp 5459 89
imp 2059 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 2057 5474
imp 5475 89
imp 5457 5476
imp 5477 89
imp 5478 196
imp 2052 5479
spec 5397 17 5398
spec 5480 5 5481
mp 1907 5482 2737
mp 2003 5483 2737
subst 534 5 0 5484 2988
= 2 0
= 118 364
imp 5487 89
all 5488
imp 5489 89
imp 1319 4708
imp 2052 5491
= 2744 5
imp 5493 89
all 5494
imp 5495 89
imp 113 5496
imp 5367 5497
all 5498
spec 130 364 2737
spec 5499 17 5500
spec 5492 173 5501
mp 1907 5502 2737
spec 107 17 2737
mp 5490 5503 5504
mp 2451 5400 5505
mp 2517 5506 2737
subst 247 1 0 5507 2998
subst 5486 0 1 5508 4060
subst 5456 0 5 5485 5509
subst 3004 8 0 5510 3009
= 2214 5
imp 5512 89
all 5513
imp 5514 89
imp 5515 2388
= 8 454
imp 5517 89
all 5518
imp 5519 89
= 2297 1824
imp 2255 2423
imp 5522 89
imp 5523 89
imp 5521 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5520 5538
imp 5539 89
imp 5516 5540
imp 5541 89
imp 5515 5542
spec 2446 364 2737
spec 5543 173 5544
= 2214 6
imp 5546 89
all 5547
imp 5548 89
imp 4708 5549
spec 180 364 2737
spec 5550 17 5551
mp 1907 5552 2737
mp 2522 5545 5553
subst 5094 0 8 5511 5554
mp 2576 2737 5555
intro 5556
mp 4691 5455 5557
intro 5558
dne 5559
intro 5560
intro 5561
gen 5562
gen 5563
gen 5564
gen 5565
mp 2582 4690 5566
intro 5567
refl 0
law 5569
intro 5570
mp 2389 2737 5571
= 174 17
imp 5573 89
all 5574
imp 5575 89
spec 186 5 2737
= 474 5
imp 5578 89
all 5579
imp 5580 89
imp 113 5581
imp 1869 5582
= 452 17
imp 5584 89
all 5585
imp 5586 89
imp 113 4700
imp 5587 5588
all 5589
spec 130 6 2737
spec 5590 1 5591
spec 5583 5 5592
mp 191 5593 2737
mp 209 5594 2737
mp 5576 5577 5595
intro 5596
dne 5597
intro 5598
mp 2441 5572 5599
intro 5600
intro 5601
gen 5602
gen 5603
mp 2447 5568 5604
intro 5605
spec 1496 1 2737
imp 5576 2295
= 25 17
imp 5609 89
all 5610
imp 5611 89
= 1779 453
imp 1851 2362
imp 5614 89
imp 5615 89
imp 2414 5616
imp 5617 89
imp 5618 89
imp 5613 5619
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
imp 5612 5633
imp 5634 89
imp 5608 5635
imp 5636 89
* 52 51
= 5638 1
+ 5 0
= 5640 5
+ 17 0
= 5642 17
= 2357 5
imp 5644 5129
imp 1521 5645
imp 1619 5646
imp 1619 5647
imp 5643 5648
+ 117 0
= 5650 117
= 1648 1723
imp 5652 89
all 5653
imp 5654 89
+ 1728 453
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5655 5661
imp 5662 89
imp 5663 89
imp 1721 5664
imp 5665 89
imp 5666 89
imp 954 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
= 452 1723
imp 5676 89
all 5677
imp 5678 89
+ 1728 132
= 17 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
imp 5687 89
imp 1721 5688
imp 5689 89
imp 5690 89
imp 954 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5155 2295
imp 2118 2362
imp 5701 89
imp 5702 89
imp 1949 5703
imp 5704 89
imp 5705 89
imp 5161 5706
imp 5707 89
imp 5708 89
all 5709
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
imp 5160 5720
imp 5721 89
imp 5700 5722
imp 5723 89
imp 2358 5724
imp 1521 5725
imp 5699 5726
imp 5675 5727
imp 5651 5728
all 5729
+ 132 0
= 5731 132
imp 5213 2295
imp 4433 2362
imp 5734 89
imp 5735 89
imp 2094 5736
imp 5737 89
imp 5738 89
imp 5219 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5218 5753
imp 5754 89
imp 5733 5755
imp 5756 89
imp 2358 5757
imp 1521 5758
imp 2356 5759
imp 2332 5760
imp 5732 5761
all 5762
all 5763
= 2744 748
imp 5765 89
all 5766
imp 5767 89
imp 5768 2295
= 1632 748
imp 5770 89
all 5771
imp 5772 89
= 1637 1406
imp 1714 2362
imp 5775 89
imp 5776 89
imp 4409 5777
imp 5778 89
imp 5779 89
imp 5774 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5773 5794
imp 5795 89
imp 5769 5796
imp 5797 89
imp 2358 5798
imp 1748 5799
imp 1851 5800
imp 2414 5801
imp 5613 5802
all 5803
all 5804
all 5805
= 1626 1228
imp 5807 89
all 5808
imp 5809 89
imp 5810 712
= 2821 1228
imp 5812 89
all 5813
imp 5814 89
= 2826 1638
imp 2886 1754
imp 5817 89
imp 5818 89
imp 1677 5819
imp 5820 89
imp 5821 89
imp 5816 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5815 5836
imp 5837 89
imp 5811 5838
imp 5839 89
imp 1853 5840
imp 1748 5841
imp 1973 5842
imp 1816 5843
imp 5105 5844
all 5845
all 5846
all 5847
all 5848
= 1779 1228
= 2815 748
imp 5851 89
all 5852
imp 5853 89
imp 5854 712
= 1632 1373
imp 5856 89
all 5857
imp 5858 89
= 1637 1781
imp 2862 1757
imp 5861 89
imp 5862 89
imp 5860 5863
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
imp 5859 5877
imp 5878 89
imp 5855 5879
imp 5880 89
imp 1853 5881
imp 1748 5882
imp 1851 5883
imp 1949 5884
imp 5850 5885
all 5886
all 5887
all 5888
all 5889
all 5890
spec 2045 5 2737
spec 5891 5 5892
spec 5849 51 5893
spec 5806 0 5894
spec 5764 1 5895
spec 5730 1 5896
spec 5649 51 5897
add0 5
law 5899
mp 5641 5898 5900
mp 1451 5901 2737
mp 1451 5902 2737
mp 1008 5903 2737
* 5 51
* 5905 51
= 5906 1
spec 53 1 2737
= 5906 52
refl 5638
law 5910
subst 5909 52 1 5908 5911
subst 5907 52 1 5908 5912
mp 5639 5904 5913
mp 5637 2737 5914
intro 5915
gen 5916
mp 1495 5607 5917
intro 5918
dne 5919
gen 5920
mp 2387 5606 5921
intro 5922
= 474 1826
imp 5924 89
all 5925
imp 5926 89
+ 1831 117
= 17 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5927 5933
imp 5934 89
imp 5935 89
imp 1823 5936
imp 5937 89
imp 5938 89
imp 954 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
spec 1496 132 2737
imp 2628 4725
imp 2695 4733
imp 5952 89
imp 5953 89
imp 2671 5954
imp 5955 89
imp 5956 89
imp 2635 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 2633 5971
imp 5972 89
imp 5951 5973
imp 5974 89
= 616 0
imp 4233 5976
+ 1228 748
* 59 5978
= 5979 17
imp 5980 89
imp 1748 5981
imp 5982 89
imp 5983 89
imp 2774 5984
imp 5985 89
imp 5986 89
imp 4263 5987
imp 5988 89
imp 5989 89
imp 4239 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 4238 6004
imp 6005 89
imp 5977 6006
imp 6007 89
= 2297 0
imp 3087 6009
+ 1373 1228
* 59 6011
= 6012 17
imp 6013 89
imp 1748 6014
imp 6015 89
imp 6016 89
imp 3057 6017
imp 6018 89
imp 6019 89
imp 3129 6020
imp 6021 89
imp 6022 89
imp 3093 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 3092 6037
imp 6038 89
imp 6010 6039
imp 6040 89
* 454 1
* 1722 6042
* 6043 2297
* 1625 17
= 6044 6045
= 174 1922
imp 6047 89
all 6048
imp 6049 89
imp 6050 993
all 6051
all 6052
* 1824 117
s 6054
+ 6055 1
* 3082 5
s 6057
= 6056 6058
imp 6059 89
all 6060
imp 6061 89
* 1 6058
+ 6063 6054
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6062 6069
imp 6070 89
imp 6071 89
imp 6053 6072
imp 6073 89
imp 6074 89
imp 954 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
* 1789 132
s 6084
+ 6085 1
= 6086 2468
imp 6087 89
all 6088
imp 6089 89
+ 2473 6084
= 17 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6090 6096
imp 6097 89
imp 6098 89
imp 2465 6099
imp 6100 89
imp 6101 89
imp 954 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
* 1922 453
s 6111
+ 6112 1
= 6113 2163
imp 6114 89
all 6115
imp 6116 89
+ 2168 6111
= 17 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6117 6123
imp 6124 89
imp 6125 89
imp 2160 6126
imp 6127 89
imp 6128 89
imp 954 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
+ 1452 454
= 6138 1625
+ 1625 1452
= 6140 1824
* 2067 748
s 6142
+ 6143 1
= 6144 2230
imp 6145 89
all 6146
imp 6147 89
+ 2235 6142
= 17 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6148 6154
imp 6155 89
imp 6156 89
imp 2227 6157
imp 6158 89
imp 6159 89
imp 954 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
= 474 2468
imp 6169 89
all 6170
imp 6171 89
+ 2473 117
= 17 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
imp 6180 89
imp 2465 6181
imp 6182 89
imp 6183 89
imp 954 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
* 6045 1
* 6193 2256
= 6194 6054
= 2256 0
imp 3158 6196
+ 1406 1373
* 59 6198
= 6199 17
imp 6200 89
imp 1748 6201
imp 6202 89
imp 6203 89
imp 3226 6204
imp 6205 89
imp 6206 89
imp 3202 6207
imp 6208 89
imp 6209 89
imp 3165 6210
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
imp 3163 6224
imp 6225 89
imp 6197 6226
imp 6227 89
imp 6195 6228
imp 6192 6229
imp 6137 6230
imp 6168 6231
imp 6141 6232
+ 1824 1625
= 6234 1789
* 1687 1228
s 6236
+ 6237 1
= 6238 2646
imp 6239 89
all 6240
imp 6241 89
+ 2651 6236
= 17 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
imp 6250 89
imp 2643 6251
imp 6252 89
imp 6253 89
imp 954 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
= 474 2163
imp 6263 89
all 6264
imp 6265 89
+ 2168 117
= 17 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6266 6272
imp 6273 89
imp 6274 89
imp 2160 6275
imp 6276 89
imp 6277 89
imp 954 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
= 4728 6084
= 4727 0
imp 3394 6288
+ 1638 1406
* 59 6290
= 6291 17
imp 6292 89
imp 1748 6293
imp 6294 89
imp 6295 89
imp 3462 6296
imp 6297 89
imp 6298 89
imp 3438 6299
imp 6300 89
imp 6301 89
imp 3401 6302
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
imp 6313 89
all 6314
imp 6315 89
imp 3399 6316
imp 6317 89
imp 6289 6318
imp 6319 89
imp 6287 6320
imp 6286 6321
imp 2695 6322
imp 6262 6323
imp 6235 6324
all 6325
+ 1789 1824
= 6327 1922
= 474 2230
imp 6329 89
all 6330
imp 6331 89
+ 2235 117
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6332 6338
imp 6339 89
imp 6340 89
imp 2227 6341
imp 6342 89
imp 6343 89
imp 954 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
= 5978 0
imp 3625 6353
+ 1781 1638
* 59 6355
= 6356 17
imp 6357 89
imp 1748 6358
imp 6359 89
imp 6360 89
imp 3693 6361
imp 6362 89
imp 6363 89
imp 3669 6364
imp 6365 89
imp 6366 89
imp 3632 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 3630 6381
imp 6382 89
imp 6354 6383
imp 6384 89
imp 5980 6385
imp 6352 6386
imp 2774 6387
imp 4263 6388
imp 6328 6389
all 6390
all 6391
= 3852 2067
imp 6393 89
all 6394
imp 6395 89
= 6011 0
imp 6396 6397
= 3718 1687
imp 6399 89
all 6400
imp 6401 89
+ 2636 117
= 6403 3022
= 452 3644
imp 6405 89
all 6406
imp 6407 89
+ 3649 132
= 17 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6408 6414
imp 6415 89
imp 6416 89
imp 3641 6417
imp 6418 89
imp 6419 89
imp 954 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
+ 1686 1781
* 59 6429
= 6430 17
imp 6431 89
imp 1748 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
imp 6437 89
imp 3899 6438
imp 6439 89
imp 6440 89
imp 6404 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6402 6455
imp 6456 89
imp 6398 6457
imp 6458 89
imp 6013 6459
imp 1748 6460
imp 3057 6461
imp 3129 6462
imp 3093 6463
all 6464
all 6465
all 6466
+ 3030 1
= 6468 1687
imp 6469 89
all 6470
imp 6471 89
imp 6472 712
= 3921 1650
imp 6474 89
all 6475
imp 6476 89
+ 3022 117
= 6478 3094
v n21
s 6480
= 174 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 993
all 6486
all 6487
s 3634
* 6489 5
s 6490
= 1648 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 453
= 17 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
imp 6504 89
imp 6488 6505
imp 6506 89
imp 6507 89
imp 954 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
= 452 3874
imp 6517 89
all 6518
imp 6519 89
+ 3879 132
= 17 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6520 6526
imp 6527 89
imp 6528 89
imp 3871 6529
imp 6530 89
imp 6531 89
imp 954 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 1754
imp 6541 89
imp 6542 89
imp 6516 6543
imp 6544 89
imp 6545 89
imp 6479 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6477 6560
imp 6561 89
imp 6473 6562
imp 6563 89
imp 1853 6564
imp 1748 6565
imp 3226 6566
imp 3202 6567
imp 3165 6568
all 6569
all 6570
all 6571
all 6572
= 1779 1650
+ 3102 1
= 6575 748
imp 6576 89
all 6577
imp 6578 89
imp 6579 712
= 1632 2636
imp 6581 89
all 6582
imp 6583 89
= 1637 3167
v n22
s 6586
= 174 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 993
all 6592
all 6593
s 3864
* 6595 5
s 6596
= 1648 6597
imp 6598 89
all 6599
imp 6600 89
* 1 6597
+ 6602 453
= 17 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6601 6608
imp 6609 89
imp 6610 89
imp 6594 6611
imp 6612 89
imp 6613 89
imp 954 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 1757
imp 6623 89
imp 6624 89
imp 6585 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6584 6639
imp 6640 89
imp 6580 6641
imp 6642 89
imp 1853 6643
imp 1748 6644
imp 1851 6645
imp 3438 6646
imp 6574 6647
all 6648
all 6649
all 6650
all 6651
all 6652
spec 2045 1625 2737
spec 6653 1452 6654
spec 6573 2297 6655
spec 6467 454 6656
spec 6392 6045 6657
spec 6326 1722 6658
spec 6233 6042 6659
= 6140 1
+ 1452 453
s 6662
+ 1625 748
s 6664
= 6665 198
refl 6663
law 6667
subst 6666 6662 1228 2737 6668
+ 453 748
+ 51 6670
+ 51 6671
= 1 6665
= 6665 1
+ 6671 51
+ 748 1228
+ 51 6676
+ 6677 51
= 6678 1
+ 6670 51
+ 51 6680
+ 6676 51
+ 51 6682
= 6683 239
= 6682 1
+ 453 2937
+ 748 239
+ 51 1632
= 6687 6688
+ 1228 8
+ 5 2821
= 6690 6691
all 6692
spec 34 453 2737
spec 6693 51 6694
spec 6689 748 6695
+ 453 2934
+ 748 2935
= 6698 1632
refl 6697
law 6700
subst 6699 2934 2937 2943 6701
+ 6676 1
+ 748 2821
= 6703 6704
+ 1228 5
+ 6706 1
= 6707 6690
all 6708
spec 23 453 2737
spec 6709 748 6710
spec 6705 51 6711
subst 6685 6697 6686 6702 6712
subst 6685 6686 6671 6696 6713
refl 6681
law 6715
subst 6684 6680 6671 6714 6716
+ 6677 1
+ 51 6703
= 6718 6719
+ 51 5
+ 6721 1
+ 51 8
= 6722 6723
all 6724
spec 23 51 2737
spec 6725 6670 6726
spec 6720 51 6727
subst 6679 6681 6672 6717 6728
s 6671
= 1 6678
+ 6671 0
s 6732
+ 6677 0
s 6734
= 6735 198
add0 6671
law 6737
refl 6733
law 6739
subst 6736 6732 6671 6738 6740
addS 6671 0
law 6742
subst 6679 6733 6730 6741 6743
refl 6675
law 6745
subst 6731 6675 6730 6744 6746
= 6664 1
+ 2937 453
+ 51 1228
+ 6750 748
= 6751 1
+ 51 4727
+ 51 5978
= 6754 239
spec 2941 453 2942
refl 6753
law 6757
subst 6755 4727 6670 6756 6758
+ 6750 1
+ 51 2821
= 6760 6761
spec 6725 748 6726
spec 6762 453 6763
subst 6752 6753 6671 6759 6764
+ 1 748
= 6664 6766
refl 6662
law 6768
subst 6767 1452 2937 2961 6769
subst 6748 6749 6671 6765 6770
subst 6666 6662 6671 6771 6668
subst 6674 6730 6675 6747 6772
subst 6674 6675 6672 6729 6773
subst 6673 6663 6672 6774 6668
+ 51 453
+ 2937 6776
+ 6750 2937
= 6778 1
+ 748 6776
+ 51 6780
+ 1228 2937
+ 51 6782
= 6783 239
= 6782 1
+ 1228 239
= 6786 6761
+ 1373 8
+ 5 3263
= 6788 6789
all 6790
spec 34 748 2737
spec 6791 51 6792
spec 6787 453 6793
subst 6785 6753 6671 6759 6794
refl 6781
law 6796
subst 6784 6780 6671 6795 6797
spec 6762 6776 6763
subst 6779 6781 6672 6798 6799
+ 2937 454
+ 6750 1452
= 6802 6760
= 1452 1
+ 453 51
= 1632 6766
spec 15 453 2737
spec 6806 51 6807
= 1 2934
= 2934 1
+ 453 0
s 6811
= 2946 198
add0 453
law 6814
refl 6812
law 6816
subst 6813 6811 453 6815 6817
addS 453 0
law 6819
subst 6810 6812 454 6818 6820
refl 6805
law 6822
subst 6809 6805 454 6821 6823
subst 6804 6805 6776 6808 6824
refl 6801
law 6826
subst 6803 454 6776 6825 6827
+ 1 1452
= 6140 6829
refl 6138
law 6831
subst 6830 1452 2937 2961 6832
subst 6661 6801 6777 6828 6833
subst 6661 6777 6672 6800 6834
subst 6661 6672 6663 6775 6835
subst 6661 6663 1625 6669 6836
mp 6139 6660 6837
= 474 2069
imp 6839 89
all 6840
imp 6841 89
+ 2074 117
= 17 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6842 6848
imp 6849 89
imp 6850 89
imp 2066 6851
imp 6852 89
imp 6853 89
imp 954 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
* 2067 117
s 6863
+ 6864 1
= 6865 2230
imp 6866 89
all 6867
imp 6868 89
+ 2235 6863
= 17 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 6877 89
imp 2227 6878
imp 6879 89
imp 6880 89
imp 954 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6862 6889
spec 1492 1228 2737
spec 6890 17 6891
mp 1949 6892 2737
mp 6137 6838 6893
= 474 1924
imp 6895 89
all 6896
imp 6897 89
+ 1929 117
= 17 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
imp 6906 89
imp 1921 6907
imp 6908 89
imp 6909 89
imp 954 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
* 1922 117
s 6919
+ 6920 1
= 6921 2163
imp 6922 89
all 6923
imp 6924 89
+ 2168 6919
= 17 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
imp 6933 89
imp 2160 6934
imp 6935 89
imp 6936 89
imp 954 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6918 6945
spec 1492 748 2737
spec 6946 5 6947
mp 1973 6948 2737
mp 6110 6894 6949
= 474 1791
imp 6951 89
all 6952
imp 6953 89
+ 1796 117
= 17 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6954 6960
imp 6961 89
imp 6962 89
imp 1788 6963
imp 6964 89
imp 6965 89
imp 954 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
* 1789 117
s 6975
+ 6976 1
= 6977 2468
imp 6978 89
all 6979
imp 6980 89
+ 2473 6975
= 17 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6981 6987
imp 6988 89
imp 6989 89
imp 2465 6990
imp 6991 89
imp 6992 89
imp 954 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 6974 7001
spec 1492 453 2737
spec 7002 1 7003
mp 5947 7004 2737
mp 6083 6950 7005
* 6045 1722
* 7007 2256
= 7008 1
* 5 6042
* 7010 132
* 1452 7011
* 1722 1
* 7013 117
* 454 7014
+ 7012 7015
* 17 1722
* 7017 453
* 1625 7018
* 6045 5
* 7020 132
* 1452 7021
+ 7019 7022
= 7023 1
* 1452 17
* 454 17
+ 7025 7026
* 1625 117
* 1452 117
+ 7028 7029
* 198 117
= 7030 7031
= 1 1373
= 1 6664
subst 7034 6662 1228 2737 6769
refl 1228
law 7036
subst 7033 1228 6662 7035 7037
= 7030 1
* 17 453
* 17 748
+ 7040 7041
+ 17 7042
+ 17 7043
* 6663 17
* 6665 117
= 1 7046
= 7046 1
* 6672 17
+ 51 6677
* 7050 117
= 7051 1
* 51 17
* 6671 17
+ 7053 7054
* 51 117
* 6677 117
+ 7056 7057
= 7058 1
+ 17 7054
+ 117 7057
= 7061 118
= 7057 1
* 6670 17
+ 7053 7064
* 6676 117
+ 7056 7066
= 7067 1
+ 17 7064
+ 117 7066
= 7070 118
= 7066 1
* 453 17
* 748 17
+ 7073 7074
* 748 117
* 1228 117
+ 7076 7077
= 7078 1
+ 7040 7074
* 117 748
+ 7081 7077
+ 7081 1
= 7082 7083
* 1228 1
* 1 1228
= 7085 7086
spec 66 748 2737
spec 7087 17 7088
refl 7080
law 7090
subst 7084 7074 7041 7089 7091
+ 1 7077
= 7078 7093
* 1 748
= 751 7095
spec 66 453 2737
spec 7096 17 7097
refl 7075
law 7099
subst 7094 7073 7040 7098 7100
subst 7079 7080 7042 7092 7101
* 6676 1
+ 751 7085
= 7103 7104
* 6706 1
+ 7085 59
= 7106 7107
all 7108
spec 80 453 2737
spec 7109 748 7110
spec 7105 17 7111
subst 7072 7075 7042 7102 7112
refl 7069
law 7114
subst 7071 7064 7042 7113 7115
+ 1 7066
= 7067 7117
spec 56 17 2737
refl 7065
law 7120
subst 7118 7053 17 7119 7121
subst 7068 7069 7043 7116 7122
* 6677 1
+ 55 7103
= 7124 7125
* 6721 1
+ 55 59
= 7127 7128
all 7129
spec 80 51 2737
spec 7130 6670 7131
spec 7126 17 7132
subst 7063 7065 7043 7123 7133
refl 7060
law 7135
subst 7062 7054 7043 7134 7136
+ 1 7057
= 7058 7138
refl 7055
law 7140
subst 7139 7053 17 7119 7141
subst 7059 7060 7044 7137 7142
* 7050 1
+ 55 7124
= 7144 7145
spec 7130 6671 7131
spec 7146 17 7147
subst 7052 7055 7044 7143 7148
* 1 117
= 7046 7150
refl 7045
law 7152
subst 7151 6663 6672 6774 7153
subst 7048 7049 7044 7149 7154
subst 7047 7045 7044 7155 7153
+ 17 7041
+ 17 7040
+ 7157 7158
* 117 1228
+ 117 7160
+ 117 7081
+ 7161 7162
= 7163 1
+ 7041 7158
+ 17 7165
+ 7160 7162
+ 117 7167
= 7168 118
= 7167 1
+ 7041 7040
+ 17 7171
+ 7160 7081
+ 117 7173
= 7174 118
+ 7160 1
+ 1 7160
= 7176 7177
spec 15 7041 2737
spec 7178 7040 7179
refl 7172
law 7181
subst 7175 7171 7042 7180 7182
+ 7160 118
+ 117 7176
= 7184 7185
* 132 1373
+ 7187 8
+ 7187 1
+ 5 7189
= 7188 7190
all 7191
spec 34 7041 2737
spec 7192 17 7193
spec 7186 7040 7194
subst 7170 7172 7043 7183 7195
refl 7166
law 7197
subst 7169 7165 7043 7196 7198
+ 7161 1
= 7200 7185
+ 132 5
+ 7202 1
+ 132 8
= 7203 7204
all 7205
spec 23 17 2737
spec 7206 7041 7207
spec 7201 7158 7208
subst 7164 7166 7044 7199 7209
+ 7157 7026
+ 7161 7029
= 7212 7200
= 7029 1
* 6776 17
* 2937 117
= 7216 1
+ 7053 7073
+ 7056 7076
= 7219 1
+ 17 7073
+ 117 7076
= 7222 118
refl 7221
law 7224
subst 7223 7073 7040 7098 7225
+ 1 7076
= 7219 7227
refl 7218
law 7229
subst 7228 7053 17 7119 7230
subst 7220 7221 7158 7226 7231
* 2937 1
+ 55 751
= 7233 7234
spec 7130 453 7131
spec 7235 17 7236
subst 7217 7218 7158 7232 7237
= 7029 7150
refl 7026
law 7240
subst 7239 454 6776 6825 7241
subst 7214 7215 7158 7238 7242
refl 7211
law 7244
subst 7213 7026 7158 7243 7245
+ 1 7029
= 7030 7247
= 7028 1
* 2937 17
* 6750 117
= 7251 1
+ 7053 7074
+ 7056 7077
= 7254 1
+ 17 7074
+ 117 7077
= 7257 118
refl 7256
law 7259
subst 7258 7074 7041 7089 7260
= 7254 7093
refl 7253
law 7263
subst 7262 7053 17 7119 7264
subst 7255 7256 7157 7261 7265
* 6750 1
+ 55 7085
= 7267 7268
spec 7130 748 7131
spec 7269 17 7270
subst 7252 7253 7157 7266 7271
= 7028 7150
refl 7025
law 7274
subst 7273 1452 2937 2961 7275
subst 7249 7250 7157 7272 7276
refl 7027
law 7278
subst 7248 7025 7157 7277 7279
subst 7039 7211 7159 7246 7280
subst 7039 7159 7044 7210 7281
subst 7039 7044 7045 7156 7282
subst 7032 6662 1228 7038 7283
* 1625 1
+ 7285 7022
= 7286 7030
= 1 7018
+ 748 454
= 7289 1228
imp 2819 712
imp 2862 5819
imp 7292 89
imp 7293 89
imp 2827 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 2825 7308
imp 7309 89
imp 7291 7310
imp 7311 89
= 453 0
imp 3261 7313
* 59 1406
= 7315 17
imp 7316 89
imp 1748 7317
imp 7318 89
imp 7319 89
imp 3327 7320
imp 7321 89
imp 7322 89
imp 3303 7323
imp 7324 89
imp 7325 89
imp 3269 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 3267 7340
imp 7341 89
imp 7314 7342
imp 7343 89
+ 1228 1452
= 7345 1373
= 2744 2069
imp 7347 89
all 7348
imp 7349 89
+ 2074 748
= 17 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7350 7356
imp 7357 89
imp 7358 89
imp 2066 7359
imp 7360 89
imp 7361 89
imp 954 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
* 70 453
= 7371 117
imp 6192 7372
imp 1949 7373
imp 7370 7374
imp 7346 7375
imp 7344 7376
= 748 0
imp 3491 7378
* 59 1638
= 7380 17
imp 7381 89
imp 1748 7382
imp 7383 89
imp 7384 89
imp 3557 7385
imp 7386 89
imp 7387 89
imp 3533 7388
imp 7389 89
imp 7390 89
imp 3499 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 3497 7405
imp 7406 89
imp 7379 7407
imp 7408 89
+ 1373 1625
= 7410 1406
= 1626 1689
imp 7412 89
all 7413
imp 7414 89
+ 1694 1228
= 17 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7415 7421
imp 7422 89
imp 7423 89
imp 1685 7424
imp 7425 89
imp 7426 89
imp 954 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
= 2584 132
imp 6286 7436
imp 4433 7437
imp 7435 7438
imp 7411 7439
imp 7409 7440
all 7441
= 1228 0
imp 3722 7443
* 59 1781
= 7445 17
imp 7446 89
imp 1748 7447
imp 7448 89
imp 7449 89
imp 3788 7450
imp 7451 89
imp 7452 89
imp 3764 7453
imp 7454 89
imp 7455 89
imp 3730 7456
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
imp 3728 7470
imp 7471 89
imp 7444 7472
imp 7473 89
+ 1406 1824
= 7475 1638
imp 6352 3228
imp 1714 7477
imp 1677 7478
imp 7476 7479
imp 7474 7480
all 7481
all 7482
= 3921 1781
imp 7484 89
all 7485
imp 7486 89
= 1373 0
imp 7487 7488
+ 1781 1
= 7490 1686
imp 7491 89
all 7492
imp 7493 89
+ 1678 117
= 7495 1640
= 452 3739
imp 7497 89
all 7498
imp 7499 89
+ 3744 132
= 17 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7500 7506
imp 7507 89
imp 7508 89
imp 3737 7509
imp 7510 89
imp 7511 89
imp 954 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
* 59 1686
= 7521 17
imp 7522 89
imp 1748 7523
imp 7524 89
imp 7525 89
imp 7520 7526
imp 7527 89
imp 7528 89
imp 3965 7529
imp 7530 89
imp 7531 89
imp 7496 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7494 7546
imp 7547 89
imp 7489 7548
imp 7549 89
imp 1748 1750
imp 2886 7551
imp 2862 7552
imp 2827 7553
imp 7550 7554
all 7555
all 7556
all 7557
+ 1650 1
= 7559 1686
imp 7560 89
all 7561
imp 7562 89
imp 7563 712
+ 1686 1
= 7565 1649
imp 7566 89
all 7567
imp 7568 89
+ 1640 117
= 7570 2828
= 174 6480
imp 7572 89
all 7573
imp 7574 89
imp 7575 993
all 7576
all 7577
* 3634 5
s 7579
= 1648 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 453
= 17 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
imp 7593 89
imp 7578 7594
imp 7595 89
imp 7596 89
imp 954 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
= 452 3940
imp 7606 89
all 7607
imp 7608 89
+ 3945 132
= 17 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7609 7615
imp 7616 89
imp 7617 89
imp 3938 7618
imp 7619 89
imp 7620 89
imp 954 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 1754
imp 7630 89
imp 7631 89
imp 7605 7632
imp 7633 89
imp 7634 89
imp 7571 7635
imp 7636 89
imp 7637 89
all 7638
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
imp 7569 7649
imp 7650 89
imp 7564 7651
imp 7652 89
imp 3327 1854
imp 3303 7654
imp 3269 7655
imp 7653 7656
all 7657
all 7658
all 7659
all 7660
+ 2636 1
= 7662 748
imp 7663 89
all 7664
imp 7665 89
imp 7666 712
= 1632 1678
imp 7668 89
all 7669
imp 7670 89
= 1637 3166
= 174 6586
imp 7673 89
all 7674
imp 7675 89
imp 7676 993
all 7677
all 7678
* 3864 5
s 7680
= 1648 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 453
= 17 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
imp 7694 89
imp 7679 7695
imp 7696 89
imp 7697 89
imp 954 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 1757
imp 7707 89
imp 7708 89
imp 7672 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7671 7723
imp 7724 89
imp 7667 7725
imp 7726 89
= 1779 1649
imp 3533 1855
imp 7728 7729
imp 7727 7730
all 7731
all 7732
all 7733
all 7734
all 7735
spec 1864 1228 2737
spec 7736 748 7737
spec 7661 132 7738
spec 7558 454 7739
spec 7483 17 7740
spec 7442 5 7741
spec 7377 6042 7742
mp 7312 7743 2737
= 7345 1
subst 7034 6662 6671 6771 6769
= 7345 2821
refl 7289
law 7748
subst 7747 454 6776 6825 7749
subst 7745 6780 6671 6795 7750
subst 7745 6671 6662 7746 7751
subst 7745 6662 1228 2737 7752
mp 7290 7744 7753
mp 1949 7754 2737
mp 1973 7755 2737
mp 6083 7756 7005
refl 7011
law 7758
subst 7288 7011 17 7757 7759
* 1452 1
+ 7028 7761
= 7762 7030
= 1 7021
= 6662 1228
imp 3014 2727
imp 3057 3232
imp 7767 89
imp 7768 89
imp 2862 7769
imp 7770 89
imp 7771 89
imp 3021 7772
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
imp 3019 7786
imp 7787 89
imp 7766 7788
imp 7789 89
imp 3355 712
imp 3226 1754
imp 7792 89
imp 7793 89
imp 3303 7794
imp 7795 89
imp 7796 89
imp 3361 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 3360 7811
imp 7812 89
imp 7791 7813
imp 7814 89
= 6664 1373
* 6193 132
= 7817 117
imp 6974 7818
imp 6137 7819
imp 7370 7820
imp 7816 7821
imp 7815 7822
imp 3585 7313
imp 3462 7320
imp 7825 89
imp 7826 89
imp 3533 7827
imp 7828 89
imp 7829 89
imp 3591 7830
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
imp 3590 7844
imp 7845 89
imp 7824 7846
imp 7847 89
+ 1824 1228
= 7849 1406
= 1974 132
imp 6918 7851
imp 2695 7852
imp 7435 7853
imp 7850 7854
imp 7848 7855
all 7856
imp 3816 7378
imp 3693 7385
imp 7859 89
imp 7860 89
imp 3764 7861
imp 7862 89
imp 7863 89
imp 3822 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 3821 7878
imp 7879 89
imp 7858 7880
imp 7881 89
+ 1789 1373
= 7883 1638
imp 6862 2585
imp 2774 7885
imp 1677 7886
imp 7884 7887
imp 7882 7888
all 7889
all 7890
= 3921 2067
imp 7892 89
all 7893
imp 7894 89
imp 7895 7443
= 3718 1686
imp 7897 89
all 7898
imp 7899 89
= 6403 1640
imp 6428 7450
imp 7902 89
imp 7903 89
imp 3965 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
imp 7909 89
all 7910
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
imp 7900 7921
imp 7922 89
imp 7896 7923
imp 7924 89
imp 1748 3228
imp 3057 7926
imp 2862 7927
imp 3021 7928
imp 7925 7929
all 7930
all 7931
all 7932
= 7559 1687
imp 7934 89
all 7935
imp 7936 89
imp 7937 712
= 3921 1649
imp 7939 89
all 7940
imp 7941 89
= 6478 2828
imp 7605 6543
imp 7944 89
imp 7945 89
imp 7943 7946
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
imp 7957 89
all 7958
imp 7959 89
imp 7942 7960
imp 7961 89
imp 7938 7962
imp 7963 89
imp 3226 1854
imp 3303 7965
imp 3361 7966
imp 7964 7967
all 7968
all 7969
all 7970
all 7971
spec 7736 1452 7737
spec 7972 117 7973
spec 7933 453 7974
spec 7891 17 7975
spec 7857 1722 7976
spec 7823 1 7977
mp 7790 7978 2737
mp 7765 7979 2737
mp 1949 7980 2737
mp 6110 7981 6949
mp 5947 7982 2737
refl 7014
law 7984
subst 7764 7014 17 7983 7985
subst 7763 17 7014 7986 7279
subst 7287 17 7011 7760 7987
subst 7024 7027 6045 7284 7988
* 5 117
* 1 7990
* 117 453
* 5 7992
* 1 7993
* 453 748
* 117 7995
* 5 7996
* 1 7997
* 5 7081
* 1 7999
* 5 132
* 1 8001
* 132 453
* 5 8003
* 1 8004
* 132 7995
* 5 8006
* 1 8007
* 132 748
* 5 8009
* 1 8010
+ 8008 8011
+ 8005 8012
+ 8002 8013
+ 8000 8014
+ 7998 8015
+ 7994 8016
+ 7991 8017
= 1 7023
+ 7998 8000
+ 7994 8020
+ 7991 8021
+ 8014 8022
* 5 7040
* 17 7995
* 5 8025
* 748 1228
* 453 8027
* 17 8028
* 5 8029
* 453 1228
* 17 8031
* 5 8032
+ 8030 8033
+ 8026 8034
+ 8024 8035
* 17 132
* 5 8037
* 17 8009
* 5 8039
* 132 8027
* 17 8041
* 5 8042
* 132 1228
* 17 8044
* 5 8045
+ 8043 8046
+ 8040 8047
+ 8038 8048
+ 8036 8049
= 8050 1
+ 8000 8013
+ 7998 8052
+ 7994 8053
+ 7991 8054
+ 8002 8055
+ 8046 8035
+ 8043 8057
+ 8040 8058
+ 8038 8059
+ 8024 8060
= 8061 1
+ 8002 8054
+ 7991 8063
+ 8024 8059
+ 8038 8065
+ 8038 1
= 8066 8067
= 8065 1
+ 8002 8053
+ 7994 8070
+ 8024 8058
+ 8040 8072
+ 8040 1
= 8073 8074
= 8072 1
+ 8002 8052
+ 7998 8077
+ 8024 8057
+ 8043 8079
+ 8043 1
= 8080 8081
+ 8046 1
+ 8024 8083
+ 8024 1
+ 8046 8085
= 8084 8086
* 17 7081
+ 8088 8
+ 8088 1
+ 5 8090
= 8089 8091
all 8092
spec 34 8002 2737
spec 8093 8000 8094
spec 8087 8013 8095
refl 8078
law 8097
subst 8082 8077 8015 8096 8098
+ 8024 8081
+ 8043 8085
= 8100 8101
spec 8093 7998 8094
spec 8102 8052 8103
subst 8076 8078 8016 8099 8104
refl 8071
law 8106
subst 8075 8070 8016 8105 8107
+ 8024 8074
+ 8040 8085
= 8109 8110
spec 8093 7994 8094
spec 8111 8053 8112
subst 8069 8071 8017 8108 8113
refl 8064
law 8115
subst 8068 8063 8017 8114 8116
+ 8024 8067
+ 8038 8085
= 8118 8119
spec 8093 7991 8094
spec 8120 8054 8121
subst 8062 8064 8018 8117 8122
+ 8013 8022
+ 8002 8124
+ 8035 8049
+ 8024 8126
= 8127 8085
= 8126 1
+ 8000 8012
+ 7998 8130
+ 7994 8131
+ 7991 8132
+ 8005 8133
+ 8046 8034
+ 8043 8135
+ 8040 8136
+ 8038 8137
+ 8026 8138
= 8139 1
+ 8005 8132
+ 7991 8141
+ 8026 8137
+ 8038 8143
= 8144 8067
= 8143 1
+ 8005 8131
+ 7994 8147
+ 8026 8136
+ 8040 8149
= 8150 8074
= 8149 1
+ 8005 8130
+ 7998 8153
+ 8026 8135
+ 8043 8155
= 8156 8081
+ 8026 8083
+ 8026 1
+ 8046 8159
= 8158 8160
* 117 8027
* 17 8162
+ 8163 8
+ 8163 1
+ 5 8165
= 8164 8166
all 8167
spec 34 8005 2737
spec 8168 8000 8169
spec 8161 8012 8170
refl 8154
law 8172
subst 8157 8153 8052 8171 8173
+ 8026 8081
+ 8043 8159
= 8175 8176
spec 8168 7998 8169
spec 8177 8130 8178
subst 8152 8154 8053 8174 8179
refl 8148
law 8181
subst 8151 8147 8053 8180 8182
+ 8026 8074
+ 8040 8159
= 8184 8185
spec 8168 7994 8169
spec 8186 8131 8187
subst 8146 8148 8054 8183 8188
refl 8142
law 8190
subst 8145 8141 8054 8189 8191
+ 8026 8067
+ 8038 8159
= 8193 8194
spec 8168 7991 8169
spec 8195 8132 8196
subst 8140 8142 8055 8192 8197
+ 8012 8022
+ 8005 8199
+ 8034 8049
+ 8026 8201
= 8202 8159
= 8201 1
+ 8000 8011
+ 7998 8205
+ 7994 8206
+ 7991 8207
+ 8008 8208
+ 8046 8033
+ 8043 8210
+ 8040 8211
+ 8038 8212
+ 8030 8213
= 8214 1
+ 8008 8207
+ 7991 8216
+ 8030 8212
+ 8038 8218
= 8219 8067
= 8218 1
+ 8008 8206
+ 7994 8222
+ 8030 8211
+ 8040 8224
= 8225 8074
= 8224 1
+ 8008 8205
+ 7998 8228
+ 8030 8210
+ 8043 8230
= 8231 8081
+ 8030 8083
+ 8030 1
+ 8046 8234
= 8233 8235
* 1228 1373
* 748 8237
* 117 8238
* 17 8239
+ 8240 8
+ 8240 1
+ 5 8242
= 8241 8243
all 8244
spec 34 8008 2737
spec 8245 8000 8246
spec 8236 8011 8247
refl 8229
law 8249
subst 8232 8228 8130 8248 8250
+ 8030 8081
+ 8043 8234
= 8252 8253
spec 8245 7998 8246
spec 8254 8205 8255
subst 8227 8229 8131 8251 8256
refl 8223
law 8258
subst 8226 8222 8131 8257 8259
+ 8030 8074
+ 8040 8234
= 8261 8262
spec 8245 7994 8246
spec 8263 8206 8264
subst 8221 8223 8132 8260 8265
refl 8217
law 8267
subst 8220 8216 8132 8266 8268
+ 8030 8067
+ 8038 8234
= 8270 8271
spec 8245 7991 8246
spec 8272 8207 8273
subst 8215 8217 8133 8269 8274
+ 8011 8022
+ 8008 8276
+ 8033 8049
+ 8030 8278
= 8279 8234
= 8278 1
+ 8011 8021
+ 7991 8282
+ 8033 8048
+ 8038 8284
= 8285 8067
= 8284 1
+ 8011 8020
+ 7994 8288
+ 8033 8047
+ 8040 8290
= 8291 8074
= 8290 1
+ 8011 8000
+ 7998 8294
+ 8033 8046
+ 8043 8296
= 8297 8081
+ 8033 1
+ 1 8033
= 8299 8300
spec 15 8011 2737
spec 8301 8000 8302
refl 8295
law 8304
subst 8298 8294 8205 8303 8305
+ 8033 8081
+ 8043 8299
= 8307 8308
* 748 1373
* 117 8310
* 17 8311
+ 8312 8
+ 8312 1
+ 5 8314
= 8313 8315
all 8316
spec 34 8011 2737
spec 8317 7998 8318
spec 8309 8000 8319
subst 8293 8295 8206 8306 8320
refl 8289
law 8322
subst 8292 8288 8206 8321 8323
+ 8033 8074
+ 8040 8299
= 8325 8326
spec 8317 7994 8318
spec 8327 8020 8328
subst 8287 8289 8207 8324 8329
refl 8283
law 8331
subst 8286 8282 8207 8330 8332
+ 8033 8067
+ 8038 8299
= 8334 8335
spec 8317 7991 8318
spec 8336 8021 8337
subst 8281 8283 8208 8333 8338
refl 8277
law 8340
subst 8280 8276 8208 8339 8341
+ 8034 1
+ 8030 8299
= 8343 8344
+ 8240 5
+ 8346 1
= 8347 8241
all 8348
spec 23 8008 2737
spec 8349 8011 8350
spec 8345 8022 8351
subst 8204 8277 8209 8342 8352
subst 8204 8209 8133 8275 8353
refl 8200
law 8355
subst 8203 8199 8133 8354 8356
+ 8035 1
+ 8026 8343
= 8358 8359
+ 8163 5
+ 8361 1
= 8362 8164
all 8363
spec 23 8005 2737
spec 8364 8012 8365
spec 8360 8022 8366
subst 8129 8200 8134 8357 8367
subst 8129 8134 8055 8198 8368
refl 8125
law 8370
subst 8128 8124 8055 8369 8371
+ 8036 1
+ 8024 8358
= 8373 8374
+ 8088 5
+ 8376 1
= 8377 8089
all 8378
spec 23 8002 2737
spec 8379 8013 8380
spec 8375 8022 8381
subst 8051 8125 8056 8372 8382
subst 8051 8056 8018 8123 8383
+ 8014 7015
+ 8036 7022
= 8386 8373
= 7022 1
+ 7991 8000
* 6776 8389
+ 8038 8046
* 2937 8391
= 8392 1
+ 7994 7998
+ 8389 8394
+ 8040 8043
+ 8391 8396
= 8397 1
+ 8000 8394
+ 7991 8399
+ 8046 8396
+ 8038 8401
= 8402 8067
= 8401 1
+ 8000 7998
+ 7994 8405
+ 8046 8043
+ 8040 8407
= 8408 8074
+ 1 8046
= 8083 8410
spec 15 8000 2737
spec 8411 7998 8412
refl 8406
law 8414
subst 8409 8405 8020 8413 8415
+ 8046 8074
+ 8040 8083
= 8417 8418
* 453 1373
* 117 8420
* 17 8421
+ 8422 8
+ 8422 1
+ 5 8424
= 8423 8425
all 8426
spec 34 8000 2737
spec 8427 7994 8428
spec 8419 7998 8429
subst 8404 8406 8021 8416 8430
refl 8400
law 8432
subst 8403 8399 8021 8431 8433
+ 8391 1
+ 8038 8083
= 8435 8436
* 17 7992
+ 8438 5
+ 8439 1
+ 8438 8
= 8440 8441
all 8442
spec 23 7991 2737
spec 8443 8000 8444
spec 8437 8394 8445
subst 8398 8400 8022 8434 8446
* 51 8389
* 453 8389
+ 8448 8449
* 51 8391
* 748 8391
+ 8451 8452
= 8453 1
+ 8389 8449
+ 8391 8452
= 8456 8435
= 8452 1
* 453 7991
* 453 8000
+ 8459 8460
* 748 8038
* 748 8046
+ 8462 8463
= 8464 1
+ 7994 8460
+ 8040 8463
= 8467 8074
= 8463 1
* 453 7999
* 1 8470
* 748 8045
* 5 8472
= 8473 59
= 8472 1
* 453 7081
* 5 8476
* 748 8044
* 17 8478
= 8479 70
= 8478 1
* 7992 748
* 8009 1
* 132 751
= 8483 8484
* 582 1
* 453 59
= 8486 8487
all 8488
spec 86 117 2737
spec 8489 453 8490
spec 8485 748 8491
* 453 117
* 8493 748
* 748 132
* 8495 1228
= 8496 7086
spec 7096 117 7097
refl 8494
law 8499
subst 8497 8493 7992 8498 8500
= 1 8496
* 8495 1
* 748 336
= 8503 8504
* 1228 5
* 8506 1
* 1228 59
= 8507 8508
all 8509
spec 86 453 2737
spec 8510 117 8511
spec 8505 748 8512
subst 8502 8494 8476 8513 8500
subst 8481 8494 8482 8501 8514
subst 8481 8482 7996 8492 8515
refl 8477
law 8517
subst 8480 8476 7996 8516 8518
* 5 453
* 8520 7081
* 7041 1
* 17 751
= 8522 8523
* 153 1
* 117 59
= 8525 8526
all 8527
spec 86 5 2737
spec 8528 453 8529
spec 8524 7081 8530
* 582 7081
* 7074 8044
* 1 8044
= 8533 8534
spec 7096 5 7097
refl 8532
law 8537
subst 8535 582 8520 8536 8538
= 1 8533
* 7074 1
* 748 70
= 8541 8542
spec 8510 5 8511
spec 8543 7081 8544
subst 8540 8532 8470 8545 8538
subst 8475 8532 8521 8539 8546
subst 8475 8521 8477 8531 8547
subst 8475 8477 7997 8519 8548
refl 8471
law 8550
subst 8474 8470 7997 8549 8551
* 1 453
* 8553 7999
* 5 748
* 8555 1
* 5 751
= 8556 8557
spec 86 1 2737
spec 85 453 8559
spec 8558 7999 8560
* 585 7999
* 749 8045
* 1 8045
= 8563 8564
spec 7096 1 7097
refl 8562
law 8567
subst 8565 585 8553 8566 8568
= 1 8563
* 749 1
* 748 59
= 8571 8572
spec 8510 1 8511
spec 8573 7999 8574
subst 8570 8562 8460 8575 8568
subst 8469 8562 8554 8569 8576
subst 8469 8554 8471 8561 8577
subst 8469 8471 7998 8552 8578
refl 8466
law 8580
subst 8468 8460 7998 8579 8581
+ 1 8463
= 8464 8583
= 8462 1
* 453 7990
* 1 8586
* 748 8037
* 5 8588
= 8589 59
= 8588 1
* 5 8493
* 17 8495
= 8593 70
refl 8592
law 8595
subst 8594 8493 7992 8498 8596
* 8520 117
spec 8524 117 8530
* 582 117
* 7074 132
* 1 132
= 8601 8602
refl 8600
law 8604
subst 8603 582 8520 8536 8605
= 1 8601
spec 8543 117 8544
subst 8607 8600 8586 8608 8605
subst 8591 8600 8598 8606 8609
subst 8591 8598 8592 8599 8610
subst 8591 8592 7993 8597 8611
refl 8587
law 8613
subst 8590 8586 7993 8612 8614
* 8553 7990
spec 8558 7990 8560
* 585 7990
* 749 8037
* 1 8037
= 8619 8620
refl 8618
law 8622
subst 8621 585 8553 8566 8623
= 1 8619
spec 8573 7990 8574
subst 8625 8618 8459 8626 8623
subst 8585 8618 8616 8624 8627
subst 8585 8616 8587 8617 8628
subst 8585 8587 7994 8615 8629
refl 8461
law 8631
subst 8584 8459 7994 8630 8632
subst 8465 8466 8394 8582 8633
* 748 8067
+ 8462 751
= 8635 8636
* 1228 8
+ 8506 7085
= 8638 8639
all 8640
spec 74 453 2737
spec 8641 7991 8642
spec 8637 8000 8643
subst 8458 8461 8394 8634 8644
refl 8455
law 8646
subst 8457 8449 8394 8645 8647
+ 1 8452
= 8453 8649
= 8451 1
* 51 7991
* 51 8000
+ 8652 8653
* 51 8038
* 51 8046
+ 8655 8656
= 8657 1
+ 7991 8653
+ 8038 8656
= 8660 8067
spec 56 8000 2737
refl 8659
law 8663
subst 8661 8653 8000 8662 8664
+ 1 8656
= 8657 8666
spec 56 7991 2737
refl 8654
law 8669
subst 8667 8652 7991 8668 8670
subst 8658 8659 8389 8665 8671
* 51 8067
+ 8655 55
= 8673 8674
* 51 8
+ 940 55
= 8676 8677
all 8678
spec 74 51 2737
spec 8679 7991 8680
spec 8675 8000 8681
subst 8651 8654 8389 8672 8682
refl 8450
law 8684
subst 8650 8448 8389 8683 8685
subst 8454 8455 8395 8648 8686
spec 7235 8389 7236
subst 8393 8450 8395 8687 8688
subst 8393 8395 8022 8447 8689
* 6776 7014
* 2937 7021
= 8692 7233
= 7021 1
* 1 8555
+ 64 8695
* 8696 117
* 5 17
* 17 1228
* 5 8699
+ 8698 8700
* 8701 132
= 8702 1
* 64 117
* 8695 117
+ 8704 8705
* 8698 132
* 8700 132
+ 8707 8708
= 8709 1
+ 7991 8705
+ 8038 8708
= 8712 8067
= 8708 1
* 8555 117
* 1 8715
* 8699 132
* 5 8717
= 8718 59
= 8717 1
* 5 7076
* 1228 132
* 17 8722
= 8723 70
spec 7087 117 7088
refl 8721
law 8726
subst 8724 7076 7081 8725 8727
* 8699 1
* 17 7085
= 8729 8730
spec 8528 748 8529
spec 8731 117 8732
subst 8720 8721 7999 8728 8733
refl 8716
law 8735
subst 8719 8715 7999 8734 8736
* 8700 1
* 5 8729
= 8738 8739
spec 85 8555 8559
spec 8740 117 8741
subst 8714 8716 8000 8737 8742
refl 8711
law 8744
subst 8713 8705 8000 8743 8745
+ 1 8708
= 8709 8747
* 8698 1
* 5 70
= 8749 8750
spec 85 5 8559
spec 8751 117 8752
refl 8706
law 8754
subst 8748 8704 7991 8753 8755
subst 8710 8711 8389 8746 8756
* 8701 1
+ 8749 8738
= 8758 8759
* 17 117
+ 8761 5
* 8762 1
* 8761 1
+ 8764 59
= 8763 8765
all 8766
spec 80 64 2737
spec 8767 8695 8768
spec 8760 117 8769
subst 8703 8706 8389 8757 8770
= 7021 8602
= 7020 1
+ 5 8555
* 8774 1
+ 17 8699
* 8776 5
= 8777 1
+ 59 8556
* 8699 5
+ 69 8780
= 8781 1
+ 64 8556
+ 8698 8780
+ 8698 1
= 8784 8785
= 8780 1
* 5 7095
* 5 1228
* 17 8789
= 8790 1
* 64 748
spec 8751 748 8752
* 69 1228
= 8794 7086
* 1 17
= 70 8796
spec 66 5 2737
spec 8797 1 8798
refl 2584
law 8800
subst 8795 59 64 8799 8801
= 1 8794
spec 8528 1 8529
spec 84 748 8804
subst 8803 2584 8788 8805 8801
subst 8791 2584 8792 8802 8806
subst 8791 8792 8695 8793 8807
* 17 8506
= 8809 70
spec 7087 1 7088
refl 8557
law 8812
subst 8810 751 7095 8811 8813
spec 8731 1 8732
subst 8787 8557 8788 8814 8815
subst 8787 8788 8695 8808 8816
refl 8783
law 8818
subst 8786 8556 8695 8817 8819
+ 1 8780
= 8781 8821
refl 8779
law 8823
subst 8822 59 64 8799 8824
subst 8782 8783 8696 8820 8825
* 8776 1
+ 70 8729
= 8827 8828
* 140 1
+ 295 59
= 8830 8831
all 8832
spec 80 5 2737
spec 8833 8555 8834
spec 8829 1 8835
subst 8778 8779 8696 8826 8836
= 7020 64
= 6045 1
* 2937 5
* 6750 17
= 8841 1
+ 940 749
* 1228 17
+ 7053 8844
= 8845 1
+ 5 749
+ 17 8844
= 8848 25
spec 7087 5 7088
refl 8847
law 8851
subst 8849 749 8555 8850 8852
+ 1 8844
= 8845 8854
spec 56 5 2737
refl 8843
law 8857
subst 8855 940 5 8856 8858
subst 8846 8847 8774 8853 8859
spec 7269 5 7270
subst 8842 8843 8774 8860 8861
= 6045 8796
refl 1722
law 8864
subst 8863 1452 2937 2961 8865
subst 8839 8840 8774 8862 8866
refl 7013
law 8868
subst 8838 1722 8774 8867 8869
subst 8773 8775 8696 8837 8870
subst 8772 7013 8696 8871 7985
subst 8694 8697 8389 8771 8872
refl 8691
law 8874
subst 8693 7014 8389 8873 8875
* 1 7021
= 7022 8877
refl 7015
law 8879
subst 8878 454 6776 6825 8880
subst 8388 8691 8390 8876 8881
subst 8388 8390 8022 8690 8882
refl 8385
law 8884
subst 8387 7015 8022 8883 8885
+ 1 7022
= 7023 8887
= 7019 1
+ 8002 8005
* 2937 8890
+ 8024 8026
* 6750 8892
= 8893 1
+ 8890 8012
+ 8892 1
+ 8024 8159
= 8896 8897
spec 8379 8005 8380
spec 8898 8012 8899
* 51 8890
* 748 8890
+ 8901 8902
* 51 8892
* 1228 8892
+ 8904 8905
= 8906 1
+ 8890 8902
+ 8892 8905
= 8909 8896
= 8905 1
+ 8011 8008
spec 8301 8008 8302
* 748 8002
* 748 8005
+ 8914 8915
* 1228 8024
* 1228 8026
+ 8917 8918
= 8919 1
+ 8011 8915
+ 8033 8918
= 8922 8299
= 8918 1
* 748 8004
* 1 8925
* 1228 8025
* 5 8927
= 8928 59
= 8927 1
* 748 8003
* 5 8931
* 1228 7995
* 17 8933
= 8934 70
= 8933 1
* 748 453
* 132 8937
* 1228 748
* 453 8939
= 8940 585
spec 7087 453 7088
refl 8938
law 8943
subst 8941 8937 7995 8942 8944
* 8009 453
* 8031 1
* 453 7085
= 8947 8948
all 8573
spec 86 132 2737
spec 8950 748 8951
spec 8949 453 8952
* 8495 453
* 1228 453
* 8955 748
= 8956 7095
spec 7087 132 7088
refl 8954
law 8959
subst 8957 8495 8009 8958 8960
= 1 8956
* 8955 1
* 1228 585
= 8963 8964
* 1373 5
* 8966 1
* 1373 59
= 8967 8968
all 8969
spec 86 748 2737
spec 8970 132 8971
spec 8965 453 8972
subst 8962 8954 8931 8973 8960
subst 8936 8954 8946 8961 8974
subst 8936 8946 8938 8953 8975
subst 8936 8938 8006 8945 8976
refl 8932
law 8978
subst 8935 8931 8006 8977 8979
* 8555 8003
spec 8731 8003 8732
* 749 8003
* 8844 7995
* 1 7995
= 8984 8985
refl 8983
law 8987
subst 8986 749 8555 8850 8988
= 1 8984
* 8844 1
* 1228 70
= 8991 8992
spec 8970 5 8971
spec 8993 8003 8994
subst 8990 8983 8925 8995 8988
subst 8930 8983 8981 8989 8996
subst 8930 8981 8932 8982 8997
subst 8930 8932 8007 8980 8998
refl 8926
law 9000
subst 8929 8925 8007 8999 9001
* 7095 8004
* 8789 1
* 5 7085
= 9004 9005
spec 85 748 8559
spec 9006 8004 9007
* 751 8004
* 8506 8025
* 1 8025
= 9010 9011
refl 9009
law 9013
subst 9012 751 7095 8811 9014
= 1 9010
spec 8970 1 8971
spec 8509 8004 9017
subst 9016 9009 8915 9018 9014
subst 8924 9009 9003 9015 9019
subst 8924 9003 8926 9008 9020
subst 8924 8926 8008 9002 9021
refl 8921
law 9023
subst 8923 8915 8008 9022 9024
+ 1 8918
= 8919 9026
= 8917 1
* 748 8001
* 1 9029
* 1228 7040
* 5 9031
= 9032 59
= 9031 1
* 5 8495
* 17 8955
= 9036 70
refl 9035
law 9038
subst 9037 8495 8009 8958 9039
* 8555 132
spec 8731 132 8732
* 749 132
* 8844 453
= 9044 8553
refl 9043
law 9046
subst 9045 749 8555 8850 9047
= 1 9044
spec 8993 132 8994
subst 9049 9043 9029 9050 9047
subst 9034 9043 9041 9048 9051
subst 9034 9041 9035 9042 9052
subst 9034 9035 8010 9040 9053
refl 9030
law 9055
subst 9033 9029 8010 9054 9056
* 7095 8001
spec 9006 8001 9007
* 751 8001
* 8506 7040
* 1 7040
= 9061 9062
refl 9060
law 9064
subst 9063 751 7095 8811 9065
= 1 9061
spec 8509 8001 9017
subst 9067 9060 8914 9068 9065
subst 9028 9060 9058 9066 9069
subst 9028 9058 9030 9059 9070
subst 9028 9030 8011 9057 9071
refl 8916
law 9073
subst 9027 8914 8011 9072 9074
subst 8920 8921 8912 9025 9075
* 1228 8085
+ 8917 7085
= 9077 9078
* 1373 8
* 1373 1
+ 8966 9081
= 9080 9082
all 9083
spec 74 748 2737
spec 9084 8002 9085
spec 9079 8005 9086
subst 8911 8916 8912 9076 9087
subst 8911 8912 8012 8913 9088
refl 8908
law 9090
subst 8910 8902 8012 9089 9091
+ 1 8905
= 8906 9093
= 8904 1
* 51 8002
* 51 8005
+ 9096 9097
* 51 8024
* 51 8026
+ 9099 9100
= 9101 1
+ 8002 9097
+ 8024 9100
= 9104 8085
spec 56 8005 2737
refl 9103
law 9107
subst 9105 9097 8005 9106 9108
+ 1 9100
= 9101 9110
spec 56 8002 2737
refl 9098
law 9113
subst 9111 9096 8002 9112 9114
subst 9102 9103 8890 9109 9115
* 51 8085
+ 9099 55
= 9117 9118
spec 8679 8002 8680
spec 9119 8005 9120
subst 9095 9098 8890 9116 9121
refl 8903
law 9123
subst 9094 8901 8890 9122 9124
subst 8907 8908 8895 9092 9125
spec 7269 8890 7270
subst 8894 8903 8895 9126 9127
subst 8894 8895 8014 8900 9128
* 2937 7011
* 6750 7018
= 9131 7267
= 7018 1
* 1 8520
+ 64 9134
* 9135 132
* 5 7041
+ 8698 9137
* 9138 453
= 9139 1
* 64 132
* 9134 132
+ 9141 9142
* 8698 453
* 9137 453
+ 9144 9145
= 9146 1
+ 8002 9142
+ 8024 9145
= 9149 8085
= 9145 1
* 8520 132
* 1 9152
* 7041 453
* 5 9154
= 9155 59
= 9154 1
* 453 132
* 5 9158
* 17 8937
= 9160 70
spec 7096 132 7097
refl 9159
law 9163
subst 9161 9158 8003 9162 9164
spec 8524 132 8530
subst 9157 9159 8004 9165 9166
refl 9153
law 9168
subst 9156 9152 8004 9167 9169
* 9137 1
* 5 8522
= 9171 9172
spec 85 8520 8559
spec 9173 132 9174
subst 9151 9153 8005 9170 9175
refl 9148
law 9177
subst 9150 9142 8005 9176 9178
+ 1 9145
= 9146 9180
spec 8751 132 8752
refl 9143
law 9183
subst 9181 9141 8002 9182 9184
subst 9147 9148 8890 9179 9185
* 9138 1
+ 8749 9171
= 9187 9188
spec 8767 9134 8768
spec 9189 132 9190
subst 9140 9143 8890 9186 9191
= 7018 8553
= 7017 1
+ 1 8553
* 5 9195
* 17 8774
= 9197 1
* 5 8553
+ 59 9199
* 17 8555
+ 69 9201
= 9202 1
+ 64 9199
+ 8698 9201
= 9205 8785
= 9201 1
* 64 453
spec 8751 453 8752
* 69 748
= 9210 7095
refl 1974
law 9212
subst 9211 59 64 8799 9213
= 1 9210
spec 84 453 8804
subst 9215 1974 9199 9216 9213
subst 9207 1974 9208 9214 9217
subst 9207 9208 9134 9209 9218
refl 9204
law 9220
subst 9206 9199 9134 9219 9221
+ 1 9201
= 9202 9223
refl 9200
law 9225
subst 9224 59 64 8799 9226
subst 9203 9204 9135 9222 9227
* 117 8
+ 153 295
= 9229 9230
all 9231
spec 74 5 2737
spec 9232 1 9233
spec 72 8553 9234
subst 9198 9200 9135 9228 9235
= 7017 70
= 1722 1
* 6776 1
= 8840 1
+ 55 585
= 8843 1
+ 1 585
= 8847 8
refl 9243
law 9245
subst 9244 585 8553 8566 9246
+ 1 749
= 8843 9248
spec 56 1 2737
refl 9241
law 9251
subst 9249 55 1 9250 9252
subst 9242 9243 9195 9247 9253
spec 7235 1 7236
subst 9240 9241 9195 9254 9255
= 1722 64
refl 6042
law 9258
subst 9257 454 6776 6825 9259
subst 9238 9239 9195 9256 9260
refl 7010
law 9262
subst 9237 6042 9195 9261 9263
subst 9194 9196 9135 9236 9264
subst 9193 7010 9135 9265 7759
subst 9133 9136 8890 9192 9266
refl 9130
law 9268
subst 9132 7011 8890 9267 9269
* 1 7018
= 7019 9271
refl 7012
law 9273
subst 9272 1452 2937 2961 9274
subst 8889 9130 8891 9270 9275
subst 8889 8891 8014 9129 9276
refl 7016
law 9278
subst 8888 7012 8014 9277 9279
subst 7024 8385 8023 8886 9280
subst 7024 8023 8018 8384 9281
subst 8019 7016 8018 9282 9279
* 5 7995
* 1 9284
+ 9285 8695
+ 9134 9286
+ 64 9287
+ 117 132
* 9288 9289
* 17 8027
* 5 9291
+ 9292 8700
+ 9137 9293
+ 8698 9294
+ 132 453
* 9295 9296
= 9297 1
+ 7991 8002
+ 9299 8054
+ 8038 8024
+ 9301 8059
= 9302 1
+ 9301 1
= 9304 8119
spec 8443 8002 8444
spec 9305 8054 9306
subst 9303 8064 8018 8117 9307
* 64 9289
* 9287 9289
+ 9309 9310
* 8698 9296
* 9294 9296
+ 9312 9313
= 9314 1
+ 9299 9310
+ 9301 9313
= 9317 9304
= 9313 1
+ 7994 8005
+ 9320 8131
+ 8040 8026
+ 9322 8136
= 9323 1
+ 9322 1
= 9325 8185
* 117 8031
* 17 9327
+ 9328 5
+ 9329 1
+ 9328 8
= 9330 9331
all 9332
spec 23 7994 2737
spec 9333 8005 9334
spec 9326 8131 9335
subst 9324 8148 8054 8183 9336
* 9134 9289
* 9286 9289
+ 9338 9339
* 9137 9296
* 9293 9296
+ 9341 9342
= 9343 1
+ 9320 9339
+ 9322 9342
= 9346 9325
= 9342 1
+ 7998 8008
+ 9349 8205
+ 8043 8030
+ 9351 8210
= 9352 1
+ 9351 1
= 9354 8253
* 453 8237
* 117 9356
* 17 9357
+ 9358 5
+ 9359 1
+ 9358 8
= 9360 9361
all 9362
spec 23 7998 2737
spec 9363 8008 9364
spec 9355 8205 9365
subst 9353 8229 8131 8251 9366
* 9285 9289
* 8695 9289
+ 9368 9369
* 9292 9296
* 8700 9296
+ 9371 9372
= 9373 1
+ 9349 9369
+ 9351 9372
= 9376 9354
= 9372 1
* 8695 132
+ 8705 9379
* 8700 453
+ 8708 9381
= 9382 1
+ 8000 9379
+ 8046 9381
= 9385 8083
= 9381 1
* 1 9041
* 8699 453
* 5 9389
= 9390 59
= 9389 1
subst 9392 9035 8010 9040 9042
refl 9388
law 9394
subst 9391 9041 8010 9393 9395
spec 8740 132 8741
subst 9387 9388 8011 9396 9397
refl 9384
law 9399
subst 9386 9379 8011 9398 9400
+ 1 9381
= 9382 9402
refl 9380
law 9404
subst 9403 8705 8000 8743 9405
subst 9383 9384 8205 9401 9406
* 8700 133
+ 8708 8738
= 9408 9409
* 117 1373
* 17 9411
* 9412 8
* 9412 5
* 9412 1
+ 9414 9415
= 9413 9416
all 9417
spec 74 8695 2737
spec 9418 117 9419
spec 9410 132 9420
subst 9378 9380 8205 9407 9421
refl 9375
law 9423
subst 9377 9369 8205 9422 9424
+ 1 9372
= 9373 9426
= 9371 1
* 9285 117
* 9285 132
+ 9429 9430
* 9292 132
* 9292 453
+ 9432 9433
= 9434 1
+ 7998 9430
+ 8043 9433
= 9437 8081
= 9433 1
* 9284 132
* 1 9440
* 9291 453
* 5 9442
= 9443 59
= 9442 1
* 7995 132
* 5 9446
* 8027 453
* 17 9448
= 9449 70
= 9448 1
* 453 8009
* 748 8031
= 9453 1
* 8003 748
* 7995 1
* 453 751
= 9456 9457
spec 8950 453 8951
spec 9458 748 9459
* 9158 748
* 8937 1228
= 9462 7086
refl 9461
law 9464
subst 9463 9158 8003 9162 9465
= 1 9462
* 8937 1
* 748 585
= 9468 9469
spec 8510 132 8511
spec 9470 748 9471
subst 9467 9461 9452 9472 9465
subst 9454 9461 9455 9466 9473
subst 9454 9455 8006 9460 9474
* 453 8495
* 748 8955
= 9477 751
refl 9476
law 9479
subst 9478 8495 8009 8958 9480
* 8027 1
* 748 7085
= 9482 9483
spec 8510 748 8511
spec 9484 132 9485
subst 9451 9476 9452 9481 9486
subst 9451 9452 8006 9475 9487
refl 9447
law 9489
subst 9450 9446 8006 9488 9490
* 9291 1
* 17 9482
= 9492 9493
spec 8528 7995 8529
spec 9494 132 9495
subst 9445 9447 8007 9491 9496
refl 9441
law 9498
subst 9444 9440 8007 9497 9499
* 9292 1
* 5 9492
= 9501 9502
spec 85 9284 8559
spec 9503 132 9504
subst 9439 9441 8008 9500 9505
refl 9436
law 9507
subst 9438 9430 8008 9506 9508
+ 1 9433
= 9434 9510
= 9432 1
* 9284 117
* 1 9513
* 9291 132
* 5 9515
= 9516 59
= 9515 1
* 7995 117
* 5 9519
* 8027 132
* 17 9521
= 9522 70
= 9521 1
* 453 7076
* 748 8722
= 9526 751
refl 9525
law 9528
subst 9527 7076 7081 8725 9529
spec 9484 117 9485
subst 9524 9525 8476 9530 9531
subst 9524 8476 7996 8516 9532
refl 9520
law 9534
subst 9523 9519 7996 9533 9535
spec 9494 117 9495
subst 9518 9520 7997 9536 9537
refl 9514
law 9539
subst 9517 9513 7997 9538 9540
spec 9503 117 9504
subst 9512 9514 7998 9541 9542
refl 9431
law 9544
subst 9511 9429 7998 9543 9545
subst 9435 9436 9349 9509 9546
* 9292 133
+ 9432 9501
= 9548 9549
* 117 8237
* 17 9551
* 9552 8
* 9552 5
* 9552 1
+ 9554 9555
= 9553 9556
all 9557
spec 74 9285 2737
spec 9558 117 9559
spec 9550 132 9560
subst 9428 9431 9349 9547 9561
refl 9370
law 9563
subst 9427 9368 9349 9562 9564
subst 9374 9375 9350 9425 9565
* 9293 1
+ 9501 8738
= 9567 9568
+ 9552 5
* 9570 1
+ 9555 59
= 9571 9572
all 9573
spec 80 9285 2737
spec 9574 8695 9575
spec 9569 9289 9576
subst 9348 9370 9350 9566 9577
subst 9348 9350 8131 9367 9578
refl 9345
law 9580
subst 9347 9339 8131 9579 9581
+ 1 9342
= 9343 9583
= 9341 1
* 9134 117
+ 9586 9142
* 9137 132
+ 9588 9145
= 9589 1
+ 7994 9142
+ 8040 9145
= 9592 8074
refl 9591
law 9594
subst 9593 9142 8005 9176 9595
= 9589 9180
= 9588 1
* 1 8598
* 7041 132
* 5 9600
= 9601 59
= 9600 1
subst 9603 8592 7993 8597 8599
refl 9599
law 9605
subst 9602 8598 7993 9604 9606
spec 9173 117 9174
subst 9598 9599 7994 9607 9608
refl 9587
law 9610
subst 9597 9586 7994 9609 9611
subst 9590 9591 9320 9596 9612
* 9137 133
+ 9588 9171
= 9614 9615
* 17 7160
* 9617 8
* 9617 5
* 9617 1
+ 9619 9620
= 9618 9621
all 9622
spec 74 9134 2737
spec 9623 117 9624
spec 9616 132 9625
subst 9585 9587 9320 9613 9626
refl 9340
law 9628
subst 9584 9338 9320 9627 9629
subst 9344 9345 9321 9582 9630
* 9294 1
+ 9171 9567
= 9632 9633
+ 9617 5
* 9635 1
+ 9620 59
= 9636 9637
all 9638
spec 80 9134 2737
spec 9639 9286 9640
spec 9634 9289 9641
subst 9319 9340 9321 9631 9642
subst 9319 9321 8054 9337 9643
refl 9316
law 9645
subst 9318 9310 8054 9644 9646
+ 1 9313
= 9314 9648
= 9312 1
+ 8704 9141
+ 8707 9144
= 9652 1
+ 7991 9141
+ 8038 9144
= 9655 8067
refl 9654
law 9657
subst 9656 9141 8002 9182 9658
+ 1 9144
= 9652 9660
refl 9651
law 9662
subst 9661 8704 7991 8753 9663
subst 9653 9654 9299 9659 9664
* 8698 133
+ 8707 8749
= 9666 9667
* 8761 8
* 8761 5
+ 9670 8764
= 9669 9671
all 9672
spec 74 64 2737
spec 9673 117 9674
spec 9668 132 9675
subst 9650 9651 9299 9665 9676
refl 9311
law 9678
subst 9649 9309 9299 9677 9679
subst 9315 9316 9300 9647 9680
* 9295 1
+ 8749 9632
= 9682 9683
spec 8767 9287 8768
spec 9684 9289 9685
subst 9298 9311 9300 9681 9686
subst 9298 9300 8018 9308 9687
* 9288 2297
* 9295 2256
= 9690 9682
+ 1 453
= 2990 9692
spec 15 132 2737
spec 9693 117 9694
refl 9689
law 9696
subst 9691 2297 9289 9695 9697
* 1 2256
= 7008 9699
= 7007 1
* 8774 9195
* 8776 8774
= 9703 1
+ 9135 9286
+ 9138 1
+ 9137 1
+ 8698 9707
= 9706 9708
+ 8762 1
+ 8761 8
= 9710 9711
all 9712
spec 23 64 2737
spec 9713 9134 9714
spec 9709 9286 9715
* 8555 9195
+ 9196 9717
* 8699 8774
+ 9197 9719
= 9720 1
+ 9135 9717
+ 9138 9719
= 9723 9706
= 9719 1
+ 8695 9285
+ 8700 1
+ 1 8700
= 9727 9728
spec 15 8695 2737
spec 9729 9285 9730
* 8555 8553
+ 8556 9732
* 8699 8555
+ 8780 9734
= 9735 1
+ 8695 9732
+ 8700 9734
= 9738 9727
= 9734 1
* 5 8985
* 5 8027
* 17 9742
= 9743 1
* 64 7995
spec 8751 7995 8752
* 59 7995
* 69 8027
* 1 8027
= 9748 9749
refl 9747
law 9751
subst 9750 59 64 8799 9752
= 1 9748
spec 84 7995 8804
subst 9754 9747 9741 9755 9752
subst 9744 9747 9745 9753 9756
subst 9744 9745 9285 9746 9757
* 748 8553
* 5 9759
* 1228 8555
* 17 9761
= 9762 70
= 9761 1
* 1 8937
* 5 8939
= 9766 59
refl 9765
law 9768
subst 9767 8937 7995 8942 9769
* 7095 453
spec 9006 453 9007
* 751 453
* 8506 748
= 9774 7095
refl 9773
law 9776
subst 9775 751 7095 8811 9777
= 1 9774
spec 8509 453 9017
subst 9779 9773 9759 9780 9777
subst 9764 9773 9771 9778 9781
subst 9764 9771 9765 9772 9782
subst 9764 9765 8985 9770 9783
refl 9760
law 9785
subst 9763 9759 8985 9784 9786
spec 8731 8553 8732
subst 9740 9760 9741 9787 9788
subst 9740 9741 9285 9758 9789
refl 9737
law 9791
subst 9739 9732 9285 9790 9792
+ 1 9734
= 9735 9794
refl 9733
law 9796
subst 9795 8556 8695 8817 9797
subst 9736 9737 9726 9793 9798
* 8699 8
+ 8780 8729
= 9800 9801
* 9411 8
* 9411 5
* 9411 1
+ 9804 9805
= 9803 9806
all 9807
spec 74 8555 2737
spec 9808 1 9809
spec 9802 8553 9810
subst 9725 9733 9726 9799 9811
subst 9725 9726 9286 9731 9812
refl 9722
law 9814
subst 9724 9717 9286 9813 9815
+ 1 9719
= 9720 9817
refl 9718
law 9819
subst 9818 9196 9135 9236 9820
subst 9721 9722 9705 9816 9821
spec 8829 9195 8835
subst 9704 9718 9705 9822 9823
subst 9704 9705 9288 9716 9824
* 8774 6042
* 8776 1722
= 9827 8827
refl 9826
law 9829
subst 9828 6042 9195 9261 9830
* 1 1722
= 7007 9832
refl 6043
law 9834
subst 9833 1722 8774 8867 9835
subst 9701 9826 9702 9831 9836
subst 9701 9702 9288 9825 9837
refl 6044
law 9839
subst 9700 6043 9288 9838 9840
subst 7009 9689 9290 9698 9841
subst 7009 9290 8018 9688 9842
subst 7009 8018 7016 9283 9843
subst 7009 7016 6045 7989 9844
mp 6046 7006 9845
mp 6041 2737 9846
intro 9847
gen 9848
mp 5949 5950 9849
intro 9850
dne 9851
mp 6008 2737 9852
intro 9853
gen 9854
mp 5949 5950 9855
intro 9856
dne 9857
mp 5975 2737 9858
intro 9859
gen 9860
mp 5949 5950 9861
intro 9862
dne 9863
intro 9864
intro 9865
intro 9866
gen 9867
gen 9868
gen 9869
gen 9870
gen 9871
mp 2294 5923 9872
intro 9873
spec 186 748 2737
= 2821 5
imp 9876 89
all 9877
imp 9878 89
= 2815 5
imp 9880 89
all 9881
imp 9882 89
imp 9879 9883
imp 2819 9884
= 3257 17
imp 9886 89
all 9887
imp 9888 89
= 3257 5
imp 9890 89
all 9891
imp 9892 89
imp 113 9893
imp 9889 9894
all 9895
spec 130 1452 2737
spec 9896 453 9897
spec 9885 748 9898
mp 1630 9899 2737
spec 1634 117 2737
mp 1780 9901 2737
intro 9902
mp 1636 9900 9903
mp 5810 9875 9904
intro 9905
dne 9906
intro 9907
mp 1631 2737 9908
+ 1373 748
= 9910 1406
imp 6974 3229
imp 9912 89
imp 9913 89
imp 4433 9914
imp 9915 89
imp 9916 89
imp 4409 9917
imp 9918 89
imp 9919 89
imp 9911 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
spec 1772 117 2737
+ 1228 453
= 9933 1373
= 1626 2069
imp 9935 89
all 9936
imp 9937 89
+ 2074 1228
= 17 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9938 9944
imp 9945 89
imp 9946 89
imp 2066 9947
imp 9948 89
imp 9949 89
imp 954 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 7436 89
imp 5947 9959
imp 9960 89
imp 9961 89
imp 2118 9962
imp 9963 89
imp 9964 89
imp 9958 9965
imp 9966 89
imp 9967 89
imp 9934 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
spec 9929 17 2737
= 4491 1228
= 2744 1924
imp 9979 89
all 9980
imp 9981 89
+ 1929 748
= 17 9983
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 9982 9988
imp 9989 89
imp 9990 89
imp 1921 9991
imp 9992 89
imp 9993 89
imp 954 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
= 474 2307
imp 10003 89
all 10004
imp 10005 89
+ 2312 117
= 17 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 10006 10012
imp 10013 89
imp 10014 89
imp 2305 10015
imp 10016 89
imp 10017 89
imp 954 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 7372 89
imp 10026 10027
imp 10028 89
imp 10029 89
imp 1816 10030
imp 10031 89
imp 10032 89
imp 10002 10033
imp 10034 89
imp 10035 89
imp 9978 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
spec 9974 5 2737
spec 10039 1 2737
mp 1780 2737 2737
mp 1816 2737 2737
mp 1851 2737 2737
mp 1748 2737 2737
mp 1853 10047 2737
intro 10048
mp 1873 10046 10049
intro 10050
mp 1876 10045 10051
intro 10052
mp 1879 10044 10053
intro 10054
mp 1882 10043 10055
intro 10056
mp 10041 10042 10057
intro 10058
mp 9976 9977 10059
intro 10060
mp 9931 9932 10061
intro 10062
intro 10063
mp 1775 9909 10064
intro 10065
intro 10066
intro 10067
intro 10068
intro 10069
intro 10070
gen 10071
gen 10072
gen 10073
gen 10074
gen 10075
gen 10076
gen 10077
mp 2046 9874 10078
intro 10079
= 132 117
imp 1748 89
all 10082
spec 1496 17 2737
= 453 132
= 69 198
imp 10086 89
all 10087
spec 203 59 2737
= 0 59
= 0 1
imp 10091 89
imp 361 10092
spec 194 0 2737
spec 10093 59 10094
= 239 153
imp 10096 89
all 10097
imp 10098 89
imp 361 10099
imp 407 10100
spec 1015 5 2737
spec 10101 1 10102
imp 6918 361
spec 1594 748 2737
spec 10104 5 10105
mp 1973 10106 2737
mp 434 10103 10107
imp 10026 361
spec 1594 117 2737
spec 10109 1 10110
mp 1748 10111 2737
mp 361 10108 10112
mp 1012 10095 10113
= 1 69
refl 59
law 10116
subst 10115 59 0 2737 10117
mp 10090 10114 10118
intro 10119
mp 90 10089 10120
= 748 453
* 748 198
* 453 198
= 10123 10124
* 1228 198
= 10126 10123
= 1228 748
imp 10127 10128
* 1373 198
= 10130 226
= 1373 5
imp 10131 10132
all 10133
spec 234 748 2737
spec 10134 453 10135
spec 10129 1 10136
= 7085 751
* 1228 412
= 10139 1
* 453 69
* 412 1228
= 10142 1
= 132 1
* 69 453
* 412 748
= 10146 1
* 748 412
= 1 10148
= 10148 1
* 453 8698
* 748 8761
= 10152 1
* 5 7073
* 17 7076
= 10155 70
refl 10154
law 10157
subst 10156 7073 7040 7098 10158
* 8520 17
spec 8524 17 8530
* 582 17
* 7074 117
= 10163 7150
refl 10162
law 10165
subst 10164 582 8520 8536 10166
= 1 10163
spec 8543 17 8544
subst 10168 10162 10151 10169 10166
subst 10153 10162 10160 10167 10170
subst 10153 10160 10154 10161 10171
subst 10153 10154 8024 10159 10172
= 10148 751
= 295 7150
spec 66 17 2737
spec 10175 5 10176
refl 10141
law 10178
subst 10174 69 8698 10177 10179
subst 10150 10151 8024 10173 10180
subst 10149 10141 8024 10181 10179
* 17 295
= 8764 10183
spec 8528 17 8529
spec 10184 453 10185
= 10146 7095
refl 10145
law 10188
subst 10187 69 8698 10177 10189
subst 10147 9144 8024 10186 10190
subst 10147 8024 10141 10182 10191
= 1 10146
= 4837 1373
+ 1373 453
= 10195 1406
* 295 748
= 10197 132
imp 5947 10198
imp 7370 10199
imp 7435 10200
imp 10196 10201
imp 7409 10202
+ 1406 748
= 10204 1638
= 2815 1652
imp 10206 89
all 10207
imp 10208 89
+ 1657 1373
= 17 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10209 10215
imp 10216 89
imp 10217 89
imp 1647 10218
imp 10219 89
imp 10220 89
imp 954 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
= 3227 453
imp 6974 10230
imp 1714 10231
imp 10229 10232
imp 10205 10233
imp 7474 10234
all 10235
+ 1638 1228
= 10237 1781
imp 6918 1750
imp 2886 10239
imp 2862 10240
imp 10238 10241
imp 7550 10242
all 10243
all 10244
= 1406 0
imp 7563 10246
* 59 1649
= 10248 17
imp 10249 89
imp 1748 10250
imp 10251 89
imp 10252 89
imp 7629 10253
imp 10254 89
imp 10255 89
imp 7605 10256
imp 10257 89
imp 10258 89
imp 7571 10259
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
imp 10270 89
all 10271
imp 10272 89
imp 7569 10273
imp 10274 89
imp 10247 10275
imp 10276 89
imp 1748 7316
imp 3327 10278
imp 3303 10279
imp 3269 10280
imp 10277 10281
all 10282
all 10283
all 10284
= 7662 1649
imp 10286 89
all 10287
imp 10288 89
imp 10289 712
+ 1649 1
= 10291 1678
imp 10292 89
all 10293
imp 10294 89
+ 2828 117
= 10296 3166
= 452 7580
imp 10298 89
all 10299
imp 10300 89
+ 7585 132
= 17 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 10301 10307
imp 10308 89
imp 10309 89
imp 7578 10310
imp 10311 89
imp 10312 89
imp 954 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 1754
imp 10322 89
imp 10323 89
imp 7706 10324
imp 10325 89
imp 10326 89
imp 10297 10327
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
imp 10295 10341
imp 10342 89
imp 10290 10343
imp 10344 89
imp 3557 1854
imp 3533 10346
imp 3499 10347
imp 10345 10348
all 10349
all 10350
all 10351
all 10352
+ 3022 1
= 10354 748
imp 10355 89
all 10356
imp 10357 89
imp 10358 712
= 1632 1640
imp 10360 89
all 10361
imp 10362 89
= 1637 3402
v n23
= 174 10365
imp 10366 89
all 10367
imp 10368 89
imp 10369 993
all 10370
all 10371
* 6481 5
s 10373
= 1648 10374
imp 10375 89
all 10376
imp 10377 89
* 1 10374
+ 10379 453
= 17 10380
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 10378 10385
imp 10386 89
imp 10387 89
imp 10372 10388
imp 10389 89
imp 10390 89
imp 954 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 1757
imp 10400 89
imp 10401 89
imp 10364 10402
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
imp 10363 10416
imp 10417 89
imp 10359 10418
imp 10419 89
= 1779 1678
imp 3764 1855
imp 10421 10422
imp 10420 10423
all 10424
all 10425
all 10426
all 10427
all 10428
spec 1864 1373 2737
spec 10429 1228 10430
spec 10353 453 10431
spec 10285 132 10432
spec 10245 117 10433
spec 10236 17 10434
spec 10203 5 10435
mp 7344 10436 2737
mp 10194 10437 2737
mp 7370 10438 2737
mp 1949 10439 2737
mp 2356 10440 2737
subst 10193 10145 117 10441 10189
subst 10144 10145 10141 10192 10442
imp 3261 7378
imp 3327 7385
imp 10445 89
imp 10446 89
imp 3303 10447
imp 10448 89
imp 10449 89
imp 3269 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 3267 10464
imp 10465 89
imp 10444 10466
imp 10467 89
imp 3491 7443
imp 3557 7450
imp 10470 89
imp 10471 89
imp 3533 10472
imp 10473 89
imp 10474 89
imp 3499 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 3497 10489
imp 10490 89
imp 10469 10491
imp 10492 89
* 295 1228
= 10494 132
imp 5947 10495
imp 7370 10496
imp 7435 10497
imp 10196 10498
imp 10493 10499
imp 3722 7488
imp 3788 7526
imp 10502 89
imp 10503 89
imp 3764 10504
imp 10505 89
imp 10506 89
imp 3730 10507
imp 10508 89
imp 10509 89
all 10510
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
imp 3728 10521
imp 10522 89
imp 10501 10523
imp 10524 89
= 1749 453
imp 6974 10526
imp 1714 10527
imp 10229 10528
imp 10205 10529
imp 10525 10530
all 10531
imp 7487 10246
imp 7520 10253
imp 10534 89
imp 10535 89
imp 3965 10536
imp 10537 89
imp 10538 89
imp 7496 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 7494 10553
imp 10554 89
imp 10533 10555
imp 10556 89
imp 6918 7316
imp 2886 10558
imp 2862 10559
imp 10238 10560
imp 10557 10561
all 10562
all 10563
= 1638 0
imp 7563 10565
* 59 1678
= 10567 17
imp 10568 89
imp 1748 10569
imp 10570 89
imp 10571 89
imp 7629 10572
imp 10573 89
imp 10574 89
imp 7605 10575
imp 10576 89
imp 10577 89
imp 7571 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
imp 7569 10592
imp 10593 89
imp 10566 10594
imp 10595 89
imp 1748 7381
imp 3327 10597
imp 3303 10598
imp 3269 10599
imp 10596 10600
all 10601
all 10602
all 10603
spec 10353 748 10431
spec 10604 132 10605
spec 10564 117 10606
spec 10532 17 10607
spec 10500 5 10608
mp 10468 10609 2737
mp 10194 10610 2737
mp 7370 10611 2737
mp 1949 10612 2737
mp 2356 10613 2737
subst 10143 117 10141 10443 10614
= 1 10142
* 8698 748
spec 10184 748 10185
= 10142 7086
refl 9210
law 10620
subst 10619 69 8698 10177 10621
subst 10143 10617 9137 10618 10622
subst 10616 9210 9137 10623 10621
* 748 8698
* 1228 8761
= 10626 1
* 5 7074
* 17 7077
= 10629 70
refl 10628
law 10631
subst 10630 7074 7041 7089 10632
* 8555 17
spec 8731 17 8732
* 749 17
* 8844 117
= 10637 7150
refl 10636
law 10639
subst 10638 749 8555 8850 10640
= 1 10637
spec 8993 17 8994
subst 10642 10636 10625 10643 10640
subst 10627 10636 10634 10641 10644
subst 10627 10634 10628 10635 10645
subst 10627 10628 9137 10633 10646
= 10139 7085
* 748 69
refl 10649
law 10650
subst 10648 69 8698 10177 10651
subst 10140 10625 9137 10647 10652
subst 10140 9137 9210 10624 10653
subst 10140 9210 10141 10615 10654
subst 10138 69 198 2737 10655
mp 10125 10137 10656
mp 10122 2737 10657
intro 10658
gen 10659
mp 10088 10121 10660
intro 10661
dne 10662
mp 10085 2737 10663
intro 10664
gen 10665
mp 10083 10084 10666
intro 10667
dne 10668
mp 10081 2737 10669
intro 10670
gen 10671
mp 5949 5950 10672
intro 10673
dne 10674
mp 4692 2737 10675
intro 10676
gen 10677
mp 5949 5950 10678
intro 10679
dne 10680
mp 37 2737 10681
intro 10682
gen 10683
mp 1911 4717 10684
intro 10685
dne 10686
mp 109 2737 10687
intro 10688
spec 5480 1 5481
mp 1907 10690 2737
mp 2028 10691 2737
subst 247 1 0 10692 2998
subst 495 0 1 10693 5484
mp 109 2737 10694
intro 10695
mp 4691 10689 10696
intro 10697
dne 10698
intro 10699
intro 10700
gen 10701
gen 10702
gen 10703
gen 10704
mp 2034 10080 10705
intro 10706
mp 1870 2737 2737
intro 10708
intro 10709
mp 1897 2737 10710
intro 10711
dne 10712
mp 1869 10713 2737
intro 10714
intro 10715
gen 10716
gen 10717
gen 10718
mp 1903 10707 10719
intro 10720
mp 1775 2737 2737
intro 10722
intro 10723
mp 1777 2737 10724
intro 10725
dne 10726
mp 1636 10727 9903
= 10145 117
= 10146 132
* 479 1228
= 10731 453
* 9158 1373
= 10733 748
* 8937 1406
= 10735 1
= 1 1228
= 3257 1652
imp 10738 89
all 10739
imp 10740 89
+ 1657 1406
= 17 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10741 10747
imp 10748 89
imp 10749 89
imp 1647 10750
imp 10751 89
imp 10752 89
imp 954 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
= 3487 2837
imp 10762 89
all 10763
imp 10764 89
+ 2842 1638
= 17 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10765 10771
imp 10772 89
imp 10773 89
imp 2835 10774
imp 10775 89
imp 10776 89
imp 954 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
= 474 2837
imp 10786 89
all 10787
imp 10788 89
+ 2842 117
= 17 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 10789 10795
imp 10796 89
imp 10797 89
imp 2835 10798
imp 10799 89
imp 10800 89
imp 954 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
= 1228 1
imp 10809 10810
imp 10785 10811
= 474 3278
imp 10813 89
all 10814
imp 10815 89
+ 3283 117
= 17 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 10816 10822
imp 10823 89
imp 10824 89
imp 3276 10825
imp 10826 89
imp 10827 89
imp 954 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 109
imp 3557 10837
all 10838
spec 1623 1638 2737
spec 10839 748 10840
spec 10812 17 10841
mp 10761 10842 2737
mp 1677 10843 2737
refl 748
law 10845
subst 10737 748 17 10844 10846
* 8553 1406
= 10848 117
= 1 748
= 2815 1689
imp 10851 89
all 10852
imp 10853 89
+ 1694 1373
= 17 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10854 10860
imp 10861 89
imp 10862 89
imp 1685 10863
imp 10864 89
imp 10865 89
imp 954 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
= 474 1652
imp 10875 89
all 10876
imp 10877 89
+ 1657 117
= 17 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10878 10884
imp 10885 89
imp 10886 89
imp 1647 10887
imp 10888 89
imp 10889 89
imp 954 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 2927
imp 10761 10899
imp 10809 109
imp 3327 10901
all 10902
spec 1623 1406 2737
spec 10903 453 10904
spec 10900 5 10905
mp 10874 10906 2737
mp 1714 10907 2737
refl 453
law 10909
subst 10850 453 5 10908 10910
* 70 1406
= 10912 117
= 1626 1924
imp 10914 89
all 10915
imp 10916 89
+ 1929 1228
= 17 10918
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
imp 10917 10923
imp 10924 89
imp 10925 89
imp 1921 10926
imp 10927 89
imp 10928 89
imp 954 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
= 2815 2069
imp 10938 89
all 10939
imp 10940 89
+ 2074 1373
= 17 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
imp 10949 89
imp 2066 10950
imp 10951 89
imp 10952 89
imp 954 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
= 453 1
imp 6862 10962
imp 10961 10963
= 474 1689
imp 10965 89
all 10966
imp 10967 89
+ 1694 117
= 17 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 89
imp 1685 10977
imp 10978 89
imp 10979 89
imp 954 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 109
imp 1714 10989
all 10990
spec 1623 1228 2737
spec 10991 132 10992
spec 10964 1 10993
mp 10937 10994 2737
imp 722 993
all 10996
all 10997
* 364 5
s 10999
= 452 11000
imp 11001 89
all 11002
imp 11003 89
* 1 11000
+ 11005 132
= 17 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 11004 11011
imp 11012 89
imp 11013 89
imp 10998 11014
imp 11015 89
imp 11016 89
imp 954 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
+ 1406 1228
= 1637 11026
+ 1 1373
= 4037 11028
= 132 1373
imp 11029 11030
= 9692 13
= 453 5
imp 11032 11033
all 11034
spec 46 117 2737
spec 11035 1228 11036
spec 11031 1406 11037
+ 1638 132
= 11039 1
+ 1638 1373
= 1 11041
refl 11026
law 11043
subst 11042 11026 1638 2737 11044
subst 11040 1638 11026 11045 2737
mp 11027 11038 11046
subst 11025 117 1228 11047 2737
mp 6918 10995 11048
subst 2929 132 1 11049 2985
subst 10913 1 132 11050 2737
subst 10849 5 453 10911 11051
subst 10736 17 748 10847 11052
intro 11053
mp 1750 2737 2737
intro 11055
intro 11056
mp 1752 2737 11057
intro 11058
dne 11059
mp 1750 11054 11060
intro 11061
intro 10047
intro 11063
mp 1752 2737 11064
intro 11065
dne 11066
mp 1748 11062 11067
intro 11068
mp 1753 2737 2737
intro 11070
intro 11071
mp 1755 2737 11072
intro 11073
dne 11074
mp 1753 11069 11075
intro 11076
mp 1714 2737 2737
intro 11078
intro 11079
mp 1755 2737 11080
intro 11081
dne 11082
mp 1714 11077 11083
intro 11084
mp 1756 2737 2737
intro 11086
intro 11087
mp 1758 2737 11088
intro 11089
dne 11090
mp 1756 11085 11091
intro 11092
mp 1677 2737 2737
intro 11094
intro 11095
mp 1758 2737 11096
intro 11097
dne 11098
mp 1677 11093 11099
intro 11100
mp 1759 2737 2737
intro 11102
intro 11103
mp 1761 2737 11104
intro 11105
dne 11106
mp 1759 11101 11107
intro 11108
mp 1639 2737 2737
intro 11110
intro 11111
mp 1761 2737 11112
intro 11113
dne 11114
mp 1639 11109 11115
intro 11116
mp 1762 11117 2737
mp 10734 2737 11118
intro 11119
gen 11120
mp 1764 2737 11121
intro 11122
dne 11123
mp 10732 2737 11124
intro 11125
gen 11126
mp 1767 2737 11127
intro 11128
dne 11129
mp 10730 2737 11130
intro 11131
gen 11132
mp 1770 2737 11133
intro 11134
dne 11135
mp 10729 2737 11136
intro 11137
gen 11138
mp 1773 10728 11139
intro 11140
dne 11141
intro 11142
intro 11143
intro 11144
intro 11145
intro 11146
gen 11147
gen 11148
gen 11149
gen 11150
gen 11151
gen 11152
gen 11153
mp 1865 10721 11154
intro 11155
= 174 1625
imp 11157 89
all 11158
imp 11159 89
imp 11160 993
all 11161
all 11162
* 2213 5
s 11164
= 452 11165
imp 11166 89
all 11167
imp 11168 89
* 1 11165
+ 11170 132
= 17 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 11169 11176
imp 11177 89
imp 11178 89
imp 11163 11179
imp 11180 89
imp 11181 89
imp 954 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
= 474 11165
imp 11191 89
all 11192
imp 11193 89
+ 11170 117
= 17 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11194 11200
imp 11201 89
imp 11202 89
imp 11163 11203
imp 11204 89
imp 11205 89
imp 954 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 109
imp 11190 11215
all 11216
all 11217
imp 1623 11218
all 11219
= 452 941
imp 11221 89
all 11222
imp 11223 89
+ 946 132
= 17 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11224 11230
imp 11231 89
imp 11232 89
imp 996 11233
imp 11234 89
imp 11235 89
imp 954 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 1521 109
imp 11244 11245
all 11246
all 11247
ind 1623
spec 1522 1 2737
mp 1521 11250 2737
subst 247 1 51 11251 2998
spec 1522 5 2737
mp 11244 11253 2737
subst 495 51 1 11252 11254
intro 11255
intro 11256
gen 11257
gen 11258
mp 11248 11249 11259
= 17 369
imp 11261 89
imp 1748 11262
imp 11263 89
imp 11264 89
all 11265
= 174 1824
imp 11267 89
all 11268
imp 11269 89
imp 11270 993
all 11271
all 11272
* 2623 5
s 11274
= 474 11275
imp 11276 89
all 11277
imp 11278 89
* 1 11275
+ 11280 117
= 17 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11279 11286
imp 11287 89
imp 11288 89
imp 11273 11289
imp 11290 89
imp 11291 89
imp 954 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
= 5 462
imp 11301 89
imp 10026 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11300 11307
spec 1591 17 2737
spec 11308 5 11309
mp 11190 11310 2737
= 17 462
imp 11312 89
imp 10026 11313
imp 11314 89
imp 11315 89
all 11316
= 452 11275
imp 11318 89
all 11319
imp 11320 89
+ 11280 132
= 17 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11321 11327
imp 11328 89
imp 11329 89
imp 11273 11330
imp 11331 89
imp 11332 89
imp 954 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
= 174 1789
imp 11342 89
all 11343
imp 11344 89
imp 11345 993
all 11346
all 11347
* 4228 5
s 11349
= 474 11350
imp 11351 89
all 11352
imp 11353 89
* 1 11350
+ 11355 117
= 17 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11354 11361
imp 11362 89
imp 11363 89
imp 11348 11364
imp 11365 89
imp 11366 89
imp 954 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
= 5 6042
imp 11376 89
imp 5947 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11375 11382
spec 1591 117 2737
spec 11383 5 11384
mp 11341 11385 2737
= 7026 1
mp 11312 2737 2737
intro 11388
intro 11389
mp 11314 2737 11390
intro 11391
dne 11392
subst 507 17 462 11393 4720
= 7026 6042
imp 5947 495
imp 2414 11396
imp 6974 109
imp 1973 11398
all 11399
spec 11400 5 2737
spec 11397 1 11401
= 117 459
imp 11403 89
imp 2356 11404
mp 2356 2737 2737
intro 11406
intro 11407
mp 11405 2737 11408
intro 11409
dne 11410
mp 2356 11402 11411
mp 10026 2737 2737
intro 11413
intro 11414
mp 11314 2737 11415
intro 11416
dne 11417
mp 10026 11412 11418
refl 459
law 11420
subst 11395 5 1 11419 11421
subst 11387 462 17 11394 11422
mp 11403 2737 2737
intro 11424
intro 11425
mp 11405 2737 11426
intro 11427
dne 11428
subst 10144 459 17 11423 11429
mp 4692 2737 11430
intro 11431
gen 11432
mp 11317 11386 11433
intro 11434
dne 11435
mp 37 2737 11436
intro 11437
gen 11438
mp 11266 11311 11439
intro 11440
dne 11441
intro 11442
intro 11443
gen 11444
gen 11445
intro 11446
gen 11447
mp 11220 11260 11448
mp 1624 11156 11449
intro 11450
imp 1547 361
all 11452
imp 1594 11453
all 11454
imp 1521 361
all 11456
ind 1594
spec 243 0 2737
subst 361 51 1 11252 11459
intro 11460
gen 11461
mp 11457 11458 11462
= 5 369
imp 11464 89
imp 1748 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11214 11470
spec 1591 5 2737
spec 11471 1 11472
mp 1547 11473 2737
subst 534 5 1582 2737 2988
= 239 364
imp 11476 89
all 11477
imp 11478 89
= 239 451
imp 11480 89
all 11481
imp 11482 89
= 239 459
imp 11484 89
all 11485
imp 11486 89
imp 361 11487
imp 11483 11488
spec 1015 173 2737
spec 11489 1 11490
spec 243 17 2737
mp 11479 11491 11492
imp 1748 361
spec 11494 1 2737
mp 1581 11495 2737
mp 361 11493 11496
subst 361 1582 5 11475 11497
intro 11498
mp 1583 2737 2737
intro 11500
intro 11501
mp 1585 2737 11502
intro 11503
dne 11504
mp 1583 11499 11505
intro 11506
mp 1581 2737 2737
intro 11508
intro 11509
mp 1585 2737 11510
intro 11511
dne 11512
mp 1581 11507 11513
intro 11514
mp 1586 11515 2737
mp 434 2737 11516
intro 11517
gen 11518
mp 1588 11474 11519
intro 11520
dne 11521
intro 11522
gen 11523
intro 11524
gen 11525
mp 11455 11463 11526
mp 1595 11451 11527
intro 11528
imp 11266 89
= 117 462
imp 11531 89
imp 10026 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
s 7026
= 7 11538
imp 11539 89
all 11540
imp 11541 89
* 1 11538
+ 11543 5
= 117 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11542 11549
imp 11550 89
imp 11551 89
all 11552
= 453 966
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 964 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
all 11563
spec 1065 5 2737
spec 11564 1 11565
spec 1063 117 11566
= 132 6042
imp 11568 89
imp 5947 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
spec 11572 1 2737
= 132 947
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 945 11580
imp 11581 89
= 748 966
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 964 11587
imp 11588 89
= 748 985
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 983 11594
imp 11595 89
imp 11589 11596
imp 1718 11597
all 11598
all 11599
= 174 1723
imp 11601 89
all 11602
imp 11603 89
+ 1728 17
= 132 11605
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
imp 11604 11610
imp 11611 89
imp 11612 89
imp 11600 11613
imp 11614 89
imp 11615 89
imp 11582 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
spec 10024 17 2737
s 7053
= 939 11623
imp 11624 89
all 11625
imp 11626 89
* 1 11623
+ 11628 51
= 117 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11627 11634
imp 11635 89
* 977 132
s 11637
= 976 11638
imp 11639 89
all 11640
imp 11641 89
* 1 11638
+ 11643 974
= 453 11644
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
imp 11642 11649
imp 11650 89
imp 1426 11651
imp 1551 11652
all 11653
all 11654
imp 11655 11552
imp 11656 89
imp 11657 89
imp 11636 11658
imp 11659 89
spec 11619 5 2737
mp 11636 2737 2737
= 7 1106
imp 11663 89
all 11664
imp 11665 89
* 1 1106
+ 11667 5
= 748 11668
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 11666 11673
imp 11674 89
+ 11000 1
s 364
* 11677 453
s 11678
= 11676 11679
imp 11680 89
all 11681
imp 11682 89
* 1 11679
+ 11684 10999
= 748 11685
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 11683 11690
imp 11691 89
imp 11675 11692
imp 4647 11693
* 977 748
s 11695
= 976 11696
imp 11697 89
all 11698
imp 11699 89
* 1 11696
+ 11701 974
= 1228 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 11700 11707
imp 11708 89
imp 1237 11709
imp 11345 11710
all 11711
spec 11712 5 2737
spec 11694 1 11713
= 2821 1625
imp 11715 89
all 11716
imp 11717 89
= 3263 5
imp 11719 89
all 11720
imp 11721 89
imp 11722 5581
imp 4616 11723
spec 5590 748 5591
spec 11724 1452 11725
mp 1551 11726 2737
spec 107 748 2737
mp 11718 11727 11728
mp 11160 11714 11729
mp 1426 11730 2737
intro 11731
intro 11732
gen 11733
gen 11734
mp 11655 2737 11735
mp 11551 11736 2737
intro 11737
mp 11657 11662 11738
intro 11739
mp 11660 11661 11740
intro 11741
mp 11621 11622 11742
intro 11743
mp 10026 2737 11744
+ 1556 1
* 2213 17
s 11747
= 11746 11748
imp 11749 89
all 11750
imp 11751 89
* 1 11748
+ 11753 1555
= 117 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11752 11759
imp 11760 89
= 452 11748
imp 11762 89
all 11763
imp 11764 89
+ 11753 132
= 117 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 11765 11771
imp 11772 89
* 2623 117
s 11774
= 1648 11775
imp 11776 89
all 11777
imp 11778 89
* 1 11775
+ 11780 453
= 132 11781
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
imp 11779 11786
imp 11787 89
= 7 11775
imp 11789 89
all 11790
imp 11791 89
+ 11780 5
= 132 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11792 11798
imp 11799 89
imp 11800 10144
imp 11788 11801
* 4228 132
s 11803
= 174 11804
imp 11805 89
all 11806
imp 11807 89
* 1 11804
+ 11809 17
= 453 11810
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 11808 11815
imp 11816 89
= 7 11804
imp 11818 89
all 11819
imp 11820 89
+ 11809 5
= 453 11822
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 11821 11827
imp 11828 89
imp 11829 109
imp 11817 11830
all 11831
= 174 1106
imp 11833 89
all 11834
imp 11835 89
+ 11667 17
= 748 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11836 11842
imp 11843 89
imp 11675 109
imp 11844 11845
all 11846
all 11847
= 1228 1180
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 1178 11853
imp 11854 89
= 1228 1301
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 1300 11860
imp 11861 89
imp 11862 109
imp 11855 11863
all 11864
all 11865
all 11866
spec 1314 17 2737
spec 11867 5 11868
spec 11848 451 11869
spec 11832 117 11870
spec 11802 462 11871
mp 11773 11872 2737
= 1648 454
imp 11874 89
all 11875
imp 11876 89
= 2744 1452
imp 11878 89
all 11879
imp 11880 89
s 7029
= 7 11882
imp 11883 89
all 11884
imp 11885 89
* 1 11882
+ 11887 5
= 132 11888
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
imp 11886 11893
imp 11894 89
+ 1723 1
= 11896 11775
imp 11897 89
all 11898
imp 11899 89
+ 11780 1722
= 132 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
imp 11900 11906
imp 11907 89
imp 11895 11908
imp 11881 11909
imp 11160 11652
all 11911
spec 11912 132 2737
spec 11910 1 11913
spec 97 451 2737
mp 11877 11914 11915
mp 11551 11916 2737
mp 11761 11873 11917
mp 11531 11745 11918
intro 11919
mp 11534 11575 11920
intro 11921
mp 11574 2737 11922
intro 11923
gen 11924
mp 11553 11567 11925
intro 11926
dne 11927
intro 11928
mp 1535 2737 2737
intro 11930
intro 11931
mp 1537 2737 11932
intro 11933
dne 11934
mp 1535 11929 11935
intro 11936
mp 1459 2737 2737
intro 11938
intro 11939
mp 1537 2737 11940
intro 11941
dne 11942
mp 1459 11937 11943
intro 11944
mp 1538 2737 2737
intro 11946
intro 11947
mp 1540 2737 11948
intro 11949
dne 11950
mp 1538 11945 11951
intro 11952
mp 954 2737 2737
intro 11954
intro 11955
mp 1540 2737 11956
intro 11957
dne 11958
mp 954 11953 11959
intro 11960
mp 1541 11961 2737
mp 11537 2737 11962
intro 11963
gen 11964
mp 1543 2737 11965
intro 11966
dne 11967
mp 11530 2737 11968
intro 11969
gen 11970
mp 1546 2737 11971
intro 11972
dne 11973
intro 11974
gen 11975
gen 11976
mp 1592 11529 11977
intro 11978
= 5 51
= 17 51
= 452 11623
imp 11982 89
all 11983
imp 11984 89
+ 11628 132
= 117 11986
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11985 11991
imp 11992 89
= 7 11623
imp 11994 89
all 11995
imp 11996 89
+ 11628 5
= 117 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11997 12003
imp 12004 89
imp 12005 2724
imp 11993 12006
s 7056
= 174 12008
imp 12009 89
all 12010
imp 12011 89
* 1 12008
+ 12013 17
= 132 12014
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 12012 12019
imp 12020 89
= 7 12008
imp 12022 89
all 12023
imp 12024 89
+ 12013 5
= 132 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 12025 12031
imp 12032 89
imp 12033 109
imp 12021 12034
all 12035
= 748 1180
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 1178 12041
imp 12042 89
= 748 1301
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 1300 12048
imp 12049 89
imp 12050 109
imp 12043 12051
all 12052
all 12053
all 12054
spec 1314 5 2737
spec 12055 1 12056
spec 1312 0 12057
spec 12036 17 12058
spec 12007 51 12059
mp 1509 12060 2737
mp 954 12061 2737
intro 12062
mp 1509 2737 2737
intro 12064
intro 12065
mp 1511 2737 12066
intro 12067
dne 12068
mp 1509 12063 12069
intro 12070
mp 996 2737 2737
intro 12072
intro 12073
mp 1511 2737 12074
intro 12075
dne 12076
mp 996 12071 12077
intro 12078
mp 1512 2737 2737
intro 12080
intro 12081
mp 1514 2737 12082
intro 12083
dne 12084
mp 1512 12079 12085
intro 12086
mp 1514 2737 11956
intro 12088
dne 12089
mp 954 12087 12090
intro 12091
mp 1515 12092 2737
mp 11981 2737 12093
intro 12094
gen 12095
mp 1517 2737 12096
intro 12097
dne 12098
mp 11980 2737 12099
intro 12100
gen 12101
mp 1520 2737 12102
intro 12103
dne 12104
intro 12105
gen 12106
mp 1523 11979 12107
intro 12108
imp 1547 89
all 12110
imp 12111 89
imp 1496 12112
all 12113
imp 1521 89
all 12115
imp 12116 89
ind 1496
spec 12115 51 2737
mp 1008 12119 2737
intro 12120
mp 12117 12118 12121
imp 11214 89
all 12123
imp 12124 89
spec 12123 58 2737
* 454 117
s 12127
+ 12128 1
= 12129 11165
imp 12130 89
all 12131
imp 12132 89
+ 11170 12127
= 17 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 12133 12139
imp 12140 89
imp 12141 89
imp 11163 12142
imp 12143 89
imp 12144 89
imp 954 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 1581 12153
spec 1492 5 2737
spec 12154 1 12155
mp 1451 12156 2737
mp 1490 12126 12157
intro 12158
mp 12125 2737 12159
intro 12160
gen 12161
mp 1495 2737 12162
intro 12163
dne 12164
intro 12165
gen 12166
mp 12114 12122 12167
mp 1497 12109 12168
intro 12169
* 454 132
s 12171
+ 12172 1
= 12173 11165
imp 12174 89
all 12175
imp 12176 89
+ 11170 12171
= 17 12178
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
imp 12177 12183
imp 12184 89
imp 12185 89
imp 11163 12186
imp 12187 89
imp 12188 89
imp 954 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
* 1452 453
s 12198
+ 12199 1
= 12200 11275
imp 12201 89
all 12202
imp 12203 89
+ 11280 12198
= 17 12205
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 12204 12210
imp 12211 89
imp 12212 89
imp 11273 12213
imp 12214 89
imp 12215 89
imp 954 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
= 7 1103
imp 12225 89
all 12226
imp 12227 89
* 1 1103
+ 12229 5
= 748 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12228 12235
imp 12236 89
imp 12237 973
imp 11270 12238
all 12239
all 12240
imp 12241 89
imp 12212 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 1237 973
imp 11345 12250
all 12251
all 12252
imp 12253 89
imp 11363 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
* 364 17
= 1406 1375
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 1372 12268
imp 12269 89
imp 12270 973
imp 1366 12271
all 12272
all 12273
imp 12274 89
imp 1362 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
all 12283
all 12284
spec 1398 5 2737
spec 12285 1 12286
spec 1396 364 12287
spec 12262 12263 12288
* 1625 748
s 12290
+ 12291 1
= 12292 11350
imp 12293 89
all 12294
imp 12295 89
+ 11355 12290
= 17 12297
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 12296 12302
imp 12303 89
imp 12304 89
imp 11348 12305
imp 12306 89
imp 12307 89
imp 954 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
* 1824 1228
s 12317
+ 12318 1
= 12319 6058
imp 12320 89
all 12321
imp 12322 89
+ 6063 12317
= 17 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12323 12329
imp 12330 89
imp 12331 89
imp 6053 12332
imp 12333 89
imp 12334 89
imp 954 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
= 117 947
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
imp 945 12348
imp 12349 89
= 453 985
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
imp 983 12355
imp 12356 89
imp 11560 12357
imp 11345 12358
all 12359
all 12360
= 117 12297
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 12296 12366
imp 12367 89
imp 12368 89
imp 12361 12369
imp 12370 89
imp 12371 89
imp 12350 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
spec 12341 5 2737
spec 12375 1 2737
= 939 12008
imp 12380 89
all 12381
imp 12382 89
+ 12013 51
= 132 12384
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 12383 12389
imp 12390 89
= 239 1452
imp 12392 89
all 12393
imp 12394 89
= 239 1625
imp 12396 89
all 12397
imp 12398 89
* 51 132
s 12400
= 7 12401
imp 12402 89
all 12403
imp 12404 89
* 1 12401
+ 12406 5
= 453 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12405 12412
imp 12413 89
imp 12414 12005
imp 12399 12415
spec 12240 0 2737
spec 12416 51 12417
spec 243 453 2737
mp 12395 12418 12419
mp 12391 12420 2737
mp 954 2737 12421
= 5 1228
imp 12423 89
* 977 453
s 12425
= 976 12426
imp 12427 89
all 12428
imp 12429 89
* 1 12426
+ 12431 974
= 748 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12430 12437
imp 12438 89
+ 977 1
= 12440 1824
imp 12441 89
all 12442
imp 12443 89
+ 11677 1
= 12445 1789
imp 12446 89
all 12447
imp 12448 89
* 11677 748
s 12450
= 7 12451
imp 12452 89
all 12453
imp 12454 89
* 1 12451
+ 12456 5
= 1228 12457
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 12455 12462
imp 12463 89
* 11677 132
s 12465
= 7 12466
imp 12467 89
all 12468
imp 12469 89
* 1 12466
+ 12471 5
= 453 12472
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 12470 12477
imp 12478 89
imp 12464 12479
imp 12449 12480
imp 1382 12237
imp 6050 12482
all 12483
spec 12484 6 2737
spec 12481 58 12485
= 12445 6
imp 12487 89
all 12488
imp 12489 89
imp 5581 12490
spec 180 6 2737
spec 12491 1228 12492
mp 1718 12493 2737
mp 12444 12486 12494
= 474 1406
imp 12496 89
all 12497
imp 12498 89
* 364 748
s 12500
= 7 12501
imp 12502 89
all 12503
imp 12504 89
* 1 12501
+ 12506 5
= 1228 12507
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 12505 12512
imp 12513 89
= 11676 12451
imp 12515 89
all 12516
imp 12517 89
+ 12456 10999
= 1228 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 12518 12524
imp 12525 89
imp 12514 12526
imp 12499 12527
* 977 1228
s 12529
= 976 12530
imp 12531 89
all 12532
imp 12533 89
* 1 12530
+ 12535 974
= 1373 12536
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 12534 12541
imp 12542 89
imp 1382 12543
imp 1820 12544
all 12545
spec 12546 5 2737
spec 12528 1 12547
mp 1718 12548 2737
all 12484
imp 2462 1416
all 12551
all 12552
= 474 1789
imp 12554 89
all 12555
imp 12556 89
imp 1308 12514
imp 12557 12558
imp 12553 12559
* 173 1406
s 12561
= 7 12562
imp 12563 89
all 12564
imp 12565 89
* 1 12562
+ 12567 5
= 1638 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 12566 12573
imp 12574 89
imp 12575 1382
imp 2157 12576
all 12577
all 12578
imp 12237 1382
imp 6050 12580
imp 12579 12581
all 12582
* 173 1638
s 12584
= 7 12585
imp 12586 89
all 12587
imp 12588 89
* 1 12585
+ 12590 5
= 1781 12591
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
imp 12589 12596
imp 12597 89
imp 12598 1415
imp 722 12599
all 12600
all 12601
imp 1237 1415
imp 656 12603
imp 12602 12604
all 12605
all 12606
* 173 1781
s 12608
= 7 12609
imp 12610 89
all 12611
imp 12612 89
* 1 12609
+ 12614 5
= 1686 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12613 12620
imp 12621 89
= 1638 1230
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 1227 12627
imp 12628 89
imp 12622 12629
imp 722 12630
all 12631
all 12632
= 1373 1327
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 1325 12638
imp 12639 89
imp 12640 12575
imp 656 12641
imp 12633 12642
all 12643
all 12644
all 12645
* 173 1686
s 12647
= 7 12648
imp 12649 89
all 12650
imp 12651 89
* 1 12648
+ 12653 5
= 1649 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 12652 12659
imp 12660 89
imp 12661 1237
imp 722 12662
all 12663
all 12664
imp 1426 12598
imp 656 12666
imp 12665 12667
all 12668
all 12669
all 12670
all 12671
= 1678 1408
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 1405 12677
imp 12678 89
imp 12679 1237
imp 722 12680
all 12681
all 12682
= 1686 1230
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 1227 12688
imp 12689 89
imp 1426 12690
imp 656 12691
imp 12683 12692
all 12693
all 12694
all 12695
all 12696
all 12697
spec 1435 453 2737
spec 12698 132 12699
spec 12672 117 12700
spec 12646 17 12701
spec 12607 1625 12702
spec 12583 5 12703
spec 12560 1 12704
mp 12550 12705 2737
mp 11270 12706 2737
mp 973 12707 2737
mp 12237 12549 12708
mp 12439 12495 12709
intro 12710
= 25 1373
imp 12712 89
all 12713
imp 12714 89
imp 496 5581
imp 126 12716
spec 215 5 2737
spec 12717 1228 12718
= 474 6
imp 12720 89
all 12721
imp 12722 89
imp 12723 126
spec 237 5 2737
spec 12724 1228 12725
mp 11270 12726 2737
mp 12715 12719 12727
mp 12424 12728 2737
mp 1718 12711 12729
mp 992 2737 12730
intro 12731
* 6 17
s 12733
+ 12734 1
s 6
* 12736 132
s 12737
= 12735 12738
imp 12739 89
all 12740
imp 12741 89
* 1 12738
+ 12743 12733
= 453 12744
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
imp 12742 12749
imp 12750 89
subst 534 5 1228 2737 2988
+ 1791 1
* 2466 132
s 12754
= 12753 12755
imp 12756 89
all 12757
imp 12758 89
* 1 12755
+ 12760 1790
= 453 12761
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12759 12766
imp 12767 89
= 7 6055
imp 12769 89
all 12770
imp 12771 89
* 1 6055
+ 12773 5
= 132 12774
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
imp 12772 12779
imp 12780 89
= 1626 6055
imp 12782 89
all 12783
imp 12784 89
+ 12773 1228
= 132 12786
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 12785 12791
imp 12792 89
= 2815 6085
imp 12794 89
all 12795
imp 12796 89
* 1 6085
+ 12798 1373
= 453 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12797 12804
imp 12805 89
= 7 6085
imp 12807 89
all 12808
imp 12809 89
+ 12798 5
= 453 12811
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 12810 12816
imp 12817 89
imp 12818 10810
imp 12806 12819
= 174 6112
imp 12821 89
all 12822
imp 12823 89
* 1 6112
+ 12825 17
= 748 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 12824 12831
imp 12832 89
= 7 6112
imp 12834 89
all 12835
imp 12836 89
+ 12825 5
= 748 12838
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
imp 12837 12843
imp 12844 89
imp 12845 109
imp 12833 12846
all 12847
= 174 12501
imp 12849 89
all 12850
imp 12851 89
+ 12506 17
= 1228 12853
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 12852 12858
imp 12859 89
imp 12514 109
imp 12860 12861
all 12862
all 12863
= 1373 1180
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 1178 12869
imp 12870 89
= 1373 1301
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 1300 12876
imp 12877 89
imp 12878 109
imp 12871 12879
all 12880
all 12881
all 12882
spec 1314 117 2737
spec 12883 17 12884
spec 12864 1228 12885
spec 12848 748 12886
spec 12820 1 12887
* 1824 453
s 12889
= 1626 12890
imp 12891 89
all 12892
imp 12893 89
* 1 12890
+ 12895 1228
= 748 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 12894 12901
imp 12902 89
= 2815 1824
imp 12904 89
all 12905
imp 12906 89
= 3257 1789
imp 12908 89
all 12909
imp 12910 89
* 1789 748
s 12912
= 7 12913
imp 12914 89
all 12915
imp 12916 89
* 1 12913
+ 12918 5
= 1228 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12917 12924
imp 12925 89
imp 12926 12818
imp 12911 12927
spec 12484 1228 2737
spec 12928 748 12929
spec 97 1625 2737
mp 12907 12930 12931
mp 12903 12932 2737
mp 12793 12888 12933
= 174 1143
imp 12935 89
all 12936
imp 12937 89
* 1 1143
+ 12939 17
= 453 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12938 12945
imp 12946 89
subst 12947 5 1228 2737 2737
mp 12781 12934 12948
subst 12768 748 1 12949 2737
subst 12751 1228 5 12752 12950
mp 992 2737 12951
intro 12952
mp 12424 12732 12953
intro 12954
dne 12955
intro 12956
intro 12957
gen 12958
gen 12959
mp 11273 2737 12960
mp 12212 12961 2737
intro 12962
mp 12215 12422 12963
intro 12964
mp 12218 12379 12965
intro 12966
mp 12377 12378 12967
intro 12968
intro 12969
mp 12241 2737 2737
intro 12971
intro 12972
mp 12243 2737 12973
intro 12974
dne 12975
mp 12241 12970 12976
intro 12977
mp 12212 2737 2737
intro 12979
intro 12980
mp 12243 2737 12981
intro 12982
dne 12983
mp 12212 12978 12984
intro 12985
mp 12244 12986 2737
mp 12343 2737 12987
intro 12988
gen 12989
mp 12246 2737 12990
intro 12991
dne 12992
mp 12316 2737 12993
intro 12994
gen 12995
mp 12249 12289 12996
intro 12997
dne 12998
intro 12999
mp 1362 2737 2737
intro 13001
intro 13002
mp 1441 2737 13003
intro 13004
dne 13005
mp 1362 13000 13006
intro 13007
mp 1439 2737 2737
intro 13009
intro 13010
mp 1441 2737 13011
intro 13012
dne 13013
mp 1439 13008 13014
intro 13015
mp 1442 2737 2737
intro 13017
intro 13018
mp 1444 2737 13019
intro 13020
dne 13021
mp 1442 13016 13022
intro 13023
mp 1444 2737 11956
intro 13025
dne 13026
mp 954 13024 13027
intro 13028
mp 1445 13029 2737
mp 12224 2737 13030
intro 13031
gen 13032
mp 1447 2737 13033
intro 13034
dne 13035
mp 12197 2737 13036
intro 13037
gen 13038
mp 1450 2737 13039
intro 13040
dne 13041
intro 13042
gen 13043
gen 13044
mp 1493 12170 13045
intro 13046
* 364 1228
s 13048
= 7 13049
imp 13050 89
all 13051
imp 13052 89
* 1 13049
+ 13054 5
= 1373 13055
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 13053 13060
imp 13061 89
imp 13062 89
all 13063
imp 1415 89
all 13065
imp 13066 89
= 1638 966
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 964 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
all 13077
spec 1065 748 2737
spec 13078 453 13079
spec 13067 5 13080
= 174 13049
imp 13082 89
all 13083
imp 13084 89
+ 13054 17
= 1373 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13085 13091
imp 13092 89
* 451 1373
s 13094
= 7 13095
imp 13096 89
all 13097
imp 13098 89
* 1 13095
+ 13100 5
= 1406 13101
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
imp 13099 13106
imp 13107 89
* 451 748
s 13109
= 174 13110
imp 13111 89
all 13112
imp 13113 89
* 1 13110
+ 13115 17
= 1228 13116
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 13114 13121
imp 13122 89
= 7 13110
imp 13124 89
all 13125
imp 13126 89
+ 13115 5
= 1228 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 13127 13133
imp 13134 89
imp 13135 109
imp 13123 13136
* 454 1228
s 13138
= 174 13139
imp 13140 89
all 13141
imp 13142 89
* 1 13139
+ 13144 17
= 1373 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13143 13150
imp 13151 89
= 7 13139
imp 13153 89
all 13154
imp 13155 89
+ 13144 5
= 1373 13157
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 13156 13162
imp 13163 89
imp 13164 109
imp 13152 13165
all 13166
* 364 1373
s 13168
= 174 13169
imp 13170 89
all 13171
imp 13172 89
* 1 13169
+ 13174 17
= 1406 13175
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13173 13180
imp 13181 89
= 7 13169
imp 13183 89
all 13184
imp 13185 89
+ 13174 5
= 1406 13187
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 13186 13192
imp 13193 89
imp 13194 109
imp 13182 13195
all 13196
all 13197
= 1638 1180
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 1178 13203
imp 13204 89
= 1638 1301
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 1300 13210
imp 13211 89
imp 13212 109
imp 13205 13213
all 13214
all 13215
all 13216
spec 1314 453 2737
spec 13217 132 13218
spec 13198 17 13219
spec 13167 1 13220
spec 13137 5 13221
imp 13108 13135
imp 2151 13223
imp 1366 12576
all 13225
spec 13226 17 2737
spec 13224 1 13227
mp 2456 13228 2737
mp 13062 13229 2737
mp 11675 13222 13230
mp 11844 13231 2737
subst 13108 1 5 13232 2737
mp 13093 2737 13233
intro 13234
gen 13235
mp 13064 13081 13236
intro 13237
dne 13238
intro 13239
intro 13240
intro 13241
gen 13242
gen 13243
gen 13244
gen 13245
gen 13246
gen 13247
gen 13248
mp 1436 13047 13249
intro 13250
imp 1090 1032
imp 361 13252
all 13253
+ 453 17
+ 13255 1
= 13256 5
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13254 13261
imp 13262 89
imp 13263 89
imp 361 13264
imp 13265 89
imp 13266 89
all 13267
+ 1913 1
= 13269 5
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 1035 13274
imp 13275 89
imp 13276 89
imp 361 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
spec 1045 118 2737
spec 13282 5 13283
imp 1415 973
imp 1551 13285
all 13286
all 13287
imp 13288 89
imp 1607 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 1382 1334
imp 1366 13298
all 13299
all 13300
imp 13301 89
all 13302
= 2990 5
imp 13304 89
all 13305
imp 13306 89
imp 4713 1032
imp 361 13308
all 13309
= 1632 5
imp 13311 89
all 13312
imp 13313 89
imp 1415 1334
imp 1551 13315
all 13316
all 13317
imp 13318 89
all 13319
imp 13320 89
imp 13314 13321
imp 13310 13322
imp 361 13323
imp 12575 1334
imp 722 13325
all 13326
all 13327
imp 13328 89
all 13329
imp 13330 89
imp 9879 13331
imp 1035 13332
imp 361 13333
all 13334
= 1781 1230
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 1227 13340
imp 13341 89
imp 13342 1334
imp 722 13343
all 13344
all 13345
imp 13346 89
all 13347
imp 13348 89
imp 11722 13349
imp 1035 13350
imp 361 13351
all 13352
all 13353
spec 1347 132 2737
spec 13354 117 13355
spec 13335 17 13356
spec 13324 1 13357
mp 361 13358 2737
mp 13254 13359 2737
= 2990 13255
imp 13361 89
all 13362
imp 13363 89
= 1632 1913
imp 13365 89
all 13366
imp 13367 89
imp 13273 13314
imp 13368 13369
= 2821 17
imp 13371 89
all 13372
imp 13373 89
imp 113 9879
imp 13374 13375
all 13376
spec 130 132 2737
spec 13377 7202 13378
spec 13370 1 13379
= 7202 7202
spec 13362 5 2737
refl 7202
law 13383
mp 13381 13382 13384
intro 13385
mp 13364 13380 13386
mp 13260 13387 2737
mp 13307 13360 13388
imp 12575 973
imp 1718 13390
all 13391
all 13392
imp 13393 89
imp 5663 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
= 452 12128
imp 13403 89
all 13404
imp 13405 89
* 1 12128
+ 13407 132
= 5 13408
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 13406 13413
imp 13414 89
= 132 12230
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 12228 13420
imp 13421 89
= 117 12230
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
imp 12228 13427
imp 13428 89
imp 13422 13429
imp 1551 13430
all 13431
all 13432
imp 13433 89
imp 13415 13434
imp 13435 89
imp 13436 89
all 13437
imp 4713 1138
imp 361 13439
all 13440
= 8 748
imp 13442 89
all 13443
imp 13444 89
imp 13445 1211
imp 361 13446
all 13447
* 1452 132
s 13449
= 174 13450
imp 13451 89
all 13452
imp 13453 89
* 1 13450
+ 13455 17
= 5 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 13454 13461
imp 13462 89
= 453 1230
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 1227 13468
imp 13469 89
imp 13470 1244
imp 1718 13471
all 13472
all 13473
imp 13474 89
imp 13463 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 1028 13480
imp 13448 13481
imp 407 13482
imp 1028 1094
imp 361 13484
all 13485
= 5 11837
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 11836 13491
imp 13492 89
= 748 1375
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 1372 13498
imp 13499 89
= 117 1375
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 1372 13505
imp 13506 89
imp 13500 13507
imp 722 13508
all 13509
all 13510
imp 13511 89
imp 13493 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 1090 13517
imp 13486 13518
imp 1086 13519
all 13520
spec 1260 1 2737
spec 1259 5 13522
spec 13521 117 13523
spec 13483 17 13524
mp 434 13525 2737
mp 13441 13526 2737
= 13269 17
imp 13528 89
all 13529
imp 13530 89
= 118 1913
imp 13532 89
all 13533
imp 13534 89
= 133 4837
imp 13536 89
all 13537
imp 13538 89
+ 4837 1
= 13540 5
imp 13541 89
all 13542
imp 13543 89
imp 13544 1319
imp 13539 13545
= 2990 17
imp 13547 89
all 13548
imp 13549 89
imp 113 13307
imp 13550 13551
all 13552
spec 130 17 2737
spec 13553 13255 13554
spec 13546 5 13555
+ 17 453
= 13557 13255
spec 13533 453 2737
+ 1 117
= 118 13560
spec 15 17 2737
spec 13561 453 13562
mp 13558 13559 13563
intro 13564
mp 13535 13556 13565
mp 13531 13566 2737
mp 122 13527 13567
= 2744 2307
imp 13569 89
all 13570
imp 13571 89
+ 2312 748
= 17 13573
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 13572 13578
imp 13579 89
imp 12598 973
imp 2302 13581
all 13582
all 13583
imp 13584 89
imp 13580 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
spec 13591 1 2737
imp 1415 13429
imp 1551 13595
all 13596
all 13597
imp 13598 89
imp 13415 13599
imp 13600 89
spec 13397 17 2737
mp 13415 2737 2737
= 453 12507
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 12505 13608
imp 13609 89
= 132 12507
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 12505 13615
imp 13616 89
imp 13610 13617
imp 4616 13618
= 453 1375
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 1372 13624
imp 13625 89
imp 13500 13626
imp 2302 13627
all 13628
spec 13629 5 2737
spec 13619 1 13630
mp 1551 13631 2737
* 364 1406
s 13633
= 7 13634
imp 13635 89
all 13636
imp 13637 89
* 1 13634
+ 13639 5
= 1638 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13638 13645
imp 13646 89
imp 13647 13610
imp 4616 13648
imp 12598 13500
imp 2302 13650
all 13651
spec 13652 5 2737
spec 13649 1 13653
mp 1551 13654 2737
mp 1415 13655 2737
mp 13422 13632 13656
intro 13657
intro 13658
gen 13659
gen 13660
mp 13598 13603 13661
intro 13662
mp 13601 13602 13663
intro 13664
mp 13399 13594 13665
intro 13666
intro 13667
mp 13433 2737 2737
intro 13669
intro 13670
mp 13435 2737 13671
intro 13672
dne 13673
mp 13433 13668 13674
intro 13675
intro 13603
intro 13677
mp 13435 2737 13678
intro 13679
dne 13680
mp 13415 13676 13681
intro 13682
mp 13436 13683 2737
mp 13593 2737 13684
intro 13685
gen 13686
mp 13438 13568 13687
intro 13688
dne 13689
mp 13402 2737 13690
intro 13691
gen 13692
mp 13303 13389 13693
intro 13694
dne 13695
intro 13696
mp 13260 2737 2737
intro 13698
intro 13699
mp 13262 2737 13700
intro 13701
dne 13702
mp 13260 13697 13703
intro 13704
mp 13254 2737 2737
intro 13706
intro 13707
mp 13262 2737 13708
intro 13709
dne 13710
mp 13254 13705 13711
intro 13712
mp 13263 2737 2737
intro 13714
intro 13715
mp 13265 2737 13716
intro 13717
dne 13718
mp 13263 13713 13719
intro 13720
mp 361 2737 2737
intro 13722
intro 13723
mp 13265 2737 13724
intro 13725
dne 13726
mp 361 13721 13727
intro 13728
mp 13266 13729 2737
mp 13297 2737 13730
intro 13731
gen 13732
mp 13268 13284 13733
intro 13734
dne 13735
gen 13736
gen 13737
gen 13738
gen 13739
mp 1399 13251 13740
intro 13741
= 174 132
imp 13743 89
all 13744
imp 13745 89
imp 1382 13429
imp 13746 13747
all 13748
all 13749
imp 13750 89
all 13751
imp 13752 89
imp 1028 13753
all 13754
spec 13754 5 2737
spec 97 5 2737
mp 5612 13756 13757
intro 13758
= 174 451
imp 13760 89
all 13761
imp 13762 89
imp 13763 13747
all 13764
all 13765
imp 13766 89
all 13767
imp 13768 89
imp 386 13769
imp 13754 13770
all 13771
= 2 17
imp 13773 89
all 13774
imp 13775 89
imp 958 1335
all 13777
all 13778
imp 13779 89
all 13780
imp 13781 89
imp 13776 13782
ind 13754
= 0 966
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 964 13789
imp 13790 89
imp 12237 13791
imp 958 13792
all 13793
all 13794
spec 13780 0 2737
= 474 0
imp 13797 89
all 13798
imp 13799 89
imp 102 5581
imp 13800 13801
spec 5590 0 5591
spec 13802 5 13803
mp 958 13804 2737
spec 102 5 2737
mp 13776 13805 13806
mp 5576 5577 13807
intro 13808
dne 13809
intro 13810
intro 13811
gen 13812
gen 13813
mp 13795 13796 13814
intro 13815
intro 13816
mp 13783 13784 13817
mp 1028 2737 2737
= 174 454
imp 13820 89
all 13821
imp 13822 89
imp 1415 1244
imp 13823 13824
all 13825
all 13826
imp 13827 89
all 13828
imp 13829 89
imp 12514 89
all 13831
imp 1382 89
all 13833
imp 13834 89
= 1406 966
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
imp 964 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
all 13845
spec 1065 453 2737
spec 13846 132 13847
spec 13835 5 13848
imp 12575 13507
imp 1456 13850
all 13851
all 13852
imp 13853 89
all 13854
imp 13855 89
* 451 453
s 13857
= 174 13858
imp 13859 89
all 13860
imp 13861 89
* 1 13858
+ 13863 17
= 5 13864
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
imp 13862 13869
imp 13870 89
imp 13626 13507
imp 1366 13872
all 13873
all 13874
imp 13875 89
imp 13871 13876
imp 13877 89
imp 13878 89
all 13879
= 59 748
imp 13881 89
all 13882
imp 13883 89
imp 4713 13884
imp 361 13885
all 13886
* 454 748
s 13888
= 174 13889
imp 13890 89
all 13891
imp 13892 89
* 1 13889
+ 13894 17
= 5 13895
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 13893 13900
imp 13901 89
= 748 1408
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 1405 13907
imp 13908 89
= 117 1408
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 1405 13914
imp 13915 89
imp 13909 13916
imp 1551 13917
all 13918
all 13919
imp 13920 89
imp 13902 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 4713 13926
imp 13887 13927
imp 718 13928
= 239 748
imp 13930 89
all 13931
imp 13932 89
= 59 1228
imp 13934 89
all 13935
imp 13936 89
imp 1028 13937
imp 361 13938
all 13939
= 5 13086
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
imp 13085 13945
imp 13946 89
= 1228 12568
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 12566 13952
imp 13953 89
= 117 12568
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 12566 13959
imp 13960 89
imp 13954 13961
imp 722 13962
all 13963
all 13964
imp 13965 89
imp 13947 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13445 13971
imp 13940 13972
imp 13933 13973
all 13974
= 1373 1230
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 1227 13980
imp 13981 89
imp 13982 1244
imp 722 13983
all 13984
all 13985
imp 13986 89
imp 1221 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 1028 13992
imp 1214 13993
imp 407 13994
all 13995
all 13996
spec 1260 5 2737
spec 13997 117 13998
spec 13975 17 13999
spec 13929 1 14000
mp 1086 14001 2737
= 8 1228
imp 14003 89
all 14004
imp 14005 89
imp 14006 13884
imp 361 14007
spec 14008 1 2737
mp 361 14009 2737
= 133 748
imp 14011 89
all 14012
imp 14013 89
= 25 453
imp 14015 89
all 14016
imp 14017 89
imp 13307 113
imp 14018 14019
spec 130 1 2737
spec 129 117 14021
spec 14020 453 14022
mp 1090 14023 2737
mp 14014 14024 2737
mp 13445 14010 14025
intro 14026
intro 14027
gen 14028
mp 1097 14002 14029
= 2821 132
imp 14031 89
all 14032
imp 14033 89
imp 11722 113
imp 12715 14035
spec 129 748 14021
spec 14036 117 14037
* 451 1228
s 14039
= 7 14040
imp 14041 89
all 14042
imp 14043 89
* 1 14040
+ 14045 5
= 1373 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 14044 14051
imp 14052 89
= 8 1373
imp 14054 89
all 14055
imp 14056 89
imp 14053 14057
= 8 1406
imp 14059 89
all 14060
imp 14061 89
imp 1415 14062
all 14063
= 8 1638
imp 14065 89
all 14066
imp 14067 89
imp 13074 14068
all 14069
all 14070
spec 1265 748 2737
spec 14071 453 14072
spec 14064 17 14073
spec 14058 1 14074
mp 12514 14075 2737
mp 14006 14038 14076
mp 14034 14077 2737
mp 1090 14030 14078
imp 12598 13916
imp 11160 14080
all 14081
all 14082
imp 14083 89
all 14084
imp 14085 89
spec 14084 1 2737
= 5 453
imp 14088 89
= 474 1228
imp 14090 89
all 14091
imp 14092 89
= 748 13187
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 13186 14098
imp 14099 89
= 132 13187
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 13186 14105
imp 14106 89
imp 14100 14107
imp 14093 14108
= 453 12568
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 12566 14114
imp 14115 89
imp 13954 14116
imp 1718 14117
all 14118
spec 14119 5 2737
spec 14109 1 14120
mp 1366 14121 2737
* 364 1638
s 14123
= 7 14124
imp 14125 89
all 14126
imp 14127 89
* 1 14124
+ 14129 5
= 1781 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 14128 14135
imp 14136 89
imp 14137 14100
imp 14093 14138
imp 12622 13954
imp 1718 14140
all 14141
spec 14142 5 2737
spec 14139 1 14143
mp 1366 14144 2737
mp 12575 14145 2737
mp 13626 14122 14146
intro 14147
spec 12717 453 12718
spec 12724 453 12725
mp 1456 14150 2737
mp 5372 14149 14151
mp 14089 14152 2737
mp 1366 14148 14153
mp 13507 2737 14154
intro 14155
* 6 1373
s 14157
= 174 14158
imp 14159 89
all 14160
imp 14161 89
* 1 14158
+ 14163 17
= 132 14164
imp 14165 89
all 14166
imp 14167 89
imp 14168 89
imp 14162 14169
imp 14170 89
subst 534 5 453 2737 2988
* 1452 1406
s 14173
= 7 14174
imp 14175 89
all 14176
imp 14177 89
* 1 14174
+ 14179 5
= 1638 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
* 1625 1373
s 14188
= 7 14189
imp 14190 89
all 14191
imp 14192 89
* 1 14189
+ 14194 5
= 132 14195
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 14193 14200
imp 14201 89
= 452 14174
imp 14203 89
all 14204
imp 14205 89
+ 14179 132
= 1638 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14206 14212
imp 14213 89
* 1625 1638
s 14215
= 1648 14216
imp 14217 89
all 14218
imp 14219 89
* 1 14216
+ 14221 453
= 1781 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 14220 14227
imp 14228 89
= 7 14216
imp 14230 89
all 14231
imp 14232 89
+ 14221 5
= 1781 14234
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 14233 14239
imp 14240 89
imp 14241 10144
imp 14229 14242
* 1824 1781
s 14244
= 174 14245
imp 14246 89
all 14247
imp 14248 89
* 1 14245
+ 14250 17
= 1686 14251
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
imp 14249 14256
imp 14257 89
= 7 14245
imp 14259 89
all 14260
imp 14261 89
+ 14250 5
= 1686 14263
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
imp 14262 14268
imp 14269 89
imp 14270 109
imp 14258 14271
all 14272
* 364 1686
s 14274
= 174 14275
imp 14276 89
all 14277
imp 14278 89
* 1 14275
+ 14280 17
= 1649 14281
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 14279 14286
imp 14287 89
= 7 14275
imp 14289 89
all 14290
imp 14291 89
+ 14280 5
= 1649 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14292 14298
imp 14299 89
imp 14300 109
imp 14288 14301
all 14302
all 14303
= 1678 1180
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 1178 14309
imp 14310 89
= 1678 1301
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 1300 14316
imp 14317 89
imp 14318 109
imp 14311 14319
all 14320
all 14321
all 14322
spec 1314 1406 2737
spec 14323 1373 14324
spec 14304 453 14325
spec 14273 117 14326
spec 14243 1 14327
mp 14214 14328 2737
mp 14187 14329 2737
subst 14202 117 1 14330 2737
intro 14331
* 6 1638
s 14333
= 174 14334
imp 14335 89
all 14336
imp 14337 89
* 1 14334
+ 14339 17
= 1781 14340
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 14338 14345
imp 14346 89
subst 10850 453 5 14172 10910
subst 14347 5 453 14348 2737
mp 14187 14332 14349
subst 14171 453 5 14172 14350
mp 13507 2737 14351
intro 14352
mp 14089 14156 14353
intro 14354
dne 14355
intro 14356
intro 14357
gen 14358
gen 14359
mp 13853 14087 14360
intro 14361
intro 14362
mp 13875 2737 2737
intro 14364
intro 14365
mp 13877 2737 14366
intro 14367
dne 14368
mp 13875 14363 14369
intro 14370
mp 13871 2737 2737
intro 14372
intro 14373
mp 13877 2737 14374
intro 14375
dne 14376
mp 13871 14371 14377
intro 14378
mp 13878 14379 2737
mp 14086 2737 14380
intro 14381
gen 14382
mp 13880 14079 14383
intro 14384
dne 14385
mp 13856 2737 14386
intro 14387
gen 14388
mp 13832 13849 14389
intro 14390
dne 14391
mp 13830 2737 14392
intro 14393
gen 14394
mp 13752 13819 14395
intro 14396
dne 14397
intro 14398
= 25 173
imp 14400 89
all 14401
imp 14402 89
imp 191 113
imp 14403 14404
spec 129 198 14021
spec 14405 17 14406
spec 107 1 2737
mp 107 14407 14408
mp 386 14409 2737
mp 1028 14399 14410
intro 14411
intro 14412
gen 14413
mp 13772 13818 14414
mp 13755 13759 14415
intro 14416
intro 14417
intro 14418
gen 14419
gen 14420
gen 14421
gen 14422
mp 1348 13742 14423
intro 14424
+ 1188 5
= 14426 453
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 1300 14431
imp 14432 89
+ 1188 17
= 14434 453
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 1178 14439
imp 14440 89
= 474 13858
imp 14442 89
all 14443
imp 14444 89
* 13858 1
+ 14446 117
= 14447 748
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 14445 14452
imp 14453 89
= 7 13858
imp 14455 89
all 14456
imp 14457 89
+ 14446 5
= 14459 748
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14458 14464
imp 14465 89
imp 14466 495
imp 14454 14467
* 13889 1
+ 14469 17
= 14470 1228
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 13893 14475
imp 14476 89
= 7 13889
imp 14478 89
all 14479
imp 14480 89
+ 14469 5
= 14482 1228
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 14481 14487
imp 14488 89
imp 14489 109
imp 14477 14490
all 14491
= 1271 1373
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 1270 14497
imp 14498 89
= 370 1373
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 368 14504
imp 14505 89
imp 14506 109
imp 14499 14507
all 14508
all 14509
spec 1290 132 2737
spec 14510 959 14511
spec 14492 5 14512
spec 14468 1 14513
+ 13863 5
= 748 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14458 14520
imp 14521 89
imp 14522 14466
* 1223 1
+ 14524 5
= 14525 1228
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 1227 14530
imp 14531 89
imp 1237 14532
all 14533
= 1373 966
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
imp 964 14539
imp 14540 89
= 1048 1373
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 964 14546
imp 14547 89
imp 14541 14548
all 14549
all 14550
spec 1295 132 2737
spec 14551 117 14552
spec 14534 17 14553
spec 14523 5 14554
mp 1187 14555 2737
mp 14441 14514 14556
spec 14523 1 14554
mp 1308 14558 2737
mp 14433 14557 14559
intro 14560
intro 14561
gen 14562
gen 14563
gen 14564
gen 14565
gen 14566
mp 1315 14425 14567
intro 14568
mp 964 2737 2737
intro 14570
intro 14571
mp 972 2737 14572
intro 14573
dne 14574
mp 964 2737 14575
mp 970 2737 2737
intro 14577
intro 14578
mp 972 2737 14579
intro 14580
dne 14581
spec 14436 1 2737
* 1146 5
+ 14584 17
= 14585 1
subst 2929 132 966 2737 2985
= 14585 42
= 1188 1179
spec 66 960 2737
spec 14589 1 14590
refl 1048
law 14592
subst 14588 1047 965 14591 14593
subst 14586 966 132 14587 14594
mp 1049 14583 14595
intro 14596
mp 14438 2737 14597
intro 14598
gen 14599
mp 969 14582 14600
intro 14601
dne 14602
mp 1052 14576 14603
intro 14604
intro 14605
gen 14606
gen 14607
gen 14608
gen 14609
mp 1296 14569 14610
intro 14611
imp 464 89
all 14613
+ 459 17
= 460 14615
= 4037 13560
imp 14617 10081
spec 11035 17 11036
spec 14618 459 14619
+ 7026 132
= 14621 1
+ 6042 117
+ 7026 117
= 14623 14624
imp 1028 495
imp 126 14626
spec 219 5 2737
spec 14627 1 14628
= 474 454
imp 14630 89
all 14631
imp 14632 89
= 452 1452
imp 14634 89
all 14635
imp 14636 89
+ 1555 117
= 14638 748
+ 6042 132
= 14640 748
imp 14641 209
imp 14639 14642
imp 14637 14643
= 1648 1625
imp 14645 89
all 14646
imp 14647 89
+ 1722 132
= 14649 1228
+ 7761 453
= 14651 1228
imp 14652 209
imp 14650 14653
imp 14648 14654
all 14655
= 2744 1824
imp 14657 89
all 14658
imp 14659 89
+ 2306 453
= 14661 1373
+ 7285 17
= 14663 1373
imp 14664 209
imp 14662 14665
imp 14660 14666
all 14667
all 14668
+ 1825 117
= 14670 1406
* 1824 1
+ 14672 17
= 14673 1406
imp 14674 209
imp 14671 14675
imp 5028 14676
all 14677
all 14678
all 14679
= 460 1638
= 463 1638
imp 14682 209
imp 14681 14683
imp 458 14684
all 14685
all 14686
all 14687
all 14688
spec 472 453 2737
spec 14689 132 14690
spec 14680 17 14691
spec 14669 117 14692
spec 14656 1 14693
spec 14644 5 14694
mp 14633 14695 2737
mp 464 14696 2737
mp 461 14697 2737
mp 113 14629 14698
= 14621 748
= 14623 748
imp 14701 1028
imp 14700 14702
imp 2633 14703
+ 1722 453
= 14705 1228
+ 7761 132
= 14707 1228
imp 14708 209
imp 14706 14709
imp 4238 14710
all 14711
+ 2306 748
= 14713 1373
imp 14714 14665
imp 3092 14715
all 14716
all 14717
spec 14680 117 14691
spec 14718 17 14719
spec 14712 5 14720
spec 14704 1 14721
mp 458 14722 2737
mp 461 14723 2737
mp 464 14724 2737
mp 209 14699 14725
subst 534 5 1 14726 2988
subst 247 1 5 14727 2998
refl 14615
law 14729
subst 14625 5 1 14728 14730
= 1 14638
refl 463
law 14733
subst 14732 463 453 2737 14734
subst 2927 463 14615 14731 14735
subst 14622 453 14615 14736 2737
mp 14616 14620 14737
mp 4692 2737 14738
intro 14739
gen 14740
mp 14614 2737 14741
intro 14742
dne 14743
mp 37 2737 14744
intro 14745
gen 14746
mp 1274 2737 14747
intro 14748
dne 14749
intro 14750
mp 1282 2737 2737
intro 14752
intro 14753
mp 1284 2737 14754
intro 14755
dne 14756
mp 1282 14751 14757
intro 14758
mp 368 2737 2737
intro 14760
intro 14761
mp 1284 2737 14762
intro 14763
dne 14764
mp 368 14759 14765
intro 14766
mp 1285 14767 2737
intro 14768
mp 1275 2737 2737
intro 14770
intro 14771
mp 1277 2737 14772
intro 14773
dne 14774
mp 1275 14769 14775
intro 14776
mp 1270 2737 2737
intro 14778
intro 14779
mp 1277 2737 14780
intro 14781
dne 14782
mp 1270 14777 14783
intro 14784
mp 1278 14785 2737
intro 14786
intro 14787
gen 14788
gen 14789
gen 14790
gen 14791
mp 1291 14612 14792
intro 14793
+ 5 965
= 14795 132
spec 14016 965 2737
* 5 1146
+ 17 14798
= 14799 1
spec 3005 965 3006
subst 14800 966 132 14587 14801
mp 14796 14797 14802
intro 14803
mp 14018 2737 14804
intro 14805
gen 14806
mp 969 14582 14807
intro 14808
dne 14809
intro 14810
gen 14811
gen 14812
gen 14813
gen 14814
mp 1266 14794 14815
intro 14816
* 6 453
s 14818
* 14819 1
* 13858 17
s 14821
= 14820 14822
imp 14823 89
all 14824
imp 14825 89
imp 411 14826
all 14827
imp 14828 89
all 14829
imp 209 1094
imp 361 14831
all 14832
* 6 748
s 14834
* 14835 1
* 12501 17
s 14837
= 14836 14838
imp 14839 89
all 14840
imp 14841 89
imp 386 14842
all 14843
imp 14844 89
all 14845
imp 14846 89
imp 14833 14847
imp 1086 14848
spec 1160 17 2737
spec 14849 5 14850
mp 407 14851 2737
mp 1214 14852 2737
+ 13863 117
= 5 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 14445 14859
imp 14860 89
imp 1382 13507
imp 1366 14862
all 14863
all 14864
imp 14865 89
imp 14861 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
s 14584
* 1145 453
+ 14873 17
* 14872 14874
+ 453 14875
= 14876 1180
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
imp 1178 14881
imp 14882 89
* 13889 117
s 14884
* 13888 1228
+ 14886 132
* 14885 14887
+ 1228 14888
= 14889 1230
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 1227 14894
imp 14895 89
imp 1237 14896
imp 722 14897
all 14898
all 14899
imp 14900 89
imp 14883 14901
imp 14902 89
s 1047
* 959 132
+ 14905 5
* 14904 14906
+ 132 14907
spec 14869 14908 2737
= 25 1145
imp 14910 89
all 14911
imp 14912 89
imp 126 12723
spec 180 5 2737
spec 14914 959 14915
= 133 1145
imp 14917 89
all 14918
imp 14919 89
= 25 132
imp 14921 89
all 14922
imp 14923 89
= 118 453
imp 14925 89
all 14926
imp 14927 89
imp 13307 126
imp 14928 14929
= 133 17
imp 14931 89
all 14932
imp 14933 89
imp 113 1319
imp 14934 14935
all 14936
spec 130 5 2737
spec 14937 117 14938
spec 14930 959 14939
mp 14924 14940 2737
+ 12400 1
= 14942 1145
imp 14943 89
all 14944
imp 14945 89
= 133 12400
imp 14947 89
all 14948
imp 14949 89
* 51 453
= 2990 14951
imp 14952 89
all 14953
imp 14954 89
+ 14951 1
= 14956 5
imp 14957 89
all 14958
imp 14959 89
imp 14960 13307
imp 14955 14961
= 1632 17
imp 14963 89
all 14964
imp 14965 89
imp 113 13314
imp 14966 14967
all 14968
spec 130 117 2737
spec 14969 7056 14970
spec 14962 959 14971
= 117 7056
imp 10144 13307
spec 115 117 2737
spec 14974 7056 14975
= 1 12400
spec 56 117 2737
refl 7056
law 14979
subst 14977 7056 117 14978 14980
mp 14973 14976 14981
mp 14950 14972 14982
= 14956 459
imp 14984 89
all 14985
imp 14986 89
imp 13307 14987
imp 11483 14988
= 239 454
imp 14990 89
all 14991
imp 14992 89
+ 7053 1
= 14994 1555
imp 14995 89
all 14996
imp 14997 89
imp 113 14998
imp 14993 14999
all 15000
= 14994 153
imp 15002 89
all 15003
imp 15004 89
imp 113 15005
imp 407 15006
all 15007
all 15008
spec 162 51 2737
spec 15009 173 15010
spec 15001 117 15011
spec 14989 117 15012
mp 11479 15013 11492
spec 97 117 2737
mp 5160 15014 15015
mp 14946 14983 15016
mp 14920 14941 15017
mp 14913 14916 15018
mp 1178 2737 15019
* 1 14906
+ 15021 132
* 15022 960
+ 15023 5
= 14908 15024
spec 14878 15022 2737
s 1188
* 15027 14874
+ 453 15028
* 1 14874
+ 15030 453
* 15031 1146
+ 15032 17
= 15029 15033
s 14446
* 13857 748
+ 15036 5
* 15035 15037
+ 748 15038
* 1 15037
+ 15040 748
* 15041 13858
+ 15042 5
= 15039 15043
all 15044
s 14469
* 13888 17
+ 15047 5
* 15046 15048
+ 17 15049
* 1 15048
+ 15051 17
* 15052 13889
+ 15053 5
= 15050 15054
all 15055
all 15056
spec 1173 959 2737
spec 15057 132 15058
spec 15045 5 15059
spec 15034 1 15060
mp 15025 15026 15061
intro 15062
mp 14880 15020 15063
intro 15064
mp 14883 2737 15065
= 14524 14888
imp 15067 89
all 15068
imp 15069 89
* 13049 1
= 15071 5
imp 15072 89
all 15073
imp 15074 89
+ 1373 5
= 15076 13086
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 13085 15081
imp 15082 89
imp 15075 15083
imp 13093 15084
+ 15036 117
* 14822 15086
= 174 13095
imp 15088 89
all 15089
imp 15090 89
+ 13100 17
= 1406 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15091 15097
imp 15098 89
* 13095 1
= 15100 5
imp 15101 89
all 15102
imp 15103 89
+ 1406 5
= 15105 15092
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
imp 15091 15110
imp 15111 89
imp 15104 15112
imp 15099 15113
all 15114
= 174 13634
imp 15116 89
all 15117
imp 15118 89
+ 13639 17
= 1638 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15119 15125
imp 15126 89
* 13634 1
= 15128 5
imp 15129 89
all 15130
imp 15131 89
+ 1638 5
= 15133 15120
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 15119 15138
imp 15139 89
imp 15132 15140
imp 15127 15141
all 15142
all 15143
= 1781 1180
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 1178 15149
imp 15150 89
+ 1781 5
= 15152 1180
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 1178 15157
imp 15158 89
imp 1192 15159
imp 15151 15160
all 15161
all 15162
all 15163
spec 1206 748 2737
spec 15164 453 15165
spec 15144 5 15166
spec 15115 1 15167
spec 15085 15087 15168
mp 1237 15169 2737
= 14524 14885
imp 15171 89
all 15172
imp 15173 89
* 1452 1228
s 15175
* 15176 132
s 15177
= 15071 15178
imp 15179 89
all 15180
imp 15181 89
* 15178 5
= 15071 15183
imp 15184 89
all 15185
imp 15186 89
imp 15182 15187
= 15100 17
imp 15189 89
all 15190
imp 15191 89
= 15100 69
imp 15193 89
all 15194
imp 15195 89
imp 15192 15196
all 15197
spec 1023 14819 2737
spec 15198 14822 15199
spec 15188 15086 15200
= 7 748
imp 15202 89
all 15203
imp 15204 89
* 6 1228
s 15206
* 15207 1
= 15208 15178
imp 15209 89
all 15210
imp 15211 89
imp 15205 15212
spec 15213 5 2737
mp 722 15214 2737
mp 15174 15201 15215
mp 15070 15170 15216
intro 15217
intro 15218
gen 15219
gen 15220
mp 14900 15066 15221
intro 15222
mp 14903 14909 15223
intro 15224
mp 14871 2737 15225
intro 15226
gen 15227
mp 14830 14853 15228
intro 15229
dne 15230
intro 15231
intro 15232
intro 15233
gen 15234
gen 15235
gen 15236
gen 15237
mp 1261 14817 15238
intro 15239
mp 1178 2737 2737
intro 15241
intro 15242
mp 1186 2737 15243
intro 15244
dne 15245
mp 1178 2737 15246
mp 1184 2737 2737
intro 15248
intro 15249
mp 1186 2737 15250
intro 15251
dne 15252
+ 748 17
= 15254 14854
imp 15255 89
all 15256
imp 15257 89
= 14446 17
imp 15259 89
all 15260
+ 13894 132
= 2058 15262
imp 15263 89
all 15264
imp 15265 89
* 8 13858
+ 15267 117
= 15254 15268
spec 15264 8 2737
* 18 13889
+ 15271 132
= 13560 15272
* 5 13858
+ 15274 117
subst 10737 748 15275 2737 10846
* 17 13889
+ 15277 132
+ 15278 1
= 15279 15272
* 13889 5
= 1 15281
refl 14446
law 15283
subst 15282 14446 17 2737 15284
subst 507 17 14446 15285 4720
+ 15278 15281
= 15287 1
* 1 8003
+ 8520 117
+ 8004 15290
+ 5 15291
+ 8553 15292
+ 15289 15293
+ 1 15294
= 1 15272
= 15272 1
+ 8004 8520
+ 5 15298
+ 8553 15299
+ 15289 15300
+ 1 15301
+ 15302 117
+ 8025 7041
+ 17 15304
+ 8555 15305
+ 9284 15306
+ 5 15307
+ 15308 132
= 15309 1
+ 15301 117
+ 1 15311
+ 15307 132
+ 5 15313
= 15314 8
= 15313 1
+ 15300 117
+ 15289 15317
+ 15306 132
+ 9284 15319
+ 9284 1
= 15320 15321
= 15319 1
+ 15299 117
+ 8553 15324
+ 15305 132
+ 8555 15326
+ 8555 1
= 15327 15328
= 15326 1
+ 15298 117
+ 5 15331
+ 15304 132
+ 17 15333
= 15334 25
+ 15304 1
+ 7041 1
+ 8025 15337
= 15336 15338
+ 8162 5
+ 15340 1
+ 8162 8
= 15341 15342
all 15343
spec 23 8004 2737
spec 15344 8520 15345
spec 15339 117 15346
refl 15332
law 15348
subst 15335 15331 15291 15347 15349
+ 15305 1
+ 17 15336
= 15351 15352
+ 117 8
= 164 15354
all 15355
spec 23 5 2737
spec 15356 15298 15357
spec 15353 117 15358
subst 15330 15332 15292 15350 15359
refl 15325
law 15361
subst 15329 15324 15292 15360 15362
+ 15306 1
+ 8555 15351
= 15364 15365
+ 8699 5
+ 15367 1
+ 8699 8
= 15368 15369
all 15370
spec 23 8553 2737
spec 15371 15299 15372
spec 15366 117 15373
subst 15323 15325 15293 15363 15374
refl 15318
law 15376
subst 15322 15317 15293 15375 15377
+ 15307 1
+ 9284 15364
= 15379 15380
+ 9291 5
+ 15382 1
+ 9291 8
= 15383 15384
all 15385
spec 23 15289 2737
spec 15386 15300 15387
spec 15381 117 15388
subst 15316 15318 15294 15378 15389
refl 15312
law 15391
subst 15315 15311 15294 15390 15392
+ 15308 1
+ 5 15379
= 15394 15395
spec 23 1 2737
spec 22 15301 15397
spec 15396 117 15398
subst 15310 15312 15295 15393 15399
= 15272 4037
= 15271 1
+ 8003 453
+ 51 15403
* 13 15404
+ 5 17
+ 7995 748
+ 51 15407
* 15406 15408
= 15409 1
+ 15289 8553
+ 1 15411
+ 15412 15299
+ 9284 8555
+ 5 15414
+ 15415 15305
= 15416 1
+ 15411 15299
+ 1 15418
+ 15414 15305
+ 5 15420
= 15421 8
+ 15414 1
+ 9284 15328
= 15423 15424
spec 15386 8553 15387
spec 15425 15299 15426
refl 15419
law 15428
subst 15422 15418 15301 15427 15429
+ 15415 1
+ 5 15423
= 15431 15432
spec 22 15411 15397
spec 15433 15299 15434
subst 15417 15419 15302 15430 15435
* 1 15404
* 5 15404
+ 15437 15438
* 5 15408
* 17 15408
+ 15440 15441
= 15442 1
+ 15412 15438
+ 15415 15441
= 15445 15431
= 15441 1
* 5 15403
+ 5905 15448
* 17 51
* 17 15407
+ 15450 15451
= 15452 1
+ 5 15448
+ 17 15451
= 15455 25
+ 7995 1
* 17 15457
+ 8025 70
= 15458 15459
spec 9232 8003 9233
spec 15460 453 15461
refl 15454
law 15463
subst 15456 15448 15298 15462 15464
+ 1 15451
= 15452 15466
spec 53 5 2737
refl 15449
law 15469
subst 15467 5905 5 15468 15470
subst 15453 15454 15299 15465 15471
* 17 239
+ 15450 70
= 15473 15474
spec 9232 51 9233
spec 15475 15403 15476
subst 15447 15449 15299 15472 15477
refl 15444
law 15479
subst 15446 15438 15299 15478 15480
+ 1 15441
= 15442 15482
= 15440 1
* 1 15403
+ 52 15485
* 5 15407
+ 5905 15487
= 15488 1
+ 1 15485
+ 5 15487
= 15491 8
* 5 15457
+ 9284 59
= 15493 15494
spec 74 1 2737
spec 73 8003 15496
spec 15495 453 15497
refl 15490
law 15499
subst 15492 15485 15411 15498 15500
+ 1 15487
= 15488 15502
refl 15486
law 15504
subst 15503 52 1 5908 15505
subst 15489 15490 15412 15501 15506
* 5 239
+ 5905 59
= 15508 15509
spec 73 51 15496
spec 15510 15403 15511
subst 15484 15486 15412 15507 15512
refl 15439
law 15514
subst 15483 15437 15412 15513 15515
subst 15443 15444 15413 15481 15516
* 15406 1
+ 59 70
= 15518 15519
spec 80 1 2737
spec 79 5 15521
spec 15520 15404 15522
subst 15410 15439 15413 15517 15523
subst 15410 15413 15302 15436 15524
* 13 13858
* 15406 13889
= 15527 15518
= 13889 1
+ 15403 51
+ 15407 51
= 15531 1
+ 8003 6776
+ 7995 239
+ 51 15457
= 15534 15535
+ 8027 8
+ 8027 1
+ 5 15538
= 15537 15539
all 15540
spec 34 8003 2737
spec 15541 51 15542
spec 15536 453 15543
+ 8003 6805
+ 7995 2934
= 15546 15457
refl 15545
law 15548
subst 15547 6805 6776 6808 15549
+ 15407 1
+ 7995 1632
= 15551 15552
+ 8027 5
+ 15554 1
= 15555 15537
all 15556
spec 23 8003 2737
spec 15557 453 15558
spec 15553 51 15559
subst 15532 15545 15533 15550 15560
subst 15532 15533 15404 15544 15561
s 15403
= 1 15531
+ 15403 0
s 15565
+ 15407 0
s 15567
= 15568 198
add0 15403
law 15570
refl 15566
law 15572
subst 15569 15565 15403 15571 15573
addS 15403 0
law 15575
subst 15532 15566 15563 15574 15576
refl 15530
law 15578
subst 15564 15530 15563 15577 15579
= 13889 198
= 13888 1
+ 51 132
* 15583 453
* 6776 748
= 15585 1
+ 453 8003
spec 6806 8003 6807
+ 14951 8003
* 51 748
+ 15590 7995
+ 1 7995
= 15591 15592
spec 56 453 2737
refl 15589
law 15595
subst 15593 14951 453 15594 15596
= 9239 9241
spec 7130 132 7131
spec 15598 453 15599
subst 15586 15589 15587 15597 15600
subst 15586 15587 15403 15588 15601
= 13888 7095
= 454 1
+ 132 51
spec 9693 51 9694
= 1 6805
= 6805 1
s 5731
= 6812 198
add0 132
law 15611
refl 15609
law 15613
subst 15610 5731 132 15612 15614
addS 132 0
law 15616
subst 15608 15609 451 15615 15617
refl 15605
law 15619
subst 15607 15605 451 15618 15620
subst 15604 15605 15583 15606 15621
refl 13857
law 15623
subst 15603 451 15583 15622 15624
subst 15582 15584 15403 15602 15625
refl 13858
law 15627
subst 15581 13857 15403 15626 15628
subst 15529 15563 15530 15580 15629
subst 15529 15530 15404 15562 15630
refl 15526
law 15632
subst 15528 13858 15404 15631 15633
= 15271 13894
refl 15267
law 15636
subst 15635 8 13 3007 15637
subst 15402 15526 15405 15634 15638
subst 15402 15405 15302 15525 15639
refl 15268
law 15641
subst 15401 15267 15302 15640 15642
subst 15297 15303 15295 15400 15643
subst 15296 15268 15295 15644 15642
+ 15292 15412
+ 7041 132
+ 8025 15647
+ 17 15648
+ 15649 15415
= 15650 1
+ 8553 15291
+ 15289 15652
+ 1 15653
+ 5 15654
+ 8555 15648
+ 9284 15656
+ 5 15657
+ 17 15658
= 15659 1
+ 5 15653
+ 1 15661
+ 17 15657
+ 5 15663
= 15664 8
= 15663 1
+ 5 15652
+ 15289 15667
+ 17 15656
+ 9284 15669
= 15670 15321
+ 17 15328
+ 8555 25
= 15672 15673
+ 5 118
= 15354 15675
all 15676
spec 34 5 2737
spec 15677 8553 15678
spec 15674 15291 15679
refl 15668
law 15681
subst 15671 15667 15293 15680 15682
+ 17 15321
+ 9284 25
= 15684 15685
spec 15677 15289 15678
spec 15686 15652 15687
subst 15666 15668 15294 15683 15688
refl 15662
law 15690
subst 15665 15661 15294 15689 15691
spec 15677 1 15678
spec 32 15653 15693
subst 15660 15662 15295 15692 15694
+ 15291 15412
+ 5 15696
+ 15648 15415
+ 17 15698
= 15699 25
= 15698 1
+ 8553 15290
+ 15289 15702
+ 1 15703
+ 8004 15704
+ 8555 15647
+ 9284 15706
+ 5 15707
+ 8025 15708
= 15709 1
+ 8004 15703
+ 1 15711
+ 8025 15707
+ 5 15713
= 15714 8
= 15713 1
+ 8004 15702
+ 15289 15717
+ 8025 15706
+ 9284 15719
= 15720 15321
+ 8025 15328
+ 8025 1
+ 8555 15723
= 15722 15724
+ 8162 1
+ 5 15726
= 15342 15727
all 15728
spec 34 8004 2737
spec 15729 8553 15730
spec 15725 15290 15731
refl 15718
law 15733
subst 15721 15717 15652 15732 15734
+ 8025 15321
+ 9284 15723
= 15736 15737
spec 15729 15289 15730
spec 15738 15702 15739
subst 15716 15718 15653 15735 15740
refl 15712
law 15742
subst 15715 15711 15653 15741 15743
+ 8025 8
+ 5 15723
= 15745 15746
spec 15729 1 15730
spec 15747 15703 15748
subst 15710 15712 15654 15744 15749
+ 15290 15412
+ 8004 15751
+ 15647 15415
+ 8025 15753
= 15754 15723
= 15753 1
+ 8553 117
+ 15289 15757
+ 1 15758
+ 8520 15759
+ 8555 132
+ 9284 15761
+ 5 15762
+ 7041 15763
= 15764 1
+ 8520 15758
+ 1 15766
+ 7041 15762
+ 5 15768
= 15769 8
= 15768 1
+ 8520 15757
+ 15289 15772
+ 7041 15761
+ 9284 15774
= 15775 15321
+ 7041 15328
+ 8555 15337
= 15777 15778
+ 7160 8
+ 5 7176
= 15780 15781
all 15782
spec 34 8520 2737
spec 15783 8553 15784
spec 15779 117 15785
refl 15773
law 15787
subst 15776 15772 15702 15786 15788
+ 7041 15321
+ 9284 15337
= 15790 15791
spec 15783 15289 15784
spec 15792 15757 15793
subst 15771 15773 15703 15789 15794
refl 15767
law 15796
subst 15770 15766 15703 15795 15797
+ 7041 8
+ 5 15337
= 15799 15800
spec 15783 1 15784
spec 15801 15758 15802
subst 15765 15767 15704 15798 15803
+ 117 15412
+ 8520 15805
+ 132 15415
+ 7041 15807
= 15808 15337
= 15807 1
+ 117 15411
+ 1 15811
+ 132 15414
+ 5 15813
= 15814 8
= 15813 1
+ 117 8553
+ 15289 15817
+ 132 8555
+ 9284 15819
= 15820 15321
= 133 4037
spec 15 117 2737
spec 15822 8553 15823
refl 15818
law 15825
subst 15821 15817 15757 15824 15826
+ 132 15321
+ 9284 133
= 15828 15829
+ 453 8
+ 5 2990
= 15831 15832
all 15833
spec 34 117 2737
spec 15834 15289 15835
spec 15830 8553 15836
subst 15816 15818 15758 15827 15837
refl 15812
law 15839
subst 15815 15811 15758 15838 15840
+ 5 133
= 7204 15842
spec 15834 1 15835
spec 15843 15411 15844
subst 15810 15812 15759 15841 15845
refl 15806
law 15847
subst 15809 15805 15759 15846 15848
+ 15647 1
+ 7041 133
= 15850 15851
+ 7160 5
+ 15853 1
= 15854 15780
all 15855
spec 23 8520 2737
spec 15856 117 15857
spec 15852 15412 15858
subst 15756 15806 15760 15849 15859
subst 15756 15760 15704 15804 15860
refl 15752
law 15862
subst 15755 15751 15704 15861 15863
+ 15648 1
+ 8025 15850
= 15865 15866
spec 15344 15290 15345
spec 15867 15412 15868
subst 15701 15752 15705 15864 15869
subst 15701 15705 15654 15750 15870
refl 15697
law 15872
subst 15700 15696 15654 15871 15873
+ 15649 1
+ 17 15865
= 15875 15876
spec 15356 15291 15357
spec 15877 15412 15878
subst 15651 15697 15655 15874 15879
subst 15651 15655 15295 15695 15880
+ 15292 14446
+ 15649 15281
= 15883 15875
= 15281 1
* 15404 1
* 15408 5
= 15887 1
* 15403 1
+ 55 15889
* 15407 5
+ 940 15891
= 15892 1
+ 1 15889
+ 5 15891
= 15895 8
= 15891 1
* 8003 1
+ 15898 585
* 7995 5
+ 15900 749
= 15901 1
+ 15289 585
+ 9284 749
= 15904 15321
refl 15903
law 15906
subst 15905 585 8553 8566 15907
= 15901 9248
= 15900 1
* 132 8553
* 453 8555
= 15912 1
* 8602 453
* 8520 1
* 5 585
= 15915 15916
spec 85 132 8559
spec 15917 453 15918
* 336 453
* 582 748
= 15921 7095
= 585 8553
spec 66 132 2737
spec 15923 1 15924
refl 15920
law 15926
subst 15922 336 8602 15925 15927
= 1 15921
spec 8950 1 8951
spec 8488 453 15930
subst 15929 15920 15911 15931 15927
subst 15913 15920 15914 15928 15932
subst 15913 15914 15289 15919 15933
* 132 585
* 453 749
= 15936 585
refl 15935
law 15938
subst 15937 585 8553 8566 15939
spec 9458 1 9459
subst 15910 15935 15911 15940 15941
subst 15910 15911 15289 15934 15942
refl 15899
law 15944
subst 15909 15898 15289 15943 15945
subst 15902 15903 15411 15908 15946
* 15407 1
+ 9456 751
= 15948 15949
* 15554 1
+ 9482 59
= 15951 15952
all 15953
spec 80 8003 2737
spec 15954 453 15955
spec 15950 1 15956
subst 15897 15899 15411 15947 15957
refl 15894
law 15959
subst 15896 15889 15411 15958 15960
+ 1 15891
= 15892 15962
refl 15890
law 15964
subst 15963 55 1 9250 15965
subst 15893 15894 15412 15961 15966
* 15408 1
+ 55 15948
= 15968 15969
spec 7130 15403 7131
spec 15970 1 15971
subst 15888 15890 15412 15967 15972
= 15281 64
subst 15974 13858 15404 15631 15284
subst 15885 15886 15412 15973 15975
refl 15882
law 15977
subst 15884 14446 15412 15976 15978
+ 1 15281
= 15287 15980
= 15278 1
= 15278 4037
= 15277 1
= 15277 70
refl 15274
law 15986
subst 15985 13858 15404 15631 15987
subst 15984 15438 15299 15478 15988
refl 15275
law 15990
subst 15983 15274 15299 15989 15991
subst 15982 15324 15292 15360 15992
+ 15275 14446
refl 15994
law 15995
subst 15981 15275 15292 15993 15996
subst 15288 15882 15646 15979 15997
subst 15288 15646 15295 15881 15998
subst 15288 15295 15268 15645 15999
subst 15280 14446 17 15286 16000
subst 15273 15275 748 15276 16001
mp 15269 15270 16002
intro 16003
mp 15266 2737 16004
intro 16005
gen 16006
mp 15261 2737 16007
intro 16008
dne 16009
mp 15258 2737 16010
intro 16011
gen 16012
mp 1183 15253 16013
intro 16014
dne 16015
mp 1197 15247 16016
intro 16017
intro 16018
intro 16019
gen 16020
gen 16021
gen 16022
gen 16023
gen 16024
mp 1207 15240 16025
intro 16026
* 1349 480
+ 117 16028
= 16029 1
* 1 8761
* 117 117
* 17 16032
* 1 16033
+ 17 8761
+ 5 16035
+ 16034 16036
+ 16031 16037
+ 7991 16038
+ 64 16039
* 5 480
+ 16041 117
* 16042 451
+ 16043 17
= 1 16044
= 16044 1
+ 16034 16035
+ 16031 16047
+ 7991 16048
+ 64 16049
+ 16050 5
* 117 132
* 5 16052
* 132 132
* 117 16054
* 5 16055
+ 117 16052
+ 16056 16057
+ 16053 16058
+ 8038 16059
+ 8698 16060
+ 16061 17
= 16062 1
+ 16049 5
+ 64 16064
+ 16060 17
+ 8698 16066
= 16067 8785
= 16066 1
+ 16048 5
+ 7991 16070
+ 16059 17
+ 8038 16072
= 16073 8067
= 16072 1
+ 16047 5
+ 16031 16076
+ 16058 17
+ 16053 16078
+ 16053 1
= 16079 16080
= 16078 1
+ 16035 5
+ 16034 16083
+ 16057 17
+ 16056 16085
+ 16056 1
= 16086 16087
= 16085 1
+ 5 8761
+ 17 16090
+ 117 25
+ 17 118
= 16092 16093
all 15843
spec 34 17 2737
spec 16095 5 16096
spec 16094 8761 16097
+ 17 8762
+ 16052 17
+ 117 16100
= 16101 118
+ 16052 1
+ 1 16052
= 16103 16104
spec 15 8761 2737
spec 16105 5 16106
refl 16099
law 16108
subst 16102 8762 16090 16107 16109
+ 16057 1
+ 117 16103
= 16111 16112
spec 7206 8761 7207
spec 16113 5 16114
subst 16089 16099 16091 16110 16115
subst 16089 16091 16036 16098 16116
refl 16084
law 16118
subst 16088 16083 16036 16117 16119
+ 16058 1
+ 16056 16111
= 16121 16122
* 453 453
* 132 16124
* 17 16125
+ 16126 5
+ 16127 1
+ 16126 8
= 16128 16129
all 16130
spec 23 16034 2737
spec 16131 16035 16132
spec 16123 5 16133
subst 16082 16084 16037 16120 16134
refl 16077
law 16136
subst 16081 16076 16037 16135 16137
+ 16059 1
+ 16053 16121
= 16139 16140
* 17 8003
+ 16142 5
+ 16143 1
+ 16142 8
= 16144 16145
all 16146
spec 23 16031 2737
spec 16147 16047 16148
spec 16141 5 16149
subst 16075 16077 16038 16138 16150
refl 16071
law 16152
subst 16074 16070 16038 16151 16153
+ 16060 1
+ 8038 16139
= 16155 16156
spec 8443 16048 8444
spec 16157 5 16158
subst 16069 16071 16039 16154 16159
refl 16065
law 16161
subst 16068 16064 16039 16160 16162
+ 16061 1
+ 8698 16155
= 16164 16165
spec 9713 16049 9714
spec 16166 5 16167
subst 16063 16065 16040 16163 16168
= 16044 42
= 16043 1
+ 16031 17
+ 64 16172
+ 51 117
* 16173 16174
+ 16053 117
+ 8698 16176
* 16177 15583
= 16178 1
+ 64 7991
+ 16180 16048
+ 8698 8038
+ 16182 1
+ 8698 8067
= 16183 16184
spec 9713 7991 9714
spec 16185 16048 16186
* 64 16174
* 16172 16174
+ 16188 16189
* 8698 15583
* 16176 15583
+ 16191 16192
= 16193 1
+ 16180 16189
+ 16182 16192
= 16196 16183
= 16192 1
+ 16031 16034
+ 16199 16035
+ 16053 16056
+ 16201 1
+ 16053 16087
= 16202 16203
spec 16147 16034 16148
spec 16204 16035 16205
* 16031 16174
* 17 16174
+ 16207 16208
* 16053 15583
* 117 15583
+ 16210 16211
= 16212 1
+ 16199 16208
+ 16201 16211
= 16215 16202
= 16211 1
+ 15450 8761
* 117 51
+ 16219 16052
= 16220 16104
spec 53 17 2737
refl 16218
law 16223
subst 16221 15450 17 16222 16224
* 117 239
+ 16219 295
= 16226 16227
* 132 8
+ 334 336
= 16229 16230
all 16231
spec 74 17 2737
spec 16232 51 16233
spec 16228 117 16234
subst 16217 16218 16035 16225 16235
refl 16214
law 16237
subst 16216 16208 16035 16236 16238
+ 1 16211
= 16212 16240
= 16210 1
* 16031 51
* 16031 117
+ 16243 16244
* 16053 51
* 16053 132
+ 16246 16247
= 16248 1
+ 16031 16244
+ 16053 16247
= 16251 16080
= 16247 1
* 8761 117
* 1 16254
* 16052 132
* 5 16256
= 16257 59
* 16052 1
* 117 336
= 16259 16260
* 334 1
* 132 59
= 16262 16263
all 16264
spec 86 17 2737
spec 16265 117 16266
spec 16261 117 16267
refl 16255
law 16269
subst 16258 16254 16033 16268 16270
* 16053 1
* 5 16259
= 16272 16273
spec 85 8761 8559
spec 16274 117 16275
subst 16253 16255 16034 16271 16276
refl 16250
law 16278
subst 16252 16244 16034 16277 16279
+ 1 16247
= 16248 16281
spec 53 16031 2737
refl 16245
law 16284
subst 16282 16243 16031 16283 16285
subst 16249 16250 16199 16280 16286
* 16053 239
+ 16246 16272
= 16288 16289
* 16142 8
* 16142 5
* 16142 1
+ 16292 16293
= 16291 16294
all 16295
spec 74 16031 2737
spec 16296 51 16297
spec 16290 117 16298
subst 16242 16245 16199 16287 16299
refl 16209
law 16301
subst 16241 16207 16199 16300 16302
subst 16213 16214 16200 16239 16303
* 16176 1
+ 16272 295
= 16305 16306
* 16143 1
+ 16293 59
= 16308 16309
all 16310
spec 80 16031 2737
spec 16311 17 16312
spec 16307 16174 16313
subst 16198 16209 16200 16304 16314
subst 16198 16200 16048 16206 16315
refl 16195
law 16317
subst 16197 16189 16048 16316 16318
+ 1 16192
= 16193 16320
= 16191 1
* 64 51
+ 16323 8704
* 8698 51
+ 16325 8707
= 16326 1
+ 64 8704
+ 8698 8707
= 16329 8785
refl 16328
law 16331
subst 16330 8704 7991 8753 16332
+ 1 8707
= 16326 16334
spec 53 64 2737
refl 16324
law 16337
subst 16335 16323 64 16336 16338
subst 16327 16328 16180 16333 16339
* 8698 239
+ 16325 8749
= 16341 16342
spec 9673 51 9674
spec 16343 117 16344
subst 16322 16324 16180 16340 16345
refl 16190
law 16347
subst 16321 16188 16180 16346 16348
subst 16194 16195 16181 16319 16349
* 16177 1
+ 8749 16305
= 16351 16352
spec 8767 16172 8768
spec 16353 16174 16354
subst 16179 16190 16181 16350 16355
subst 16179 16181 16050 16187 16356
* 16173 364
* 16177 451
= 16359 16351
= 451 1
+ 117 51
spec 15822 51 15823
= 1 15605
= 15605 1
s 5650
= 15609 198
add0 117
law 16368
refl 16366
law 16370
subst 16367 5650 117 16369 16371
addS 117 0
law 16373
subst 16365 16366 364 16372 16374
refl 16362
law 16376
subst 16364 16362 364 16375 16377
subst 16361 16362 16174 16363 16378
refl 16358
law 16380
subst 16360 364 16174 16379 16381
* 1 451
= 16043 16383
= 16042 1
+ 64 16031
+ 16386 17
+ 8698 16053
+ 16388 1
+ 8698 16080
= 16389 16390
spec 9713 16031 9714
spec 16391 17 16392
= 16042 13560
= 16041 1
* 1 16090
* 5 25
+ 8698 59
= 16397 16398
spec 73 5 15496
spec 16399 8761 16400
= 16041 59
= 480 1
= 480 42
= 336 8602
spec 66 117 2737
spec 16405 17 16406
refl 1163
law 16408
subst 16404 412 8761 16407 16409
subst 16403 8762 16090 16107 16410
refl 1166
law 16412
subst 16402 1163 16090 16411 16413
subst 16395 16396 16386 16401 16414
refl 1167
law 16416
subst 16394 1166 16386 16415 16417
subst 16385 16387 16173 16393 16418
refl 1168
law 16420
subst 16384 1167 16173 16419 16421
subst 16171 16358 16175 16382 16422
subst 16171 16175 16050 16357 16423
refl 1169
law 16425
subst 16170 1168 16050 16424 16426
subst 16046 16051 16040 16169 16427
subst 16045 1169 16040 16428 16426
+ 16034 16090
+ 16031 16430
+ 7991 16431
+ 64 16432
+ 17 16433
+ 17 16052
+ 16056 16435
+ 16053 16436
+ 8038 16437
+ 8698 16438
+ 117 16439
= 16440 1
+ 17 16432
+ 64 16442
+ 117 16438
+ 8698 16444
= 16445 8785
= 16444 1
+ 17 16431
+ 7991 16448
+ 117 16437
+ 8038 16450
= 16451 8067
= 16450 1
+ 17 16430
+ 16031 16454
+ 117 16436
+ 16053 16456
= 16457 16080
= 16456 1
+ 16034 16091
+ 117 16435
+ 16056 16461
= 16462 16087
refl 16460
law 16464
subst 16463 16091 16036 16098 16465
+ 117 16087
+ 16056 118
= 16467 16468
spec 16095 16034 16096
spec 16469 16090 16470
subst 16459 16460 16037 16466 16471
refl 16455
law 16473
subst 16458 16454 16037 16472 16474
+ 117 16080
+ 16053 118
= 16476 16477
spec 16095 16031 16096
spec 16478 16430 16479
subst 16453 16455 16038 16475 16480
refl 16449
law 16482
subst 16452 16448 16038 16481 16483
+ 117 8067
+ 8038 118
= 16485 16486
spec 16095 7991 16096
spec 16487 16431 16488
subst 16447 16449 16039 16484 16489
refl 16443
law 16491
subst 16446 16442 16039 16490 16492
+ 117 8785
+ 8698 118
= 16494 16495
spec 16095 64 16096
spec 16496 16432 16497
subst 16441 16443 16040 16493 16498
= 16029 118
= 16028 1
+ 1 7150
+ 51 16502
* 16503 16090
+ 5 8001
+ 51 16505
* 16506 16435
= 16507 1
+ 7991 16199
+ 64 16509
+ 16090 16510
+ 8038 16201
+ 8698 16512
+ 16435 16513
= 16514 1
+ 16034 8761
+ 16031 16516
+ 7991 16517
+ 64 16518
+ 5 16519
+ 16056 16052
+ 16053 16521
+ 8038 16522
+ 8698 16523
+ 17 16524
= 16525 1
+ 5 16518
+ 64 16527
+ 17 16523
+ 8698 16529
= 16530 8785
= 16529 1
+ 5 16517
+ 7991 16533
+ 17 16522
+ 8038 16535
= 16536 8067
= 16535 1
+ 5 16516
+ 16031 16539
+ 17 16521
+ 16053 16541
= 16542 16080
+ 17 16087
+ 16056 25
= 16544 16545
spec 15677 16034 15678
spec 16546 8761 16547
refl 16540
law 16549
subst 16543 16539 16430 16548 16550
+ 17 16080
+ 16053 25
= 16552 16553
spec 15677 16031 15678
spec 16554 16516 16555
subst 16538 16540 16431 16551 16556
refl 16534
law 16558
subst 16537 16533 16431 16557 16559
+ 17 8067
+ 8038 25
= 16561 16562
spec 15677 7991 15678
spec 16563 16517 16564
subst 16532 16534 16432 16560 16565
refl 16528
law 16567
subst 16531 16527 16432 16566 16568
+ 17 8785
+ 8698 25
= 16570 16571
spec 15677 64 15678
spec 16572 16518 16573
subst 16526 16528 16433 16569 16574
+ 8761 16510
+ 5 16576
+ 16052 16513
+ 17 16578
= 16579 25
= 16578 1
+ 8761 16509
+ 64 16582
+ 16052 16512
+ 8698 16584
= 16585 8785
= 16584 1
+ 8761 16199
+ 7991 16588
+ 16052 16201
+ 8038 16590
= 16591 8067
= 16590 1
+ 8761 16034
+ 16031 16594
+ 16052 16056
+ 16053 16596
= 16597 16080
spec 16105 16034 16106
refl 16595
law 16600
subst 16598 16594 16516 16599 16601
+ 16052 16080
+ 16053 16103
= 16603 16604
+ 8003 8
+ 8003 1
+ 5 16607
= 16606 16608
all 16609
spec 34 8761 2737
spec 16610 16031 16611
spec 16605 16034 16612
subst 16593 16595 16517 16602 16613
refl 16589
law 16615
subst 16592 16588 16517 16614 16616
+ 16052 8067
+ 8038 16103
= 16618 16619
spec 16610 7991 16611
spec 16620 16199 16621
subst 16587 16589 16518 16617 16622
refl 16583
law 16624
subst 16586 16582 16518 16623 16625
+ 16052 8785
+ 8698 16103
= 16627 16628
spec 16610 64 16611
spec 16629 16509 16630
subst 16581 16583 16519 16626 16631
refl 16577
law 16633
subst 16580 16576 16519 16632 16634
+ 16435 1
+ 17 16103
= 16636 16637
spec 15356 8761 15357
spec 16638 16510 16639
subst 16515 16577 16520 16635 16640
subst 16515 16520 16433 16575 16641
* 51 16090
* 16502 16090
+ 16643 16644
* 51 16435
* 16505 16435
+ 16646 16647
= 16648 1
+ 16090 16644
+ 16435 16647
= 16651 16636
= 16647 1
+ 7991 16034
+ 16386 16654
+ 8038 16056
+ 16388 16656
= 16657 1
+ 16031 16654
+ 64 16659
+ 16053 16656
+ 8698 16661
= 16662 8785
+ 16053 8067
+ 8038 16080
= 16664 16665
+ 16142 1
+ 5 16667
= 16145 16668
all 16669
spec 34 16031 2737
spec 16670 7991 16671
spec 16666 16034 16672
refl 16660
law 16674
subst 16663 16659 16509 16673 16675
spec 16391 16654 16392
subst 16658 16660 16510 16676 16677
* 7150 16090
+ 16396 16679
* 5 16435
* 8001 16435
+ 16681 16682
= 16683 1
+ 16386 16679
+ 16388 16682
= 16686 16389
= 16682 1
* 7150 5
* 7150 8761
+ 16689 16690
* 8001 17
* 8001 16052
+ 16692 16693
= 16694 1
+ 7991 16690
+ 8038 16693
= 16697 8067
= 16693 1
* 117 8761
* 1 16700
* 132 16052
* 5 16702
= 16703 59
= 16702 1
* 412 117
* 479 132
= 16707 8602
refl 16706
law 16709
subst 16708 412 8761 16407 16710
= 1 16707
* 479 1
* 132 295
= 16713 16714
spec 8489 17 8490
spec 16715 117 16716
subst 16712 16706 16700 16717 16710
subst 16705 16706 16254 16711 16718
subst 16705 16254 16033 16268 16719
refl 16701
law 16721
subst 16704 16700 16033 16720 16722
* 8001 1
* 5 336
= 16724 16725
spec 85 117 8559
spec 16726 8761 16727
subst 16699 16701 16034 16723 16728
refl 16696
law 16730
subst 16698 16690 16034 16729 16731
+ 1 16693
= 16694 16733
= 16692 1
* 1 153
* 5 151
= 16737 59
spec 16405 5 16406
refl 16736
law 16740
subst 16738 153 7990 16739 16741
spec 16726 5 16727
subst 16735 16736 7991 16742 16743
refl 16691
law 16745
subst 16734 16689 7991 16744 16746
subst 16695 16696 16654 16732 16747
* 8001 25
+ 16692 16724
= 16749 16750
* 7040 8
* 7040 5
* 7040 1
+ 16753 16754
= 16752 16755
all 16756
spec 74 7150 2737
spec 16757 5 16758
spec 16751 8761 16759
subst 16688 16691 16654 16748 16760
refl 16685
law 16762
subst 16687 16679 16654 16761 16763
+ 1 16682
= 16683 16765
refl 16680
law 16767
subst 16766 16396 16386 16401 16768
subst 16684 16685 16655 16764 16769
* 16505 1
+ 59 16724
= 16771 16772
spec 79 7150 15521
spec 16773 16090 16774
subst 16653 16680 16655 16770 16775
subst 16653 16655 16510 16678 16776
refl 16650
law 16778
subst 16652 16644 16510 16777 16779
+ 1 16647
= 16648 16781
= 16646 1
* 51 8761
+ 940 16784
* 51 16052
+ 7053 16786
= 16787 1
+ 5 16784
+ 17 16786
= 16790 25
spec 56 8761 2737
refl 16789
law 16793
subst 16791 16784 8761 16792 16794
+ 1 16786
= 16787 16796
refl 16785
law 16798
subst 16797 940 5 8856 16799
subst 16788 16789 16090 16795 16800
* 51 25
+ 7053 55
= 16802 16803
spec 8679 5 8680
spec 16804 8761 16805
subst 16783 16785 16090 16801 16806
refl 16645
law 16808
subst 16782 16643 16090 16807 16809
subst 16649 16650 16511 16780 16810
* 16506 1
+ 55 16771
= 16812 16813
spec 7130 16502 7131
spec 16814 16090 16815
subst 16508 16645 16511 16811 16816
subst 16508 16511 16433 16642 16817
* 16503 1163
* 16506 480
= 16820 16812
refl 16819
law 16822
subst 16821 1163 16090 16411 16823
* 1 480
= 16028 16825
= 1349 1
+ 16502 51
+ 16505 51
= 16829 1
+ 51 7150
+ 1 16831
+ 5 239
= 16833 6723
spec 34 1 2737
spec 33 51 16835
spec 16834 7150 16836
+ 7150 51
+ 1 16838
+ 8001 51
+ 5 16840
= 16841 8
+ 8001 1
+ 1 8001
= 16843 16844
spec 15 7150 2737
spec 16845 51 16846
refl 16839
law 16848
subst 16842 16838 16831 16847 16849
+ 16505 1
+ 5 16843
= 16851 16852
spec 22 7150 15397
spec 16853 51 16854
subst 16830 16839 16832 16850 16855
subst 16830 16832 16503 16837 16856
s 16502
= 1 16829
+ 16502 0
s 16860
+ 16505 0
s 16862
= 16863 198
add0 16502
law 16865
refl 16861
law 16867
subst 16864 16860 16502 16866 16868
addS 16502 0
law 16870
subst 16830 16861 16858 16869 16871
refl 16828
law 16873
subst 16859 16828 16858 16872 16874
= 1349 198
= 459 1
* 16174 1
* 15583 5
= 16879 1
+ 55 295
+ 940 334
= 16882 1
+ 1 295
+ 5 334
= 16885 8
spec 16405 1 16406
refl 16884
law 16888
subst 16886 295 7150 16887 16889
+ 1 334
= 16882 16891
refl 16881
law 16893
subst 16892 55 1 9250 16894
subst 16883 16884 16502 16890 16895
* 15583 1
+ 55 336
= 16897 16898
spec 7130 117 7131
spec 16899 1 16900
subst 16880 16881 16502 16896 16901
= 459 64
refl 369
law 16904
subst 16903 364 16174 16379 16905
subst 16877 16878 16502 16902 16906
refl 1162
law 16908
subst 16876 369 16502 16907 16909
subst 16827 16858 16828 16875 16910
subst 16827 16828 16503 16857 16911
refl 1164
law 16913
subst 16826 1162 16503 16912 16914
subst 16501 16819 16504 16824 16915
subst 16501 16504 16433 16818 16916
refl 1165
law 16918
subst 16500 1164 16433 16917 16919
subst 16030 16434 16040 16499 16920
subst 16030 16040 1169 16429 16921
gen 16922
gen 16923
gen 16924
gen 16925
mp 1174 16027 16926
intro 16927
imp 386 14826
all 16929
imp 16930 89
all 16931
imp 16932 89
imp 209 16933
all 16934
spec 16934 1 2737
spec 97 1 2737
mp 97 16936 16937
intro 16938
imp 368 14826
all 16940
imp 16941 89
all 16942
imp 16943 89
imp 447 16944
imp 16934 16945
all 16946
= 7 0
imp 16948 89
all 16949
imp 16950 89
imp 16951 1152
all 16952
imp 16953 89
all 16954
imp 16955 89
imp 102 16956
ind 16934
* 6 117
s 16959
* 16960 1
* 960 0
s 16962
= 16961 16963
imp 16964 89
all 16965
imp 16966 89
imp 16951 16967
all 16968
spec 16954 0 2737
spec 186 1 2737
imp 102 191
imp 958 16972
all 5583
spec 130 198 2737
spec 16974 0 16975
spec 16973 1 16976
mp 16951 16977 2737
spec 102 1 2737
mp 102 16978 16979
mp 185 16971 16980
intro 16981
dne 16982
intro 16983
gen 16984
mp 16969 16970 16985
intro 16986
intro 16987
mp 16957 16958 16988
spec 14405 5 14406
mp 107 16990 14408
mp 447 16991 2737
mp 209 2737 16992
* 13889 17
s 16994
= 14836 16995
imp 16996 89
all 16997
imp 16998 89
imp 5404 16999
all 17000
imp 17001 89
all 17002
imp 17003 89
* 1106 5
= 17005 15035
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
all 17010
* 1223 5
= 17012 15046
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 411 17019
imp 5160 17020
imp 13887 17021
imp 718 17022
imp 13445 13937
imp 361 17024
all 17025
* 1368 5
s 15071
= 17027 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
imp 447 17035
imp 14018 17036
imp 17026 17037
imp 13933 17038
all 17039
= 239 1228
imp 17041 89
all 17042
imp 17043 89
= 59 1373
imp 17045 89
all 17046
imp 17047 89
imp 1090 17048
imp 361 17049
all 17050
* 1401 5
* 13169 1
s 17053
= 17052 17054
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 447 17061
imp 1101 17062
imp 17051 17063
imp 17044 17064
all 17065
all 17066
spec 1122 117 2737
spec 17067 17 17068
spec 17040 17 17069
spec 17023 5 17070
mp 1086 17071 2737
mp 1097 17072 2737
spec 97 17 2737
mp 5104 17073 17074
mp 656 17075 2737
= 7 454
imp 17077 89
all 17078
imp 17079 89
* 15176 17
s 17081
= 15208 17082
imp 17083 89
all 17084
imp 17085 89
imp 17080 17086
all 17087
imp 17088 89
all 17089
imp 17090 89
= 7 1452
imp 17092 89
all 17093
imp 17094 89
* 14158 1
* 14189 17
s 17097
= 17096 17098
imp 17099 89
all 17100
imp 17101 89
imp 17095 17102
all 17103
imp 17104 89
all 17105
imp 17106 89
* 132 17082
+ 17108 17
* 15176 17109
s 17110
= 15208 17111
imp 17112 89
all 17113
imp 17114 89
imp 17080 17115
all 17116
* 17 15035
+ 17118 1
spec 17105 17119 2737
* 1401 1
= 17121 5
imp 17122 89
all 17123
imp 17124 89
s 15281
* 14885 17126
* 117 17126
+ 17128 5
* 13889 17129
s 17130
= 1 17111
* 15176 1
s 17133
* 132 17134
+ 17135 1
* 15176 17136
s 17137
* 15178 17134
= 17138 17139
* 14189 1
s 17141
* 5 17142
+ 17143 1
* 14189 17144
s 17145
* 14189 5
s 17147
* 17148 17142
= 17146 17149
all 17150
spec 1133 13889 2737
spec 17151 117 17152
spec 17140 5 17153
refl 17131
law 17155
subst 17132 17131 17127 17154 17156
imp 2992 89
* 15178 17082
= 15208 17159
imp 17160 89
all 17161
imp 17162 89
* 14189 453
s 17164
= 17121 17165
imp 17166 89
all 17167
imp 17168 89
* 17165 5
= 17121 17170
imp 17171 89
all 17172
imp 17173 89
imp 17169 17174
= 15128 17
imp 17176 89
all 17177
imp 17178 89
= 15128 69
imp 17180 89
all 17181
imp 17182 89
imp 17179 17183
all 17184
* 198 748
s 17186
spec 1023 17187 2737
spec 17185 14885 17188
spec 17175 17126 17189
= 17096 17165
imp 17191 89
all 17192
imp 17193 89
imp 15205 17194
spec 17195 1 2737
spec 215 1 2737
spec 214 132 17197
spec 237 1 2737
spec 236 132 17199
mp 17080 17200 2737
mp 4713 17198 17201
mp 17158 17202 2737
mp 488 17196 17203
mp 15212 17190 17204
mp 17163 2737 17205
intro 17206
* 14189 117
s 17208
* 17165 17209
= 17096 17210
imp 17211 89
all 17212
imp 17213 89
subst 247 1 132 2737 2998
* 1452 1373
s 17216
* 17217 1
= 17218 5
imp 17219 89
all 17220
imp 17221 89
* 17126 14885
= 1 17159
* 15178 1
* 1 15178
= 17225 17226
spec 66 14885 2737
spec 17227 17126 17228
refl 17127
law 17230
subst 17224 17127 17223 17229 17231
* 13139 1
= 17233 17082
imp 17234 89
all 17235
imp 17236 89
= 17218 17209
imp 17238 89
all 17239
imp 17240 89
* 17209 5
= 17218 17242
imp 17243 89
all 17244
imp 17245 89
imp 17241 17246
* 1625 1406
s 17248
* 17249 1
= 17250 17
imp 17251 89
all 17252
imp 17253 89
= 17250 69
imp 17255 89
all 17256
imp 17257 89
imp 17254 17258
all 17259
spec 1023 13110 2737
spec 17260 17126 17261
spec 17247 14885 17262
* 13110 17
= 17264 17126
spec 17235 17 2737
mp 17265 17266 2737
intro 17267
mp 17237 17263 17268
subst 17222 17223 17127 17232 17269
subst 17214 132 1 17215 17270
mp 17163 2737 17271
intro 17272
mp 17158 17207 17273
intro 17274
dne 17275
subst 17125 17127 17131 17157 17276
intro 17277
gen 17278
mp 17117 17120 17279
intro 17280
mp 17107 2737 17281
intro 17282
gen 17283
mp 17008 2737 17284
intro 17285
dne 17286
mp 17091 2737 17287
intro 17288
gen 17289
mp 17011 17076 17290
intro 17291
dne 17292
mp 17004 2737 17293
intro 17294
gen 17295
mp 16932 16993 17296
intro 17297
dne 17298
intro 17299
intro 17300
gen 17301
mp 16947 16989 17302
mp 16935 16939 17303
intro 17304
intro 17305
gen 17306
gen 17307
mp 1161 16928 17308
intro 17309
s 153
* 17 17311
+ 17312 5
* 117 17313
s 17314
= 17315 1
* 17 17
* 5 17317
* 1 17318
+ 8796 8698
+ 17319 17320
+ 51 17321
s 412
* 17323 17311
= 1 17324
= 17324 1
+ 51 8698
+ 51 8796
* 17327 17328
+ 51 8761
+ 51 7990
* 17330 17331
= 17332 1
+ 17319 8698
+ 17328 17334
* 5 16033
+ 17336 8761
+ 17331 17337
= 17338 1
+ 8796 17334
+ 51 17340
+ 7990 17337
+ 51 17342
= 17343 239
+ 17336 1
+ 7990 17345
+ 7990 1
+ 17336 17347
= 17346 17348
+ 8037 8
+ 8037 1
+ 5 17351
= 17350 17352
all 17353
spec 34 8796 2737
spec 17354 17319 17355
spec 17349 8698 17356
refl 17341
law 17358
subst 17344 17340 17321 17357 17359
+ 17331 1
+ 51 17347
= 17361 17362
spec 6725 8796 6726
spec 17363 17334 17364
subst 17339 17341 17322 17360 17365
* 51 17328
* 8698 17328
+ 17367 17368
* 51 17331
* 8761 17331
+ 17370 17371
= 17372 1
+ 17328 17368
+ 17331 17371
= 17375 17361
= 17371 1
+ 8698 17319
+ 8761 1
+ 1 8761
= 17379 17380
spec 15 8698 2737
spec 17381 17319 17382
* 8698 8796
+ 16325 17384
* 8761 51
* 8761 7990
+ 17386 17387
= 17388 1
+ 8698 17384
+ 8761 17387
= 17391 17379
= 17387 1
* 1 17317
* 5 17394
* 5 16032
* 17 17396
= 17397 1
* 64 17317
spec 8751 17317 8752
* 59 17317
* 69 16032
* 1 16032
= 17402 17403
refl 17401
law 17405
subst 17404 59 64 8799 17406
= 1 17402
spec 84 17317 8804
subst 17408 17401 17395 17409 17406
subst 17398 17401 17399 17407 17410
subst 17398 17399 17319 17400 17411
* 17 8796
* 5 17413
* 117 7990
* 17 17415
= 17416 70
= 17415 1
* 8796 17
* 7990 1
* 5 295
= 17420 17421
spec 85 17 8559
spec 17422 17 17423
* 70 17
* 153 117
= 17426 7150
spec 10175 1 10176
refl 17425
law 17429
subst 17427 70 8796 17428 17430
= 1 17426
spec 16265 1 16266
spec 8527 17 17433
subst 17432 17425 17413 17434 17430
subst 17418 17425 17419 17431 17435
subst 17418 17419 17394 17424 17436
refl 17414
law 17438
subst 17417 17413 17394 17437 17439
spec 10184 8796 10185
subst 17393 17414 17395 17440 17441
subst 17393 17395 17319 17412 17442
refl 17390
law 17444
subst 17392 17384 17319 17443 17445
+ 1 17387
= 17388 17447
spec 53 8698 2737
refl 17385
law 17450
subst 17448 16325 8698 17449 17451
subst 17389 17390 17378 17446 17452
* 8761 239
+ 17386 8764
= 17454 17455
* 16052 8
* 16052 5
+ 17458 16259
= 17457 17459
all 17460
spec 74 8698 2737
spec 17461 51 17462
spec 17456 8796 17463
subst 17377 17385 17378 17453 17464
subst 17377 17378 17334 17383 17465
refl 17374
law 17467
subst 17376 17368 17334 17466 17468
+ 1 17371
= 17372 17470
= 17370 1
* 51 51
* 51 8796
+ 17473 17474
* 51 7990
+ 17473 17476
= 17477 1
+ 51 17474
+ 51 17476
= 17480 239
spec 56 8796 2737
refl 17479
law 17483
subst 17481 17474 8796 17482 17484
+ 1 17476
= 17477 17486
spec 56 51 2737
refl 17475
law 17489
subst 17487 17473 51 17488 17490
subst 17478 17479 17328 17485 17491
* 51 239
+ 17473 55
= 17493 17494
spec 8679 51 8680
spec 17495 8796 17496
subst 17472 17475 17328 17492 17497
refl 17369
law 17499
subst 17471 17367 17328 17498 17500
subst 17373 17374 17335 17469 17501
* 17330 1
+ 55 8764
= 17503 17504
spec 7130 8698 7131
spec 17505 17328 17506
subst 17333 17369 17335 17502 17507
subst 17333 17335 17322 17366 17508
* 17327 1124
* 17330 17311
= 17511 17503
= 17311 1
+ 8796 51
+ 1 7990
= 17347 17515
spec 15 8796 2737
spec 17516 51 17517
s 8796
+ 7990 51
= 1 17520
= 17520 1
+ 8796 0
s 17523
+ 7990 0
s 17525
= 17526 198
add0 8796
law 17528
refl 17524
law 17530
subst 17527 17523 8796 17529 17531
addS 8796 0
law 17533
subst 17522 17524 17519 17532 17534
refl 17514
law 17536
subst 17521 17514 17519 17535 17537
= 17311 198
refl 1124
law 17540
subst 17539 70 8796 17428 17541
subst 17513 17519 17514 17538 17542
subst 17513 17514 17328 17518 17543
refl 17510
law 17545
subst 17512 1124 17328 17544 17546
* 1 17311
= 17324 17548
= 17323 1
+ 8698 51
spec 17381 51 17382
s 8698
+ 8761 51
= 1 17554
= 17554 1
+ 8698 0
s 17557
+ 8761 0
s 17559
= 17560 198
add0 8698
law 17562
refl 17558
law 17564
subst 17561 17557 8698 17563 17565
addS 8698 0
law 17567
subst 17556 17558 17553 17566 17568
refl 17551
law 17570
subst 17555 17551 17553 17569 17571
= 17323 198
refl 1129
law 17574
subst 17573 69 8698 10177 17575
subst 17550 17553 17551 17572 17576
subst 17550 17551 17327 17552 17577
refl 1130
law 17579
subst 17549 1129 17327 17578 17580
subst 17326 17510 17329 17547 17581
subst 17326 17329 17322 17509 17582
subst 17325 1130 17322 17583 17580
+ 17321 51
+ 7990 8761
+ 17336 17586
+ 17587 51
= 17588 1
+ 51 17320
+ 17319 17590
+ 17336 239
+ 51 17345
= 17592 17593
* 17 16055
+ 17595 8
+ 17595 1
+ 5 17597
= 17596 17598
all 17599
spec 34 17319 2737
spec 17600 51 17601
spec 17594 17320 17602
+ 17320 51
+ 17319 17604
+ 17586 51
+ 17336 17606
= 17607 17345
= 17606 1
+ 8796 17327
+ 7990 239
= 17611 17362
spec 17354 51 17355
spec 17612 8698 17613
+ 8796 17551
+ 7990 17554
= 17616 17347
refl 17615
law 17618
subst 17617 17551 17327 17552 17619
+ 17586 1
+ 7990 17379
= 17621 17622
+ 8037 5
+ 17624 1
= 17625 17350
all 17626
spec 23 8796 2737
spec 17627 8698 17628
spec 17623 51 17629
subst 17609 17615 17610 17620 17630
subst 17609 17610 17590 17614 17631
refl 17605
law 17633
subst 17608 17604 17590 17632 17634
+ 17587 1
+ 17336 17621
= 17636 17637
+ 17595 5
+ 17639 1
= 17640 17596
all 17641
spec 23 17319 2737
spec 17642 17320 17643
spec 17638 51 17644
subst 17589 17605 17591 17635 17645
subst 17589 17591 17322 17603 17646
s 17321
= 1 17588
+ 17321 0
s 17650
+ 17587 0
s 17652
= 17653 198
add0 17321
law 17655
refl 17651
law 17657
subst 17654 17650 17321 17656 17658
addS 17321 0
law 17660
subst 17589 17651 17648 17659 17661
refl 17585
law 17663
subst 17649 17585 17648 17662 17664
= 17315 198
= 17314 1
* 1 8698
+ 17668 5
+ 1 17669
* 17 17670
* 5 8761
+ 17672 17
+ 5 17673
* 117 17674
= 17675 1
* 17 17669
+ 70 17677
* 117 17673
+ 153 17679
= 17680 1
+ 8796 17677
+ 7990 17679
= 17683 17347
= 17679 1
* 17 17668
+ 17686 69
* 117 17672
+ 17688 412
= 17689 1
+ 17319 69
+ 17336 412
= 17692 17345
refl 17691
law 17694
subst 17693 69 8698 10177 17695
+ 1 412
= 17689 17697
= 17688 1
* 17 8698
* 1 17700
* 5 16700
= 17702 59
= 16700 1
* 8698 17
spec 10184 17 10185
* 69 17
= 16706 7150
refl 17707
law 17709
subst 17708 69 8698 10177 17710
= 1 16706
* 412 1
* 117 70
= 17713 17714
spec 16265 5 16266
spec 17715 17 17716
subst 17712 17707 17700 17717 17710
subst 17704 17707 17705 17711 17718
subst 17704 17705 17318 17706 17719
refl 17701
law 17721
subst 17703 17700 17318 17720 17722
* 8796 8698
spec 17422 8698 17423
* 70 8698
* 153 8761
= 17727 16031
refl 17726
law 17729
subst 17728 70 8796 17428 17730
= 1 17727
spec 8527 8698 17433
subst 17732 17726 17686 17733 17730
subst 17699 17726 17724 17731 17734
subst 17699 17724 17701 17725 17735
subst 17699 17701 17319 17723 17736
refl 17687
law 17738
subst 17698 17686 17319 17737 17739
subst 17690 17691 17334 17696 17740
+ 17672 1
* 117 17742
+ 17688 295
= 17743 17744
spec 16232 17668 16233
spec 17745 5 17746
subst 17685 17687 17334 17741 17747
refl 17682
law 17749
subst 17684 17677 17334 17748 17750
+ 1 17679
= 17680 17752
refl 17678
law 17754
subst 17753 70 8796 17428 17755
subst 17681 17682 17340 17751 17756
spec 16232 1 16233
spec 9231 17669 17758
subst 17676 17678 17340 17757 17759
subst 17676 17340 17321 17357 17760
= 17314 295
= 17313 1
+ 17669 1
+ 17673 5
= 17765 1
+ 17668 13
+ 17672 8
+ 5 17742
= 17768 17769
* 17 16052
+ 17771 8
+ 17771 1
+ 5 17773
= 17772 17774
all 17775
spec 34 17668 2737
spec 17776 1 17777
spec 17770 5 17778
+ 17668 8
+ 17672 18
= 17781 17742
refl 17780
law 17783
subst 17782 8 13 3007 17784
+ 17673 1
+ 17672 25
= 17786 17787
+ 17771 5
+ 17789 1
= 17790 17772
all 17791
spec 23 17668 2737
spec 17792 5 17793
spec 17788 1 17794
subst 17766 17780 17767 17785 17795
subst 17766 17767 17670 17779 17796
= 17313 13
= 17312 1
* 5 17328
* 17 17331
= 17801 1
+ 5 17668
spec 3005 17668 3006
* 5 8796
+ 5905 17805
* 17 7990
+ 15450 17807
= 17808 1
+ 5 17805
+ 17 17807
= 17811 25
= 17807 1
* 64 17
spec 8751 17 8752
* 59 17
* 69 117
= 17817 7150
refl 17816
law 17819
subst 17818 59 64 8799 17820
= 1 17817
spec 84 17 8804
subst 17822 17816 17805 17823 17820
subst 17813 17816 17814 17821 17824
subst 17813 17814 17668 17815 17825
refl 17810
law 17827
subst 17812 17805 17668 17826 17828
+ 1 17807
= 17808 17830
refl 17806
law 17832
subst 17831 5905 5 15468 17833
subst 17809 17810 17803 17829 17834
spec 15475 8796 15476
subst 17802 17806 17803 17835 17836
subst 17802 17803 17669 17804 17837
= 17312 70
refl 1125
law 17840
subst 17839 1124 17328 17544 17841
subst 17799 17800 17669 17838 17842
refl 1126
law 17844
subst 17798 1125 17669 17843 17845
subst 17763 17764 17670 17797 17846
refl 1127
law 17848
subst 17762 1126 17670 17847 17849
subst 17667 17671 17321 17761 17850
refl 1128
law 17852
subst 17666 1127 17321 17851 17853
subst 17316 17648 17585 17665 17854
subst 17316 17585 17322 17647 17855
subst 17316 17322 1130 17584 17856
gen 17857
gen 17858
gen 17859
mp 1134 17310 17860
intro 17861
* 12501 5
* 13110 1
s 17864
= 17863 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
= 58 453
imp 17873 89
all 17874
spec 13886 198 2737
spec 243 1 2737
mp 243 17876 17877
imp 1319 191
imp 13746 17879
spec 16974 17 16975
spec 17880 117 17881
+ 198 5
= 17883 17
spec 384 5 2737
+ 6 17
= 17886 1
+ 51 13
+ 173 5
= 1 17889
= 17889 1
+ 51 17
+ 17892 5
= 17893 1
+ 51 18
= 17895 239
refl 6723
law 17897
subst 17896 8 13 3007 17898
+ 17892 1
+ 51 25
= 17900 17901
spec 6725 5 6726
spec 17902 1 17903
subst 17894 6723 17888 17899 17904
= 17889 13
= 173 1
spec 3005 51 3006
+ 17 51
= 1 17909
= 17909 1
s 5640
s 5642
= 17913 198
refl 17912
law 17915
subst 17914 5640 5 5900 17916
addS 5 0
law 17918
subst 17911 17912 6 17917 17919
refl 924
law 17921
subst 17910 924 6 17920 17922
subst 17907 924 6721 17908 17923
refl 7
law 17925
subst 17906 6 6721 17924 17926
subst 17891 6722 17888 17905 17927
subst 17890 7 17888 17928 17926
+ 239 5
spec 6725 1 6726
spec 6724 5 17931
= 17886 42
= 6 1
+ 1 51
spec 15 1 2737
spec 14 51 17936
= 1 924
= 924 1
+ 1 0
s 17940
= 17912 198
add0 1
law 17943
refl 17941
law 17945
subst 17942 17940 1 17944 17946
addS 1 0
law 17948
subst 17939 17941 198 17947 17949
refl 17935
law 17951
subst 17938 17935 198 17950 17952
subst 17934 17935 239 17937 17953
refl 17883
law 17955
subst 17933 198 239 17954 17956
subst 17887 17930 17888 17932 17957
subst 17887 17888 7 17929 17958
subst 17887 7 17 2737 17959
mp 17884 17885 17960
intro 17961
mp 386 17882 17962
mp 1912 17963 2737
mp 411 17878 17964
* 14040 5
s 17233
= 17966 17967
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
* 12501 1
* 12500 12500
* 12500 17976
s 17977
= 17975 17978
imp 17979 89
all 17980
= 239 12500
imp 17982 89
all 17983
imp 17984 89
spec 1074 1102 2737
spec 11489 453 11490
mp 11479 17987 11492
mp 13933 17988 2737
mp 17985 17986 17989
* 454 1373
s 17991
* 17992 5
s 17218
= 17993 17994
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
* 451 17
* 451 14039
* 18002 18003
+ 18004 5
* 14040 18005
= 18006 17967
imp 18007 89
all 18008
imp 18009 89
* 364 12500
* 10999 18011
+ 18012 1
spec 17999 18013 2737
* 12501 18013
* 13110 18012
s 18016
= 18015 18017
spec 18008 18012 2737
= 18006 1
* 12501 18012
+ 18021 17975
* 14040 18004
+ 18023 17966
= 18024 1
+ 18021 17978
* 14039 14039
* 14039 18027
s 18028
+ 18023 18029
= 18030 1
* 1222 18012
s 18032
+ 18021 18033
* 13048 18004
s 18035
+ 18023 18036
= 18037 1
+ 12501 1222
* 18039 18012
s 18040
+ 14040 13048
* 18042 18004
s 18043
* 1 18004
s 18045
= 18044 18046
= 1 13139
= 13139 1
+ 364 173
* 18050 748
s 18051
+ 451 364
* 18053 1228
s 18054
= 18055 1
+ 12500 1222
s 18057
= 1 18042
+ 14040 1
+ 14039 1
s 18061
= 18060 18062
spec 11 12500 2737
spec 18063 1222 18064
refl 18039
law 18066
subst 18059 18039 18058 18065 18067
= 18055 198
* 18053 1
+ 462 369
= 18070 18071
+ 454 5
* 18073 1
+ 6042 59
= 18074 18075
all 18076
spec 80 364 2737
spec 18077 173 18078
spec 18072 748 18079
refl 18052
law 18081
subst 18069 18051 18057 18080 18082
subst 18056 18058 18039 18068 18083
s 7086
= 13139 18085
s 2047
= 1 18053
addS 364 17
law 18089
refl 18050
law 18091
subst 18088 18050 18087 18090 18092
= 454 198
+ 451 117
= 1 18095
refl 2047
law 18097
subst 18096 2047 132 2737 18098
refl 451
law 18100
subst 18094 132 2047 18099 18101
subst 15604 18087 18050 18093 18102
refl 13110
law 18104
subst 18086 451 18050 18103 18105
subst 18049 18052 18039 18084 18106
subst 18048 13110 18039 18107 18105
refl 18041
law 18109
subst 18047 18039 13110 18108 18110
+ 18021 18032
s 18112
+ 18023 18035
s 18114
= 18115 198
= 1 18043
* 18042 1
* 14040 1
* 13048 1
+ 18119 18120
= 18118 18121
+ 17992 5
* 18123 1
* 17992 1
+ 18125 59
= 18124 18126
all 18127
spec 80 12501 2737
spec 18128 1222 18129
spec 18122 18012 18130
refl 18040
law 18132
subst 18117 18040 18112 18131 18133
refl 18113
law 18135
subst 18116 18112 18040 18134 18136
addS 18021 18032
law 18138
subst 18038 18113 18041 18137 18139
subst 18038 18041 18017 18111 18140
+ 18023 198
= 18030 18142
= 1 18035
= 18035 1
* 173 10999
* 748 18011
* 18146 18147
* 1228 18003
* 1 18149
= 18150 18028
* 364 18002
= 1 18152
= 18152 1
* 364 974
* 451 12263
= 18156 462
refl 18155
law 18158
subst 18157 974 748 2737 18159
+ 17672 7990
+ 8698 18161
+ 5 18162
= 1 18156
= 18156 1
+ 5 8698
* 16174 18166
* 15583 16035
= 18168 1
+ 18166 18161
+ 16035 1
+ 17 17379
= 18171 18172
spec 15356 8698 15357
spec 18173 18161 18174
* 51 18166
* 117 18166
+ 18176 18177
* 51 16035
* 132 16035
+ 18179 18180
= 18181 1
+ 18166 18177
+ 16035 18180
= 18184 18171
= 18180 1
+ 7990 17672
+ 1 8037
= 17351 18188
spec 15 7990 2737
spec 18189 17672 18190
* 117 8698
+ 153 18192
* 132 8761
+ 151 18194
= 18195 1
+ 7990 18192
+ 8037 18194
= 18198 17351
= 18194 1
* 5 412
* 17 479
= 18202 70
refl 18201
law 18204
subst 18203 412 8761 16407 18205
* 7990 17
* 8037 1
* 17 336
= 18208 18209
spec 8528 117 8529
spec 18210 17 18211
* 153 17
* 151 117
= 18214 7150
refl 18213
law 18216
subst 18215 153 7990 16739 18217
= 1 18214
* 151 1
* 132 70
= 18220 18221
spec 8489 5 8490
spec 18222 17 18223
subst 18219 18213 18192 18224 18217
subst 18200 18213 18207 18218 18225
subst 18200 18207 18201 18212 18226
subst 18200 18201 17672 18206 18227
refl 18197
law 18229
subst 18199 18192 17672 18228 18230
+ 1 18194
= 18195 18232
refl 18193
law 18234
subst 18233 153 7990 16739 18235
subst 18196 18197 18187 18231 18236
* 132 25
+ 151 336
= 18238 18239
* 453 8
+ 582 585
= 18241 18242
all 18243
spec 74 117 2737
spec 18244 5 18245
spec 18240 8698 18246
subst 18186 18193 18187 18237 18247
subst 18186 18187 18161 18191 18248
refl 18183
law 18250
subst 18185 18177 18161 18249 18251
+ 1 18180
= 18181 18253
= 18179 1
* 51 8698
+ 940 18256
+ 7053 16784
= 18258 1
+ 5 18256
+ 17 16784
= 18261 25
spec 56 8698 2737
refl 18260
law 18264
subst 18262 18256 8698 18263 18265
+ 1 16784
= 18258 18267
refl 18257
law 18269
subst 18268 940 5 8856 18270
subst 18259 18260 18166 18266 18271
spec 16804 8698 16805
subst 18255 18257 18166 18272 18273
refl 18178
law 18275
subst 18254 18176 18166 18274 18276
subst 18182 18183 18170 18252 18277
spec 16899 18166 16900
subst 18169 18178 18170 18278 18279
subst 18169 18170 18163 18175 18280
* 16174 974
* 15583 12263
= 18283 16897
= 12263 1
* 17892 5
* 16174 17
= 18287 1
+ 940 69
+ 7053 412
= 18290 1
+ 5 69
+ 17 412
= 18293 25
refl 18292
law 18295
subst 18294 69 8698 10177 18296
= 18290 17697
refl 18289
law 18299
subst 18298 940 5 8856 18300
subst 18291 18292 18166 18297 18301
= 16878 16881
spec 7130 17 7131
spec 18303 5 18304
subst 18288 18289 18166 18302 18305
= 12263 8796
= 364 1
spec 13561 51 13562
= 1 16362
= 16362 1
= 16366 198
add0 17
law 18313
refl 17913
law 18315
subst 18312 5642 17 18314 18316
addS 17 0
law 18318
subst 18311 17913 173 18317 18319
refl 17909
law 18321
subst 18310 17909 173 18320 18322
subst 18308 17909 17892 18309 18323
refl 974
law 18325
subst 18307 173 17892 18324 18326
subst 18285 18286 18166 18306 18327
refl 18282
law 18329
subst 18284 974 18166 18328 18330
* 1 12263
= 18156 18332
subst 18333 364 16174 16379 18159
subst 18165 18282 18167 18331 18334
subst 18165 18167 18163 18281 18335
subst 18164 18155 18163 18336 18159
+ 5 7990
* 17892 18338
+ 17 8037
* 16174 18340
= 18341 1
+ 8698 17672
+ 18338 18343
+ 8761 17771
+ 18340 18345
= 18346 1
+ 7990 18343
+ 5 18348
+ 8037 18345
+ 17 18350
= 18351 25
= 18350 1
+ 8698 18187
+ 8037 17771
+ 8761 18355
= 18356 17379
refl 18354
law 18358
subst 18357 18187 18161 18191 18359
+ 8037 17379
+ 8761 17351
= 18361 18362
+ 7992 8
+ 7992 1
+ 5 18365
= 18364 18366
all 18367
spec 34 7990 2737
spec 18368 8698 18369
spec 18363 17672 18370
subst 18353 18354 18162 18360 18371
refl 18349
law 18373
subst 18352 18348 18162 18372 18374
+ 18340 1
+ 17 17351
= 18376 18377
spec 15356 7990 15357
spec 18378 18343 18379
subst 18347 18349 18163 18375 18380
* 51 18338
* 17 18338
+ 18382 18383
* 51 18340
* 117 18340
+ 18385 18386
= 18387 1
+ 18338 18383
+ 18340 18386
= 18390 18376
= 18386 1
+ 69 17807
* 117 8037
+ 412 18394
= 18395 1
+ 8698 17807
+ 8761 18394
= 18398 17379
= 18394 1
* 8698 117
spec 10184 117 10185
* 412 132
= 18403 8602
refl 17817
law 18405
subst 18404 69 8698 10177 18406
= 1 18403
spec 17715 117 17716
subst 18408 17817 17807 18409 18406
subst 18400 17817 18401 18407 18410
subst 18400 18401 17672 18402 18411
refl 18397
law 18413
subst 18399 17807 17672 18412 18414
+ 1 18394
= 18395 18416
refl 18393
law 18418
subst 18417 69 8698 10177 18419
subst 18396 18397 18343 18415 18420
* 117 25
+ 412 295
= 18422 18423
spec 16232 5 16233
spec 18424 7990 18425
subst 18392 18393 18343 18421 18426
refl 18389
law 18428
subst 18391 18383 18343 18427 18429
+ 1 18386
= 18387 18431
= 18385 1
+ 940 17476
* 51 8037
+ 7053 18435
= 18436 1
+ 5 17476
+ 17 18435
= 18439 25
spec 56 7990 2737
refl 18438
law 18442
subst 18440 17476 7990 18441 18443
+ 1 18435
= 18436 18445
refl 18434
law 18447
subst 18446 940 5 8856 18448
subst 18437 18438 18338 18444 18449
spec 16804 7990 16805
subst 18433 18434 18338 18450 18451
refl 18384
law 18453
subst 18432 18382 18338 18452 18454
subst 18388 18389 18344 18430 18455
spec 18303 18338 18304
subst 18342 18384 18344 18456 18457
subst 18342 18344 18163 18381 18458
* 17892 10999
* 16174 18002
= 18461 16878
= 18002 1
* 16174 5
* 15583 17
= 18465 1
+ 940 153
+ 7053 151
= 18468 1
+ 5 153
+ 17 151
= 18471 25
refl 18470
law 18473
subst 18472 153 7990 16739 18474
+ 1 151
= 18468 18476
refl 18467
law 18478
subst 18477 940 5 8856 18479
subst 18469 18470 18338 18475 18480
spec 16899 5 16900
subst 18466 18467 18338 18481 18482
= 18002 8796
refl 10999
law 18485
subst 18484 364 16174 16379 18486
subst 18463 18464 18338 18483 18487
refl 18460
law 18489
subst 18462 10999 18338 18488 18490
* 1 18002
= 18152 18492
refl 18146
law 18494
subst 18493 173 17892 18324 18495
subst 18154 18460 18339 18491 18496
subst 18154 18339 18163 18459 18497
subst 18154 18163 18155 18337 18498
subst 18154 18155 12500 18160 18499
subst 18153 18146 12500 18500 18495
* 14039 1
= 18502 18028
= 1 18149
= 18149 1
* 748 364
* 18506 12500
* 1228 451
* 18508 14039
* 1 14039
= 18509 18510
spec 7087 364 7088
refl 18507
law 18513
subst 18511 18506 12500 18512 18514
= 1 18509
* 18508 1
* 1228 462
= 18517 18518
spec 8970 364 8971
spec 18519 12500 18520
subst 18516 18507 18147 18521 18514
subst 18505 18507 17976 18515 18522
refl 18147
law 18524
subst 18504 18147 17976 18523 18525
refl 17977
law 18527
subst 18503 17976 18147 18526 18528
subst 18151 12500 18146 18501 18529
* 18002 1
* 13048 18531
* 18152 7085
= 18532 18533
* 13094 59
* 459 9081
= 18535 18536
all 18537
* 7026 59
* 1555 70
= 18539 18540
all 18541
all 18542
spec 1081 173 2737
spec 18543 748 18544
spec 18538 10999 18545
spec 18534 18011 18546
subst 18145 18148 17977 18530 18547
refl 18032
law 18549
subst 18144 18032 17977 18548 18550
refl 18026
law 18552
subst 18143 17977 18032 18551 18553
subst 18031 18034 18017 18141 18554
+ 18023 1
= 18024 18556
refl 18022
law 18558
subst 18557 17975 17978 2737 18559
subst 18025 18026 18017 18555 18560
+ 18004 1
* 14040 18562
+ 18023 18119
= 18563 18564
* 17992 8
+ 17993 18125
= 18566 18567
all 18568
spec 74 12501 2737
spec 18569 18012 18570
spec 18565 1 18571
subst 18020 18022 18017 18561 18572
mp 18018 18019 18573
intro 18574
mp 18010 18014 18575
intro 18576
mp 18001 2737 18577
intro 18578
gen 18579
mp 17981 17990 18580
intro 18581
dne 18582
mp 17974 2737 18583
intro 18584
gen 18585
mp 17875 17965 18586
intro 18587
dne 18588
mp 17872 2737 18589
intro 18590
gen 18591
mp 446 2737 18592
intro 18593
dne 18594
intro 18595
intro 18596
intro 18597
intro 18598
gen 18599
gen 18600
gen 18601
gen 18602
mp 1123 17862 18603
intro 18604
* 479 69
= 18606 1
* 117 83
* 117 69
* 132 18609
= 18610 1
* 117 8750
* 151 153
= 1 18613
spec 18222 70 18223
refl 1077
law 18616
subst 18614 1077 18612 18615 18617
= 18610 336
= 18609 1
* 17 153
= 1 18621
= 18621 1
= 18621 70
refl 8750
law 18625
subst 18624 70 8796 17428 18626
subst 18623 17805 17668 17826 18627
subst 18622 8750 17668 18628 18626
* 17 64
= 18192 1
* 1 69
= 18201 59
refl 18632
law 18634
subst 18633 69 8698 10177 18635
* 8796 5
spec 17422 5 17423
* 70 5
= 18213 8796
refl 18639
law 18641
subst 18640 70 8796 17428 18642
= 1 18213
spec 8527 5 17433
subst 18644 18639 18630 18645 18642
subst 18631 18639 18637 18643 18646
subst 18631 18637 18632 18638 18647
subst 18631 18632 17668 18636 18648
= 18609 295
refl 83
law 18651
subst 18650 59 64 8799 18652
subst 18620 18630 17668 18649 18653
subst 18620 17668 8750 18629 18654
refl 18608
law 18656
subst 18619 83 8750 18655 18657
subst 18611 18612 1077 18618 18658
spec 16715 59 16716
subst 18607 18608 1077 18659 18660
gen 18661
gen 18662
gen 18663
gen 18664
mp 1082 18605 18665
intro 18666
spec 362 1 2737
mp 361 18668 2737
* 17 17317
s 18670
= 1582 18671
imp 18672 89
all 18673
imp 18674 89
s 59
* 6 18676
= 18677 1069
spec 18673 18676 2737
s 64
* 198 18680
* 1 1
* 1 18682
s 18683
= 18681 18684
subst 534 5 198 2737 2988
* 6 5
s 18687
* 12736 18688
= 18689 1
+ 18682 18683
+ 18682 18691
+ 18682 18692
+ 1 18693
+ 1 18694
+ 1 18695
+ 51 18696
+ 51 18697
* 198 198
* 198 18699
s 18700
* 6 6
* 6 18702
s 18703
= 1 18704
= 18704 1
+ 18697 51
+ 1067 1068
+ 1067 18708
+ 1067 18709
+ 5 18710
+ 5 18711
+ 5 18712
+ 51 18713
+ 18714 51
= 18715 1
+ 18696 51
+ 51 18717
+ 18713 51
+ 51 18719
= 18720 239
= 18719 1
+ 51 18695
+ 1 18723
spec 16834 18695 16836
+ 18695 51
+ 1 18726
+ 18712 51
+ 5 18728
= 18729 8
= 18728 1
+ 51 18694
+ 1 18732
spec 16834 18694 16836
+ 18694 51
+ 1 18735
+ 18711 51
+ 5 18737
= 18738 8
= 18737 1
+ 51 18693
+ 1 18741
spec 16834 18693 16836
+ 18693 51
+ 1 18744
+ 18710 51
+ 5 18746
= 18747 8
= 18746 1
+ 51 18692
+ 18682 18750
+ 1067 239
+ 1067 1
+ 51 18753
= 18752 18754
+ 17317 8
+ 17317 1
+ 5 18757
= 18756 18758
all 18759
spec 34 18682 2737
spec 18760 51 18761
spec 18755 18692 18762
+ 18692 51
+ 18682 18764
+ 18709 51
+ 1067 18766
= 18767 18753
= 18766 1
+ 51 18691
+ 18682 18770
spec 18755 18691 18762
+ 18691 51
+ 18682 18773
+ 18708 51
+ 1067 18775
= 18776 18753
= 18775 1
+ 51 18683
+ 18682 18779
spec 18755 18683 18762
+ 18683 51
+ 18682 18782
+ 1068 51
+ 1067 18784
= 18785 18753
+ 1068 1
+ 1 1068
= 18787 18788
spec 15 18683 2737
spec 18789 51 18790
refl 18783
law 18792
subst 18786 18782 18779 18791 18793
+ 18708 1
+ 1067 18787
= 18795 18796
+ 17317 5
+ 18798 1
= 18799 18756
all 18800
spec 23 18682 2737
spec 18801 18683 18802
spec 18797 51 18803
subst 18778 18783 18780 18794 18804
subst 18778 18780 18770 18781 18805
refl 18774
law 18807
subst 18777 18773 18770 18806 18808
+ 18709 1
+ 1067 18795
= 18810 18811
spec 18801 18691 18802
spec 18812 51 18813
subst 18769 18774 18771 18809 18814
subst 18769 18771 18750 18772 18815
refl 18765
law 18817
subst 18768 18764 18750 18816 18818
+ 18710 1
+ 1067 18810
= 18820 18821
spec 18801 18692 18802
spec 18822 51 18823
subst 18749 18765 18751 18819 18824
subst 18749 18751 18741 18763 18825
refl 18745
law 18827
subst 18748 18744 18741 18826 18828
+ 18711 1
+ 5 18820
= 18830 18831
spec 22 18693 15397
spec 18832 51 18833
subst 18740 18745 18742 18829 18834
subst 18740 18742 18732 18743 18835
refl 18736
law 18837
subst 18739 18735 18732 18836 18838
+ 18712 1
+ 5 18830
= 18840 18841
spec 22 18694 15397
spec 18842 51 18843
subst 18731 18736 18733 18839 18844
subst 18731 18733 18723 18734 18845
refl 18727
law 18847
subst 18730 18726 18723 18846 18848
+ 18713 1
+ 5 18840
= 18850 18851
spec 22 18695 15397
spec 18852 51 18853
subst 18722 18727 18724 18849 18854
subst 18722 18724 18697 18725 18855
refl 18718
law 18857
subst 18721 18717 18697 18856 18858
+ 18714 1
+ 51 18850
= 18860 18861
spec 6725 18696 6726
spec 18862 51 18863
subst 18716 18718 18698 18859 18864
s 18697
= 1 18715
+ 18697 0
s 18868
+ 18714 0
s 18870
= 18871 198
add0 18697
law 18873
refl 18869
law 18875
subst 18872 18868 18697 18874 18876
addS 18697 0
law 18878
subst 18716 18869 18866 18877 18879
refl 18707
law 18881
subst 18867 18707 18866 18880 18882
= 18704 198
= 18703 1
+ 1 18682
+ 1 18886
+ 51 18887
* 239 18888
+ 5 1067
+ 5 18890
+ 51 18891
* 6721 18892
= 18893 1
+ 1 18692
+ 18888 18895
+ 5 18709
+ 18892 18897
= 18898 1
+ 18887 18895
+ 51 18900
+ 18891 18897
+ 51 18902
= 18903 239
= 18902 1
+ 18886 18895
+ 1 18906
+ 18890 18897
+ 5 18908
= 18909 8
= 18908 1
+ 18682 18895
+ 1 18912
+ 1067 18897
+ 5 18914
= 18915 8
+ 1067 8
+ 5 18753
= 18917 18918
spec 18760 1 18761
spec 18919 18692 18920
refl 18913
law 18922
subst 18916 18912 18694 18921 18923
+ 18890 1
= 18925 18918
spec 22 18682 15397
spec 18926 18895 18927
subst 18911 18913 18695 18924 18928
refl 18907
law 18930
subst 18910 18906 18695 18929 18931
+ 18891 1
+ 5 18925
= 18933 18934
spec 22 18886 15397
spec 18935 18895 18936
subst 18905 18907 18696 18932 18937
refl 18901
law 18939
subst 18904 18900 18696 18938 18940
+ 18892 1
+ 51 18933
= 18942 18943
spec 6725 18887 6726
spec 18944 18895 18945
subst 18899 18901 18697 18941 18946
* 51 18888
* 1 18888
+ 18948 18949
* 51 18892
* 5 18892
+ 18951 18952
= 18953 1
+ 18888 18949
+ 18892 18952
= 18956 18942
= 18952 1
* 1 18887
+ 52 18959
* 5 18891
+ 5905 18961
= 18962 1
+ 1 18959
+ 5 18961
= 18965 8
= 18961 1
* 1 18886
+ 18682 18968
* 5 18890
+ 1067 18970
= 18971 18753
* 5 8
+ 1067 59
= 18973 18974
spec 73 1 15496
spec 18975 18682 18976
refl 18969
law 18978
subst 18972 18968 18691 18977 18979
spec 18975 18886 18976
subst 18967 18969 18692 18980 18981
refl 18964
law 18983
subst 18966 18959 18692 18982 18984
+ 1 18961
= 18962 18986
refl 18960
law 18988
subst 18987 52 1 5908 18989
subst 18963 18964 18895 18985 18990
spec 15510 18887 15511
subst 18958 18960 18895 18991 18992
refl 18955
law 18994
subst 18957 18949 18895 18993 18995
+ 1 18952
= 18953 18997
= 18951 1
* 51 18887
+ 17473 19000
* 51 18891
+ 17473 19002
= 19003 1
+ 51 19000
+ 51 19002
= 19006 239
= 19002 1
* 51 18886
+ 55 19009
* 51 18890
+ 940 19011
= 19012 1
+ 1 19009
+ 5 19011
= 19015 8
= 19011 1
* 51 18682
+ 55 19018
* 51 1067
+ 940 19020
= 19021 1
+ 1 19018
+ 5 19020
= 19024 8
spec 56 18682 2737
refl 19023
law 19027
subst 19025 19018 18682 19026 19028
+ 1 19020
= 19021 19030
refl 19019
law 19032
subst 19031 55 1 9250 19033
subst 19022 19023 18886 19029 19034
spec 8679 1 8680
spec 8678 18682 19036
subst 19017 19019 18886 19035 19037
refl 19014
law 19039
subst 19016 19009 18886 19038 19040
+ 1 19011
= 19012 19042
refl 19010
law 19044
subst 19043 55 1 9250 19045
subst 19013 19014 18887 19041 19046
spec 8678 18886 19036
subst 19008 19010 18887 19047 19048
refl 19005
law 19050
subst 19007 19000 18887 19049 19051
+ 1 19002
= 19003 19053
refl 19001
law 19055
subst 19054 17473 51 17488 19056
subst 19004 19005 18888 19052 19057
spec 17495 18887 17496
subst 18999 19001 18888 19058 19059
refl 18950
law 19061
subst 18998 18948 18888 19060 19062
subst 18954 18955 18896 18996 19063
spec 7130 1 7131
spec 7129 18888 19065
subst 18894 18950 18896 19064 19066
subst 18894 18896 18697 18947 19067
* 239 18699
* 6721 18702
= 19070 7127
= 18702 1
* 239 239
* 6721 6721
= 19074 1
+ 239 18886
spec 6724 18886 17931
* 1 239
+ 17493 19078
* 51 6721
* 5 6721
+ 19080 19081
= 19082 1
+ 239 19078
+ 6721 19081
= 19085 6722
= 19081 1
+ 52 18682
+ 5905 1067
+ 1 1067
= 19089 19090
refl 19088
law 19092
subst 19091 52 1 5908 19093
spec 15510 1 15511
subst 19087 19088 18886 19094 19095
refl 19084
law 19097
subst 19086 19078 18886 19096 19098
+ 1 19081
= 19082 19100
= 19080 1
+ 17473 940
= 19103 1
+ 51 55
+ 51 940
= 19106 239
refl 19105
law 19108
subst 19107 55 1 9250 19109
+ 1 940
= 19103 19111
refl 17494
law 19113
subst 19112 17473 51 17488 19114
subst 19104 19105 239 19110 19115
spec 17495 1 17496
subst 19102 17494 239 19116 19117
refl 19079
law 19119
subst 19101 17493 239 19118 19120
subst 19083 19084 19076 19099 19121
spec 7129 239 19065
subst 19075 19079 19076 19122 19123
subst 19075 19076 18888 19077 19124
* 239 198
* 6721 6
= 19127 7127
refl 19126
law 19129
subst 19128 198 239 17954 19130
* 1 6
= 18702 19132
refl 18699
law 19134
subst 19133 198 239 17954 19135
subst 19072 19126 19073 19131 19136
subst 19072 19073 18888 19125 19137
refl 19069
law 19139
subst 19071 18699 18888 19138 19140
* 1 18702
= 18703 19142
refl 18700
law 19144
subst 19143 198 239 17954 19145
subst 18885 19069 18889 19141 19146
subst 18885 18889 18697 19068 19147
refl 18701
law 19149
subst 18884 18700 18697 19148 19150
subst 18706 18866 18707 18883 19151
subst 18706 18707 18698 18865 19152
subst 18705 18701 18698 19153 19150
+ 51 239
+ 51 18886
* 19155 19156
+ 51 6721
+ 51 18890
* 19158 19159
= 19160 1
+ 1 18895
+ 51 19162
+ 19156 19163
+ 5 18897
+ 51 19165
+ 19159 19166
= 19167 1
+ 18886 19163
+ 51 19169
+ 18890 19166
+ 51 19171
= 19172 239
= 19171 1
+ 18682 19163
+ 1 19175
+ 1067 19166
+ 5 19177
= 19178 8
= 19177 1
+ 18682 19162
+ 51 19181
+ 1067 19165
+ 51 19183
= 19184 239
= 19183 1
spec 18919 18895 18920
subst 19186 18913 18695 18924 19187
refl 19182
law 19189
subst 19185 19181 18695 19188 19190
spec 18755 19162 18762
subst 19180 19182 18723 19191 19192
refl 19176
law 19194
subst 19179 19175 18723 19193 19195
spec 18926 19163 18927
subst 19174 19176 18724 19196 19197
subst 19174 18724 18697 18725 19198
refl 19170
law 19200
subst 19173 19169 18697 19199 19201
+ 19159 1
+ 51 18925
= 19203 19204
spec 6725 18886 6726
spec 19205 19163 19206
subst 19168 19170 18698 19202 19207
* 51 19156
* 239 19156
+ 19209 19210
* 51 19159
* 6721 19159
+ 19212 19213
= 19214 1
+ 19156 19210
+ 19159 19213
= 19217 19203
= 19213 1
+ 1 18691
+ 19156 19220
+ 5 18708
+ 19159 19222
= 19223 1
+ 18886 19220
+ 51 19225
+ 18890 19222
+ 51 19227
= 19228 239
= 19227 1
+ 18682 19220
+ 1 19231
+ 1067 19222
+ 5 19233
= 19234 8
spec 18919 18691 18920
refl 19232
law 19237
subst 19235 19231 18895 19236 19238
spec 18926 19220 18927
subst 19230 19232 19162 19239 19240
refl 19226
law 19242
subst 19229 19225 19162 19241 19243
spec 19205 19220 19206
subst 19224 19226 19163 19244 19245
* 1 19156
+ 19209 19247
* 5 19159
+ 19212 19249
= 19250 1
+ 19156 19247
+ 19159 19249
= 19253 19203
= 19249 1
+ 52 18968
+ 5905 18970
= 19257 1
+ 1 18968
+ 5 18970
= 19260 8
refl 19259
law 19262
subst 19261 18968 18691 18977 19263
+ 1 18970
= 19257 19265
refl 19256
law 19267
subst 19266 52 1 5908 19268
subst 19258 19259 19220 19264 19269
spec 15510 18886 15511
subst 19255 19256 19220 19270 19271
refl 19252
law 19273
subst 19254 19247 19220 19272 19274
+ 1 19249
= 19250 19276
= 19212 1
+ 17473 19009
+ 17473 19011
= 19280 1
+ 51 19009
+ 51 19011
= 19283 239
refl 19282
law 19285
subst 19284 19009 18886 19038 19286
= 19280 19042
refl 19279
law 19289
subst 19288 17473 51 17488 19290
subst 19281 19282 19156 19287 19291
spec 17495 18886 17496
subst 19278 19279 19156 19292 19293
refl 19248
law 19295
subst 19277 19209 19156 19294 19296
subst 19251 19252 19221 19275 19297
spec 7129 19156 19065
subst 19219 19248 19221 19298 19299
subst 19219 19221 19163 19246 19300
refl 19216
law 19302
subst 19218 19210 19163 19301 19303
+ 1 19213
= 19214 19305
refl 19211
law 19307
subst 19306 19209 19156 19294 19308
subst 19215 19216 19164 19304 19309
* 19158 1
+ 55 7127
= 19311 19312
spec 7130 239 7131
spec 19313 19156 19314
subst 19161 19211 19164 19310 19315
subst 19161 19164 18698 19208 19316
* 198 1
s 19318
* 19155 19319
* 19158 18688
= 19321 19311
= 18688 1
+ 18886 51
+ 18890 51
= 19325 1
+ 51 18682
+ 1 19327
spec 16834 18682 16836
+ 18682 51
+ 1 19330
+ 1067 51
+ 5 19332
= 19333 8
= 18753 19090
spec 15 18682 2737
spec 19335 51 19336
refl 19331
law 19338
subst 19334 19330 19327 19337 19339
spec 18926 51 18927
subst 19326 19331 19328 19340 19341
subst 19326 19328 19156 19329 19342
s 18886
= 1 19325
+ 18886 0
s 19346
+ 18890 0
s 19348
= 19349 198
add0 18886
law 19351
refl 19347
law 19353
subst 19350 19346 18886 19352 19354
addS 18886 0
law 19356
subst 19326 19347 19344 19355 19357
refl 19324
law 19359
subst 19345 19324 19344 19358 19360
= 18688 198
= 18687 1
* 239 1
* 6721 5
= 19365 1
+ 55 18682
+ 940 1067
= 19368 19090
refl 19367
law 19370
subst 19369 55 1 9250 19371
spec 7129 1 19065
subst 19366 19367 18886 19372 19373
= 18687 64
refl 19318
law 19376
subst 19375 198 239 17954 19377
subst 19363 19364 18886 19374 19378
refl 19319
law 19380
subst 19362 19318 18886 19379 19381
subst 19323 19344 19324 19361 19382
subst 19323 19324 19156 19343 19383
refl 19320
law 19385
subst 19322 19319 19156 19384 19386
* 1 18688
= 18689 19388
s 198
= 12736 1
+ 239 51
+ 6721 51
= 19393 1
+ 51 17935
+ 51 924
= 19396 239
refl 19395
law 19398
subst 19397 17935 239 17937 19399
spec 6724 51 17931
subst 19394 19395 19155 19400 19401
s 239
= 1 19393
+ 239 0
s 19405
+ 6721 0
s 19407
= 19408 198
add0 239
law 19410
refl 19406
law 19412
subst 19409 19405 239 19411 19413
addS 239 0
law 19415
subst 19394 19406 19403 19414 19416
refl 19392
law 19418
subst 19404 19392 19403 19417 19419
= 12736 198
refl 19390
law 19422
subst 19421 198 239 17954 19423
subst 19391 19403 19392 19420 19424
subst 19391 19392 19155 19402 19425
* 19390 19319
refl 19427
law 19428
subst 19389 19390 19155 19426 19429
subst 18690 19320 19157 19387 19430
subst 18690 19157 18698 19317 19431
subst 18690 18698 18701 19154 19432
subst 18685 198 5 18686 19433
mp 18678 18679 19434
intro 19435
mp 18675 2737 19436
intro 19437
gen 19438
mp 201 18669 19439
intro 19440
dne 19441
intro 19442
gen 19443
mp 1075 18667 19444
intro 19445
imp 1055 89
all 19447
= 14426 17
imp 19449 89
all 19450
imp 19451 89
imp 19452 89
imp 1300 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
* 198 5
spec 381 19459 2737
spec 19458 17 19460
imp 1308 89
all 19462
imp 19463 89
spec 19462 1 2737
imp 14433 1308
* 1103 1
+ 19467 5
= 19468 748
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
imp 12228 19473
imp 19474 89
imp 19475 12237
all 19476
= 1048 1228
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
imp 964 19482
imp 19483 89
= 1228 966
imp 19485 89
all 19486
imp 19487 89
imp 19488 89
imp 964 19489
imp 19490 89
imp 19484 19491
all 19492
all 19493
spec 1059 117 2737
spec 19494 17 19495
spec 19477 5 19496
spec 19466 1 19497
mp 1055 19498 2737
mp 973 19465 19499
intro 19500
mp 19464 2737 19501
intro 19502
gen 19503
mp 19448 19461 19504
intro 19505
dne 19506
gen 19507
gen 19508
gen 19509
mp 1066 19446 19510
intro 19511
mp 1054 2737 14572
intro 19513
dne 19514
mp 964 2737 19515
mp 1052 2737 2737
intro 19517
intro 19518
mp 1054 2737 19519
intro 19520
dne 19521
spec 1182 1 2737
= 1 14585
subst 19524 1048 132 2737 14593
subst 10962 1048 966 14594 19525
mp 967 19523 19526
intro 19527
mp 1184 2737 19528
intro 19529
gen 19530
mp 1051 19522 19531
intro 19532
dne 19533
mp 970 19516 19534
intro 19535
intro 19536
gen 19537
gen 19538
gen 19539
gen 19540
mp 1060 19512 19541
intro 19542
= 8 364
imp 19544 89
all 19545
imp 19546 89
imp 19547 1032
imp 361 19548
all 19549
imp 19550 1036
imp 19551 89
imp 19552 89
imp 361 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 1044 19558
all 19559
imp 292 1032
imp 361 19561
all 19562
imp 19563 205
imp 19564 89
imp 19565 89
imp 361 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
ind 1044
= 59 173
imp 19573 89
all 19574
imp 19575 89
imp 292 19576
imp 361 19577
all 19578
imp 107 89
imp 19579 19580
imp 19581 89
imp 19582 89
imp 243 19583
imp 19584 89
spec 19569 198 2737
mp 243 2737 17877
= 239 0
imp 19588 89
all 19589
imp 19590 89
spec 186 0 2737
imp 113 361
imp 434 19593
all 19594
spec 130 51 2737
spec 19595 1 19596
spec 19594 0 19597
mp 361 19598 2737
mp 292 19599 2737
mp 19591 19592 19600
intro 19601
dne 19602
intro 19603
intro 19604
gen 19605
mp 19579 2737 19606
mp 107 19607 14408
intro 19608
mp 19582 19587 19609
intro 19610
mp 19585 19586 19611
intro 19612
mp 19571 19572 19613
= 8 451
imp 19615 89
all 19616
imp 19617 89
imp 19618 1032
imp 361 19619
all 19620
imp 1319 89
imp 19621 19622
imp 19623 89
imp 19624 89
imp 361 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
* 5 173
= 239 19631
imp 19632 89
all 19633
imp 19634 89
* 17 364
= 59 19636
imp 19637 89
all 19638
imp 19639 89
imp 19547 19640
imp 361 19641
all 19642
= 118 19631
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
imp 19643 19648
imp 19649 89
imp 19650 89
imp 19635 19651
imp 19652 89
spec 19628 19132 2737
= 239 173
imp 19655 89
all 19656
imp 19657 89
spec 1015 1 2737
spec 1014 6 19659
mp 361 19660 2737
spec 243 5 2737
mp 19658 19661 19662
mp 19635 2737 19663
= 1 173
imp 19665 89
= 70 153
imp 19667 89
all 19668
imp 19669 89
imp 808 19670
spec 1023 1 2737
spec 1022 5 19672
spec 19671 173 19673
imp 1090 1138
imp 361 19675
spec 19676 1 2737
mp 361 19677 2737
spec 236 17 17199
spec 214 173 17197
mp 19547 19680 2737
mp 19666 19681 2737
mp 368 19679 19682
mp 1028 19678 19683
mp 1032 19674 19684
mp 19640 2737 19685
intro 19686
= 64 19631
spec 19638 5 2737
= 8796 19636
subst 247 1 173 2737 2998
* 1 364
= 369 19692
spec 66 173 2737
spec 19693 5 19694
subst 19690 173 1 19691 19695
mp 19688 19689 19696
intro 19697
mp 19640 2737 19698
intro 19699
mp 19666 19687 19700
intro 19701
dne 19702
intro 19703
intro 19704
gen 19705
mp 19643 2737 19706
= 8 19631
imp 19708 89
all 19709
imp 19710 89
spec 13553 1 13554
spec 14936 19132 19712
mp 126 19713 2737
spec 575 1 2737
spec 574 6 19715
mp 19658 19716 19662
mp 19711 19714 19717
mp 19647 19707 19718
intro 19719
mp 19650 19664 19720
intro 19721
mp 19653 19654 19722
intro 19723
intro 19724
mp 126 2737 2737
intro 19726
intro 19727
mp 1037 2737 19728
intro 19729
dne 19730
mp 126 19725 19731
intro 19732
mp 1035 2737 2737
intro 19734
intro 19735
mp 1037 2737 19736
intro 19737
dne 19738
mp 1035 19733 19739
intro 19740
mp 1038 2737 2737
intro 19742
intro 19743
mp 1040 2737 19744
intro 19745
dne 19746
mp 1038 19741 19747
intro 19748
mp 1040 2737 13724
intro 19750
dne 19751
mp 361 19749 19752
intro 19753
mp 1041 19754 2737
mp 19630 2737 19755
intro 19756
gen 19757
mp 1043 2737 19758
intro 19759
dne 19760
intro 19761
gen 19762
mp 19560 19614 19763
gen 19764
mp 1046 19543 19765
intro 19766
= 336 412
imp 19768 89
all 19769
imp 19770 89
* 117 64
= 19772 69
spec 19769 64 2737
* 132 8698
= 19775 1
* 295 5
* 334 17
= 19778 8796
refl 19777
law 19780
subst 19779 295 17 2737 19781
= 1 19778
spec 8489 1 8490
spec 16264 5 19784
subst 19783 19777 19772 19785 19781
subst 19776 19777 69 19782 19786
mp 19773 19774 19787
intro 19788
mp 19771 2737 19789
intro 19790
gen 19791
mp 298 2737 19792
intro 19793
dne 19794
intro 19795
gen 19796
gen 19797
gen 19798
mp 1024 19767 19799
intro 19800
+ 17473 1
= 19802 69
imp 19803 89
all 19804
imp 19805 89
= 239 17473
imp 19807 89
all 19808
imp 19809 89
= 19802 5
imp 19811 89
all 19812
imp 19813 89
imp 19814 361
imp 19810 19815
spec 19595 17473 19596
spec 19816 59 19817
= 51 17473
= 51 1
imp 19820 361
spec 115 51 2737
spec 19821 17473 19822
= 1 17473
refl 17473
law 19825
subst 19824 17473 51 17488 19826
mp 19819 19823 19827
mp 19810 19818 19828
= 19802 153
imp 19830 89
all 19831
imp 19832 89
imp 361 19833
imp 407 19834
= 14994 334
imp 19836 89
all 19837
imp 19838 89
imp 113 19839
imp 1086 19840
all 19841
spec 15009 5 15010
spec 19842 51 19843
spec 19835 1 19844
mp 434 19845 2737
mp 361 19846 2737
mp 19806 19829 19847
intro 19848
intro 19849
gen 19850
gen 19851
mp 1016 19801 19852
intro 19853
= 51 947
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
imp 945 19859
imp 19860 89
= 51 966
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
imp 964 19866
imp 19867 89
= 51 985
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
imp 983 19873
imp 19874 89
imp 19868 19875
imp 958 19876
all 19877
all 19878
imp 19861 89
imp 19879 19880
imp 19881 89
imp 19882 89
imp 19861 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
spec 1006 51 2737
s 17473
= 939 19890
imp 19891 89
all 19892
imp 19893 89
* 1 19890
+ 19895 51
= 51 19896
imp 19897 89
all 19898
imp 19899 89
imp 19900 89
imp 19894 19901
imp 19902 89
* 173 51
s 19904
= 7 19905
imp 19906 89
all 19907
imp 19908 89
* 1 19905
+ 19910 5
= 51 19911
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
imp 19909 19916
imp 19917 89
* 977 51
s 19919
= 976 19920
imp 19921 89
all 19922
imp 19923 89
* 1 19920
+ 19925 974
= 51 19926
imp 19927 89
all 19928
imp 19929 89
imp 19930 89
imp 19924 19931
imp 19932 89
imp 19918 19933
imp 958 19934
all 19935
all 19936
imp 19903 89
imp 19937 19938
imp 19939 89
imp 19940 89
imp 19903 19941
imp 19942 89
spec 19886 51 2737
+ 245 0
= 19945 19890
spec 19892 0 2737
= 19945 1
+ 51 51
= 1 19890
= 19890 1
= 1 19949
= 19949 1
+ 51 0
s 19954
= 19955 198
refl 19955
law 19957
subst 19956 19954 51 5412 19958
addS 51 0
law 19960
subst 19953 19955 245 19959 19961
refl 19949
law 19963
subst 19952 19949 245 19962 19964
= 19890 198
refl 19890
law 19967
subst 19966 17473 51 17488 19968
subst 19951 245 19949 19965 19969
subst 19950 19890 19949 19970 19968
+ 19949 0
add0 19949
law 19973
= 19945 17940
refl 19945
law 19976
subst 19975 245 19949 19965 19977
subst 19948 19972 19949 19974 19978
subst 19948 19949 19890 19971 19979
mp 19946 19947 19980
intro 19981
mp 19894 2737 19982
* 0 19890
+ 19984 51
= 51 19985
spec 19898 0 2737
= 1 19985
= 19985 1
+ 0 51
spec 3 51 2737
= 19985 17935
= 19984 1
* 0 19949
spec 49 19949 2737
= 19984 48
refl 19984
law 19997
subst 19996 19890 19949 19970 19998
subst 19993 19994 0 19995 19999
refl 19985
law 20001
subst 19992 19984 0 20000 20002
subst 19989 19990 51 19991 20003
subst 19988 19985 51 20004 20002
mp 19986 19987 20005
intro 20006
mp 19900 19983 20007
intro 20008
mp 19903 2737 20009
mp 19937 2737 13814
mp 19903 20011 20009
intro 20012
mp 19940 20010 20013
intro 20014
mp 19943 19944 20015
intro 20016
mp 19888 19889 20017
intro 20018
mp 1008 19854 20019
intro 20020
imp 209 89
spec 449 1 2737
spec 448 5 20023
mp 20022 20024 2737
mp 191 2737 20025
intro 20026
dne 20027
intro 20028
gen 20029
gen 20030
mp 938 20021 20031
intro 20032
imp 279 866
imp 866 279
imp 20035 89
imp 20034 20036
imp 20037 89
imp 928 20038
imp 20038 928
imp 20040 89
imp 20039 20041
spec 922 1 2737
spec 921 51 20043
mp 20039 2737 2737
intro 20045
intro 20046
mp 20042 20044 20047
intro 20048
dne 20049
mp 928 20050 2737
mp 20034 2737 2737
intro 20052
intro 20053
mp 20037 20051 20054
intro 20055
dne 20056
mp 279 20057 2737
mp 866 2737 20058
intro 20059
intro 20060
mp 929 2737 20061
mp 20040 2737 2737
intro 20063
intro 20064
mp 20042 20044 20065
intro 20066
dne 20067
mp 279 2737 2737
intro 20069
dne 20070
intro 20071
mp 20034 2737 20072
mp 866 2737 2737
intro 20074
dne 20075
intro 20076
mp 20035 20073 20077
intro 20078
mp 20038 20068 20079
intro 20080
mp 930 20062 20081
intro 20082
gen 20083
mp 934 20033 20084
intro 20085
+ 132 868
= 20087 870
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
all 20092
imp 20093 89
= 117 275
imp 20095 89
all 20096
imp 20097 89
imp 20098 279
imp 279 20098
imp 20100 89
imp 20099 20101
imp 20102 89
imp 20094 20103
imp 20103 20094
imp 20105 89
imp 20104 20106
imp 20107 89
spec 892 5 2737
spec 20108 1 20109
mp 887 2737 2737
intro 20111
intro 20112
mp 890 20110 20113
intro 20114
dne 20115
+ 616 868
+ 17 17
+ 20118 257
= 20117 20119
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
+ 138 868
+ 616 257
= 20127 20128
imp 20129 89
all 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
+ 117 257
= 20087 20136
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
imp 20135 20143
+ 13255 868
= 20145 20128
imp 20146 89
all 20147
imp 20148 89
imp 20149 89
all 20150
imp 20151 89
+ 453 868
= 20153 20136
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
imp 20152 20160
all 20161
all 20144
all 20163
spec 906 245 2737
spec 20164 5 20165
spec 20162 1 20166
spec 20144 1 20167
+ 0 868
= 20169 20119
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
+ 0 257
= 20117 20177
imp 20178 89
all 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
+ 2297 868
= 20185 20177
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
all 20190
imp 20191 89
= 20169 870
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
= 20185 870
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 20199 20206
imp 20192 20207
+ 2256 868
= 20209 20136
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
all 20214
imp 20215 89
= 20209 870
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 877 20223
imp 20216 20224
all 20225
imp 877 20094
imp 20143 20227
all 20228
all 20229
spec 683 245 2737
spec 20230 8 20231
spec 20226 0 20232
spec 20208 275 20233
= 257 18
imp 20235 89
all 20236
imp 20237 89
+ 17 868
= 20239 20177
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
all 20244
imp 20245 89
imp 283 20246
spec 614 245 2737
spec 20247 8 20248
imp 916 20238
imp 20238 916
imp 20251 89
imp 20250 20252
spec 288 8 2737
mp 20250 2737 2737
intro 20255
intro 20256
mp 20253 20254 20257
intro 20258
dne 20259
mp 916 20260 2737
mp 20238 20249 20261
mp 20184 20234 20262
+ 20118 868
= 20264 20177
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
+ 117 117
+ 20272 868
= 20273 870
imp 20274 89
all 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
+ 20272 257
= 20239 20281
imp 20282 89
all 20283
imp 20284 89
imp 20285 89
all 20286
imp 20287 89
imp 20280 20288
= 20239 20136
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
all 20294
imp 20295 89
imp 877 20296
all 20297
spec 356 245 2737
spec 20298 275 20299
spec 20289 0 20300
+ 5 5
= 257 20302
imp 20303 89
all 20304
imp 20305 89
spec 20247 275 20248
= 20302 275
imp 20308 89
all 20309
imp 20310 89
imp 20311 20306
imp 20306 20311
imp 20313 89
imp 20312 20314
spec 288 275 2737
mp 20312 2737 2737
intro 20317
intro 20318
mp 20315 20316 20319
intro 20320
dne 20321
= 275 275
spec 20309 1 2737
refl 275
law 20325
mp 20323 20324 20326
intro 20327
mp 20311 20322 20328
mp 20306 20307 20329
mp 20271 20301 20330
mp 20176 20263 20331
mp 20126 20168 20332
mp 877 20116 20333
intro 20334
mp 917 2737 20335
mp 20251 2737 2737
intro 20337
intro 20338
mp 20253 20254 20339
intro 20340
dne 20341
imp 20246 283
spec 332 245 2737
spec 20343 8 20344
= 20185 20281
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
imp 20280 20206
imp 20352 20353
spec 20226 275 20232
spec 20354 0 20355
imp 20143 20135
imp 20160 20152
all 20358
all 20357
all 20360
spec 911 245 2737
spec 20361 5 20362
spec 20359 1 20363
spec 20357 1 20364
mp 888 2737 2737
intro 20366
intro 20367
mp 890 20110 20368
intro 20369
dne 20370
mp 886 20371 2737
mp 877 20365 20372
mp 20126 20356 20373
mp 20271 20374 20330
mp 20184 20345 20375
mp 20238 20342 20376
intro 20377
mp 918 20336 20378
intro 20379
gen 20380
gen 20381
mp 923 20086 20382
intro 20383
+ 1779 749
+ 2297 751
= 20385 20386
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
+ 4491 8506
+ 2256 7085
= 20394 20395
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
+ 1779 7074
= 20403 20386
imp 20404 89
all 20405
imp 20406 89
spec 20400 5 2737
spec 20405 1 2737
= 20403 1
+ 594 17
+ 453 7074
+ 20412 117
= 20413 1
+ 595 17
+ 132 749
+ 20416 117
= 20417 1
+ 8553 584
+ 2297 749
= 1 20420
= 20420 1
+ 584 8553
+ 9289 8555
= 20424 1
+ 17 15757
+ 117 15328
+ 8555 118
= 20427 20428
spec 16095 8553 16096
spec 20429 117 20430
+ 17 15817
+ 117 15819
= 20433 118
refl 20432
law 20435
subst 20434 15817 15757 15824 20436
+ 9289 1
+ 117 133
= 20438 20439
spec 7206 117 7207
spec 20440 8553 20441
subst 20425 20432 20426 20437 20442
subst 20425 20426 20419 20431 20443
+ 9289 749
= 20445 20438
refl 586
law 20447
subst 20446 585 8553 8566 20448
= 20420 9248
spec 15822 17 15823
refl 895
law 20452
subst 20450 616 584 20451 20453
subst 20422 586 20423 20449 20454
subst 20422 20423 20419 20444 20455
subst 20421 895 20419 20456 20453
+ 15757 17
+ 15761 117
= 20459 1
+ 8553 616
+ 8555 2297
= 20462 15328
refl 20461
law 20464
subst 20463 616 584 20451 20465
+ 15761 1
+ 8555 133
= 20467 20468
spec 15371 117 15372
spec 20469 17 20470
subst 20460 20461 20419 20466 20471
= 20417 13560
= 20416 1
= 20416 133
refl 595
law 20476
subst 20475 585 8553 8566 20477
subst 20474 15817 15757 15824 20478
refl 20415
law 20480
subst 20473 595 15757 20479 20481
subst 20418 20458 20419 20472 20482
subst 20418 20419 895 20457 20483
= 20413 13560
refl 20411
law 20486
subst 20485 594 595 2737 20487
subst 20414 20415 895 20484 20488
+ 8520 581
= 1 20413
+ 8520 132
+ 20492 17
+ 7041 453
+ 20494 117
= 20495 1
+ 8520 138
+ 7041 1779
= 20498 15337
spec 9693 17 9694
refl 20497
law 20501
subst 20499 138 581 20500 20502
+ 20494 1
+ 7041 2990
= 20504 20505
spec 15856 132 15857
spec 20506 17 20507
subst 20496 20497 20490 20503 20508
= 20412 1
+ 132 8520
spec 9693 8520 9694
= 20412 2990
refl 594
law 20514
subst 20513 582 8520 8536 20515
subst 20510 20511 20492 20512 20516
subst 20485 594 20492 20517 20487
subst 20414 20493 20490 20509 20518
subst 20491 20411 20490 20519 20487
+ 581 8520
+ 117 453
+ 20522 7041
= 20523 1
+ 17 20492
+ 117 15337
+ 7041 118
= 20526 20527
spec 16095 8520 16096
spec 20528 132 20529
+ 17 20511
+ 453 7041
+ 117 20532
= 20533 118
refl 20531
law 20535
subst 20534 20511 20492 20512 20536
+ 20522 1
+ 117 2990
= 20538 20539
spec 7206 132 7207
spec 20540 8520 20541
subst 20524 20531 20525 20537 20542
subst 20524 20525 20490 20530 20543
+ 20522 7074
= 20545 20538
refl 583
law 20547
subst 20546 582 8520 8536 20548
+ 1 7074
= 20403 20550
refl 894
law 20552
subst 20551 138 581 20500 20553
subst 20410 583 20521 20549 20554
subst 20410 20521 20490 20544 20555
subst 20410 20490 20411 20520 20556
subst 20410 20411 895 20489 20557
mp 896 20409 20558
intro 20559
mp 20407 20408 20560
intro 20561
mp 20402 2737 20562
intro 20563
gen 20564
mp 598 2737 20565
intro 20566
dne 20567
mp 20393 2737 20568
intro 20569
gen 20570
mp 601 2737 20571
intro 20572
dne 20573
intro 20574
gen 20575
gen 20576
gen 20577
gen 20578
mp 912 20384 20579
intro 20580
+ 748 8506
+ 453 7085
= 20582 20583
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
= 20412 752
imp 20591 89
all 20592
imp 20593 89
spec 20588 5 2737
spec 20592 1 2737
+ 17 594
+ 17 595
= 20597 20598
+ 1 20412
+ 1 20416
= 20600 20601
= 20412 20416
imp 20602 20603
+ 748 7077
+ 1 20605
= 20606 13
= 20605 5
imp 20607 20608
all 20609
spec 46 594 2737
spec 20610 595 20611
spec 20604 17 20612
+ 117 20412
= 20614 1
+ 117 20416
= 1 20616
= 20616 1
= 20616 118
refl 20598
law 20620
subst 20619 595 15757 20479 20621
subst 20618 20426 20419 20431 20622
subst 20617 20598 20419 20623 20621
subst 20422 20419 20598 20624 20456
subst 20410 895 20598 20625 2737
= 1 20403
subst 20627 894 20490 20556 20553
= 20614 118
refl 20597
law 20630
subst 20629 594 20492 20517 20631
subst 20615 20525 20490 20530 20632
subst 20615 20490 894 20628 20633
subst 20615 894 20598 20626 20634
mp 20599 20613 20635
mp 596 20596 20636
intro 20637
mp 20594 20595 20638
intro 20639
mp 20590 2737 20640
intro 20641
gen 20642
mp 898 2737 20643
intro 20644
dne 20645
mp 759 2737 20646
intro 20647
gen 20648
mp 901 2737 20649
intro 20650
dne 20651
intro 20652
gen 20653
gen 20654
gen 20655
gen 20656
mp 907 20581 20657
intro 20658
spec 288 1 2737
mp 285 2737 2737
intro 20661
intro 20662
mp 287 20660 20663
intro 20664
dne 20665
spec 20343 1 20344
= 869 20177
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
all 20672
imp 20673 89
+ 132 257
= 869 20675
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20094 877
imp 20682 20683
spec 20230 1 20231
spec 20229 5 20685
spec 20684 0 20686
= 20239 20675
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
imp 20094 20694
spec 20298 5 20299
spec 20695 1 20696
mp 877 20697 2737
mp 20296 20687 20698
= 257 17
imp 20700 89
all 20701
imp 20702 89
spec 20247 5 20248
imp 881 20703
imp 20703 881
imp 20706 89
imp 20705 20707
spec 288 5 2737
mp 20705 2737 2737
intro 20710
intro 20711
mp 20708 20709 20712
intro 20713
dne 20714
mp 881 20715 2737
mp 20703 20704 20716
mp 20674 20699 20717
mp 20246 20667 20718
mp 283 20666 20719
intro 20720
mp 882 2737 20721
mp 20706 2737 2737
intro 20723
intro 20724
mp 20708 20709 20725
intro 20726
dne 20727
spec 20343 5 20344
= 20153 870
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 877 20736
imp 20160 20737
all 20738
spec 20230 5 20231
spec 20739 1 20740
spec 20228 0 20741
spec 20298 1 20299
spec 20297 5 20743
mp 20296 20744 20698
mp 877 20742 20745
spec 20247 1 20248
mp 284 2737 2737
intro 20748
intro 20749
mp 287 20660 20750
intro 20751
dne 20752
mp 279 20753 2737
mp 283 20747 20754
mp 20246 20746 20755
mp 20674 20729 20756
mp 20703 20728 20757
intro 20758
mp 883 20722 20759
intro 20760
intro 20761
mp 887 2737 20762
imp 881 89
+ 51 868
= 20765 870
imp 20766 89
all 20767
imp 20768 89
imp 20769 89
all 20770
imp 20771 89
+ 51 257
= 869 20773
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
= 20087 20773
imp 20781 89
all 20782
imp 20783 89
imp 20784 89
all 20785
imp 20786 89
imp 20772 20094
imp 20787 20788
spec 20739 51 20740
spec 20789 1 20790
imp 246 534
= 258 117
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
imp 256 20797
imp 20798 89
imp 252 20799
imp 20800 89
imp 20792 20801
imp 20802 89
imp 20803 89
all 20804
imp 838 89
all 20806
imp 20807 89
spec 568 5 2737
spec 20808 245 20809
imp 246 507
= 258 132
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
imp 256 20816
imp 20817 89
imp 252 20818
imp 20819 89
imp 20811 20820
imp 20821 89
imp 20822 270
imp 20098 89
all 20823
imp 20824 20825
imp 20825 20824
imp 20827 89
imp 20826 20828
spec 861 17 2737
mp 20826 2737 2737
intro 20831
intro 20832
mp 20829 20830 20833
intro 20834
dne 20835
mp 20824 20836 2737
spec 20823 1 20837
mp 20803 20838 2737
spec 20297 17 20743
+ 453 257
= 20239 20841
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
imp 20822 20848
imp 402 2992
= 536 453
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
imp 447 20855
imp 20856 89
imp 434 20857
imp 20858 89
imp 20850 20859
imp 20860 89
+ 748 295
= 318 20862
imp 20863 89
all 20864
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
imp 20861 20869
all 20870
spec 558 17 2737
spec 20871 245 20872
spec 20849 1 20873
mp 20803 20874 2737
mp 20694 20840 20875
subst 20736 1 51 20839 20876
mp 20787 2737 20877
intro 20878
gen 20879
mp 20805 20810 20880
intro 20881
dne 20882
mp 20780 20791 20883
= 20239 20773
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
all 20889
imp 20890 89
spec 20297 51 20743
imp 269 89
all 20893
spec 568 1 2737
spec 567 245 20895
imp 20803 270
all 20897
imp 20764 20898
imp 20898 20764
imp 20900 89
imp 20899 20901
spec 861 5 2737
mp 20899 2737 2737
intro 20904
intro 20905
mp 20902 20903 20906
intro 20907
dne 20908
imp 20098 881
imp 881 20098
imp 20911 89
imp 20910 20912
mp 20911 2737 2737
intro 20914
intro 20915
mp 20913 2737 20916
intro 20917
dne 20918
mp 881 20919 2737
mp 20098 2737 20920
intro 20921
mp 20764 20909 20922
spec 20897 1 20923
mp 269 20924 2737
imp 20803 20694
+ 453 295
= 318 20927
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 838 20934
all 20935
spec 558 5 2737
spec 20936 245 20937
spec 20926 1 20938
mp 269 20939 2737
mp 20296 20744 20940
subst 20094 1 51 20925 20941
mp 20780 2737 20942
intro 20943
gen 20944
mp 20894 20896 20945
intro 20946
dne 20947
mp 20891 20892 20948
mp 20772 20884 20949
mp 877 2737 20950
intro 20951
= 20087 20177
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
all 20957
imp 20958 89
imp 20199 20094
imp 20959 20960
spec 20739 0 20740
spec 20961 1 20962
mp 20674 20963 20717
spec 20297 0 20743
mp 882 2737 2737
intro 20966
intro 20967
mp 885 2737 20968
intro 20969
dne 20970
mp 881 20971 2737
mp 279 20753 20972
mp 283 20747 20973
mp 20246 20965 20974
mp 20199 20964 20975
mp 877 2737 20976
intro 20977
mp 20764 20952 20978
intro 20979
dne 20980
intro 20981
mp 888 20763 20982
intro 20983
gen 20984
gen 20985
mp 893 20659 20986
intro 20987
imp 246 270
= 258 51
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
imp 256 20994
imp 20995 89
imp 252 20996
imp 20997 89
imp 20989 20998
imp 20999 89
imp 21000 270
all 21001
imp 867 21002
imp 21002 867
imp 21004 89
imp 21003 21005
spec 861 51 2737
mp 21004 2737 2737
intro 21008
intro 21009
mp 21006 21007 21010
intro 21011
dne 21012
= 939 245
imp 21014 89
all 21015
imp 21016 89
= 20765 20773
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
+ 51 69
+ 51 70
= 21025 21026
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
= 939 5
imp 21034 89
all 21035
imp 21036 89
imp 402 270
= 536 51
imp 21039 89
all 21040
imp 21041 89
imp 21042 89
imp 447 21043
imp 21044 89
imp 434 21045
imp 21046 89
imp 21038 21047
imp 21048 89
imp 21049 270
all 21050
imp 21037 21051
imp 21033 21052
= 21025 819
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
all 21058
imp 21059 89
imp 21049 534
all 21061
imp 191 21062
imp 21060 21063
all 21064
spec 844 51 2737
spec 21065 51 21066
spec 21053 245 21067
= 20239 870
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
spec 693 245 2737
spec 21075 51 21076
mp 21024 21068 21077
= 19945 245
spec 21015 0 2737
= 1 245
refl 245
law 21082
subst 21081 245 19949 19965 21083
subst 19948 19949 245 21084 19979
mp 21079 21080 21085
intro 21086
mp 21017 21078 21087
mp 21002 21013 21088
mp 867 20988 21089
intro 21090
imp 20803 271
spec 273 5 2737
spec 21092 1 21093
mp 269 21094 2737
imp 196 20703
imp 20703 196
imp 21097 89
imp 21096 21098
= 257 117
imp 21100 89
all 21101
imp 21102 89
imp 196 21103
imp 21103 196
imp 21105 89
imp 21104 21106
imp 21107 89
imp 20803 21108
= 70 132
imp 21110 89
all 21111
imp 21112 89
imp 196 21113
imp 21113 196
imp 21115 89
imp 21114 21116
imp 21117 89
imp 838 21118
all 21119
spec 816 5 2737
spec 21120 245 21121
spec 21109 1 21122
mp 269 21123 2737
mp 21096 2737 2737
intro 21125
intro 21126
mp 21099 21124 21127
intro 21128
dne 21129
mp 196 21130 2737
mp 20703 20728 21131
mp 881 2737 21132
intro 21133
mp 197 21095 21134
intro 21135
gen 21136
intro 21137
mp 857 2737 21138
= 0 51
imp 5361 89
all 21141
imp 21142 89
spec 10093 51 10094
mp 21143 21144 11459
spec 20897 1 2737
mp 269 21146 2737
imp 20803 196
all 21148
imp 881 21149
imp 21149 881
imp 21151 89
imp 21150 21152
spec 852 5 2737
mp 21150 2737 2737
intro 21155
intro 21156
mp 21153 21154 21157
intro 21158
dne 21159
mp 881 21160 2737
spec 21148 1 21161
mp 269 21162 2737
subst 247 1 0 21163 2998
subst 10091 1 51 21147 21164
mp 21140 21145 21165
mp 89 2737 21166
intro 21167
gen 21168
mp 20894 20896 21169
intro 21170
dne 21171
intro 21172
intro 21173
mp 858 21139 21174
intro 21175
gen 21176
mp 862 21091 21177
intro 21178
+ 117 69
+ 0 70
= 21180 21181
imp 21182 89
all 21183
imp 21184 89
imp 21185 89
all 21186
imp 21187 89
imp 547 196
all 21189
imp 361 21190
imp 21188 21191
spec 844 1 2737
spec 843 0 21193
spec 21192 245 21194
mp 20246 21195 20755
= 19949 245
spec 250 51 2737
mp 21197 21198 21084
intro 21199
mp 252 21196 21200
intro 21201
mp 848 2737 21202
spec 21148 1 2737
mp 269 21204 2737
subst 20094 1 0 21205 20941
mp 20674 2737 21206
intro 21207
gen 21208
mp 20894 20896 21209
intro 21210
dne 21211
mp 20246 20667 21212
mp 283 20666 21213
intro 21214
mp 849 21203 21215
intro 21216
gen 21217
mp 853 21179 21218
intro 21219
imp 411 109
imp 13746 21221
imp 671 21222
all 21223
spec 661 5 2737
spec 21224 1 21225
spec 659 17 21226
+ 453 153
= 21228 548
imp 21229 89
all 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
+ 748 336
= 335 21236
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
+ 748 334
= 21244 337
imp 21245 89
all 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 21251 344
imp 21243 21252
+ 117 751
= 20416 21254
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
+ 117 749
+ 17 751
= 21262 21263
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
= 20416 21263
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
all 21275
imp 21276 89
imp 21270 21277
imp 21261 21278
all 21279
all 21280
spec 683 5 2737
spec 21281 1 21282
spec 681 117 21283
spec 21253 17 21284
imp 401 2992
= 509 453
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
imp 386 21291
imp 21292 89
imp 407 21293
imp 21294 89
imp 21286 21295
imp 21296 89
= 345 21236
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 21297 21304
imp 402 2929
= 536 748
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
imp 447 21311
imp 21312 89
imp 434 21313
imp 21314 89
imp 21306 21315
imp 21316 89
+ 1228 295
= 318 21318
imp 21319 89
all 21320
imp 21321 89
imp 21322 89
all 21323
imp 21324 89
imp 21317 21325
all 21326
spec 558 117 2737
spec 21327 5 21328
spec 21305 1 21329
mp 838 21330 2737
mp 20934 21285 21331
mp 21235 21332 2737
mp 555 21227 21333
mp 835 2737 2737
intro 21335
intro 21336
mp 837 2737 21337
intro 21338
dne 21339
imp 4700 361
imp 11483 21341
spec 19595 173 19596
spec 21342 5 21343
= 2 117
imp 21345 89
all 21346
imp 21347 89
imp 102 243
spec 180 0 2737
spec 21349 17 21350
spec 102 17 2737
mp 21348 21351 21352
mp 11479 21344 21353
mp 1869 21354 2737
mp 434 21340 21355
mp 447 2737 2737
intro 21357
intro 21358
mp 833 21356 21359
intro 21360
dne 21361
mp 447 21334 21362
mp 1869 21363 2737
intro 21364
gen 21365
intro 21366
intro 21367
gen 21368
gen 21369
gen 21370
mp 845 21220 21371
intro 21372
+ 132 153
= 21374 319
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
+ 0 336
= 345 21382
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 21389 307
spec 332 5 2737
spec 21390 17 21391
+ 453 334
= 21393 337
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
+ 17 582
= 21401 595
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
all 21406
imp 21407 89
imp 671 21408
all 21409
spec 356 5 2737
spec 21410 1 21411
spec 354 17 21412
+ 453 336
= 345 21414
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 520 21421
spec 20871 5 20872
spec 21422 1 21423
mp 547 21424 2737
mp 555 21413 21425
subst 21400 1 0 2737 21426
mp 21381 21392 21427
intro 21428
mp 809 2737 21429
imp 401 196
= 509 0
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
imp 386 21436
imp 21437 89
imp 407 21438
imp 21439 89
imp 21431 21440
imp 21441 89
imp 21442 89
all 21443
imp 801 89
all 21445
imp 21446 89
spec 568 0 2737
spec 21447 5 21448
imp 2727 196
+ 336 5
= 21451 0
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 411 21456
imp 21457 89
imp 1086 21458
imp 21459 89
imp 21450 21460
imp 21461 89
imp 21462 196
spec 803 17 2737
spec 21463 1 21464
mp 21442 21465 2737
= 21393 21382
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
imp 21473 109
imp 109 21473
imp 21475 89
imp 21474 21476
= 17 132
imp 2727 21478
+ 336 117
= 21480 453
imp 21481 89
all 21482
imp 21483 89
imp 21484 89
imp 2456 21485
imp 21486 89
imp 1086 21487
imp 21488 89
imp 21479 21489
imp 21490 89
+ 748 582
+ 0 585
= 21492 21493
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
imp 21500 495
imp 495 21500
imp 21502 89
imp 21501 21503
imp 21504 89
imp 21462 21505
imp 21491 21506
imp 712 14088
= 723 748
imp 21509 89
all 21510
imp 21511 89
imp 21512 89
imp 722 21513
imp 21514 89
imp 718 21515
imp 21516 89
imp 21508 21517
imp 21518 89
imp 712 196
= 736 0
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
imp 488 21525
imp 21526 89
imp 718 21527
imp 21528 89
imp 21520 21529
imp 21530 89
+ 1228 749
+ 0 751
= 21532 21533
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
all 21538
imp 21539 89
imp 21540 109
imp 109 21540
imp 21542 89
imp 21541 21543
imp 21544 89
imp 21531 21545
imp 21519 21546
all 21547
= 5 748
imp 7313 21549
+ 751 17
= 21551 1228
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
imp 1366 21556
imp 21557 89
imp 13933 21558
imp 21559 89
imp 21550 21560
imp 21561 89
imp 7313 534
+ 751 5
= 21564 117
imp 21565 89
all 21566
imp 21567 89
imp 21568 89
imp 15205 21569
imp 21570 89
imp 13933 21571
imp 21572 89
imp 21563 21573
imp 21574 89
+ 1373 8506
+ 132 7085
= 21576 21577
imp 21578 89
all 21579
imp 21580 89
imp 21581 89
all 21582
imp 21583 89
imp 21584 109
imp 109 21584
imp 21586 89
imp 21585 21587
imp 21588 89
imp 21575 21589
imp 21562 21590
all 21591
all 21592
imp 7378 713
+ 7085 17
= 21595 132
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
imp 1551 21600
imp 21601 89
imp 17044 21602
imp 21603 89
imp 21594 21604
imp 21605 89
imp 7378 534
= 7 1228
imp 21608 89
all 21609
imp 21610 89
+ 7085 5
= 21612 117
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
imp 21611 21617
imp 21618 89
imp 17044 21619
imp 21620 89
imp 21607 21621
imp 21622 89
+ 453 8966
+ 132 9081
= 21624 21625
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
imp 21632 109
imp 109 21632
imp 21634 89
imp 21633 21635
imp 21636 89
imp 21623 21637
imp 21606 21638
all 21639
all 21640
all 21641
spec 770 17 2737
spec 21642 117 21643
spec 21593 0 21644
spec 21548 5 21645
spec 21507 1 21646
mp 784 21647 2737
mp 21442 21648 2737
mp 21474 2737 2737
intro 21650
intro 21651
mp 21477 21649 21652
intro 21653
dne 21654
= 295 132
imp 21656 89
all 21657
imp 21658 89
= 336 5
imp 21660 89
all 21661
imp 21662 89
= 21401 21493
imp 21664 89
all 21665
imp 21666 89
imp 21667 89
all 21668
imp 21669 89
imp 21663 21670
spec 614 17 2737
spec 21671 117 21672
mp 21659 21673 2737
mp 21473 21655 21674
subst 495 1 0 21466 21675
mp 402 2737 21676
intro 21677
gen 21678
mp 21444 21449 21679
intro 21680
dne 21681
intro 21682
mp 810 21430 21683
intro 21684
intro 21685
gen 21686
gen 21687
gen 21688
mp 817 21373 21689
intro 21690
imp 402 2388
+ 70 0
= 21693 0
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
imp 434 21698
imp 21699 89
imp 434 21700
imp 21701 89
imp 21692 21702
imp 21703 89
= 773 0
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
imp 656 21709
imp 21710 89
imp 407 21711
imp 21712 89
imp 403 21713
imp 21714 89
imp 21442 109
imp 21715 21716
imp 2727 402
+ 336 17
= 21719 0
imp 21720 89
all 21721
imp 21722 89
imp 21723 89
imp 13746 21724
imp 21725 89
imp 1086 21726
imp 21727 89
imp 21718 21728
imp 21729 89
imp 21462 109
imp 21730 21731
all 21732
all 21717
all 21734
spec 789 0 2737
spec 21735 5 21736
spec 21733 1 21737
spec 21717 0 21738
mp 801 21739 2737
mp 21692 2737 5571
mp 434 2737 2737
* 5 0
+ 21743 0
= 21744 0
spec 21695 0 2737
* 17 0
+ 21747 0
= 21748 1
= 21748 17940
mul0 5
law 21751
refl 21744
law 21753
subst 21750 21743 0 21752 21754
subst 21749 4057 0 4060 21755
mp 21745 21746 21756
intro 21757
mp 21697 21742 21758
intro 21759
intro 21760
mp 21701 21741 21761
intro 21762
mp 21704 21740 21763
intro 21764
gen 21765
gen 21766
mp 804 21691 21767
intro 21768
imp 401 89
imp 2456 775
imp 21771 89
= 21719 453
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
imp 13746 21777
imp 21778 89
imp 478 21774
imp 21780 89
imp 109 4693
+ 334 117
= 21783 453
imp 21784 89
imp 2151 21785
imp 21786 89
+ 7073 132
= 21788 748
imp 21789 89
imp 4466 21790
imp 21791 89
+ 582 1
= 21793 748
imp 21794 89
imp 15205 21795
imp 21796 89
imp 10144 89
imp 37 21798
imp 21799 89
imp 21797 21800
imp 21792 21801
+ 7076 453
= 21803 1228
imp 21804 89
imp 2748 21805
imp 21806 89
+ 749 1
= 21808 1228
imp 21809 89
imp 21611 21810
imp 21811 89
imp 10962 89
imp 494 21813
imp 21814 89
imp 21812 21815
imp 21807 21816
all 21817
+ 8722 17
= 21819 1373
imp 21820 89
imp 4616 21821
imp 21822 89
= 7 1373
imp 21824 89
all 21825
imp 21826 89
+ 8506 1
= 21828 1373
imp 21829 89
imp 21827 21830
imp 21831 89
= 132 5
imp 21833 496
imp 21834 89
imp 21832 21835
imp 21823 21836
all 21837
all 21838
* 1373 117
+ 21840 17
= 21841 1406
imp 21842 89
imp 12499 21843
imp 21844 89
= 7 1406
imp 21846 89
all 21847
imp 21848 89
+ 8966 1
= 21850 1406
imp 21851 89
imp 21849 21852
imp 21853 89
imp 21854 498
imp 21845 21855
all 21856
all 21857
all 21858
= 480 1638
imp 21860 89
imp 478 21861
imp 21862 89
= 489 1638
imp 21864 89
imp 488 21865
imp 21866 89
imp 21867 498
imp 21863 21868
all 21869
all 21870
all 21871
all 21872
spec 505 453 2737
spec 21873 132 21874
spec 21859 5 21875
spec 21839 117 21876
spec 21818 1 21877
spec 21802 17 21878
mp 21787 21879 2737
mp 21781 21880 2737
mp 4692 2737 2737
intro 21882
intro 21883
mp 21782 21881 21884
intro 21885
dne 21886
intro 21887
mp 478 2737 2737
mp 21773 21889 2737
intro 21890
mp 21781 21888 21891
mp 4692 2737 21892
intro 21893
gen 21894
mp 21775 2737 21895
intro 21896
dne 21897
intro 21898
mp 21776 2737 2737
intro 21900
intro 21901
mp 21778 2737 21902
intro 21903
dne 21904
mp 21776 21899 21905
intro 21906
mp 13746 2737 2737
intro 21908
intro 21909
mp 21778 2737 21910
intro 21911
dne 21912
mp 13746 21907 21913
intro 21914
= 5 132
imp 2727 21916
imp 1086 21779
imp 21918 89
imp 21917 21919
mp 21918 2737 2737
intro 21921
intro 21922
mp 21920 2737 21923
intro 21924
dne 21925
= 0 117
imp 21927 89
= 2 132
imp 21929 89
all 21930
imp 21931 89
imp 10092 361
imp 102 21933
spec 215 0 2737
spec 21934 117 21935
spec 102 117 2737
mp 21932 21936 21937
subst 196 0 117 2737 5570
mp 2727 2737 21939
intro 21940
mp 21928 21938 21941
mp 1086 21926 21942
mp 21779 21915 21943
intro 21944
mp 2456 2737 2737
mp 774 21946 2737
intro 21947
mp 21772 21945 21948
mp 37 2737 21949
intro 21950
gen 21951
mp 776 2737 21952
intro 21953
dne 21954
intro 21955
mp 777 2737 2737
intro 21957
intro 21958
mp 779 2737 21959
intro 21960
dne 21961
mp 777 21956 21962
intro 21963
mp 656 2737 2737
intro 21965
intro 21966
mp 779 2737 21967
intro 21968
dne 21969
mp 656 21964 21970
intro 21971
mp 781 2737 2737
intro 21973
intro 21974
mp 783 2737 21975
intro 21976
dne 21977
= 0 17
imp 21979 89
spec 21934 17 21935
mp 21348 21981 21352
subst 196 0 17 2737 5570
mp 401 2737 21983
intro 21984
mp 21980 21982 21985
mp 407 21978 21986
mp 780 21972 21987
mp 109 2737 21988
intro 21989
mp 508 2737 2737
intro 21991
intro 21992
mp 519 2737 21993
intro 21994
dne 21995
mp 401 21996 2737
subst 247 1 117 21997 2998
mp 772 2737 2737
intro 21999
intro 22000
mp 783 2737 22001
intro 22002
dne 22003
mp 401 22004 2737
subst 495 117 1 21998 22005
mp 109 2737 22006
intro 22007
mp 21770 21990 22008
intro 22009
dne 22010
intro 22011
intro 22012
gen 22013
gen 22014
gen 22015
gen 22016
mp 790 21769 22017
intro 22018
imp 712 89
+ 132 8506
+ 17 7085
= 22021 22022
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
= 474 748
imp 22030 89
all 22031
imp 22032 89
imp 15205 495
imp 22033 22034
imp 22029 22035
+ 117 8966
+ 17 9081
= 22037 22038
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
imp 21611 109
imp 1551 22046
imp 22045 22047
all 22048
spec 661 132 2737
spec 22049 5 22050
spec 22036 1 22051
= 750 21263
imp 22053 89
all 22054
imp 22055 89
imp 22056 89
all 22057
imp 22058 89
+ 453 751
= 21262 22060
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
all 22065
imp 22066 89
+ 748 7085
= 22021 22068
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
all 22073
imp 22074 89
= 20582 22022
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
all 22080
imp 22081 89
imp 22082 22029
imp 22075 22083
+ 117 9081
= 21624 22085
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
all 22090
imp 22091 89
= 21624 22038
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
all 22097
imp 22098 89
imp 22045 22099
imp 22092 22100
all 22101
* 1406 5
+ 132 22103
* 1406 1
+ 117 22105
= 22104 22106
imp 22107 89
all 22108
imp 22109 89
imp 22110 89
all 22111
imp 22112 89
+ 117 22103
+ 17 22105
= 22114 22115
imp 22116 89
all 22117
imp 22118 89
imp 22119 89
all 22120
imp 22121 89
= 22104 22115
imp 22123 89
all 22124
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
imp 22122 22129
imp 22113 22130
all 22131
all 22132
spec 683 132 2737
spec 22133 5 22134
spec 22102 117 22135
spec 22084 1 22136
imp 7313 2992
= 21564 453
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 15205 22143
imp 22144 89
imp 13933 22145
imp 22146 89
imp 22138 22147
imp 22148 89
+ 17 8506
= 22150 22068
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
all 22155
imp 22156 89
imp 22149 22157
spec 21327 132 21328
spec 22158 5 22159
mp 734 22160 2737
mp 22067 22137 22161
+ 453 8506
= 22163 22022
imp 22164 89
all 22165
imp 22166 89
imp 22167 89
all 22168
imp 22169 89
imp 22170 22082
imp 20590 22171
+ 1228 8966
= 22173 22085
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
all 22178
imp 22179 89
= 22173 22038
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
imp 22045 22187
imp 22180 22188
all 22189
spec 22133 117 22134
spec 22190 17 22191
spec 22172 1 22192
mp 759 22193 2737
+ 17 749
= 22195 752
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
all 22200
imp 22201 89
+ 117 8506
= 22203 22022
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
all 22208
imp 22209 89
+ 117 7085
= 22150 22211
imp 22212 89
all 22213
imp 22214 89
imp 22215 89
all 22216
imp 22217 89
imp 22210 22218
+ 17 8966
= 22220 22085
imp 22221 89
all 22222
imp 22223 89
imp 22224 89
all 22225
imp 22226 89
imp 22045 22227
all 22228
spec 356 132 2737
spec 22229 1 22230
spec 22219 17 22231
imp 7313 507
= 21564 132
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
imp 15205 22238
imp 22239 89
imp 13933 22240
imp 22241 89
imp 22233 22242
imp 22243 89
= 22150 20583
imp 22245 89
all 22246
imp 22247 89
imp 22248 89
all 22249
imp 22250 89
imp 22244 22251
spec 20871 132 20872
spec 22252 1 22253
mp 747 22254 2737
mp 22202 22232 22255
mp 21277 22194 22256
mp 22059 22162 22257
mp 21270 22052 22258
mp 731 2737 2737
intro 22260
intro 22261
mp 733 2737 22262
intro 22263
dne 22264
= 0 132
imp 22266 89
= 2 453
imp 22268 89
all 22269
imp 22270 89
spec 21934 132 21935
spec 102 132 2737
mp 22271 22272 22273
subst 196 0 132 2737 5570
mp 712 2737 22275
intro 22276
mp 22267 22274 22277
mp 718 22265 22278
mp 722 2737 2737
intro 22280
intro 22281
mp 729 22279 22282
intro 22283
dne 22284
mp 722 22259 22285
mp 744 2737 2737
intro 22287
intro 22288
mp 746 2737 22289
intro 22290
dne 22291
mp 718 22292 22278
mp 488 2737 2737
intro 22294
intro 22295
mp 742 22293 22296
intro 22297
dne 22298
mp 488 22286 22299
mp 109 2737 22300
intro 22301
mp 735 2737 2737
intro 22303
intro 22304
mp 746 2737 22305
intro 22306
dne 22307
mp 712 22308 2737
subst 247 1 17 22309 2998
+ 453 695
+ 132 48
= 22311 22312
imp 22313 89
all 22314
imp 22315 89
imp 22316 89
all 22317
imp 22318 89
imp 22319 4692
imp 4692 22319
imp 22321 89
imp 22320 22322
+ 748 695
= 22324 697
imp 22325 89
all 22326
imp 22327 89
imp 22328 89
all 22329
imp 22330 89
imp 22331 10144
imp 10144 22331
imp 22333 89
imp 22332 22334
imp 22335 89
spec 710 117 2737
spec 22336 17 22337
mp 22320 2737 2737
intro 22339
intro 22340
mp 22323 22338 22341
intro 22342
dne 22343
+ 748 69
+ 453 70
= 22345 22346
imp 22347 89
all 22348
imp 22349 89
imp 22350 89
all 22351
imp 22352 89
subst 22353 132 0 2737 2737
mp 22319 22344 22354
subst 10144 17 1 22310 22355
mp 714 2737 2737
intro 22357
intro 22358
mp 733 2737 22359
intro 22360
dne 22361
mp 712 22362 2737
subst 495 117 1 22356 22363
mp 109 2737 22364
intro 22365
mp 22020 22302 22366
intro 22367
dne 22368
intro 22369
mp 760 2737 22370
= 21262 752
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
all 22376
imp 22377 89
= 750 21254
imp 22379 89
all 22380
imp 22381 89
imp 22382 89
all 22383
imp 22384 89
= 20582 21577
imp 22386 89
all 22387
imp 22388 89
imp 22389 89
all 22390
imp 22391 89
imp 22029 22082
imp 22392 22393
spec 22190 5 22191
spec 22394 17 22395
= 22150 21577
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
all 22401
imp 22402 89
imp 22029 22403
spec 22229 5 22230
spec 22404 117 22405
mp 22067 22406 22161
mp 22385 22396 22407
subst 534 5 1 2737 2988
subst 22251 1 5 22409 22255
mp 22378 22408 22410
intro 22411
mp 761 22371 22412
intro 22413
intro 22414
intro 22415
gen 22416
gen 22417
gen 22418
gen 22419
gen 22420
mp 771 22019 22421
intro 22422
* 0 17
+ 132 22424
= 22425 1
= 696 1
= 696 118
spec 49 1 2737
refl 697
law 22430
subst 22428 48 0 22429 22431
subst 22427 5642 17 18314 22432
subst 22426 697 17 22433 2737
= 1 22425
= 22425 133
spec 49 5 2737
refl 696
law 22438
subst 22436 695 0 22437 22439
subst 22426 5650 117 16369 22440
subst 22435 696 117 22441 22439
subst 10144 696 17 22434 22442
mp 4692 2737 22443
intro 22444
gen 22445
mp 700 2737 22446
intro 22447
dne 22448
mp 37 2737 22449
intro 22450
gen 22451
mp 703 2737 22452
intro 22453
dne 22454
intro 22455
mp 705 2737 22456
+ 132 695
= 22458 697
imp 22459 89
all 22460
imp 22461 89
imp 22462 89
all 22463
imp 22464 89
+ 17 695
= 22466 697
imp 22467 89
all 22468
imp 22469 89
imp 22470 89
all 22471
imp 22472 89
spec 693 0 2737
spec 22473 5 22474
subst 22465 5 1 2737 22475
intro 22476
mp 706 22457 22477
intro 22478
gen 22479
gen 22480
mp 711 22423 22481
intro 22482
+ 5 21747
+ 5 70
= 22484 22485
imp 22486 89
all 22487
imp 22488 89
spec 690 0 2737
+ 1 21743
= 22491 22491
spec 22487 0 2737
refl 22491
law 22494
mp 22492 22493 22495
intro 22496
mp 22489 22490 22497
intro 22498
gen 22499
gen 22500
mp 694 22483 22501
intro 22502
= 22163 21577
imp 22504 89
all 22505
imp 22506 89
imp 22507 89
all 22508
+ 453 9081
= 22173 22510
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
+ 1373 22103
+ 748 22105
= 22518 22519
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
all 22524
imp 22525 89
* 1373 138
+ 1228 22527
= 22528 22510
imp 22529 89
all 22530
imp 22531 89
spec 22524 140 2737
* 1228 140
+ 748 22534
* 1228 25
+ 132 22536
= 22535 22537
spec 22530 25 2737
= 22528 1
+ 20605 8506
* 1373 132
+ 1228 22542
* 1373 17
+ 22543 22544
= 22545 1
+ 453 8844
+ 22547 8506
+ 748 21840
+ 22549 22544
= 22550 1
+ 22163 8844
+ 748 22544
+ 22553 21840
= 22554 1
+ 21577 8844
+ 21624 21840
= 22557 1
+ 8699 132
+ 7086 22559
* 1373 140
+ 453 22561
= 1 22562
= 22562 1
+ 7086 8699
+ 132 22565
* 5 1373
+ 22567 9411
+ 453 22568
= 22569 1
+ 132 8699
+ 7086 22571
+ 453 9411
+ 22567 22573
+ 22567 1
= 22574 22575
spec 9693 8699 9694
refl 22572
law 22578
subst 22576 22571 22559 22577 22579
+ 453 22575
+ 22567 2990
= 22581 22582
+ 748 8
+ 5 1632
= 22584 22585
all 22586
spec 34 132 2737
spec 22587 7086 22588
spec 22583 8699 22589
subst 22570 22572 22560 22580 22590
= 22562 2990
= 22561 1
* 1228 42
* 1373 643
= 22595 1
+ 7085 8844
+ 8966 21840
= 22598 1
+ 7086 8844
+ 22567 21840
= 22601 22575
* 1 1373
= 9081 22603
spec 66 1228 2737
spec 22604 17 22605
refl 22600
law 22607
subst 22602 8844 8699 22606 22608
+ 1 21840
= 22598 22610
spec 22604 1 22605
refl 22597
law 22613
subst 22611 7085 7086 22612 22614
subst 22599 22600 22565 22609 22615
* 1406 8
+ 22103 22105
= 22617 22618
all 22619
spec 74 1228 2737
spec 22620 1 22621
spec 9083 17 22622
subst 22596 22597 22565 22616 22623
= 22561 9081
spec 13561 1 13562
refl 22536
law 22627
subst 22625 25 42 22626 22628
subst 22593 22594 22565 22624 22629
refl 22537
law 22631
subst 22592 22536 22565 22630 22632
subst 22564 22566 22560 22591 22633
subst 22563 22537 22560 22634 22632
+ 7086 132
+ 22636 8699
+ 22567 453
+ 22638 9411
= 22639 1
+ 22638 1
= 22641 22582
* 17 1406
+ 22643 5
+ 22644 1
+ 22643 8
= 22645 22646
all 22647
spec 23 7086 2737
spec 22648 132 22649
spec 22642 8699 22650
subst 22640 22572 22560 22580 22651
+ 22636 8844
+ 22638 21840
= 22654 22641
refl 22653
law 22656
subst 22655 8844 8699 22606 22657
= 22557 22610
= 21624 1
+ 132 7086
spec 9693 7086 9694
= 21624 2990
refl 21577
law 22664
subst 22663 7085 7086 22612 22665
subst 22660 22661 22636 22662 22666
refl 22556
law 22668
subst 22659 21577 22636 22667 22669
subst 22558 22653 22637 22658 22670
subst 22558 22637 22560 22652 22671
subst 22558 22560 22537 22635 22672
= 22554 22610
refl 22552
law 22675
subst 22674 22163 21577 2737 22676
subst 22555 22556 22537 22673 22677
+ 8699 453
+ 8789 22679
= 1 22554
+ 8789 453
+ 22682 8699
* 17 1373
+ 22684 748
+ 22685 9411
= 22686 1
+ 453 8699
+ 8789 22688
+ 748 9411
+ 22684 22690
+ 22684 1
= 22691 22692
spec 6806 8699 6807
refl 22689
law 22695
subst 22693 22688 22679 22694 22696
+ 22685 1
+ 22684 1632
= 22698 22699
* 117 1406
+ 22701 5
+ 22702 1
+ 22701 8
= 22703 22704
all 22705
spec 23 8789 2737
spec 22706 453 22707
spec 22700 8699 22708
subst 22687 22689 22680 22697 22709
+ 22682 8844
+ 22685 21840
= 22712 22698
refl 22711
law 22714
subst 22713 8844 8699 22606 22715
= 22553 1
+ 453 8789
spec 6806 8789 6807
= 22553 1632
spec 22604 5 22605
refl 22163
law 22722
subst 22720 8506 8789 22721 22723
subst 22717 22718 22682 22719 22724
subst 22674 22163 22682 22725 22676
subst 22555 22711 22683 22716 22726
subst 22555 22683 22680 22710 22727
subst 22681 22552 22680 22728 22676
+ 22679 8789
+ 9411 748
+ 22731 22684
= 22732 1
+ 8699 22682
+ 9411 22692
+ 9411 1
+ 22684 22736
= 22735 22737
* 132 1406
+ 22739 8
+ 22739 1
+ 5 22741
= 22740 22742
all 22743
spec 34 8699 2737
spec 22744 8789 22745
spec 22738 453 22746
+ 8699 22718
+ 748 22684
+ 9411 22749
= 22750 22736
refl 22748
law 22752
subst 22751 22718 22682 22719 22753
+ 22731 1
+ 9411 1632
= 22755 22756
+ 22739 5
+ 22758 1
= 22759 22740
all 22760
spec 23 8699 2737
spec 22761 453 22762
spec 22757 8789 22763
subst 22733 22748 22734 22754 22764
subst 22733 22734 22680 22747 22765
+ 22679 8506
+ 22731 22544
= 22768 22755
refl 22767
law 22770
subst 22769 8506 8789 22721 22771
+ 1 22544
= 22550 22773
= 22549 1
= 22549 1632
refl 22547
law 22777
subst 22776 8844 8699 22606 22778
subst 22775 22688 22679 22694 22779
refl 22548
law 22781
subst 22774 22547 22679 22780 22782
subst 22551 22767 22730 22772 22783
subst 22551 22730 22680 22766 22784
subst 22551 22680 22552 22729 22785
subst 22551 22552 22537 22678 22786
= 22545 22773
refl 22541
law 22789
subst 22788 20605 22547 2737 22790
subst 22546 22548 22537 22787 22791
+ 7160 748
+ 8789 22793
= 1 22545
+ 22793 8789
+ 7187 1228
+ 22797 22684
= 22798 1
+ 8789 748
+ 7160 22800
+ 7187 22692
+ 22684 7189
= 22802 22803
* 453 1406
+ 22805 8
+ 22805 1
+ 5 22807
= 22806 22808
all 22809
spec 34 7160 2737
spec 22810 8789 22811
spec 22804 748 22812
+ 748 8789
+ 7160 22814
+ 1228 22684
+ 7187 22816
= 22817 7189
spec 2941 8789 2942
refl 22815
law 22820
subst 22818 22814 22800 22819 22821
+ 22797 1
+ 7187 2821
= 22823 22824
+ 22805 5
+ 22826 1
= 22827 22806
all 22828
spec 23 7160 2737
spec 22829 748 22830
spec 22825 8789 22831
subst 22799 22815 22801 22822 22832
subst 22799 22801 22794 22813 22833
+ 22793 8506
+ 22797 22544
= 22836 22823
refl 22835
law 22838
subst 22837 8506 8789 22721 22839
= 22543 1
+ 748 7160
spec 2941 7160 2942
= 22543 2821
spec 22604 117 22605
refl 20605
law 22846
subst 22844 7077 7160 22845 22847
subst 22841 22842 22793 22843 22848
subst 22788 20605 22793 22849 22790
subst 22546 22835 22796 22840 22850
subst 22546 22796 22794 22834 22851
subst 22795 22541 22794 22852 22790
+ 8789 7160
+ 748 22854
+ 22684 7187
+ 1228 22856
= 22857 1
+ 8789 22842
+ 1228 7187
+ 22684 22860
= 22861 22692
refl 22859
law 22863
subst 22862 22842 22793 22843 22864
+ 1228 22692
+ 22684 2821
= 22866 22867
spec 6791 8789 6792
spec 22868 7160 22869
subst 22858 22859 22794 22865 22870
= 22528 2821
= 22527 1
* 1228 643
* 1373 581
= 22875 1
+ 8506 7077
+ 22544 22542
= 22878 1
+ 8789 7077
+ 22684 22542
= 22881 22692
refl 22880
law 22883
subst 22882 7077 7160 22845 22884
+ 1 22542
= 22878 22886
refl 22877
law 22888
subst 22887 8506 8789 22721 22889
subst 22879 22880 22854 22885 22890
* 1373 25
+ 22544 9081
= 22892 22893
spec 22620 5 22621
spec 22894 117 22895
subst 22876 22877 22854 22891 22896
= 22527 9081
spec 15822 5 15823
refl 22534
law 22900
subst 22898 140 643 22899 22901
subst 22873 22874 22854 22897 22902
refl 22535
law 22904
subst 22872 22534 22854 22903 22905
subst 22540 22855 22794 22871 22906
subst 22540 22794 22541 22853 22907
subst 22540 22541 22537 22792 22908
mp 22538 22539 22909
intro 22910
mp 22532 22533 22911
intro 22912
mp 22526 2737 22913
intro 22914
gen 22915
mp 22506 2737 22916
intro 22917
dne 22918
mp 22517 2737 22919
intro 22920
gen 22921
mp 22509 2737 22922
intro 22923
dne 22924
mp 22392 2737 22925
intro 22926
gen 22927
mp 598 2737 22928
intro 22929
dne 22930
mp 22385 2737 22931
intro 22932
gen 22933
mp 601 2737 22934
intro 22935
dne 22936
intro 22937
intro 22938
gen 22939
gen 22940
gen 22941
gen 22942
mp 684 22503 22943
intro 22944
+ 5 132
= 474 22946
imp 22947 89
all 22948
imp 22949 89
imp 22950 126
imp 678 22951
+ 5 453
= 174 22953
imp 22954 89
all 22955
imp 22956 89
imp 22957 113
imp 21270 22958
all 22959
spec 651 17 2737
spec 22960 5 22961
spec 22952 1 22962
mp 344 22963 2737
= 118 643
imp 22965 89
all 22966
imp 22967 89
imp 1319 5581
imp 2456 22969
spec 5590 17 5591
spec 22970 42 22971
mp 656 22972 2737
spec 22966 1 2737
mp 3005 22974 22626
intro 22975
mp 22968 22973 22976
mp 647 22964 22977
mp 113 14629 22978
= 7 584
imp 22980 89
all 22981
imp 22982 89
= 174 22946
imp 22984 89
all 22985
imp 22986 89
imp 22987 113
imp 671 22988
spec 22960 1 22961
spec 22989 5 22990
+ 132 585
= 21401 22992
imp 22993 89
all 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
imp 678 22999
= 22195 21254
imp 23001 89
all 23002
imp 23003 89
imp 23004 89
all 23005
imp 23006 89
imp 21270 23007
all 23008
spec 356 17 2737
spec 23009 5 23010
spec 23000 1 23011
mp 344 23012 2737
mp 353 22991 23013
= 118 584
imp 23015 89
all 23016
imp 23017 89
spec 17880 15406 17881
mp 386 23019 2737
= 18 15406
spec 23016 5 2737
spec 13561 5 13562
mp 23021 23022 23023
intro 23024
mp 23018 23020 23025
mp 22983 23014 23026
mp 209 22979 23027
intro 23028
intro 23029
intro 23030
gen 23031
gen 23032
gen 23033
mp 662 22945 23034
intro 23035
+ 643 1
= 23037 17
imp 23038 89
all 23039
imp 23040 89
= 474 581
imp 23042 89
all 23043
imp 23044 89
+ 581 1
= 23046 5
imp 23047 89
all 23048
imp 23049 89
imp 23050 5581
imp 23045 23051
spec 5590 42 5591
spec 23052 5 23053
mp 647 23054 2737
imp 191 23050
imp 671 23056
+ 13557 1
= 23058 5
imp 23059 89
all 23060
imp 23061 89
imp 191 23062
imp 21270 23063
all 23064
spec 641 17 2737
spec 23065 1 23066
spec 23057 5 23067
mp 353 23068 23013
imp 1036 386
spec 449 5 2737
spec 23070 1 23071
mp 205 23072 2737
mp 447 23069 23073
mp 23041 23055 23074
mp 5576 5577 23075
intro 23076
dne 23077
intro 23078
intro 23079
gen 23080
gen 23081
gen 23082
mp 652 23036 23083
intro 23084
imp 5581 126
imp 5490 23086
spec 14937 6 14938
spec 23087 1 23088
spec 107 5 2737
mp 14403 23089 23090
mp 191 23091 2737
= 20438 17
imp 23093 89
all 23094
imp 23095 89
= 164 17
imp 23097 89
all 23098
imp 23099 89
= 20438 140
imp 23101 89
all 23102
imp 23103 89
+ 9296 1
= 23105 138
imp 23106 89
all 23107
imp 23108 89
= 139 5
imp 23110 89
all 23111
imp 23112 89
= 23105 5
imp 23114 89
all 23115
imp 23116 89
imp 23113 23117
imp 23109 23118
+ 6670 1
= 23120 17
imp 23121 89
all 23122
imp 23123 89
= 23120 5
imp 23125 89
all 23126
imp 23127 89
imp 113 23128
imp 23124 23129
all 23130
spec 130 584 2737
spec 23131 25 23132
spec 23119 5 23133
= 23105 7202
imp 23135 89
all 23136
imp 23137 89
imp 13307 23138
imp 5160 23139
= 13256 1193
imp 23141 89
all 23142
imp 23143 89
imp 113 23144
imp 5218 23145
all 23146
= 1632 117
imp 23148 89
all 23149
imp 23150 89
+ 15254 1
= 23152 140
imp 23153 89
all 23154
imp 23155 89
imp 113 23156
imp 23151 23157
all 23158
all 23159
spec 149 17 2737
spec 23160 17 23161
spec 23147 117 23162
spec 23140 1 23163
mp 5104 23164 17074
= 585 5
imp 23166 89
all 23167
imp 23168 89
imp 197 13307
imp 23169 23170
spec 579 117 2737
spec 23171 1 23172
+ 138 585
= 594 23174
imp 23175 89
all 23176
imp 23177 89
imp 23178 89
all 23179
imp 23180 89
imp 23181 21663
imp 21663 23181
imp 23183 89
imp 23182 23184
+ 13255 751
= 750 23186
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 23193 23169
imp 23169 23193
imp 23195 89
imp 23194 23196
imp 23197 89
+ 616 7085
= 22203 23199
imp 23200 89
all 23201
imp 23202 89
imp 23203 89
all 23204
imp 23205 89
= 751 5
imp 23207 89
all 23208
imp 23209 89
imp 23206 23210
imp 23210 23206
imp 23212 89
imp 23211 23213
imp 23214 89
all 23215
spec 631 117 2737
spec 23216 17 23217
spec 23198 1 23218
mp 23182 2737 2737
intro 23220
intro 23221
mp 23185 23219 23222
intro 23223
dne 23224
= 1 140
refl 25
law 23227
subst 23226 25 5 2737 23228
subst 22059 5 25 23229 2737
mp 23181 23225 23230
mp 21663 23173 23231
mp 197 23232 2737
mp 1319 23165 23233
mp 23104 23134 23234
= 140 1
imp 23236 23113
spec 115 25 2737
spec 23237 5 23238
mp 110 23239 2737
mp 23100 23235 23240
intro 23241
imp 4700 4696
spec 194 17 2737
spec 23243 5 23244
mp 1869 23245 2737
= 5650 1
= 5650 118
subst 247 1 0 2737 2998
refl 5642
law 23250
subst 23248 0 1 23249 23251
subst 23247 25 5 2737 23252
= 1 5650
subst 23254 5642 17 18314 23251
subst 2724 5642 5 23253 23255
mp 37 23246 23256
intro 23257
mp 197 23242 23258
mp 23096 2737 23259
intro 23260
gen 23261
mp 112 23092 23262
intro 23263
dne 23264
intro 23265
intro 23266
gen 23267
gen 23268
gen 23269
mp 642 23085 23270
intro 23271
imp 21670 21663
spec 332 17 2737
spec 23273 1 23274
+ 616 334
+ 5650 336
= 23276 23277
imp 23278 89
all 23279
imp 23280 89
imp 23281 89
all 23282
imp 23283 89
+ 584 582
+ 5642 585
= 23285 23286
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
all 23291
imp 23292 89
= 663 21493
imp 23294 89
all 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
imp 23293 23300
+ 581 749
+ 584 751
= 23302 23303
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
all 23308
imp 23309 89
imp 23310 21261
all 23311
+ 581 8506
+ 584 7085
= 23313 23314
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
= 22021 22211
imp 23322 89
all 23323
imp 23324 89
imp 23325 89
all 23326
imp 23327 89
imp 23321 23328
all 23329
all 23330
spec 606 17 2737
spec 23331 1 23332
spec 23312 0 23333
spec 23301 5 23334
+ 2297 582
= 23336 664
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
= 1 5642
refl 5640
law 23345
subst 23344 5640 5 5900 23346
spec 23000 8 23011
mp 624 23348 2737
subst 22999 8 8 3009 23349
subst 23343 5 5640 23347 23350
mp 23284 23335 23351
mp 21389 23275 23352
intro 23353
mp 625 2737 23354
= 23276 346
imp 23356 89
all 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
+ 2297 585
= 21401 23363
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
all 23368
imp 23369 89
imp 23343 23370
spec 23009 8 23010
spec 23371 5 23372
+ 5731 585
= 21401 23374
imp 23375 89
all 23376
imp 23377 89
imp 23378 89
all 23379
imp 23380 89
imp 23300 23293
imp 21261 23310
all 23383
imp 23328 23321
all 23385
all 23386
spec 611 17 2737
spec 23387 1 23388
spec 23384 0 23389
spec 23382 5 23390
spec 21671 1 21672
mp 307 23392 2737
mp 21389 23391 23393
subst 23381 8 8 3009 23394
subst 23343 5640 5 5900 23395
mp 23362 23373 23396
intro 23397
mp 626 23355 23398
intro 23399
gen 23400
gen 23401
gen 23402
mp 632 23272 23403
intro 23404
= 335 21382
imp 23406 89
all 23407
imp 23408 89
imp 23409 89
all 23410
imp 23411 89
* 117 0
+ 17 23413
= 23414 319
imp 23415 89
all 23416
imp 23417 89
spec 23410 0 2737
= 22484 21181
spec 23416 1 2737
= 23414 1
= 153 1
+ 0 153
= 1 23424
= 23424 1
+ 0 8796
spec 3 8796 2737
= 23424 2
refl 21181
law 23430
subst 23429 70 8796 17428 23431
subst 23426 23427 8796 23428 23432
subst 23425 21181 8796 23433 23431
subst 23423 8796 21181 23434 17428
= 1 153
refl 70
law 23437
subst 23436 70 5 2737 23438
subst 495 70 21181 23435 23439
= 23414 25
mul0 17
law 23442
refl 22484
law 23444
subst 23441 21747 0 23443 23445
subst 23422 5640 5 5900 23446
subst 23422 5 21181 23440 23447
mp 23420 23421 23448
intro 23449
mp 23418 23419 23450
intro 23451
mp 23412 2737 23452
intro 23453
gen 23454
mp 329 2737 23455
intro 23456
dne 23457
intro 23458
gen 23459
gen 23460
mp 615 23405 23461
intro 23462
+ 20522 749
+ 9289 751
= 23464 23465
imp 23466 89
all 23467
imp 23468 89
imp 23469 89
all 23470
imp 23471 89
+ 132 748
+ 23473 8506
+ 9296 7085
= 23474 23475
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
= 20545 23465
imp 23483 89
all 23484
imp 23485 89
spec 23480 5 2737
spec 23484 1 2737
= 20545 1
= 1 20445
= 20445 1
subst 23491 20423 20419 20444 20449
subst 23490 586 20419 23492 20448
subst 20618 20419 586 23493 20623
subst 20629 594 595 2737 20631
subst 20615 20598 586 23494 23495
= 1 20614
subst 23497 20597 20490 20633 20631
subst 23489 20521 20490 20544 20549
subst 23489 20490 20597 23498 23499
subst 23489 20597 586 23496 23500
mp 587 23488 23501
intro 23502
mp 23486 23487 23503
intro 23504
mp 23482 2737 23505
intro 23506
gen 23507
mp 598 2737 23508
intro 23509
dne 23510
mp 23472 2737 23511
intro 23512
gen 23513
mp 601 2737 23514
intro 23515
dne 23516
intro 23517
gen 23518
gen 23519
gen 23520
gen 23521
mp 612 23463 23522
intro 23523
subst 23491 20419 20598 20624 23492
subst 23489 586 20598 23525 2737
= 1 20545
subst 23527 583 20490 23499 20548
subst 20615 20490 583 23528 20633
subst 20615 583 20598 23526 23529
mp 20599 20613 23530
mp 596 20596 23531
intro 23532
mp 20594 20595 23533
intro 23534
mp 20590 2737 23535
intro 23536
gen 23537
mp 589 2737 23538
intro 23539
dne 23540
mp 759 2737 23541
intro 23542
gen 23543
mp 592 2737 23544
intro 23545
dne 23546
intro 23547
gen 23548
gen 23549
gen 23550
gen 23551
mp 607 23524 23552
intro 23553
+ 153 1
= 23555 17
imp 23556 89
all 23557
imp 23558 89
= 118 153
imp 23560 89
all 23561
imp 23562 89
= 133 151
imp 23564 89
all 23565
imp 23566 89
= 152 5
imp 23568 89
all 23569
imp 23570 89
imp 23571 1319
imp 23567 23572
spec 13553 70 13554
spec 23573 5 23574
= 133 334
imp 23576 89
all 23577
imp 23578 89
imp 361 23579
spec 575 17 2737
spec 23580 1 23581
spec 21934 1 21935
mp 102 23583 16979
subst 196 0 1 2737 5570
mp 196 2737 23585
intro 23586
mp 10092 23584 23587
mp 361 23582 23588
mp 23563 23575 23589
imp 23423 23571
spec 115 70 2737
spec 23591 5 23592
mp 327 23593 2737
mp 23559 23590 23594
intro 23595
= 153 295
subst 23597 1 0 2737 23438
subst 23423 21747 0 23443 23598
subst 495 70 0 23599 23439
mp 402 2737 23600
intro 23601
mp 197 23596 23602
mp 122 2737 23603
intro 23604
gen 23605
mp 329 2737 23606
intro 23607
dne 23608
intro 23609
intro 23610
gen 23611
gen 23612
mp 580 23554 23613
intro 23614
+ 15450 1
= 23616 69
imp 23617 89
all 23618
imp 23619 89
= 25 15450
imp 23621 89
all 23622
imp 23623 89
= 118 16219
imp 23625 89
all 23626
imp 23627 89
+ 16219 1
= 23629 5
imp 23630 89
all 23631
imp 23632 89
imp 23633 126
imp 23628 23634
spec 14937 5905 14938
spec 23635 59 23636
= 5 5905
imp 495 126
spec 115 5 2737
spec 23639 5905 23640
= 1 15450
refl 5905
law 23643
subst 23642 5905 5 15468 23644
mp 23638 23641 23645
mp 23624 23637 23646
= 23629 153
imp 23648 89
all 23649
imp 23650 89
imp 361 23651
imp 5104 23652
= 152 334
imp 23654 89
all 23655
imp 23656 89
imp 113 23657
imp 5160 23658
all 23659
= 2990 117
imp 23661 89
all 23662
imp 23663 89
+ 7073 1
= 23665 153
imp 23666 89
all 23667
imp 23668 89
imp 113 23669
imp 23664 23670
all 23671
all 23672
spec 162 5 2737
spec 23673 5 23674
spec 23660 51 23675
spec 23653 1 23676
mp 5612 23677 13757
mp 361 23678 2737
mp 23620 23647 23679
intro 23680
gen 23681
gen 23682
mp 576 23615 23683
intro 23684
= 387 132
imp 23686 89
imp 386 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 23692 89
all 23693
imp 23694 89
imp 361 23695
spec 399 5 2737
spec 23696 1 23697
mp 361 23698 23588
imp 520 89
all 23700
imp 23701 89
imp 2727 2992
= 21451 453
imp 23704 89
all 23705
imp 23706 89
imp 23707 89
imp 411 23708
imp 23709 89
imp 1086 23710
imp 23711 89
imp 23703 23712
imp 23713 89
imp 23714 89
all 23715
imp 23716 89
spec 23715 1 2737
imp 417 23714
imp 712 2929
= 736 748
imp 23721 89
all 23722
imp 23723 89
imp 23724 89
imp 488 23725
imp 23726 89
imp 718 23727
imp 23728 89
imp 23720 23729
imp 23730 89
imp 493 23731
all 23732
= 387 748
imp 23734 89
imp 386 23735
imp 23736 89
imp 401 10850
= 509 1228
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
imp 386 23743
imp 23744 89
imp 407 23745
imp 23746 89
imp 23738 23747
imp 23748 89
imp 23737 23749
all 23750
all 23751
spec 563 117 2737
spec 23752 17 23753
spec 23733 5 23754
spec 23719 1 23755
mp 391 23756 2737
mp 520 23718 23757
intro 23758
mp 23717 2737 23759
intro 23760
gen 23761
mp 393 2737 23762
intro 23763
dne 23764
mp 23702 2737 23765
intro 23766
gen 23767
mp 396 23699 23768
intro 23769
dne 23770
mp 567 2737 23771
intro 23772
= 5 5
imp 196 23774
+ 59 17
= 23776 17
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
imp 191 23781
imp 23782 89
imp 361 23783
imp 23784 89
imp 23775 23785
imp 23786 89
spec 565 5 2737
intro 2988
mp 23775 2737 23789
spec 10093 1 10094
mp 361 23791 2737
mp 10091 23792 23249
intro 23793
dne 23794
intro 23795
mp 23784 23790 23796
intro 23797
mp 23787 23788 23798
intro 23799
mp 567 2737 23800
intro 23801
mp 197 23773 23802
intro 23803
dne 23804
gen 23805
gen 23806
mp 569 23685 23807
intro 23808
spec 10093 17 10094
imp 191 361
imp 19658 23811
spec 19595 198 19596
spec 23812 17 23813
spec 21349 1 21350
mp 102 23815 16979
mp 243 23814 23816
mp 386 2737 2737
intro 23818
intro 23819
mp 390 2737 23820
intro 23821
dne 23822
mp 386 23817 23823
mp 407 23810 23824
subst 507 17 0 2737 4720
mp 21979 23825 23826
intro 23827
dne 23828
intro 23829
mp 508 2737 23830
mp 386 2737 23823
spec 511 5 2737
mp 388 2737 2737
intro 23834
intro 23835
mp 390 2737 23836
intro 23837
dne 23838
mp 388 23833 23839
intro 23840
mp 513 23832 23841
intro 23842
intro 23843
mp 517 23831 23844
intro 23845
intro 23846
gen 23847
gen 23848
gen 23849
gen 23850
mp 564 23809 23851
intro 23852
= 23555 132
imp 23854 89
imp 411 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 407 23860
imp 23861 89
imp 21431 23862
imp 23863 89
imp 23864 89
all 23865
= 387 453
imp 23867 89
imp 386 23868
imp 23869 89
imp 23870 89
all 23871
imp 23872 89
imp 434 23873
imp 23874 89
imp 430 23875
imp 23876 89
imp 23877 89
all 23878
imp 23879 89
spec 442 17 2737
spec 23880 5 23881
= 335 21414
imp 23883 89
all 23884
imp 23885 89
imp 23886 89
all 23887
imp 23888 89
spec 23887 1 2737
+ 117 21747
= 22485 23891
spec 550 0 2737
= 318 1
+ 153 17
= 23895 1
+ 132 23413
= 1 23897
= 23897 1
= 23897 133
refl 23891
law 23901
subst 23900 21747 0 23443 23902
subst 23899 5650 117 16369 23903
subst 23898 23891 117 23904 23902
= 152 453
imp 23906 89
imp 488 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
imp 1086 23912
imp 23913 89
imp 21718 23914
imp 23915 89
imp 23714 23854
imp 23916 23917
imp 712 402
= 23665 748
imp 23920 89
imp 15205 23921
imp 23922 89
imp 23923 89
all 23924
imp 23925 89
imp 718 23926
imp 23927 89
imp 23919 23928
imp 23929 89
imp 23731 490
imp 23930 23931
all 23932
= 413 1228
imp 23934 89
imp 411 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
imp 407 23940
imp 23941 89
imp 403 23942
imp 23943 89
imp 23749 23734
imp 23944 23945
all 23946
all 23947
spec 532 117 2737
spec 23948 17 23949
spec 23933 1 23950
spec 23918 5 23951
mp 23864 23952 2737
mp 784 23953 2737
subst 23896 117 23891 23905 23954
+ 8796 5
= 1 23895
= 23895 42
refl 536
law 23959
subst 23958 70 8796 17428 23960
subst 23957 536 23956 23961 23960
+ 5 8796
spec 3005 8796 3006
= 318 25
refl 22485
law 23966
subst 23965 70 8796 17428 23967
subst 23894 23963 23956 23964 23968
subst 23894 23956 536 23962 23969
subst 23894 536 23891 23955 23970
mp 23892 23893 23971
intro 23972
mp 552 23890 23973
intro 23974
mp 23889 2737 23975
intro 23976
gen 23977
mp 23866 23882 23978
intro 23979
dne 23980
intro 23981
gen 23982
gen 23983
gen 23984
mp 559 23853 23985
intro 23986
imp 2727 401
+ 479 1
= 23989 453
imp 23990 89
imp 488 23991
imp 23992 89
imp 23993 89
all 23994
imp 23995 89
imp 1086 23996
imp 23997 89
imp 23988 23998
imp 23999 89
imp 23714 417
imp 24000 24001
imp 1086 24002
imp 23731 493
imp 23930 24004
imp 718 24005
all 24006
imp 23749 23737
imp 23944 24008
imp 407 24009
all 24010
all 24011
spec 526 117 2737
spec 24012 17 24013
spec 24007 5 24014
spec 24003 1 24015
mp 407 24016 21986
mp 424 24017 2737
mp 520 24018 2737
mp 390 24019 23836
intro 24020
dne 24021
mp 388 2737 24022
intro 24023
= 1163 1
spec 3 1 2737
= 1163 13
= 412 1
= 412 8796
refl 69
law 24030
subst 24029 17 0 2737 24031
subst 24028 695 0 22437 24032
refl 387
law 24034
subst 24027 69 0 24033 24035
subst 24025 2 1 24026 24036
subst 24025 1 117 21997 24037
mp 388 2737 24038
intro 24039
mp 21770 24024 24040
intro 24041
dne 24042
intro 24043
intro 24044
gen 24045
gen 24046
gen 24047
gen 24048
mp 533 23987 24049
intro 24050
mp 421 2737 2737
intro 24052
intro 24053
mp 423 2737 24054
intro 24055
dne 24056
mp 407 24057 2737
= 1163 132
imp 24059 89
imp 13746 24060
imp 24061 89
+ 9158 1
= 24063 748
imp 24064 89
imp 15205 24065
imp 24066 89
= 5 17
imp 24068 89
imp 2724 24069
+ 479 5
= 24071 453
imp 24072 89
imp 722 24073
imp 24074 89
+ 9158 17
= 24076 748
imp 24077 89
imp 22033 24078
imp 24079 89
imp 21797 21835
imp 24080 24081
= 452 1228
imp 24083 89
all 24084
imp 24085 89
+ 8937 117
= 24087 1228
imp 24088 89
imp 24086 24089
imp 24090 89
imp 11033 4696
imp 24092 89
imp 21812 24093
imp 24091 24094
all 24095
+ 8939 17
= 24097 1373
imp 24098 89
imp 4616 24099
imp 24100 89
= 748 5
imp 24102 496
imp 24103 89
imp 21832 24104
imp 24101 24105
all 24106
all 24107
spec 21859 117 21875
spec 24108 5 24109
spec 24096 1 24110
spec 24082 17 24111
mp 24075 24112 2737
mp 21781 24113 2737
mp 24068 2737 2737
intro 24115
intro 24116
mp 24070 24114 24117
intro 24118
dne 24119
subst 24067 5 17 24120 2737
intro 24121
mp 21781 24122 21891
mp 484 2737 24123
intro 24124
gen 24125
mp 21775 2737 24126
intro 24127
dne 24128
intro 24129
mp 21776 24130 21905
intro 24131
mp 13746 24132 21913
intro 24133
mp 1086 21926 2737
mp 21779 24134 24135
intro 24136
mp 414 2737 2737
intro 24138
intro 24139
mp 416 2737 24140
intro 24141
dne 24142
mp 414 24137 24143
intro 24144
mp 411 2737 2737
intro 24146
intro 24147
mp 416 2737 24148
intro 24149
dne 24150
mp 411 24145 24151
intro 24152
mp 417 24153 2737
mp 24062 2737 24154
intro 24155
gen 24156
mp 419 24058 24157
intro 24158
dne 24159
intro 24160
intro 24161
intro 24162
gen 24163
gen 24164
gen 24165
gen 24166
mp 527 24051 24167
intro 24168
= 453 198
imp 24170 89
all 24171
spec 362 132 2737
spec 21342 132 21343
mp 11479 24174 21353
intro 21889
intro 24176
mp 483 2737 24177
intro 24178
dne 24179
mp 478 24175 24180
mp 718 24173 24181
= 132 17
imp 494 89
imp 24183 24184
imp 24185 89
= 452 6
imp 24187 89
all 24188
imp 24189 89
* 198 132
+ 24191 117
= 24192 748
imp 24193 89
imp 24190 24194
imp 24195 89
* 198 17
+ 24197 5
= 24198 748
imp 24199 89
imp 178 24200
imp 24201 89
imp 13445 10962
imp 13314 24203
spec 219 132 2737
spec 24204 17 24205
= 474 173
imp 24207 89
all 24208
imp 24209 89
+ 16959 17
= 24211 1228
+ 58 132
= 24213 1228
imp 24214 1090
imp 24212 24215
imp 24210 24216
+ 974 117
= 24218 1373
+ 1582 453
= 24220 1373
imp 24221 209
imp 24219 24222
imp 2451 24223
all 24224
+ 10999 132
= 24226 1406
= 1271 1406
imp 24228 209
imp 24227 24229
imp 2146 24230
all 24231
all 24232
= 460 1781
= 463 1781
imp 24235 209
imp 24234 24236
imp 458 24237
all 24238
all 24239
all 24240
all 24241
spec 472 748 2737
spec 24242 1 24243
spec 14688 5 24244
spec 24233 117 24245
spec 24225 17 24246
spec 24217 132 24247
mp 178 24248 2737
mp 24199 24249 2737
mp 24193 24250 2737
mp 23664 24206 24251
= 1648 173
imp 24253 89
all 24254
imp 24255 89
+ 14818 132
= 24257 1228
+ 58 17
= 24259 1228
imp 24260 13445
imp 24258 24261
imp 24256 24262
= 2744 364
imp 24264 89
all 24265
imp 24266 89
+ 974 453
= 24268 1373
+ 1582 117
= 24270 1373
imp 24271 209
imp 24269 24272
imp 24267 24273
all 24274
= 1626 451
imp 24276 89
all 24277
imp 24278 89
+ 10999 748
= 24280 1406
imp 24281 24229
imp 24279 24282
all 24283
all 24284
spec 14688 117 24244
spec 24285 5 24286
spec 24275 132 24287
spec 24263 17 24288
mp 24190 24289 2737
mp 24193 24290 2737
mp 24199 24291 2737
mp 14928 24252 24292
mp 24183 2737 24293
+ 24191 5
= 24192 24295
= 4037 42
imp 24297 24183
spec 11035 5 11036
spec 24298 24191 24299
= 24257 1
= 24211 24259
subst 2929 132 17 24293 2985
refl 24198
law 24304
subst 24302 17 132 24303 24305
= 1 24211
subst 24307 24198 748 2737 24305
subst 10810 24198 24295 24306 24308
subst 24301 748 24295 24309 2737
mp 24296 24300 24310
mp 494 24294 24311
intro 24312
intro 24313
mp 24199 2737 2737
intro 24315
intro 24316
mp 24201 2737 24317
intro 24318
dne 24319
mp 24199 24314 24320
intro 24321
mp 178 2737 2737
intro 24323
intro 24324
mp 24201 2737 24325
intro 24326
dne 24327
mp 178 24322 24328
intro 24329
+ 7150 17
= 24331 1228
imp 24332 89
imp 5581 24333
imp 24334 89
subst 24335 453 198 2737 2737
mp 24202 24330 24336
intro 24337
mp 24193 2737 2737
intro 24339
intro 24340
mp 24195 2737 24341
intro 24342
dne 24343
mp 24193 24338 24344
intro 24345
mp 24190 2737 2737
intro 24347
intro 24348
mp 24195 2737 24349
intro 24350
dne 24351
mp 24190 24346 24352
intro 24353
+ 8553 132
= 24355 1228
imp 24356 89
imp 4708 24357
imp 24358 89
subst 24359 453 198 2737 2737
mp 24196 24354 24360
mp 24186 2737 24361
intro 24362
gen 24363
mp 24172 24182 24364
intro 24365
dne 24366
intro 24367
intro 24368
gen 24369
gen 24370
gen 24371
gen 24372
gen 24373
gen 24374
mp 506 24169 24375
intro 24376
s 14621
+ 24378 1
= 24379 14621
imp 24380 89
all 24381
imp 24382 89
spec 186 460 2737
+ 14638 1
= 24385 14621
imp 24386 89
all 24387
imp 24388 89
= 24379 14638
imp 24390 89
all 24391
imp 24392 89
+ 7029 453
s 24394
+ 24395 1
+ 7025 132
= 24396 24397
imp 24398 89
all 24399
imp 24400 89
+ 24397 1
= 24402 5
imp 24403 89
all 24404
imp 24405 89
= 24396 5
imp 24407 89
all 24408
imp 24409 89
imp 24406 24410
imp 24401 24411
* 1625 132
+ 24413 748
s 24414
+ 24415 1
= 24416 17
imp 24417 89
all 24418
imp 24419 89
= 24416 5
imp 24421 89
all 24422
imp 24423 89
imp 113 24424
imp 24420 24425
all 24426
s 460
spec 130 24428 2737
spec 24427 463 24429
spec 24412 460 24430
+ 7026 454
+ 24432 1
= 24433 14638
imp 24434 89
all 24435
imp 24436 89
= 24379 24432
imp 24438 89
all 24439
imp 24440 89
+ 7029 1452
= 24396 24442
imp 24443 89
all 24444
imp 24445 89
+ 24442 1
= 24447 5
imp 24448 89
all 24449
imp 24450 89
imp 24451 24410
imp 24446 24452
+ 459 451
spec 24427 24454 24429
spec 24453 463 24455
+ 7026 451
+ 24457 1
= 24458 24432
imp 24459 89
all 24460
imp 24461 89
= 24379 24457
imp 24463 89
all 24464
imp 24465 89
+ 7029 454
= 24396 24467
imp 24468 89
all 24469
imp 24470 89
+ 24467 1
= 24472 5
imp 24473 89
all 24474
imp 24475 89
imp 24476 24410
imp 24471 24477
+ 459 364
spec 24427 24479 24429
spec 24478 24454 24480
= 24428 24479
= 24378 1
imp 24483 24410
spec 115 24428 2737
spec 24484 24479 24485
= 1 24457
addS 459 117
law 24488
refl 24479
law 24490
subst 24487 24479 24428 24489 24491
mp 24482 24486 24492
mp 24466 24481 24493
+ 7026 1
= 24495 7026
imp 24496 89
all 24497
imp 24498 89
+ 7029 1
= 24500 7029
imp 24501 89
all 24502
imp 24503 89
+ 7029 5
= 24472 24505
imp 24506 89
all 24507
imp 24508 89
imp 4708 24509
imp 24504 24510
+ 24413 1
= 24512 24413
imp 24513 89
all 24514
imp 24515 89
+ 24413 17
+ 24517 1
+ 24413 5
= 24518 24519
imp 24520 89
all 24521
imp 24522 89
imp 113 24523
imp 24516 24524
all 24525
+ 12889 1
= 24527 117
imp 24528 89
all 24529
imp 24530 89
+ 12889 17
+ 24532 1
= 24533 140
imp 24534 89
all 24535
imp 24536 89
imp 113 24537
imp 24531 24538
all 24539
all 24540
spec 149 459 2737
spec 24541 459 24542
spec 24526 364 24543
spec 24511 451 24544
spec 97 459 2737
mp 24499 24545 24546
mp 458 24547 2737
mp 24462 24494 24548
mp 24441 24456 24549
+ 1555 1
= 24551 14638
imp 24552 89
all 24553
imp 24554 89
= 24433 1555
imp 24556 89
all 24557
imp 24558 89
= 24447 7025
imp 24560 89
all 24561
imp 24562 89
+ 7025 1
= 24564 5
imp 24565 89
all 24566
imp 24567 89
imp 24568 24451
imp 24563 24569
+ 24413 1625
+ 24571 1
= 24572 17
imp 24573 89
all 24574
imp 24575 89
= 24572 5
imp 24577 89
all 24578
imp 24579 89
imp 113 24580
imp 24576 24581
all 24582
spec 130 24454 2737
spec 24583 462 24584
spec 24570 463 24585
* 454 173
+ 24587 1
= 24588 1555
imp 24589 89
all 24590
imp 24591 89
= 24433 24587
imp 24593 89
all 24594
imp 24595 89
* 1452 364
= 24447 24597
imp 24598 89
all 24599
imp 24600 89
+ 24597 1
= 24602 5
imp 24603 89
all 24604
imp 24605 89
imp 24606 24451
imp 24601 24607
* 451 6
spec 24583 24609 24584
spec 24608 462 24610
= 24454 24609
= 24432 1
imp 24613 24451
spec 115 24454 2737
spec 24614 24609 24615
= 1 24587
mulS 451 5
law 24618
refl 24609
law 24620
subst 24617 24609 24454 24619 24621
mp 24612 24616 24622
mp 24596 24611 24623
= 24602 1722
imp 24625 89
all 24626
imp 24627 89
imp 5581 24628
imp 11881 24629
= 1626 1625
imp 24631 89
all 24632
imp 24633 89
+ 6045 1
= 24635 2306
imp 24636 89
all 24637
imp 24638 89
imp 113 24639
imp 24634 24640
all 24641
* 1824 17
+ 24643 1
= 24644 153
imp 24645 89
all 24646
imp 24647 89
imp 113 24648
imp 4580 24649
all 24650
all 24651
spec 162 451 2737
spec 24652 451 24653
spec 24642 6 24654
spec 24630 1 24655
mp 11877 24656 11915
mp 191 24657 2737
mp 24592 24624 24658
mp 24559 24586 24659
= 463 463
spec 24553 17 2737
mp 24661 24662 14734
intro 24663
mp 24555 24660 24664
mp 24437 24550 24665
mp 24393 24431 24666
= 463 460
= 14638 1
imp 24669 24406
spec 115 463 2737
spec 24670 460 24671
= 1 14621
refl 460
law 24674
subst 24673 460 453 2737 24675
subst 24669 453 460 24676 2737
mp 24668 24672 24677
mp 24389 24667 24678
mp 24383 24384 24679
intro 24680
mp 191 24681 20025
intro 24682
dne 24683
intro 24684
intro 24685
intro 24686
gen 24687
gen 24688
gen 24689
gen 24690
gen 24691
gen 24692
mp 473 24377 24693
intro 24694
imp 247 89
spec 214 5 17197
imp 1036 1028
spec 211 5 2737
spec 24698 1 24699
mp 205 24700 2737
mp 209 24697 24701
spec 23639 1 23640
subst 247 1 5 2737 2998
mp 109 24703 24704
mp 113 2737 24705
intro 24706
mp 24696 24702 24707
intro 24708
gen 24709
gen 24710
mp 450 24695 24711
intro 24712
imp 23866 89
imp 493 89
all 24715
imp 24716 89
imp 1086 24717
imp 24718 89
imp 21450 24719
imp 24720 89
imp 24721 89
all 24722
imp 24723 89
spec 24722 5 2737
imp 417 24000
imp 493 23930
all 24727
imp 23737 23944
all 24729
all 24730
spec 428 117 2737
spec 24731 17 24732
spec 24728 5 24733
spec 24726 1 24734
mp 391 24735 2737
mp 424 24725 24736
intro 24737
mp 24724 2737 24738
intro 24739
gen 24740
mp 393 2737 24741
intro 24742
dne 24743
mp 24714 2737 24744
intro 24745
gen 24746
mp 396 23699 24747
intro 24748
dne 24749
mp 441 2737 24750
intro 24751
imp 196 2388
+ 21743 1
= 24754 17
imp 24755 89
imp 447 24756
imp 24757 89
imp 24758 89
all 24759
imp 24760 89
imp 361 24761
imp 24762 89
imp 24753 24763
imp 24764 89
spec 439 0 2737
mp 24753 2737 5571
mp 24762 24767 23796
intro 24768
mp 24765 24766 24769
intro 24770
mp 441 2737 24771
intro 24772
mp 197 24752 24773
intro 24774
dne 24775
gen 24776
gen 24777
mp 443 24713 24778
intro 24779
mp 403 2737 23830
spec 418 1 2737
mp 391 24782 2737
intro 24783
intro 24784
mp 421 24781 24785
intro 24786
intro 24787
gen 24788
gen 24789
gen 24790
gen 24791
mp 429 24780 24792
intro 24793
imp 23860 89
all 24795
imp 24796 89
imp 23873 89
all 24798
imp 24799 89
= 7 173
imp 24801 89
all 24802
imp 24803 89
+ 1582 5
= 24805 132
imp 24806 89
all 24807
imp 24808 89
imp 24809 89
imp 24804 24810
imp 24811 89
imp 24812 89
all 24813
spec 381 1 2737
spec 380 17 24815
+ 10999 1
= 24817 453
imp 24818 89
imp 5404 24819
imp 24820 89
imp 24821 89
all 24822
imp 24823 89
imp 24824 89
all 24825
imp 24826 89
+ 459 1
= 24828 748
imp 24829 89
imp 17080 24830
imp 24831 89
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
all 24836
imp 24837 89
spec 24836 1 2737
imp 1270 24807
imp 24840 89
spec 24822 5 2737
mp 24806 14778 2737
intro 24843
mp 24841 24842 24844
intro 24845
mp 24824 24839 24846
intro 24847
mp 24838 2737 24848
intro 24849
gen 24850
mp 24808 2737 24851
intro 24852
dne 24853
intro 24854
mp 24809 2737 2737
intro 24856
intro 24857
mp 24811 2737 24858
intro 24859
dne 24860
mp 24809 24855 24861
intro 24862
mp 24804 2737 2737
intro 24864
intro 24865
mp 24811 2737 24866
intro 24867
dne 24868
mp 24804 24863 24869
intro 24870
mp 24812 24871 2737
mp 24827 2737 24872
intro 24873
gen 24874
mp 24814 24816 24875
intro 24876
dne 24877
subst 24800 198 5 18686 24878
mp 24797 2737 24879
intro 24880
gen 24881
mp 201 18669 24882
intro 24883
dne 24884
intro 24885
gen 24886
gen 24887
mp 400 24794 24888
intro 24889
= 370 173
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
imp 368 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 380 24900
all 24901
= 24805 0
imp 24903 89
all 24904
imp 24905 89
imp 24906 89
imp 24804 24907
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
ind 380
+ 58 0
= 24914 0
imp 24915 89
all 24916
imp 24917 89
imp 24918 89
imp 243 24919
imp 24920 89
spec 24910 0 2737
* 198 0
+ 24923 0
= 24924 0
spec 24916 0 2737
* 6 0
+ 24927 0
= 24928 1
mul0 198
law 24930
add0 24923
law 24932
subst 24929 24923 0 24931 24933
mp 24925 24926 24934
intro 24935
mp 24918 19587 24936
intro 24937
mp 24921 24922 24938
intro 24939
mp 24912 24913 24940
+ 462 5
= 24942 364
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
imp 5404 24947
imp 24948 89
imp 24949 89
all 24950
imp 24951 89
mp 374 2737 2737
intro 24953
intro 24954
mp 376 2737 24955
intro 24956
dne 24957
+ 6042 5
= 24959 451
imp 24960 89
all 24961
imp 24962 89
imp 24963 89
imp 17080 24964
imp 24965 89
imp 24966 89
all 24967
imp 24968 89
= 6 364
imp 24970 89
= 12440 451
imp 24972 89
all 24973
imp 24974 89
+ 462 173
= 24976 364
imp 24977 89
all 24978
imp 24979 89
imp 24980 89
imp 24975 24981
imp 24982 89
spec 24967 6 2737
imp 17907 89
= 12445 5
imp 24986 89
all 24987
imp 24988 89
imp 24985 24989
imp 5581 24990
spec 215 6 2737
spec 24991 364 24992
mp 13763 24993 2737
mp 24971 24994 2737
mp 24975 2737 24995
+ 369 6
= 24997 173
spec 24978 1 2737
+ 459 173
= 25000 1
s 370
s 14615
= 25003 198
refl 25002
law 25005
subst 25004 370 17 2737 25006
addS 369 5
law 25008
subst 25001 25002 173 25007 25009
mp 24998 24999 25010
intro 25011
mp 24980 24996 25012
intro 25013
mp 24983 24984 25014
intro 25015
mp 24969 2737 25016
intro 25017
+ 462 0
= 25019 364
imp 25020 89
all 25021
imp 25022 89
imp 25023 89
imp 11483 25024
imp 25025 89
spec 24967 0 2737
spec 243 117 2737
mp 11483 2737 25028
* 364 198
+ 25030 0
= 25031 173
spec 25021 198 2737
+ 24609 0
= 25034 1
+ 369 364
= 24454 1
+ 64 1
+ 64 173
= 25038 25039
= 1 451
refl 6
law 25042
subst 19665 6 364 2737 25043
refl 364
law 25045
subst 25041 364 6 25044 25046
+ 58 6
refl 25048
law 25049
subst 25040 6 364 25047 25050
subst 25037 24997 173 25010 25051
mulS 364 1
law 25053
add0 25030
law 25055
subst 25035 25030 25036 25054 25056
subst 25035 25036 173 25052 25057
mp 25032 25033 25058
intro 25059
mp 25023 25029 25060
intro 25061
mp 25026 25027 25062
intro 25063
mp 24969 2737 25064
intro 25065
mp 24971 25018 25066
intro 25067
dne 25068
mp 24969 2737 25069
intro 25070
gen 25071
mp 373 24958 25072
intro 25073
dne 25074
intro 25075
mp 376 2737 14762
intro 25077
dne 25078
mp 368 25076 25079
mp 24952 2737 25080
intro 25081
gen 25082
mp 379 2737 25083
intro 25084
dne 25085
intro 25086
gen 25087
mp 24902 24941 25088
gen 25089
mp 382 24890 25090
intro 25091
spec 203 1 2737
mp 197 25093 23794
intro 25094
gen 25095
mp 363 25092 25096
intro 25097
= 663 22992
imp 25099 89
all 25100
imp 25101 89
imp 25102 89
all 25103
imp 25104 89
= 20416 22060
imp 25106 89
all 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
spec 25110 1 2737
= 337 335
spec 25100 5 2737
+ 132 7073
= 1 25116
refl 335
law 25118
subst 25117 335 337 2737 25119
mp 25114 25115 25120
intro 25121
mp 25102 25113 25122
intro 25123
mp 25112 2737 25124
intro 25125
gen 25126
mp 340 2737 25127
intro 25128
dne 25129
mp 25105 2737 25130
intro 25131
gen 25132
mp 343 2737 25133
intro 25134
dne 25135
intro 25136
gen 25137
gen 25138
gen 25139
mp 357 25098 25140
intro 25141
= 336 117
imp 25143 89
all 25144
imp 25145 89
+ 117 151
= 336 25147
imp 25148 89
all 25149
imp 25150 89
= 336 151
imp 25152 89
all 25153
imp 25154 89
= 585 7202
imp 25156 89
all 25157
imp 25158 89
= 585 132
imp 25160 89
all 25161
imp 25162 89
imp 25159 25163
imp 23169 25164
= 751 18
imp 25166 89
all 25167
imp 25168 89
= 751 17
imp 25170 89
all 25171
imp 25172 89
imp 25169 25173
imp 23210 25174
all 25175
spec 316 117 2737
spec 25176 17 25177
spec 25165 153 25178
= 153 153
spec 25153 5 2737
refl 153
law 25182
mp 25180 25181 25183
intro 25184
mp 25155 25179 25185
= 295 318
spec 25149 1 2737
= 334 1
= 1 25147
refl 318
law 25191
subst 25190 318 319 2737 25192
+ 0 334
= 1 25194
= 25194 1
+ 0 7150
spec 3 7150 2737
= 25194 2
refl 319
law 25200
subst 25199 295 7150 16887 25201
subst 25196 25197 7150 25198 25202
subst 25195 319 7150 25203 25201
subst 25189 7150 319 25204 16887
subst 25189 319 318 25193 25205
mp 25187 25188 25206
intro 25207
mp 25151 25186 25208
mp 25146 2737 25209
intro 25210
gen 25211
mp 322 2737 25212
intro 25213
dne 25214
mp 299 2737 25215
intro 25216
gen 25217
mp 325 2737 25218
intro 25219
dne 25220
intro 25221
gen 25222
gen 25223
mp 333 25142 25224
intro 25225
= 295 15406
imp 25227 89
all 25228
imp 25229 89
= 336 17
imp 25231 89
all 25232
imp 25233 89
= 336 18
imp 25235 89
all 25236
imp 25237 89
imp 25238 21663
imp 25234 25239
= 585 17
imp 25241 89
all 25242
imp 25243 89
= 585 18
imp 25245 89
all 25246
imp 25247 89
imp 25248 23169
imp 25244 25249
all 25250
spec 311 17 2737
spec 25251 1 25252
spec 25240 5 25253
mp 307 25254 2737
subst 21663 8 13 3007 2737
mp 25230 25255 25256
intro 25257
intro 25258
gen 25259
gen 25260
gen 25261
mp 317 25226 25262
intro 25263
= 336 616
imp 25265 89
all 25266
= 585 117
imp 25268 89
all 25269
imp 25270 89
+ 2297 1
= 25272 132
imp 25273 89
all 25274
imp 25275 89
spec 92 132 2737
subst 23210 0 17 23826 25277
intro 25278
imp 4835 89
all 25280
imp 25281 89
spec 293 17 2737
+ 0 132
= 20438 25284
imp 25285 89
all 25286
imp 25287 89
+ 0 5
= 7203 25289
imp 25290 89
all 25291
imp 25292 89
= 133 0
imp 25294 89
all 25295
imp 25296 89
imp 25293 25297
+ 1193 1
= 25299 18
imp 25300 89
all 25301
imp 25302 89
imp 25303 13550
all 25304
spec 171 17 2737
spec 25305 0 25306
spec 25298 117 25307
= 25272 25284
imp 25309 89
all 25310
imp 25311 89
= 20438 2297
imp 25313 89
all 25314
imp 25315 89
= 23105 2256
imp 25317 89
all 25318
imp 25319 89
+ 2256 1
= 25321 5
imp 25322 89
all 25323
imp 25324 89
imp 25325 23117
imp 25320 25326
+ 0 117
spec 23131 616 23132
spec 25327 25328 25329
= 584 616
= 9289 1
imp 25332 23117
spec 115 584 2737
spec 25333 616 25334
= 1 2297
refl 616
law 25337
subst 25336 616 584 20451 25338
mp 25331 25335 25339
mp 25316 25330 25340
= 133 25284
imp 25342 89
all 25343
imp 25344 89
= 25321 453
imp 25346 89
all 25347
imp 25348 89
imp 13307 25325
imp 25349 25350
+ 4727 1
= 25352 17
imp 25353 89
all 25354
imp 25355 89
= 25352 5
imp 25357 89
all 25358
imp 25359 89
imp 113 25360
imp 25356 25361
all 25362
spec 130 616 2737
spec 25363 117 25364
spec 25351 25328 25365
mp 25276 25366 2737
= 117 25328
spec 14974 25328 14975
= 1 25284
spec 3 117 2737
refl 25328
law 25372
subst 25370 25328 117 25371 25373
mp 25368 25369 25374
mp 25345 25367 25375
mp 25312 25341 25376
mp 25288 25308 25377
mp 25282 25283 25378
mp 401 25279 25379
intro 25380
= 21793 132
imp 25382 89
all 25383
imp 25384 89
= 25272 582
imp 25386 89
all 25387
imp 25388 89
= 25321 7074
imp 25390 89
all 25391
imp 25392 89
+ 7074 1
= 25394 5
imp 25395 89
all 25396
imp 25397 89
imp 25398 25325
imp 25393 25399
spec 25363 336 25364
spec 25400 117 25401
= 616 336
= 2297 1
imp 25404 25325
spec 115 616 2737
spec 25405 336 25406
= 1 582
refl 336
law 25409
subst 25408 336 616 2737 25410
mp 25403 25407 25411
mp 25389 25402 25412
= 23665 132
imp 25414 89
all 25415
imp 25416 89
= 21793 7073
imp 25418 89
all 25419
imp 25420 89
= 25394 7076
imp 25422 89
all 25423
imp 25424 89
+ 7076 1
= 25426 5
imp 25427 89
all 25428
imp 25429 89
imp 25430 25398
imp 25425 25431
+ 7077 1
= 25433 17
imp 25434 89
all 25435
imp 25436 89
= 25433 5
imp 25438 89
all 25439
imp 25440 89
imp 113 25441
imp 25437 25442
all 25443
spec 130 336 2737
spec 25444 334 25445
spec 25432 117 25446
= 25394 749
imp 25448 89
all 25449
imp 25450 89
imp 113 25451
imp 5773 25452
+ 8844 1
= 25454 8506
imp 25455 89
all 25456
imp 25457 89
imp 113 25458
imp 5815 25459
all 25460
= 3263 117
imp 25462 89
all 25463
imp 25464 89
+ 22544 1
= 25466 153
imp 25467 89
all 25468
imp 25469 89
imp 113 25470
imp 25465 25471
all 25472
all 25473
spec 162 132 2737
spec 25474 132 25475
spec 25461 1 25476
spec 25453 5 25477
spec 97 132 2737
mp 5218 25478 25479
mp 209 25480 24701
mp 25421 25447 25481
= 334 117
= 7073 1
imp 25484 25430
spec 115 334 2737
spec 25485 117 25486
mp 25483 25487 2737
mp 25417 25482 25488
mp 25385 25413 25489
mp 25276 25381 25490
mp 25271 2737 25491
intro 25492
= 751 132
imp 25494 89
all 25495
imp 25496 89
spec 25495 1 2737
= 22992 2297
= 9248 4037
= 749 132
imp 25500 25501
= 8854 13
= 8844 5
imp 25503 25504
all 25505
spec 46 585 2737
spec 25506 117 25507
spec 25502 132 25508
= 750 1
+ 7073 585
+ 7076 749
= 25512 1
* 453 25
* 748 140
= 25515 1
= 25515 751
refl 25514
law 25518
subst 25517 25 5 2737 25519
subst 25516 582 2297 2737 25520
= 1 25515
* 748 118
+ 7076 751
= 25523 25524
spec 8641 17 8642
spec 25525 1 25526
subst 25522 25514 25511 25527 25519
subst 25513 25514 2297 25521 25528
= 750 9248
= 1 7076
refl 7073
law 25532
subst 25531 7073 132 2737 25533
refl 22992
law 25535
subst 25530 132 7073 25534 25536
subst 25510 25511 2297 25529 25537
mp 25499 25509 25538
mp 25268 25498 25539
intro 25540
mp 25497 2737 25541
intro 25542
gen 25543
mp 112 2737 25544
intro 25545
dne 25546
mp 25271 2737 25547
intro 25548
mp 205 25493 25549
intro 25550
dne 25551
mp 25271 2737 25552
intro 25553
gen 25554
mp 25267 2737 25555
intro 25556
dne 25557
mp 25234 2737 25558
intro 25559
gen 25560
mp 298 2737 25561
intro 25562
dne 25563
intro 25564
intro 25565
gen 25566
gen 25567
gen 25568
mp 312 25264 25569
intro 25570
spec 219 1 2737
spec 218 0 25572
mp 292 25573 2737
mp 102 25574 16979
intro 25575
gen 25576
mp 294 25571 25577
intro 25578
spec 20701 1 2737
= 868 1
subst 534 5 275 2737 2988
* 19949 1
* 19949 5
= 25584 1
+ 55 55
+ 940 940
= 25587 1
+ 1 55
+ 5 940
= 25590 8
refl 25589
law 25592
subst 25591 55 1 9250 25593
= 25587 19111
refl 25586
law 25596
subst 25595 55 1 9250 25597
subst 25588 25589 275 25594 25598
= 25583 25586
spec 7130 51 7131
spec 25600 1 25601
subst 25585 25586 275 25599 25602
= 868 64
refl 257
law 25605
subst 25604 245 19949 19965 25606
subst 25581 25583 275 25603 25607
subst 25581 275 5 25582 25608
mp 280 25580 25609
intro 25610
mp 20703 2737 25611
intro 25612
gen 25613
mp 278 2737 25614
intro 25615
dne 25616
intro 25617
mp 284 2737 25618
spec 879 1 2737
= 1 868
subst 25621 257 5 2737 25606
subst 495 257 275 25608 25622
mp 276 25620 25623
intro 25624
mp 881 2737 25625
intro 25626
gen 25627
mp 282 2737 25628
intro 25629
dne 25630
intro 25631
mp 285 25619 25632
intro 25633
gen 25634
mp 289 25579 25635
intro 25636
= 8 51
imp 25638 89
all 25639
imp 25640 89
spec 218 51 25572
spec 236 51 17199
mp 266 2737 2737
intro 25644
intro 25645
mp 268 2737 25646
intro 25647
dne 25648
spec 243 51 2737
mp 252 25649 25650
mp 256 2737 2737
intro 25652
intro 25653
mp 264 25651 25654
intro 25655
dne 25656
mp 256 25643 25657
mp 25641 25642 25658
mp 361 25659 23588
intro 25660
intro 25661
gen 25662
gen 25663
mp 274 25637 25664
intro 25665
gen 23816
mp 244 25666 25667
intro 25668
+ 17909 1
= 25670 924
imp 25671 89
all 25672
imp 25673 89
= 7203 18
imp 25675 89
all 25676
imp 25677 89
imp 25678 14934
all 25679
spec 171 5 2737
spec 25680 1 25681
spec 169 51 25682
= 174 924
imp 25684 89
all 25685
imp 25686 89
= 25670 173
imp 25688 89
all 25689
imp 25690 89
+ 16362 1
= 25692 364
imp 25693 89
all 25694
imp 25695 89
= 25692 5
imp 25697 89
all 25698
imp 25699 89
imp 5581 25700
imp 25696 25701
+ 15605 1
= 25703 17
imp 25704 89
all 25705
imp 25706 89
= 25703 5
imp 25708 89
all 25709
imp 25710 89
imp 113 25711
imp 25707 25712
all 25713
spec 130 924 2737
spec 25714 6 25715
spec 25702 17935 25716
= 924 6
imp 17911 25700
spec 115 924 2737
spec 25719 6 25720
subst 19665 6 6721 17924 25043
subst 17911 6721 6 25722 17908
mp 25718 25721 25723
mp 25691 25717 25724
= 7 924
imp 25726 89
all 25727
imp 25728 89
imp 191 5581
imp 24210 25730
spec 5590 198 5591
spec 25731 17935 25732
mp 178 25733 2737
= 198 17935
imp 17934 191
spec 115 198 2737
spec 25736 17935 25737
subst 17938 17935 239 17937 17952
subst 17934 239 17935 25739 17954
mp 25735 25738 25740
mp 25729 25734 25741
mp 25687 25725 25742
mp 25674 25683 25743
intro 25744
gen 25745
gen 25746
mp 238 25669 25747
intro 25748
imp 122 89
= 226 225
* 117 198
= 225 25752
imp 25753 4694
imp 1912 25754
= 25752 226
imp 25756 494
imp 14934 25757
all 25758
spec 231 5 2737
spec 25759 17 25760
spec 25755 1 25761
imp 19622 1090
spec 211 17 2737
spec 25763 5 25764
mp 25750 25765 2737
mp 1101 25762 25766
* 117 6
= 1 25768
refl 225
law 25770
subst 25769 225 226 2737 25771
mp 25751 25767 25772
subst 534 5 17 25773 2988
mp 37 2737 25774
intro 25775
= 25752 225
imp 25777 4692
imp 137 25778
* 132 198
= 25780 226
imp 25781 21833
imp 13550 25782
all 25783
spec 231 17 2737
spec 25784 5 25785
spec 25779 1 25786
mp 122 25787 2737
mp 227 25788 2737
mp 37 2737 25789
intro 25790
mp 25750 25776 25791
intro 25792
dne 25793
intro 25794
gen 25795
gen 25796
gen 25797
mp 235 25749 25798
intro 25799
= 19132 0
= 132 133
= 1 5731
refl 5650
law 25804
subst 25803 5650 117 16369 25805
subst 25802 0 1 23249 25806
subst 10144 118 17 2737 25807
intro 25808
= 25038 0
= 8785 0
imp 25811 196
spec 223 64 2737
spec 25812 1 25813
+ 8698 5
= 25815 1
= 1 19631
mulS 1 5
law 25818
refl 19132
law 25820
subst 25817 19132 25038 25819 25821
subst 25816 19132 0 2737 25822
mp 25810 25814 25823
mp 196 25809 25824
intro 25825
+ 25768 19132
+ 25768 0
= 25827 25828
+ 1 19631
= 25830 17940
= 19631 0
imp 25831 25832
+ 1 19636
= 25834 13
= 19636 5
imp 25835 25836
all 25837
spec 46 19132 2737
spec 25838 0 25839
spec 25833 25768 25840
* 132 173
+ 25842 19631
= 25843 1
* 118 6
* 7202 173
= 25846 1
* 17 6
* 117 173
= 25849 1
+ 25842 0
= 1 25851
add0 25768
law 25853
refl 25828
law 25855
subst 25852 25828 25768 25854 25856
= 1 25842
refl 25768
law 25859
subst 25858 25768 25848 2737 25860
subst 25850 25768 25828 25857 25861
* 1 173
= 25846 25863
refl 25845
law 25865
subst 25864 118 17 2737 25866
subst 25847 25848 25828 25862 25867
+ 7990 117
+ 64 25869
+ 1 25870
= 1 25846
* 13560 6721
* 22946 17892
= 25874 1
+ 1 64
+ 25876 25869
+ 18166 1
+ 5 8785
= 25878 25879
spec 22 64 15397
spec 25880 25869 25881
* 1 6721
* 117 6721
+ 25883 25884
* 5 17892
* 132 17892
+ 25886 25887
= 25888 1
+ 25876 25884
+ 18166 25887
= 25891 25878
= 25887 1
+ 117 7990
spec 15822 7990 15823
+ 16219 153
* 132 51
+ 25897 151
= 25898 1
+ 117 153
+ 132 151
= 25901 133
refl 25900
law 25903
subst 25902 153 7990 16739 25904
= 25898 18476
spec 53 117 2737
refl 25896
law 25908
subst 25906 16219 117 25907 25909
subst 25899 25900 25894 25905 25910
* 132 239
+ 25897 336
= 25912 25913
spec 18244 51 18245
spec 25914 5 25915
subst 25893 25896 25894 25911 25916
subst 25893 25894 25869 25895 25917
refl 25890
law 25919
subst 25892 25884 25869 25918 25920
+ 1 25887
= 25888 25922
= 25886 1
+ 52 64
+ 5905 8698
+ 1 8698
= 25926 25927
refl 25925
law 25929
subst 25928 52 1 5908 25930
spec 15510 5 15511
subst 25924 25925 25876 25931 25932
refl 25885
law 25934
subst 25923 25883 25876 25933 25935
subst 25889 25890 25877 25921 25936
* 22946 1
+ 59 336
= 25938 25939
spec 79 117 15521
spec 25940 6721 25941
subst 25875 25885 25877 25937 25942
subst 25875 25877 25871 25882 25943
* 13560 6
* 22946 173
= 25946 25938
refl 25945
law 25948
subst 25947 6 6721 17924 25949
spec 15822 1 15823
subst 25864 118 13560 25951 25866
subst 25847 25945 25873 25950 25952
subst 25847 25873 25871 25944 25953
subst 25872 25845 25871 25954 25866
+ 25869 25876
+ 8037 132
+ 25957 18166
= 25958 1
+ 64 117
+ 1 25960
+ 7990 25961
+ 8698 132
+ 5 25963
+ 8037 25964
= 25965 1
+ 7990 25960
+ 1 25967
+ 8037 25963
+ 5 25969
= 25970 8
+ 8037 8785
+ 8698 17351
= 25972 25973
spec 18368 64 18369
spec 25974 117 25975
refl 25968
law 25977
subst 25971 25967 25870 25976 25978
spec 18368 1 18369
spec 17353 25960 25980
subst 25966 25968 25871 25979 25981
+ 117 25876
+ 7990 25983
+ 132 18166
+ 8037 25985
= 25986 17351
= 25985 1
+ 117 64
+ 1 25989
+ 132 8698
+ 5 25991
= 25992 8
spec 15822 64 15823
refl 25990
law 25995
subst 25993 25989 25960 25994 25996
spec 15843 64 15844
subst 25988 25990 25961 25997 25998
refl 25984
law 26000
subst 25987 25983 25961 25999 26001
+ 25957 1
+ 8037 133
= 26003 26004
+ 7992 5
+ 26006 1
= 26007 18364
all 26008
spec 23 7990 2737
spec 26009 117 26010
spec 26005 25876 26011
subst 25959 25984 25962 26002 26012
subst 25959 25962 25871 25982 26013
+ 25869 19132
+ 25957 19631
= 26016 26003
= 19631 1
= 19631 59
subst 26019 6 6721 17924 25821
subst 26018 25883 25876 25933 26020
refl 26015
law 26022
subst 26017 19132 25876 26021 26023
= 25843 25830
= 25842 1
= 25842 336
subst 26027 6 6721 17924 25860
subst 26026 25884 25869 25918 26028
refl 25827
law 26030
subst 26025 25768 25869 26029 26031
subst 25844 26015 25956 26024 26032
subst 25844 25956 25871 26014 26033
subst 25844 25871 25845 25955 26034
subst 25844 25845 25828 25868 26035
mp 25829 25841 26036
mp 25801 25826 26037
mp 4692 2737 26038
intro 26039
gen 26040
mp 121 2737 26041
intro 26042
dne 26043
intro 26044
intro 26045
gen 26046
gen 26047
gen 26048
mp 232 25800 26049
intro 26050
+ 5 198
= 26052 0
= 198 0
imp 26053 26054
imp 222 26055
all 26056
= 17940 0
imp 26058 2388
ind 222
mp 26059 26060 5571
= 9 0
nz 8
law 26063
s 18
= 26065 1
+ 17 6
= 1 26067
addS 5 1
law 26069
refl 26052
law 26071
subst 26068 26052 9 26070 26072
subst 26066 26052 0 2737 26073
mp 26062 26064 26074
intro 26075
dne 26076
intro 26077
intro 26078
gen 26079
mp 26057 26061 26080
gen 26081
mp 224 26051 26082
intro 26083
spec 12717 1 12718
mp 113 26085 2737
mp 192 26086 2737
mp 191 5593 26087
mp 209 26088 2737
mp 5576 5577 26089
intro 26090
dne 26091
intro 26092
intro 26093
gen 26094
gen 26095
mp 220 26084 26096
intro 26097
mp 197 25093 2737
spec 1905 1 2737
= 4808 1
= 1 138
refl 140
law 26103
subst 26102 140 17 2737 26104
subst 507 17 140 26105 4720
= 4808 133
+ 51 13560
+ 117 198
+ 132 6
= 1 26110
= 26110 1
+ 117 239
+ 132 6721
= 26114 1
+ 51 118
+ 51 7202
= 26117 239
refl 26116
law 26119
subst 26118 118 13560 25951 26120
+ 132 239
+ 51 133
= 26122 26123
spec 15834 51 15835
spec 26124 1 26125
subst 26115 26116 26108 26121 26126
= 26110 133
refl 26109
law 26129
subst 26128 198 239 17954 26130
subst 26112 26113 26108 26127 26131
subst 26111 26109 26108 26132 26130
+ 16174 1
+ 15583 5
= 26135 1
+ 15583 1
= 26137 26123
spec 6725 117 6726
spec 26138 1 26139
subst 26136 26116 26108 26121 26140
= 4808 13
refl 474
law 26143
subst 26142 364 16174 16379 26144
subst 26101 26134 26108 26141 26145
subst 26101 26108 26109 26133 26146
subst 26107 198 5 18686 26147
subst 26101 140 17 26106 26148
mp 1866 26100 26149
intro 26150
mp 1907 2737 26151
intro 26152
gen 26153
mp 201 26099 26154
intro 26155
dne 26156
mp 1869 2737 26157
intro 26158
= 117 118
subst 26160 0 1 23249 23255
subst 2724 25 5 2737 26161
mp 37 2737 26162
intro 26163
dne 26164
mp 1869 2737 26165
intro 26166
mp 197 26159 26167
intro 26168
dne 26169
mp 1869 2737 26170
intro 26171
gen 26172
mp 112 2737 26173
intro 26174
dne 26175
intro 26176
intro 26177
gen 26178
gen 26179
mp 216 26098 26180
intro 26181
= 8 173
imp 26183 89
all 26184
imp 26185 89
imp 935 26186
all 26187
imp 211 26188
all 26189
imp 102 89
imp 26191 292
all 26192
ind 211
mp 102 2737 16979
intro 26195
dne 26196
intro 26197
gen 26198
mp 26193 26194 26199
= 25 364
imp 26201 89
all 26202
imp 26203 89
spec 180 1 2737
spec 179 17 26205
spec 25763 1 2737
imp 1319 24190
spec 180 17 2737
spec 26208 1 26209
mp 126 26210 2737
subst 4700 198 5 18686 26211
mp 1869 2737 26212
intro 26213
mp 1036 26207 26214
mp 1028 26206 26215
subst 19618 198 5 18686 26216
mp 26204 2737 26217
intro 26218
gen 26219
mp 201 26099 26220
intro 26221
dne 26222
mp 26186 2737 26223
intro 26224
spec 102 6 2737
subst 19547 0 1 23249 26226
mp 26186 2737 26227
intro 26228
mp 197 26225 26229
intro 26230
dne 26231
intro 26232
gen 26233
intro 26234
gen 26235
mp 26190 26200 26236
mp 212 26182 26237
intro 26238
imp 26054 89
= 6 198
imp 26241 89
all 26242
imp 26243 89
imp 26240 26244
imp 203 26245
all 26246
imp 2388 89
= 0 198
imp 26249 89
all 26250
imp 26251 89
imp 26248 26252
ind 203
mp 2388 2737 5570
intro 26255
dne 26256
intro 26257
mp 26253 26254 26258
= 198 198
spec 26242 1 2737
refl 198
law 26262
mp 26260 26261 26263
intro 26264
intro 26265
intro 26266
gen 26267
mp 26247 26259 26268
mp 204 26239 26269
intro 26270
spec 115 1 2737
spec 114 5 26272
mp 247 26273 22409
mp 209 5594 26274
mp 5576 5577 26275
intro 26276
intro 26277
gen 26278
gen 26279
mp 195 26271 26280
intro 26281
nz 1
law 26283
= 26052 5640
+ 1 6
= 26286 17940
= 6 0
imp 26287 26288
+ 1 173
= 26290 13
= 173 5
imp 26291 26292
all 26293
spec 46 198 2737
spec 26294 0 26295
spec 26289 5 26296
= 26067 1
subst 17891 5 5640 23347 2737
+ 17 6721
= 26300 1
+ 17 239
= 26302 17901
spec 15677 51 15678
spec 26303 1 26304
subst 26301 6723 17888 17899 26305
= 26067 25
subst 26307 198 239 17954 26072
subst 26298 16833 17888 26306 26308
subst 26298 17888 7 17929 26309
subst 26298 7 5640 26299 26310
mp 26285 26297 26311
mp 26054 26284 26312
mp 89 2737 26313
intro 26314
gen 26315
mp 184 2737 26316
intro 26317
dne 26318
intro 26319
gen 26320
mp 187 26282 26321
intro 26322
spec 24208 1 2737
+ 364 5
= 26325 198
subst 534 5 25 23229 2988
= 26325 1
+ 51 42
s 25
s 140
= 1 26331
= 26331 1
+ 42 51
+ 643 51
= 26335 1
+ 1 17892
spec 16834 17 16836
+ 1 17909
+ 5 16362
= 26340 8
refl 26339
law 26342
subst 26341 17909 17892 18309 26343
= 23037 15675
spec 22 17 15397
spec 26345 51 26346
subst 26336 26339 26337 26344 26347
subst 26336 26337 26329 26338 26348
s 42
= 1 26335
+ 42 0
s 26352
+ 643 0
s 26354
= 26355 198
add0 42
law 26357
refl 26353
law 26359
subst 26356 26352 42 26358 26360
addS 42 0
law 26362
subst 26336 26353 26350 26361 26363
refl 26334
law 26365
subst 26351 26334 26350 26364 26366
= 26331 198
refl 26330
law 26369
subst 26368 25 42 22626 26370
subst 26333 26350 26334 26367 26371
subst 26333 26334 26329 26349 26372
subst 26332 26330 26329 26373 26370
+ 16174 5
= 26375 1
+ 51 140
= 26377 239
refl 17901
law 26379
subst 26378 25 42 22626 26380
= 26134 26116
spec 6725 17 6726
spec 26382 1 26383
subst 26376 17901 26329 26381 26384
= 26325 13
refl 174
law 26387
subst 26386 173 17892 18324 26388
subst 26328 17900 26329 26385 26389
subst 26328 26329 26330 26374 26390
subst 26326 25 5 26327 26391
mp 175 26324 26392
intro 26393
mp 24210 2737 26394
intro 26395
gen 26396
mp 112 2737 26397
intro 26398
dne 26399
intro 26400
gen 26401
gen 26402
mp 181 26323 26403
intro 26404
spec 135 1 2737
+ 118 5
= 26407 18
= 7203 118
= 7202 117
imp 26409 26410
= 13256 8
= 13255 5
imp 26412 26413
all 26414
spec 40 118 2737
spec 26415 17 26416
spec 26411 5 26417
+ 7202 17
= 26419 1
+ 1 643
+ 138 5
= 1 26422
= 26422 1
+ 581 5
= 26425 1
+ 5 13560
spec 32 117 15693
+ 17 7202
= 26429 25
refl 15675
law 26431
subst 26430 118 13560 25951 26432
+ 17 133
= 23046 26434
spec 15356 117 15357
spec 26435 1 26436
subst 26426 15675 26427 26433 26437
subst 26426 26427 26421 26428 26438
= 26422 13
refl 164
law 26441
subst 26440 140 643 22899 26442
subst 26424 23037 26421 26439 26443
subst 26423 164 26421 26444 26442
+ 13560 5
+ 22946 17
= 26447 1
+ 1 140
+ 5 138
= 26450 8
refl 26449
law 26452
subst 26451 140 643 22899 26453
+ 22946 1
= 26455 15842
spec 22 117 15397
spec 26456 5 26457
subst 26448 26449 26421 26454 26458
= 26419 42
refl 26407
law 26461
subst 26460 118 13560 25951 26462
subst 26420 26446 26421 26459 26463
subst 26420 26421 164 26445 26464
subst 26420 164 18 2737 26465
mp 26408 26418 26466
mp 119 26406 26467
intro 26468
mp 137 2737 26469
intro 26470
gen 26471
mp 167 2737 26472
intro 26473
dne 26474
intro 26475
gen 26476
gen 26477
gen 26478
mp 172 26405 26479
intro 26480
+ 8493 1
= 26482 151
imp 26483 89
all 26484
imp 26485 89
+ 8495 1
= 26487 8493
imp 26488 89
all 26489
imp 26490 89
+ 7990 336
+ 8493 26492
= 26493 151
spec 26489 26492 2737
+ 8037 64
+ 8495 26496
= 26497 7150
= 1 15254
refl 1193
law 26500
subst 26499 1193 132 2737 26501
subst 2929 132 1193 26502 2985
* 15254 5
+ 8037 26504
+ 8495 26505
* 15254 1
= 26506 26507
= 1 7202
refl 118
law 26510
subst 26509 118 17 2737 26511
subst 507 17 118 26512 4720
= 26506 1
+ 7990 7992
+ 8553 26515
+ 64 26516
* 1193 118
* 15254 7202
= 1 26519
= 26519 1
* 22953 13560
+ 17 748
* 26523 22946
= 26524 1
+ 64 7990
+ 8553 7992
+ 26526 26527
+ 8698 8037
+ 8555 8009
+ 26529 26530
= 26531 1
+ 7990 26527
+ 64 26533
+ 8037 26530
+ 8698 26535
= 26536 8785
+ 8037 15328
+ 8555 17351
= 26538 26539
spec 18368 8553 18369
spec 26540 7992 26541
refl 26534
law 26543
subst 26537 26533 26516 26542 26544
+ 26529 1
= 26546 25973
spec 9713 7990 9714
spec 26547 26527 26548
subst 26532 26534 26517 26545 26549
* 5 13560
* 453 13560
+ 26551 26552
* 17 22946
* 748 22946
+ 26554 26555
= 26556 1
+ 26526 26552
+ 26529 26555
= 26559 26546
= 26555 1
+ 585 8493
+ 749 8495
= 26563 1
+ 8553 8493
+ 8555 8495
= 26566 15328
refl 26565
law 26568
subst 26567 8493 7992 8498 26569
+ 1 8495
= 26563 26571
refl 26562
law 26573
subst 26572 585 8553 8566 26574
subst 26564 26565 26527 26570 26575
* 748 8
+ 749 751
= 26577 26578
spec 8641 1 8642
spec 26579 117 26580
subst 26561 26562 26527 26576 26581
refl 26558
law 26583
subst 26560 26552 26527 26582 26584
+ 1 26555
= 26556 26586
= 26554 1
+ 59 7990
+ 69 8037
= 26590 18188
refl 26589
law 26592
subst 26591 59 64 8799 26593
spec 72 117 9234
subst 26588 26589 26526 26594 26595
refl 26553
law 26597
subst 26587 26551 26526 26596 26598
subst 26557 26558 26528 26585 26599
* 26523 1
+ 70 751
= 26601 26602
spec 8833 453 8834
spec 26603 13560 26604
subst 26525 26553 26528 26600 26605
subst 26525 26528 26517 26550 26606
* 22953 118
* 26523 7202
= 26609 26601
refl 26608
law 26611
subst 26610 118 13560 25951 26612
* 1 7202
= 26519 26614
spec 6806 5 6807
refl 26518
law 26617
subst 26615 1193 22953 26616 26618
subst 26521 26608 26522 26613 26619
subst 26521 26522 26517 26607 26620
subst 26520 26518 26517 26621 26618
+ 8553 7990
+ 64 26623
+ 7992 26624
+ 8555 8037
+ 8698 26626
+ 8009 26627
= 26628 1
+ 7992 26623
+ 64 26630
+ 8009 26626
+ 8698 26632
= 26633 8785
= 26632 1
+ 7992 7990
+ 8553 26636
+ 8009 8037
+ 8555 26638
= 26639 15328
+ 8009 1
+ 1 8009
= 26641 26642
spec 15 7992 2737
spec 26643 7990 26644
refl 26637
law 26646
subst 26640 26636 26515 26645 26647
+ 8009 15328
+ 8555 26641
= 26649 26650
+ 8031 8
+ 8031 1
+ 5 26653
= 26652 26654
all 26655
spec 34 7992 2737
spec 26656 8553 26657
spec 26651 7990 26658
subst 26635 26637 26516 26648 26659
refl 26631
law 26661
subst 26634 26630 26516 26660 26662
+ 8009 8785
+ 8698 26641
= 26664 26665
spec 26656 64 26657
spec 26666 26623 26667
subst 26629 26631 26517 26663 26668
* 1193 1
+ 7990 26670
+ 7992 26671
+ 8009 26505
= 26673 26641
= 26505 1
+ 64 8553
+ 7990 26676
+ 8698 8555
+ 8037 26678
= 26679 1
+ 7990 8553
+ 64 26681
+ 8037 8555
+ 8698 26683
= 26684 8785
spec 18189 8553 18190
refl 26682
law 26687
subst 26685 26681 26623 26686 26688
spec 25974 8553 25975
subst 26680 26682 26624 26689 26690
= 26505 17351
= 26504 1
* 22953 1
* 26523 5
= 26695 1
+ 59 585
+ 69 749
= 26698 1
+ 64 585
+ 8698 749
= 26701 8785
refl 26700
law 26703
subst 26702 585 8553 8566 26704
= 26698 9248
refl 26697
law 26707
subst 26706 59 64 8799 26708
subst 26699 26700 26676 26705 26709
spec 26603 1 26604
subst 26696 26697 26676 26710 26711
= 26504 64
refl 26670
law 26714
subst 26713 1193 22953 26616 26715
subst 26693 26694 26676 26712 26716
refl 26671
law 26718
subst 26692 26670 26676 26717 26719
subst 26675 26677 26624 26691 26720
refl 26672
law 26722
subst 26674 26671 26624 26721 26723
+ 1 26505
= 26506 26725
+ 8493 26671
refl 26727
law 26728
subst 26726 8493 7992 8498 26729
subst 26514 26672 26625 26724 26730
subst 26514 26625 26517 26669 26731
subst 26514 26517 26518 26622 26732
subst 26508 118 17 26513 26733
subst 26498 1193 132 26503 26734
mp 26494 26495 26735
intro 26736
mp 26491 2737 26737
intro 26738
gen 26739
mp 121 2737 26740
intro 26741
dne 26742
mp 26486 2737 26743
intro 26744
gen 26745
mp 136 2737 26746
intro 26747
dne 26748
intro 26749
intro 26750
gen 26751
gen 26752
gen 26753
gen 26754
mp 163 26481 26755
intro 26756
+ 1779 1
= 26758 138
imp 26759 89
all 26760
imp 26761 89
+ 4491 1
= 26763 1779
imp 26764 89
all 26765
imp 26766 89
+ 1779 8
= 26768 138
spec 26765 8 2737
+ 4491 18
= 26771 13560
= 26771 23152
= 26771 1
+ 5 20522
+ 1 26775
+ 1193 118
+ 15254 7202
= 1 26778
= 26778 1
+ 22953 13560
+ 26523 22946
= 26782 1
+ 1 20522
+ 5 26784
spec 32 20522 15693
+ 453 13560
+ 5 26787
+ 748 22946
+ 17 26789
= 26790 25
= 26789 1
+ 1 1779
+ 5 4491
= 26794 8
spec 6806 117 6807
refl 26793
law 26797
subst 26795 1779 20522 26796 26798
spec 6693 1 6694
spec 22586 117 26800
subst 26792 26793 26784 26799 26801
refl 26788
law 26803
subst 26791 26787 26784 26802 26804
+ 26523 1
+ 17 1632
= 26806 26807
spec 15356 453 15357
spec 26808 13560 26809
subst 26783 26788 26785 26805 26810
subst 26783 26785 26776 26786 26811
+ 22953 118
+ 26523 7202
= 26814 26806
refl 26813
law 26816
subst 26815 118 13560 25951 26817
+ 1 7202
= 26778 26819
refl 26777
law 26821
subst 26820 1193 22953 26616 26822
subst 26780 26813 26781 26818 26823
subst 26780 26781 26776 26812 26824
subst 26779 26777 26776 26825 26822
+ 20522 13
+ 23473 15406
= 26828 1
+ 1 22953
+ 117 26830
+ 5 26523
+ 132 26832
= 26833 1
+ 117 22953
+ 1 26835
+ 132 26523
+ 5 26837
= 26838 8
+ 132 25
= 26840 26434
spec 15834 5 15835
spec 26841 453 26842
refl 26836
law 26844
subst 26839 26835 26775 26843 26845
spec 15843 22953 15844
subst 26834 26836 26776 26846 26847
+ 453 13
+ 117 26849
+ 748 15406
+ 132 26851
= 26852 133
= 26851 1
+ 1 1193
+ 5 15254
= 26856 8
refl 26855
law 26858
subst 26857 1193 22953 26616 26859
spec 22586 5 26800
subst 26854 26855 26830 26860 26861
refl 26850
law 26863
subst 26853 26849 26830 26862 26864
+ 23473 1
+ 132 1632
= 26866 26867
= 25299 15831
all 26869
spec 23 117 2737
spec 26870 453 26871
spec 26868 13 26872
subst 26829 26850 26831 26865 26873
subst 26829 26831 26776 26848 26874
+ 20522 8
+ 23473 18
= 26877 26866
refl 26876
law 26879
subst 26878 8 13 3007 26880
+ 1 18
= 26771 26882
refl 26768
law 26884
subst 26883 1779 20522 26796 26885
subst 26774 26876 26827 26881 26886
subst 26774 26827 26776 26875 26887
subst 26774 26776 26777 26826 26888
subst 26773 118 17 26513 26889
subst 26772 1193 132 26503 26890
mp 26769 26770 26891
intro 26892
mp 26767 2737 26893
intro 26894
gen 26895
mp 121 2737 26896
intro 26897
dne 26898
mp 26762 2737 26899
intro 26900
gen 26901
mp 136 2737 26902
intro 26903
dne 26904
intro 26905
intro 26906
gen 26907
gen 26908
gen 26909
gen 26910
mp 150 26757 26911
intro 26912
= 7204 17
spec 23662 8 2737
+ 453 18
= 26916 1
= 26916 13
= 1 13255
subst 26919 7202 117 2737 13384
subst 2992 117 7202 26920 2995
+ 1 22946
+ 13255 5
= 1 26923
= 26923 1
+ 13557 5
= 26926 1
+ 5 4037
spec 32 132 15693
+ 17 1193
= 26930 25
spec 9693 1 9694
refl 15842
law 26933
subst 26931 133 4037 26932 26934
+ 17 2990
= 23058 26936
spec 15356 132 15357
spec 26937 1 26938
subst 26927 15842 26928 26935 26939
subst 26927 26928 26922 26929 26940
= 26923 13
spec 9693 5 9694
refl 7203
law 26944
subst 26942 7202 22946 26943 26945
subst 26925 26455 26922 26941 26946
subst 26924 7203 26922 26947 26945
+ 132 13
+ 453 15406
= 26950 1
+ 5 13255
= 26952 8
refl 26819
law 26954
subst 26953 7202 22946 26943 26955
spec 22587 1 22588
spec 15833 5 26957
subst 26951 26819 26922 26956 26958
= 26916 2990
refl 7204
law 26961
subst 26960 8 13 3007 26962
subst 26917 26949 26922 26959 26963
subst 26917 26922 7203 26948 26964
subst 26918 7202 117 26921 26965
subst 26917 118 17 26513 26966
mp 26914 26915 26967
intro 26968
mp 23664 2737 26969
intro 26970
gen 26971
mp 121 2737 26972
intro 26973
dne 26974
mp 14934 2737 26975
intro 26976
gen 26977
mp 121 2737 26978
intro 26979
dne 26980
intro 26981
intro 26982
gen 26983
gen 26984
gen 26985
mp 131 26913 26986
intro 26987
= 5640 1
spec 111 0 2737
= 5642 1
subst 26991 5 1 2737 5900
mp 26989 26990 26992
intro 26993
intro 26994
gen 26995
gen 26996
mp 116 26988 26997
intro 26998
= 17935 198
spec 105 51 2737
= 1 6
subst 27002 198 239 17954 26263
subst 17939 239 198 27003 17937
mp 27000 27001 27004
intro 27005
gen 27006
mp 108 26999 27007
intro 27008
spec 100 1 2737
mp 3 27010 24026
intro 27011
gen 27012
mp 103 27009 27013
intro 27014
= 17940 1
spec 95 0 2737
mp 27016 27017 17944
intro 27018
gen 27019
mp 98 27015 27020
intro 27021
* 1 0
= 27023 0
spec 90 0 2737
mul0 1
law 27026
mp 27024 27025 27027
intro 27028
gen 27029
mp 93 27022 27030
intro 27031
* 69 198
* 17 226
= 27033 27034
imp 84 27035
all 27036
* 5 27023
= 2415 27038
ind 84
* 69 0
= 27041 1
= 21747 70
= 1 21743
refl 27023
law 27045
subst 27044 27023 0 27027 27046
refl 21743
law 27048
subst 27043 0 27023 27047 27049
= 1 21747
subst 27051 21743 0 21752 27049
subst 10091 21743 27038 27050 27052
mul0 59
law 27054
subst 27042 0 27038 27053 27055
mp 27039 27040 27056
* 412 6
= 27058 1
+ 82 69
* 412 5
+ 27061 412
= 27062 1
+ 83 69
+ 18609 412
= 27065 1
+ 59 5
* 17 27067
+ 69 17
* 117 27069
= 27070 295
= 1 25848
mulS 5 1
law 27073
refl 226
law 27075
subst 27072 226 27067 27074 27076
refl 27068
law 27078
subst 27071 27067 226 27077 27079
= 1 27070
* 117 387
+ 18609 295
= 27082 27083
spec 16232 59 16233
spec 27084 5 27085
subst 27081 27068 27064 27086 27079
subst 27066 27068 27034 27080 27087
= 27062 17697
refl 27060
law 27090
subst 27089 82 83 2737 27091
subst 27063 27064 27034 27088 27092
mulS 69 1
law 27094
subst 27059 27060 27034 27093 27095
intro 27096
gen 27097
mp 27037 27057 27098
gen 27099
gen 27100
mp 87 27032 27101
intro 27102
* 616 5
= 27104 1
* 1 18
* 5 616
= 27107 1
+ 8796 64
+ 7990 8698
= 27110 1
+ 70 64
+ 153 8698
= 27113 23555
spec 66 1 2737
spec 65 5 27115
refl 27112
law 27117
subst 27114 64 59 27116 27118
= 27110 25927
spec 65 17 27115
refl 27109
law 27122
subst 27120 8796 70 27121 27123
subst 27111 27112 77 27119 27124
* 5 118
+ 7990 59
= 27126 27127
spec 73 17 15496
spec 27128 5 27129
subst 27108 27109 77 27125 27130
* 616 1
* 1 616
= 27132 27133
spec 66 18 2737
spec 27134 1 27135
subst 27105 27106 77 27131 27136
gen 27137
gen 27138
gen 27139
mp 81 27103 27140
intro 27141
* 17 26052
+ 69 225
= 27143 27144
imp 72 27145
all 27146
* 5 17940
+ 59 21743
= 27148 27149
ind 72
* 17 5640
= 27152 1
= 69 1
+ 59 0
+ 69 0
= 27156 387
refl 27155
law 27158
subst 27157 0 21743 27052 27159
= 1 27156
add0 59
law 27162
subst 27161 27155 59 27163 27159
subst 27154 27155 27149 27160 27164
= 27152 70
refl 27148
law 27167
subst 27166 17940 1 17944 27168
subst 27153 59 27149 27165 27169
mp 27150 27151 27170
* 117 26067
= 27172 1
* 17 9
* 117 26065
= 27175 1
+ 68 17
* 117 18
+ 27178 117
= 27179 1
+ 71 17
+ 412 153
+ 27182 117
= 27183 1
+ 70 17
+ 69 27185
+ 153 117
+ 412 27187
= 27188 413
mulS 17 1
law 27190
subst 25769 225 27185 27191 25771
refl 27186
law 27193
subst 27189 27185 225 27192 27194
+ 27182 1
+ 412 23555
= 27196 27197
+ 24071 1
+ 479 8
= 27199 27200
all 27201
spec 23 69 2737
spec 27202 70 27203
spec 27198 17 27204
subst 27184 27186 27144 27195 27205
= 27179 13560
refl 27177
law 27208
subst 27207 68 71 2737 27209
subst 27180 27181 27144 27206 27210
mulS 17 8
law 27212
subst 27176 27177 27144 27211 27213
= 27172 295
refl 27143
law 27216
subst 27215 26052 9 26070 27217
subst 27173 27174 27144 27214 27218
intro 27219
gen 27220
mp 27147 27171 27221
gen 27222
gen 27223
mp 75 27142 27224
intro 27225
= 226 19459
imp 65 27227
all 27228
= 27023 48
ind 65
= 21743 1
= 1 695
refl 48
law 27234
subst 27233 48 0 22429 27235
subst 27232 0 48 27236 27027
mp 27230 27231 27237
= 25848 1
= 27069 1
+ 64 5
= 1 12733
spec 62 1 2737
spec 61 5 27243
refl 19459
law 27245
subst 27242 19459 27241 27244 27246
= 27069 42
refl 27067
law 27249
subst 27248 59 64 2737 27250
subst 27240 27241 19459 27247 27251
subst 27239 27067 19459 27252 27074
intro 27253
gen 27254
mp 27229 27238 27255
gen 27256
mp 67 27226 27257
intro 27258
* 6 198
+ 226 198
= 27260 27261
imp 61 27262
all 27263
+ 27023 0
= 24923 27265
ind 61
= 24927 1
= 1 21744
add0 27023
law 27270
refl 27265
law 27272
subst 27269 27265 27023 27271 27273
subst 10091 27023 27265 27274 27047
subst 27268 0 27265 27275 24931
mp 27266 27267 27276
* 173 6
= 27278 1
+ 974 173
= 27280 1
+ 60 6
+ 69 5
+ 27283 173
= 27284 1
+ 60 5
s 27286
+ 27283 17
s 27288
= 27289 1
+ 27067 1
s 27291
+ 27069 5
s 27293
= 27294 1
+ 27067 198
+ 27069 6
= 27297 26286
refl 27296
law 27299
subst 27298 27067 226 27077 27300
= 1 27297
addS 27067 1
law 27303
subst 27302 27296 27292 27304 27300
subst 27295 27296 27261 27301 27305
= 27289 198
+ 27283 1
+ 387 5
= 27308 27309
+ 1163 1
+ 413 5
= 27311 27312
all 27313
spec 29 59 2737
spec 27314 1 27315
spec 27310 5 27316
refl 27287
law 27318
subst 27307 27286 27291 27317 27319
subst 27290 27292 27261 27306 27320
addS 60 5
law 27322
subst 27285 27287 27261 27321 27323
= 27280 26290
subst 27325 58 60 2737 25050
subst 27281 27282 27261 27324 27326
mulS 6 1
law 27328
subst 27279 25048 27261 27327 27329
intro 27330
gen 27331
mp 27264 27277 27332
gen 27333
mp 63 27259 27334
intro 27335
* 51 198
= 27337 198
imp 56 27338
all 27339
* 51 0
= 27341 0
ind 56
mul0 51
law 27344
mp 27342 27343 27345
* 51 6
= 27347 1
+ 55 51
+ 940 51
= 27350 1
+ 55 0
s 27352
+ 940 0
s 27354
= 27355 1
s 55
= 941 198
refl 27357
law 27359
subst 27358 55 1 2737 27360
= 27355 198
add0 55
law 27363
refl 27353
law 27365
subst 27362 27352 55 27364 27366
subst 27356 27357 198 27361 27367
addS 55 0
law 27369
subst 27351 27353 198 27368 27370
mulS 51 1
law 27372
subst 27348 27349 198 27371 27373
intro 27374
gen 27375
mp 27340 27346 27376
mp 57 27336 27377
intro 27378
= 5905 1
+ 27023 1
+ 21743 5
= 27382 1
= 27382 13
refl 27381
law 27385
subst 27384 27023 0 27027 27386
subst 27383 2 1 24026 27387
mulS 1 0
law 27389
subst 27380 27381 1 27388 27390
gen 27391
mp 54 27379 27392
intro 27393
* 0 198
= 27395 0
imp 49 27396
all 27397
* 0 0
= 27399 0
ind 49
mul0 0
law 27402
mp 27400 27401 27403
* 0 6
= 27405 1
+ 48 0
+ 695 0
= 27408 1
add0 48
law 27410
subst 27409 48 0 2737 27411
mulS 0 1
law 27413
subst 27406 27407 0 27412 27414
intro 27415
gen 27416
mp 27398 27404 27417
mp 50 27394 27418
intro 27419
= 118 25
imp 27421 4692
= 133 8
imp 27423 21833
all 27424
spec 40 17 2737
spec 27425 5 27426
spec 27422 1 27427
= 643 1
spec 14 5 17936
subst 27429 13 8 27430 2737
subst 23236 42 8 27431 22626
mp 36 27428 27432
intro 27433
gen 27434
gen 27435
gen 27436
mp 47 27420 27437
intro 27438
+ 17 198
= 27440 26052
imp 27441 37
imp 38 27442
all 27443
= 5640 17940
imp 27445 109
ind 38
subst 26991 17940 1 17944 2737
subst 495 5640 1 27448 23347
intro 27449
mp 27446 27447 27450
= 26330 9
inj 25 8
law 27453
+ 117 6
= 27455 1
subst 27456 26052 9 26070 2737
= 1 27455
addS 17 1
law 27459
refl 27440
law 27461
subst 27458 27440 26330 27460 27462
subst 26333 27440 9 27457 27463
mp 27452 27454 27464
mp 36 2737 27465
intro 27466
intro 27467
gen 27468
mp 27444 27451 27469
gen 27470
gen 27471
mp 41 27439 27472
intro 27473
+ 117 18
= 27475 1
+ 616 5
= 27477 1
+ 15406 1
= 633 16093
spec 15356 17 15357
spec 27480 1 27481
= 27477 13
refl 19
law 27484
subst 27483 18 15406 23023 27485
subst 27478 27479 31 27482 27486
= 1 27477
+ 616 1
= 27489 16092
spec 7206 5 7207
spec 27490 1 27491
subst 27488 19 20 27492 27485
subst 27476 19 31 27487 27493
gen 27494
gen 27495
gen 27496
mp 35 27474 27497
intro 27498
+ 17 13
+ 140 17
= 1 27501
spec 7206 1 7207
spec 15355 5 27503
refl 26
law 27505
subst 27502 26 27500 27504 27506
= 27475 118
refl 20
law 27509
subst 27508 8 13 3007 27510
subst 27476 27500 26 27507 27511
subst 27478 20 26 27512 27492
gen 27513
gen 27514
gen 27515
mp 30 27499 27516
intro 27517
+ 18 198
+ 17 26052
= 27519 27520
imp 21 27521
all 27522
+ 8 0
+ 5 17940
= 27524 27525
ind 21
+ 18 0
= 27528 1
= 18 25
= 1 5640
refl 17940
law 27532
subst 27531 17940 1 17944 27533
subst 27530 1 17940 27534 3009
add0 8
law 27536
subst 27529 8 27525 27535 27537
mp 27526 27527 27538
+ 616 6
= 27540 1
s 19
s 27477
= 27543 1
s 20
s 27475
= 27546 1
+ 17 9
+ 117 26065
= 27549 118
refl 27548
law 27551
subst 27550 9 26052 26073 27552
= 1 27549
addS 17 8
law 27555
subst 27554 27548 27545 27556 27552
subst 27547 27548 27520 27553 27557
= 27543 198
refl 27542
law 27560
subst 27559 19 20 2737 27561
subst 27544 27545 27520 27558 27562
addS 18 1
law 27564
subst 27541 27542 27520 27563 27565
intro 27566
gen 27567
mp 27523 27539 27568
gen 27569
gen 27570
mp 24 27518 27571
intro 27572
= 26052 17883
imp 14 27574
all 27575
= 17940 2
ind 14
= 1 25289
refl 2
law 27580
subst 27579 2 1 24026 27581
subst 26989 1 2 27582 17944
mp 27577 27578 27583
s 13
= 1 17886
spec 11 1 2737
spec 10 5 27587
subst 27586 17883 27585 27588 17956
= 26065 198
refl 9
law 27591
subst 27590 8 13 2737 27592
subst 26066 27585 17883 27589 27593
subst 26298 9 17883 27594 26070
intro 27595
gen 27596
mp 27576 27584 27597
gen 27598
mp 16 27573 27599
intro 27600
+ 6 198
s 26052
= 27602 27603
imp 10 27604
all 27605
+ 198 0
= 27607 17941
ind 10
+ 6 0
= 27610 1
subst 26241 1 17940 27534 26263
add0 198
law 27613
subst 27611 198 17941 27612 27614
mp 27608 27609 27615
+ 173 6
= 27617 1
s 7
s 17889
= 27620 1
s 9
s 26065
= 27623 198
refl 27622
law 27625
subst 27624 9 26052 26073 27626
= 27620 198
refl 27619
law 27629
subst 27628 7 9 2737 27630
subst 27621 27622 27603 27627 27631
addS 6 1
law 27633
subst 27618 27619 27603 27632 27634
intro 27635
gen 27636
mp 27606 27616 27637
gen 27638
mp 12 27601 27639
intro 27640
+ 0 198
= 27642 198
imp 3 27643
all 27644
= 4057 0
ind 3
mp 27646 27647 4060
+ 0 6
= 27649 1
s 2
s 25289
= 27652 198
refl 27651
law 27654
subst 27653 2 1 2737 27655
addS 0 1
law 27657
subst 27650 27651 198 27656 27658
intro 27659
gen 27660
mp 27645 27648 27661
mp 4 27641 27662"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 9
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 9 result5
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 4 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n0)) + n6) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ n0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((Nat.succ n1) + n6) = (Nat.succ n0)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → (n2 = n5)) → (((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → False) → (n2 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((Nat.succ n1) + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → (n3 = n5)) → (((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → False) → (n3 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n6 : Nat, ((n1 = (n6 + n6)) → False)) → False) → False) → (n4 = n5)) → ((((∀ n6 : Nat, ((n1 = (n6 + n6)) → False)) → False) → (n4 = 0)) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (Nat.succ n0)) + n6) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ n0))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ n0)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → (n2 = n5)) ∧ (((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → False) → (n2 = 0))))) → ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((Nat.succ n1) + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → (n3 = n5)) ∧ (((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → False) → (n3 = 0))))) → ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ ((((∃ n6 : Nat, (n1 = (n6 + n6))) → False) → (n4 = n5)) ∧ ((∃ n6 : Nat, (n1 = (n6 + n6))) → (n4 = 0))))) → (n2 = (n3 + n4)))))))))) :=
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
