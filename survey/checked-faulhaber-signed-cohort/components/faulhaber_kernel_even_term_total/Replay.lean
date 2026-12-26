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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n8
v n3
+ 18 19
v n10
= 20 21
s 10
s 23
+ 24 2
v n1
* 23 26
s 27
= 25 28
imp 29 6
all 30
imp 31 6
v n2
* 2 28
+ 34 23
= 33 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 32 40
imp 41 6
s 33
+ 43 2
v n15
= 44 45
imp 46 6
all 47
imp 48 6
s 26
+ 50 2
* 43 19
s 52
= 51 53
imp 54 6
all 55
imp 56 6
v n4
* 2 53
+ 59 26
= 58 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 57 65
imp 66 6
* 43 26
s 68
+ 69 2
s 43
* 71 19
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 2 73
+ 78 68
= 58 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 67 86
imp 49 87
all 88
all 89
s 4
+ 91 2
v n13
s 93
* 94 26
s 95
= 92 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 4
= 33 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 90 110
imp 111 6
imp 112 6
imp 42 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
= 44 93
imp 122 6
all 123
imp 124 6
imp 125 87
all 126
all 127
s 58
+ 129 2
v n11
s 131
* 132 26
s 133
= 130 134
imp 135 6
all 136
imp 137 6
* 2 134
+ 139 58
= 33 140
imp 141 6
all 142
imp 143 6
imp 144 6
imp 138 145
imp 146 6
imp 147 6
imp 128 148
imp 149 6
imp 150 6
imp 42 151
imp 152 6
imp 153 6
all 154
imp 155 6
imp 156 6
all 157
imp 158 6
= 44 18
imp 160 6
all 161
imp 162 6
imp 163 87
all 164
all 165
s 19
+ 167 2
v n6
s 169
* 170 26
s 171
= 168 172
imp 173 6
all 174
imp 175 6
* 2 172
+ 177 19
= 33 178
imp 179 6
all 180
imp 181 6
imp 182 6
imp 176 183
imp 184 6
imp 185 6
imp 166 186
imp 187 6
imp 188 6
imp 42 189
imp 190 6
imp 191 6
all 192
imp 193 6
imp 194 6
all 195
imp 196 6
* 26 2
* 198 58
= 199 33
imp 200 6
imp 197 201
imp 202 6
imp 203 6
imp 159 204
imp 205 6
imp 206 6
imp 121 207
imp 208 6
imp 209 6
imp 22 210
imp 211 6
imp 212 6
all 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 17 224
imp 225 6
imp 12 226
imp 227 6
+ 2 2
= 4 229
imp 230 6
all 231
imp 232 6
= 33 2
imp 233 234
imp 233 6
= 33 10
imp 236 237
imp 238 6
imp 235 239
imp 240 6
imp 241 6
imp 228 242
imp 243 6
imp 244 6
all 245
imp 246 6
= 130 4
imp 248 6
all 249
imp 250 6
imp 251 11
= 13 58
imp 253 6
all 254
imp 255 6
= 20 0
v n12
= 44 258
imp 259 6
all 260
imp 261 6
imp 262 87
all 263
all 264
s 21
* 266 26
s 267
= 92 268
imp 269 6
all 270
imp 271 6
* 2 268
+ 273 4
= 33 274
imp 275 6
all 276
imp 277 6
imp 278 6
imp 272 279
imp 280 6
imp 281 6
imp 265 282
imp 283 6
imp 284 6
imp 42 285
imp 286 6
imp 287 6
all 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 207
imp 294 6
imp 295 6
imp 257 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 256 310
imp 311 6
imp 252 312
imp 313 6
= 33 198
imp 315 6
imp 314 316
imp 317 6
imp 318 6
imp 247 319
imp 320 6
imp 321 6
all 322
imp 323 6
imp 324 6
all 325
imp 326 6
imp 327 6
all 328
imp 329 6
all 330
all 331
all 332"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 252 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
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
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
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
imp 252 1139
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
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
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
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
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
imp 403 1215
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
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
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
imp 403 1285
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
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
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
= 374 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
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
imp 252 1394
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
= 336 1377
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
imp 252 1429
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
imp 403 1096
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
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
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
imp 252 1495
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
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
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
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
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
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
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
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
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
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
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
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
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
imp 785 1712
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
imp 987 469
all 1725
all 1726
= 374 17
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
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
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
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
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
imp 252 1812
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
= 233 127
imp 365 1288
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
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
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
imp 252 1940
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
+ 998 1
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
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
imp 252 1999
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
+ 1 1
= 112 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 104
imp 2047 89
imp 2049 1461
imp 2050 89
imp 2048 2051
imp 2052 89
imp 2053 89
imp 1869 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
all 2062
all 2063
= 297 112
imp 2065 89
all 2066
imp 2067 89
imp 2068 191
= 113 234
imp 2070 89
all 2071
imp 2072 89
= 1771 298
imp 1503 1848
imp 2075 89
imp 2076 89
imp 2074 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2073 2091
imp 2092 89
imp 2069 2093
imp 2094 89
imp 2095 2054
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
+ 376 1
= 2103 112
imp 2104 89
all 2105
imp 2106 89
imp 2107 191
= 113 375
imp 2109 89
all 2110
imp 2111 89
= 1771 327
= 297 1159
imp 2114 89
all 2115
imp 2116 89
+ 1164 234
= 17 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
imp 2125 89
imp 1155 2126
imp 2127 89
imp 2128 89
imp 252 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 1848
imp 2138 89
imp 2139 89
imp 2113 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2112 2154
imp 2155 89
imp 2108 2156
imp 2157 89
imp 2158 2054
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
hyp
spec 2063 17 2167
spec 2166 1 2168
+ 299 1
= 2170 375
imp 2171 89
all 2172
imp 2173 89
imp 2174 191
= 1104 298
imp 2176 89
all 2177
imp 2178 89
= 1109 1035
v n16
= 169 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 292
all 2186
all 2187
s 1148
* 2189 5
s 2190
= 297 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 234
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
imp 2188 2205
imp 2206 89
imp 2207 89
imp 252 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 1184 1618
imp 2217 89
imp 2218 89
imp 2216 2219
imp 2220 89
imp 2221 89
imp 2180 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2179 2236
imp 2237 89
imp 2175 2238
imp 2239 89
= 375 2043
imp 2241 89
all 2242
imp 2243 89
= 17 1
imp 2244 2245
imp 2244 89
= 17 0
imp 2247 2248
imp 2249 89
imp 2246 2250
imp 2251 89
imp 2252 89
imp 2240 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
= 297 375
imp 2259 89
all 2260
imp 2261 89
imp 2262 191
= 1104 234
imp 2264 89
all 2265
imp 2266 89
= 1109 298
imp 1503 2219
imp 2269 89
imp 2270 89
imp 2268 2271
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
imp 2282 89
all 2283
imp 2284 89
imp 2267 2285
imp 2286 89
imp 2263 2287
imp 2288 89
= 17 59
imp 2290 89
imp 2289 2291
imp 2292 89
imp 2293 89
imp 2258 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 1911 191
= 1467 375
imp 1538 1618
imp 2308 89
imp 2309 89
imp 1070 2310
imp 2311 89
imp 2312 89
imp 2307 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 132 2327
imp 2328 89
imp 2306 2329
imp 2330 89
imp 2331 89
all 2332
= 336 17
imp 2334 89
all 2335
imp 2336 89
imp 2337 191
= 25 127
imp 2339 89
all 2340
imp 2341 89
= 1033 337
imp 1796 1735
imp 2344 89
imp 2345 89
imp 2343 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2342 2360
imp 2361 89
imp 2338 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
spec 2041 5 2167
spec 2367 17 2368
+ 1043 1
= 2370 337
imp 2371 89
all 2372
imp 2373 89
imp 2374 191
+ 337 1
= 2376 327
imp 2377 89
all 2378
imp 2379 89
+ 253 112
= 2381 1156
v n17
= 169 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 292
all 2388
all 2389
s 1111
* 2391 5
s 2392
= 297 2393
imp 2394 89
all 2395
imp 2396 89
* 1 2393
+ 2398 234
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
imp 2406 89
imp 2390 2407
imp 2408 89
imp 2409 89
imp 252 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
= 336 1122
imp 2419 89
all 2420
imp 2421 89
+ 1127 127
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 1118 2431
imp 2432 89
imp 2433 89
imp 252 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 1618
imp 2443 89
imp 2444 89
imp 2418 2445
imp 2446 89
imp 2447 89
imp 2382 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2380 2462
imp 2463 89
imp 2375 2464
imp 2465 89
= 337 2043
imp 2467 89
all 2468
imp 2469 89
imp 2470 2245
imp 2470 89
imp 2472 2248
imp 2473 89
imp 2471 2474
imp 2475 89
imp 2476 89
imp 2466 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
= 2103 337
imp 2483 89
all 2484
imp 2485 89
imp 2486 191
= 2376 375
imp 2488 89
all 2489
imp 2490 89
= 2381 327
imp 2137 2445
imp 2493 89
imp 2494 89
imp 2492 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2491 2509
imp 2510 89
imp 2487 2511
imp 2512 89
imp 2513 2291
imp 2514 89
imp 2515 89
imp 2482 2516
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
= 572 59
imp 2528 89
imp 2289 2529
imp 2530 89
imp 2531 89
imp 2258 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
spec 2525 59 2167
= 1097 234
imp 2542 89
all 2543
imp 2544 89
imp 2545 191
+ 234 1
= 2547 337
imp 2548 89
all 2549
imp 2550 89
+ 298 112
= 2552 253
= 336 1478
imp 2554 89
all 2555
imp 2556 89
+ 1483 127
= 17 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2557 2563
imp 2564 89
imp 2565 89
imp 1475 2566
imp 2567 89
imp 2568 89
imp 252 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 1618
imp 2578 89
imp 2579 89
imp 1147 2580
imp 2581 89
imp 2582 89
imp 2553 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2551 2597
imp 2598 89
imp 2546 2599
imp 2600 89
= 234 2043
imp 2602 89
all 2603
imp 2604 89
= 112 1
imp 2605 2606
imp 2605 89
= 112 0
imp 2608 2609
imp 2610 89
imp 2607 2611
imp 2612 89
imp 2613 89
imp 2601 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 1577 191
= 2547 127
imp 2621 89
all 2622
imp 2623 89
= 2552 337
imp 1796 2580
imp 2626 89
imp 2627 89
imp 2625 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2624 2642
imp 2643 89
imp 2620 2644
imp 2645 89
= 69 70
imp 2647 89
imp 2646 2648
imp 2649 89
imp 2650 89
imp 2619 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
spec 2538 5 2167
= 2103 127
imp 2658 89
all 2659
imp 2660 89
imp 2661 191
= 128 375
imp 2663 89
all 2664
imp 2665 89
= 1467 327
imp 2137 2310
imp 2668 89
imp 2669 89
imp 2667 2670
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
imp 2666 2684
imp 2685 89
imp 2662 2686
imp 2687 89
= 127 2043
imp 2689 89
all 2690
imp 2691 89
imp 2692 2245
imp 2692 89
imp 2694 2248
imp 2695 89
imp 2693 2696
imp 2697 89
imp 2698 89
imp 2688 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
= 59 59
imp 2705 89
imp 2331 2706
imp 2707 89
imp 2708 89
imp 2704 2709
imp 2710 89
spec 2654 1 2167
mp 2704 2167 2167
mp 2331 2167 2167
refl 59
law 2715
mp 2705 2714 2716
intro 2717
mp 2708 2713 2718
intro 2719
mp 2711 2712 2720
intro 2721
mp 2656 2657 2722
intro 2723
mp 2540 2541 2724
intro 2725
mp 2527 2167 2726
intro 2727
gen 2728
mp 2333 2369 2729
intro 2730
dne 2731
mp 2305 2167 2732
intro 2733
gen 2734
mp 2102 2169 2735
intro 2736
dne 2737
gen 2738
gen 2739
gen 2740
intro 2741
spec 2367 1 2368
imp 1460 191
imp 1503 2310
imp 2745 89
imp 2746 89
imp 1468 2747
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
imp 1466 2761
imp 2762 89
imp 2744 2763
imp 2764 89
imp 2692 104
imp 2694 1461
imp 2767 89
imp 2766 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
= 17 2043
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
= 0 1
imp 2047 2785
imp 2049 231
imp 2787 89
imp 2786 2788
imp 2789 89
imp 2790 89
imp 1869 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
spec 2777 0 2167
imp 2783 2785
imp 2784 231
imp 2799 89
imp 2798 2800
imp 2801 89
imp 2802 89
imp 1756 2803
imp 2804 89
spec 2794 1 2167
mp 1756 2167 2167
mp 2783 2167 2167
intro 2808
dne 2809
intro 2810
mp 2798 2167 2811
refl 0
law 2813
intro 2814
mp 2799 2812 2815
intro 2816
mp 2802 2807 2817
intro 2818
mp 2805 2806 2819
intro 2820
mp 2796 2797 2821
intro 2822
mp 2779 2167 2823
intro 2824
spec 2777 1 2167
= 1 1
imp 2783 2827
imp 2784 191
imp 2829 89
imp 2828 2830
imp 2831 89
imp 2832 89
imp 1756 2833
imp 2834 89
spec 2057 1 2167
refl 1
law 2837
intro 2838
mp 2828 2167 2839
mp 2829 2840 2811
intro 2841
mp 2832 2807 2842
intro 2843
mp 2835 2836 2844
intro 2845
mp 2059 2826 2846
intro 2847
mp 2779 2167 2848
intro 2849
mp 2784 2825 2850
intro 2851
dne 2852
mp 2779 2167 2853
intro 2854
gen 2855
mp 2039 2743 2856
intro 2857
dne 2858
gen 2859
gen 2860
mp 2064 2742 2861
intro 2862
s 373
+ 2864 1
= 2865 17
imp 2866 89
all 2867
imp 2868 89
imp 2869 191
= 25 373
imp 2871 89
all 2872
imp 2873 89
= 1033 376
= 297 1923
imp 2876 89
all 2877
imp 2878 89
+ 1928 234
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2879 2885
imp 2886 89
imp 2887 89
imp 1920 2888
imp 2889 89
imp 2890 89
imp 252 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 1735
imp 2900 89
imp 2901 89
imp 2875 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2874 2916
imp 2917 89
imp 2870 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
all 2923
imp 2041 2924
all 2925
imp 465 191
= 25 0
imp 2928 89
all 2929
imp 2930 89
= 1033 0
= 297 239
imp 2933 89
all 2934
imp 2935 89
+ 244 234
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 2944 89
imp 443 2945
imp 2946 89
imp 2947 89
imp 252 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 1735
imp 2957 89
imp 2958 89
imp 2932 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2931 2973
imp 2974 89
imp 2927 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
all 2980
ind 2041
imp 469 231
imp 216 89
all 2984
imp 2985 89
= 233 0
imp 2956 412
imp 2988 89
imp 2989 89
imp 2987 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2986 3004
imp 3005 89
imp 2983 3006
imp 3007 89
spec 2978 0 2167
imp 469 3008
spec 435 0 2167
spec 3010 1 3011
imp 2785 89
imp 3013 469
imp 97 3014
spec 210 0 2167
spec 3015 1 3016
spec 97 1 2167
mp 97 3017 3018
subst 191 0 1 2167 2814
mp 191 2167 3020
intro 3021
mp 3013 3019 3022
mp 469 3012 3023
mp 3008 3009 3024
intro 3025
mp 2980 2167 3026
intro 3027
imp 469 1231
imp 2956 1880
imp 3030 89
imp 3031 89
imp 2987 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 2986 3046
imp 3047 89
imp 3029 3048
imp 3049 89
spec 2978 51 2167
= 1 5
subst 3052 1 0 2167 2838
spec 1312 0 2167
subst 3050 0 1 3053 3054
mp 3050 3051 3055
intro 3056
mp 2980 2167 3057
intro 3058
mp 192 3028 3059
intro 3060
dne 3061
gen 3062
mp 2981 2982 3063
spec 198 1 2167
mp 192 3065 2167
= 1973 112
imp 3067 89
all 3068
imp 3069 89
imp 3070 191
= 113 335
imp 3072 89
all 3073
imp 3074 89
= 1771 338
imp 2007 1848
imp 3077 89
imp 3078 89
imp 3076 3079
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
imp 3090 89
all 3091
imp 3092 89
imp 3075 3093
imp 3094 89
imp 3071 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
= 297 17
imp 3101 89
all 3102
imp 3103 89
imp 3104 191
= 25 234
imp 3106 89
all 3107
imp 3108 89
= 1033 298
imp 1503 1735
imp 3111 89
imp 3112 89
imp 3110 3113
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
imp 3124 89
all 3125
imp 3126 89
imp 3109 3127
imp 3128 89
imp 3105 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
spec 3134 1 2167
= 1644 127
imp 3136 89
all 3137
imp 3138 89
imp 3139 191
= 128 296
imp 3141 89
all 3142
imp 3143 89
= 1467 299
imp 1685 2310
imp 3146 89
imp 3147 89
imp 3145 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3144 3162
imp 3163 89
imp 3140 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
= 297 373
imp 3170 89
all 3171
imp 3172 89
imp 3173 191
= 374 234
imp 3175 89
all 3176
imp 3177 89
= 1912 298
imp 1503 1951
imp 3180 89
imp 3181 89
imp 3179 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3178 3196
imp 3197 89
imp 3174 3198
imp 3199 89
imp 3200 89
all 3201
= 2103 17
imp 3203 89
all 3204
imp 3205 89
imp 3206 191
= 25 375
imp 3208 89
all 3209
imp 3210 89
= 1033 327
imp 2137 1735
imp 3213 89
imp 3214 89
imp 3212 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3211 3229
imp 3230 89
imp 3207 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
spec 3236 6 2167
s 376
+ 3238 1
= 3239 234
imp 3240 89
all 3241
imp 3242 89
imp 3243 191
= 2547 376
imp 3245 89
all 3246
imp 3247 89
= 2552 1043
= 169 2189
imp 3250 89
all 3251
imp 3252 89
imp 3253 292
all 3254
all 3255
s 1157
* 3257 5
s 3258
= 297 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 234
= 17 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3263 3270
imp 3271 89
imp 3272 89
imp 3256 3273
imp 3274 89
imp 3275 89
imp 252 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 2580
imp 3285 89
imp 3286 89
imp 3249 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3248 3301
imp 3302 89
imp 3244 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3139 216
imp 1538 1692
imp 3310 89
imp 3311 89
imp 1685 3312
imp 3313 89
imp 3314 89
imp 3145 3315
imp 3316 89
imp 3317 89
all 3318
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
imp 3144 3329
imp 3330 89
imp 3309 3331
imp 3332 89
spec 3306 8 2167
= 3239 5
imp 3335 89
all 3336
imp 3337 89
= 18 0
imp 3338 3339
= 8 376
imp 3341 89
all 3342
imp 3343 89
= 233 1043
+ 375 234
* 59 3346
= 3347 17
imp 3348 89
imp 403 3349
imp 3350 89
imp 3351 89
imp 365 3352
imp 3353 89
imp 3354 89
imp 3284 3355
imp 3356 89
imp 3357 89
imp 3345 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3344 3372
imp 3373 89
imp 3340 3374
imp 3375 89
= 1 127
refl 112
law 3378
subst 3377 112 168 2167 3379
imp 2068 1461
imp 1503 1823
imp 3382 89
imp 3383 89
imp 2074 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 2073 3398
imp 3399 89
imp 3381 3400
imp 3401 89
imp 2661 2248
* 59 375
= 3404 17
imp 3405 89
imp 403 3406
imp 3407 89
imp 3408 89
imp 1538 3409
imp 3410 89
imp 3411 89
imp 2137 3412
imp 3413 89
imp 3414 89
imp 2667 3415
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
imp 3426 89
all 3427
imp 3428 89
imp 2666 3429
imp 3430 89
imp 3403 3431
imp 3432 89
= 2103 335
imp 3434 89
all 3435
imp 3436 89
imp 3437 191
= 336 375
imp 3439 89
all 3440
imp 3441 89
= 1578 327
imp 2137 1621
imp 3444 89
imp 3445 89
imp 3443 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3442 3460
imp 3461 89
imp 3438 3462
imp 3463 89
= 3239 335
imp 3465 89
all 3466
imp 3467 89
imp 3468 2928
= 336 376
imp 3470 89
all 3471
imp 3472 89
= 1578 1043
+ 375 127
* 59 3475
= 3476 17
imp 3477 89
imp 403 3478
imp 3479 89
imp 3480 89
imp 1614 3481
imp 3482 89
imp 3483 89
imp 3284 3484
imp 3485 89
imp 3486 89
imp 3474 3487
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
imp 3473 3501
imp 3502 89
imp 3469 3503
imp 3504 89
imp 3464 3505
imp 3433 3506
imp 2545 1461
imp 2577 1544
imp 3509 89
imp 3510 89
imp 1147 3511
imp 3512 89
imp 3513 89
imp 2553 3514
imp 3515 89
imp 3516 89
all 3517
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
imp 2551 3528
imp 3529 89
imp 3508 3530
imp 3531 89
= 1097 296
imp 3533 89
all 3534
imp 3535 89
imp 3536 191
= 297 337
imp 3538 89
all 3539
imp 3540 89
+ 299 112
= 3542 253
= 336 1660
imp 3544 89
all 3545
imp 3546 89
+ 1665 127
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3547 3553
imp 3554 89
imp 3555 89
imp 1657 3556
imp 3557 89
imp 3558 89
imp 252 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 1618
imp 3568 89
imp 3569 89
imp 1147 3570
imp 3571 89
imp 3572 89
imp 3543 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3541 3587
imp 3588 89
imp 3537 3589
imp 3590 89
s 338
+ 3592 1
= 3593 296
imp 3594 89
all 3595
imp 3596 89
imp 3597 216
= 297 338
imp 3599 89
all 3600
imp 3601 89
= 3542 1511
= 169 2391
imp 3604 89
all 3605
imp 3606 89
imp 3607 292
all 3608
all 3609
s 1120
* 3611 5
s 3612
= 297 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 234
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
imp 3626 89
imp 3610 3627
imp 3628 89
imp 3629 89
imp 252 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3567 1692
imp 3639 89
imp 3640 89
imp 3638 3641
imp 3642 89
imp 3643 89
imp 3603 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3602 3658
imp 3659 89
imp 3598 3660
imp 3661 89
imp 3591 3662
imp 3532 3663
all 3664
= 2170 112
imp 3666 89
all 3667
imp 3668 89
imp 3669 1461
= 113 298
imp 3671 89
all 3672
imp 3673 89
= 1771 1035
imp 2216 1823
imp 3676 89
imp 3677 89
imp 3675 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3674 3692
imp 3693 89
imp 3670 3694
imp 3695 89
= 2170 373
imp 3697 89
all 3698
imp 3699 89
imp 3700 191
= 374 298
imp 3702 89
all 3703
imp 3704 89
= 1912 1035
imp 2216 1951
imp 3707 89
imp 3708 89
imp 3706 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3705 3723
imp 3724 89
imp 3701 3725
imp 3726 89
s 299
+ 3728 1
= 3729 373
imp 3730 89
all 3731
imp 3732 89
imp 3733 216
= 374 299
imp 3735 89
all 3736
imp 3737 89
= 1912 1476
s 2181
= 169 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 292
all 3745
all 3746
s 2189
* 3748 5
s 3749
= 297 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 234
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 89
imp 3747 3764
imp 3765 89
imp 3766 89
imp 252 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 2010
imp 3776 89
imp 3777 89
imp 3739 3778
imp 3779 89
imp 3780 89
all 3781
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
imp 3738 3792
imp 3793 89
imp 3734 3794
imp 3795 89
imp 3727 3796
imp 3696 3797
all 3798
all 3799
spec 2036 127 2167
spec 3800 17 3801
spec 3665 5 3802
spec 3507 1 3803
mp 3402 3804 2167
mp 3200 3805 2167
subst 3376 168 112 3380 3806
mp 3333 3334 3807
intro 3808
mp 3308 2167 3809
intro 3810
gen 3811
mp 3202 3237 3812
intro 3813
dne 3814
mp 3169 2167 3815
intro 3816
gen 3817
mp 2366 3135 3818
intro 3819
dne 3820
mp 3100 2167 3821
intro 3822
gen 3823
mp 196 3066 3824
intro 3825
dne 3826
mp 2923 2167 3827
intro 3828
+ 276 1
= 3830 5
imp 3831 89
all 3832
imp 3833 89
imp 3834 1231
= 8 168
imp 3836 89
all 3837
imp 3838 89
= 233 296
= 169 1511
imp 3841 89
all 3842
imp 3843 89
imp 3844 292
all 3845
all 3846
* 3728 5
s 3848
= 297 3849
imp 3850 89
all 3851
imp 3852 89
* 1 3849
+ 3854 234
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3853 3860
imp 3861 89
imp 3862 89
imp 3847 3863
imp 3864 89
imp 3865 89
imp 252 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 1880
imp 3875 89
imp 3876 89
imp 3840 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3839 3891
imp 3892 89
imp 3835 3893
imp 3894 89
spec 2921 51 2167
= 2865 5
imp 3897 89
all 3898
imp 3899 89
imp 3900 1231
= 8 373
imp 3902 89
all 3903
imp 3904 89
= 233 376
imp 2899 1880
imp 3907 89
imp 3908 89
imp 3906 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3905 3923
imp 3924 89
imp 3901 3925
imp 3926 89
spec 1312 6 2167
subst 3927 0 1 3053 3928
mp 3895 3896 3929
intro 3930
mp 2923 2167 3931
intro 3932
mp 192 3829 3933
intro 3934
dne 3935
gen 3936
intro 3937
gen 3938
mp 2926 3064 3939
mp 2042 2863 3940
intro 3941
imp 1765 89
= 112 17
imp 3944 89
= 17 112
imp 3946 89
imp 2606 89
= 336 5
imp 3949 89
all 3950
imp 3951 89
imp 3948 3952
imp 853 3953
spec 210 17 2167
spec 3954 112 3955
= 297 5
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
= 8 234
imp 3962 89
all 3963
imp 3964 89
imp 3961 3965
spec 1316 112 2167
spec 3966 17 3967
mp 3943 3968 2167
mp 1770 3956 3969
= 1 112
refl 17
law 3972
subst 3971 17 112 2167 3973
mp 3944 2167 3974
intro 3975
mp 3947 3970 3976
imp 1648 3339
imp 1614 3352
imp 3979 89
imp 3980 89
imp 1685 3981
imp 3982 89
imp 3983 89
imp 1650 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 785 3998
imp 3999 89
imp 3978 4000
imp 4001 89
imp 1572 1461
imp 1614 1544
imp 4004 89
imp 4005 89
imp 1503 4006
imp 4007 89
imp 4008 89
imp 1579 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 1577 4023
imp 4024 89
imp 4003 4025
imp 4026 89
imp 1460 2248
imp 1503 3412
imp 4029 89
imp 4030 89
imp 1468 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 1466 4045
imp 4046 89
imp 4028 4047
imp 4048 89
+ 335 5
= 4050 234
= 2103 234
imp 4052 89
all 4053
imp 4054 89
imp 4055 2609
= 2547 375
imp 4057 89
all 4058
imp 4059 89
= 2552 327
* 59 337
= 4062 17
imp 4063 89
imp 403 4064
imp 4065 89
imp 4066 89
imp 2577 4067
imp 4068 89
imp 4069 89
imp 2137 4070
imp 4071 89
imp 4072 89
imp 4061 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4060 4087
imp 4088 89
imp 4056 4089
imp 4090 89
= 2103 296
imp 4092 89
all 4093
imp 4094 89
imp 4095 191
= 3542 327
imp 2137 3570
imp 4098 89
imp 4099 89
imp 4097 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 2262 4114
imp 4115 89
imp 4096 4116
imp 4117 89
= 3239 296
imp 4119 89
all 4120
imp 4121 89
= 113 0
imp 4122 4123
= 297 376
imp 4125 89
all 4126
imp 4127 89
= 3542 1043
+ 337 127
* 59 4130
= 4131 17
imp 4132 89
imp 403 4133
imp 4134 89
imp 4135 89
imp 3567 4136
imp 4137 89
imp 4138 89
imp 3284 4139
imp 4140 89
imp 4141 89
imp 4129 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4128 4156
imp 4157 89
imp 4124 4158
imp 4159 89
imp 4118 4160
imp 4091 4161
imp 4051 4162
+ 296 17
= 4164 375
imp 1101 1461
imp 1184 1544
imp 4167 89
imp 4168 89
imp 1147 4169
imp 4170 89
imp 4171 89
imp 1110 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 1108 4186
imp 4187 89
imp 4166 4188
imp 4189 89
= 1097 376
imp 4191 89
all 4192
imp 4193 89
imp 4194 191
+ 1043 112
= 4196 253
= 336 3259
imp 4198 89
all 4199
imp 4200 89
+ 3264 127
= 17 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4201 4207
imp 4208 89
imp 4209 89
imp 3256 4210
imp 4211 89
imp 4212 89
imp 252 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 1618
imp 4222 89
imp 4223 89
imp 1147 4224
imp 4225 89
imp 4226 89
imp 4197 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 2486 4241
imp 4242 89
imp 4195 4243
imp 4244 89
= 3593 376
imp 4246 89
all 4247
imp 4248 89
imp 4249 216
= 2103 338
imp 4251 89
all 4252
imp 4253 89
= 4196 1511
imp 4221 1692
imp 4256 89
imp 4257 89
imp 3638 4258
imp 4259 89
imp 4260 89
imp 4255 4261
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
imp 4272 89
all 4273
imp 4274 89
imp 4254 4275
imp 4276 89
imp 4250 4277
imp 4278 89
imp 4245 4279
imp 4190 4280
imp 4165 4281
all 4282
+ 376 17
= 4284 337
= 2170 337
imp 4286 89
all 4287
imp 4288 89
imp 4289 1461
= 2376 298
imp 4291 89
all 4292
imp 4293 89
= 2381 1035
imp 2442 1544
imp 4296 89
imp 4297 89
imp 2216 4298
imp 4299 89
imp 4300 89
imp 4295 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4294 4315
imp 4316 89
imp 4290 4317
imp 4318 89
= 2170 338
imp 4320 89
all 4321
imp 4322 89
imp 4323 191
= 1097 298
imp 4325 89
all 4326
imp 4327 89
+ 1511 112
= 4329 1035
= 336 3613
imp 4331 89
all 4332
imp 4333 89
+ 3618 127
= 17 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4334 4340
imp 4341 89
imp 4342 89
imp 3610 4343
imp 4344 89
imp 4345 89
imp 252 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 1618
imp 4355 89
imp 4356 89
imp 2216 4357
imp 4358 89
imp 4359 89
imp 4330 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4328 4374
imp 4375 89
imp 4324 4376
imp 4377 89
= 3729 338
imp 4379 89
all 4380
imp 4381 89
imp 4382 216
= 1097 299
imp 4384 89
all 4385
imp 4386 89
= 4329 1476
imp 4354 1692
imp 4389 89
imp 4390 89
imp 3775 4391
imp 4392 89
imp 4393 89
imp 4388 4394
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
imp 4405 89
all 4406
imp 4407 89
imp 4387 4408
imp 4409 89
imp 4383 4410
imp 4411 89
imp 4378 4412
imp 4319 4413
imp 4285 4414
all 4415
all 4416
= 1455 298
= 2370 127
imp 4419 89
all 4420
imp 4421 89
imp 4422 1461
= 128 327
imp 4424 89
all 4425
imp 4426 89
= 1467 1156
imp 2418 1547
imp 4429 89
imp 4430 89
imp 4428 4431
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
imp 4442 89
all 4443
imp 4444 89
imp 4427 4445
imp 4446 89
imp 4423 4447
imp 4448 89
= 2370 335
imp 4450 89
all 4451
imp 4452 89
imp 4453 191
= 336 327
imp 4455 89
all 4456
imp 4457 89
= 1578 1156
imp 2418 1621
imp 4460 89
imp 4461 89
imp 4459 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4458 4476
imp 4477 89
imp 4454 4478
imp 4479 89
+ 1921 1
= 4481 335
imp 4482 89
all 4483
imp 4484 89
imp 4485 216
= 336 1043
imp 4487 89
all 4488
imp 4489 89
= 1578 1157
s 2383
= 169 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 292
all 4497
all 4498
s 2391
* 4500 5
s 4501
= 297 4502
imp 4503 89
all 4504
imp 4505 89
* 1 4502
+ 4507 234
= 17 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
imp 4515 89
imp 4499 4516
imp 4517 89
imp 4518 89
imp 252 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 1695
imp 4528 89
imp 4529 89
imp 4491 4530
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
imp 4490 4544
imp 4545 89
imp 4486 4546
imp 4547 89
imp 4480 4548
imp 4449 4549
imp 4418 4550
all 4551
all 4552
all 4553
spec 1723 127 2167
spec 4554 112 4555
spec 4417 1 4556
spec 4283 17 4557
spec 4163 5 4558
mp 1908 4559 2167
mp 4049 4560 2167
mp 4027 4561 2167
mp 4002 2167 4562
intro 4563
gen 4564
mp 1910 3977 4565
intro 4566
dne 4567
mp 2031 2167 4568
intro 4569
imp 1648 191
imp 1685 1621
imp 4572 89
imp 4573 89
imp 1650 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 785 4588
imp 4589 89
imp 4571 4590
imp 4591 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 4596 89
all 4597
imp 4598 89
imp 4599 1231
= 113 112
imp 4601 89
all 4602
imp 4603 89
= 1771 375
imp 1820 1288
imp 4606 89
imp 4607 89
imp 1070 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4604 4625
imp 4626 89
imp 4600 4627
imp 4628 89
imp 4599 1461
imp 1070 1823
imp 4631 89
imp 4632 89
imp 4605 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4604 4647
imp 4648 89
imp 4630 4649
imp 4650 89
= 336 127
imp 4652 89
all 4653
imp 4654 89
imp 4655 2248
= 128 127
imp 4657 89
all 4658
imp 4659 89
= 1467 337
imp 1796 3412
imp 4662 89
imp 4663 89
imp 4661 4664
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
imp 4675 89
all 4676
imp 4677 89
imp 4660 4678
imp 4679 89
imp 4656 4680
imp 4681 89
imp 4655 191
imp 1796 2310
imp 4684 89
imp 4685 89
imp 4661 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4660 4700
imp 4701 89
imp 4683 4702
imp 4703 89
imp 4704 2245
imp 4682 4705
= 297 234
imp 4707 89
all 4708
imp 4709 89
imp 4710 1461
= 2547 234
imp 4712 89
all 4713
imp 4714 89
= 2552 298
imp 1503 3511
imp 4717 89
imp 4718 89
imp 4716 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4715 4733
imp 4734 89
imp 4711 4735
imp 4736 89
imp 4710 191
imp 1503 2580
imp 4739 89
imp 4740 89
imp 4716 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4715 4755
imp 4756 89
imp 4738 4757
imp 4758 89
imp 4759 104
imp 4737 4760
all 4761
imp 2107 1461
imp 2137 1823
imp 4764 89
imp 4765 89
imp 2113 4766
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
imp 4777 89
all 4778
imp 4779 89
imp 2112 4780
imp 4781 89
imp 4763 4782
imp 4783 89
imp 2158 104
imp 4784 4785
all 4786
all 4787
spec 1874 17 2167
spec 4788 17 4789
spec 4762 5 4790
spec 4706 51 4791
= 7 127
imp 4793 89
all 4794
imp 4795 89
imp 4796 2248
= 1467 127
imp 1258 3412
imp 4799 89
imp 4800 89
imp 4798 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 853 4815
imp 4816 89
imp 4797 4817
imp 4818 89
subst 4819 112 17 2167 2167
mp 4651 4792 4820
spec 1901 17 2167
mp 4629 4821 4822
refl 5
law 4824
subst 4595 5 51 4823 4825
= 456 51
imp 1642 191
imp 1572 4828
imp 3233 191
imp 3206 4830
all 4831
spec 1760 112 2167
spec 4832 168 4833
spec 4829 1 4834
= 7 335
imp 4836 89
all 4837
imp 4838 89
subst 3377 112 17 2167 3379
spec 92 168 2167
subst 4839 17 112 4840 4841
mp 1906 4835 4842
mp 1972 4843 2167
subst 3052 1 0 4844 2838
add0 51
law 4846
subst 4827 0 1 4845 4847
subst 4594 51 5 4826 4848
refl 8
law 4850
subst 4593 8 51 4849 4851
imp 4839 1231
= 1578 127
imp 1614 1288
imp 4855 89
imp 4856 89
imp 1258 4857
imp 4858 89
imp 4859 89
imp 4854 4860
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
imp 3952 4874
imp 4875 89
imp 4853 4876
imp 4877 89
= 373 193
refl 168
law 4880
subst 4879 17 112 4840 4881
spec 1901 168 2167
subst 4878 168 373 4882 4883
subst 4592 51 8 4852 4884
mp 2031 2167 4885
intro 4886
mp 3945 4570 4887
intro 4888
dne 4889
mp 2031 2167 4890
intro 4891
= 13 0
imp 2765 191
imp 1460 4894
spec 4832 17 4833
spec 4895 5 4896
mp 1765 4897 2167
mp 1844 4898 2167
subst 4595 5 0 4899 4825
= 2 0
= 113 373
imp 4902 89
all 4903
imp 4904 89
imp 853 3960
imp 1460 4906
= 2103 5
imp 4908 89
all 4909
imp 4910 89
imp 108 4911
imp 3206 4912
all 4913
spec 125 373 2167
spec 4914 17 4915
spec 4907 168 4916
mp 1765 4917 2167
spec 102 17 2167
mp 4905 4918 4919
mp 1906 4835 4920
mp 1972 4921 2167
subst 3052 1 0 4922 2838
add0 0
law 4924
subst 4901 0 1 4923 4925
subst 4893 0 5 4900 4926
subst 4593 8 0 4927 4851
= 1644 5
imp 4929 89
all 4930
imp 4931 89
imp 4932 231
= 8 296
imp 4934 89
all 4935
imp 4936 89
= 233 299
imp 1685 412
imp 4939 89
imp 4940 89
imp 4938 4941
imp 4942 89
imp 4943 89
all 4944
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
imp 4937 4955
imp 4956 89
imp 4933 4957
imp 4958 89
imp 4932 4959
spec 435 373 2167
spec 4960 168 4961
= 1644 6
imp 4963 89
all 4964
imp 4965 89
imp 3960 4966
spec 175 373 2167
spec 4967 17 4968
mp 1765 4969 2167
mp 1977 4962 4970
subst 4592 0 8 4928 4971
mp 2031 2167 4972
intro 4973
mp 3943 4892 4974
intro 4975
dne 4976
intro 4977
intro 4978
gen 4979
gen 4980
gen 4981
gen 4982
mp 2037 3942 4983
intro 4984
spec 1031 1 2167
= 169 17
imp 4987 89
all 4988
imp 4989 89
imp 4990 1231
= 25 17
imp 4992 89
all 4993
imp 4994 89
= 1033 234
imp 1094 1288
imp 4997 89
imp 4998 89
imp 326 4999
imp 5000 89
imp 5001 89
imp 4996 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 4995 5016
imp 5017 89
imp 4991 5018
imp 5019 89
* 52 51
= 5021 1
+ 5 0
= 5023 5
+ 17 0
= 5025 17
= 1283 5
imp 5027 4629
imp 1341 5028
imp 1437 5029
imp 1437 5030
imp 5026 5031
+ 112 0
= 5033 112
= 297 378
imp 5035 89
all 5036
imp 5037 89
+ 383 234
= 17 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 5038 5044
imp 5045 89
imp 5046 89
imp 372 5047
imp 5048 89
imp 5049 89
imp 252 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
= 336 378
imp 5059 89
all 5060
imp 5061 89
+ 383 127
= 17 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5062 5068
imp 5069 89
imp 5070 89
imp 372 5071
imp 5072 89
imp 5073 89
imp 252 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 4655 1231
imp 1538 1288
imp 5084 89
imp 5085 89
imp 1796 5086
imp 5087 89
imp 5088 89
imp 4661 5089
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
imp 4660 5103
imp 5104 89
imp 5083 5105
imp 5106 89
imp 1284 5107
imp 1341 5108
imp 5082 5109
imp 5058 5110
imp 5034 5111
all 5112
+ 127 0
= 5114 127
imp 4710 1231
imp 2577 1288
imp 5117 89
imp 5118 89
imp 1503 5119
imp 5120 89
imp 5121 89
imp 4716 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 4715 5136
imp 5137 89
imp 5116 5138
imp 5139 89
imp 1284 5140
imp 1341 5141
imp 365 5142
imp 1258 5143
imp 5115 5144
all 5145
all 5146
= 2103 375
imp 5148 89
all 5149
imp 5150 89
imp 5151 1231
= 1104 375
imp 5153 89
all 5154
imp 5155 89
= 1109 327
imp 1184 1288
imp 5158 89
imp 5159 89
imp 2137 5160
imp 5161 89
imp 5162 89
imp 5157 5163
imp 5164 89
imp 5165 89
all 5166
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
imp 5156 5177
imp 5178 89
imp 5152 5179
imp 5180 89
imp 1284 5181
imp 403 5182
imp 1094 5183
imp 326 5184
imp 4996 5185
all 5186
all 5187
all 5188
= 1097 337
imp 5190 89
all 5191
imp 5192 89
imp 5193 1102
= 2376 337
imp 5195 89
all 5196
imp 5197 89
= 2381 253
imp 2442 1190
imp 5200 89
imp 5201 89
imp 1147 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5198 5219
imp 5220 89
imp 5194 5221
imp 5222 89
imp 1096 5223
imp 403 5224
imp 1820 5225
imp 1070 5226
imp 4605 5227
all 5228
all 5229
all 5230
all 5231
imp 2174 1102
imp 2216 1193
imp 5234 89
imp 5235 89
imp 2180 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 2179 5250
imp 5251 89
imp 5233 5252
imp 5253 89
imp 1096 5254
imp 403 5255
imp 1094 5256
imp 1796 5257
imp 2343 5258
all 5259
all 5260
all 5261
all 5262
all 5263
spec 1225 5 2167
spec 5264 5 5265
spec 5232 51 5266
spec 5189 0 5267
spec 5147 1 5268
spec 5113 1 5269
spec 5032 51 5270
add0 5
law 5272
mp 5024 5271 5273
mp 987 5274 2167
mp 987 5275 2167
mp 455 5276 2167
* 5 51
* 5278 51
= 5279 1
spec 53 1 2167
= 5279 52
refl 5021
law 5283
subst 5282 52 1 5281 5284
subst 5280 52 1 5281 5285
mp 5022 5277 5286
mp 5020 2167 5287
intro 5288
gen 5289
mp 1030 4986 5290
intro 5291
dne 5292
gen 5293
mp 1902 4985 5294
intro 5295
= 374 301
imp 5297 89
all 5298
imp 5299 89
+ 306 112
= 17 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5300 5306
imp 5307 89
imp 5308 89
imp 295 5309
imp 5310 89
imp 5311 89
imp 252 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
spec 1031 127 2167
= 127 112
imp 403 89
all 5325
spec 1031 17 2167
= 234 127
= 69 193
imp 5329 89
all 5330
= 59 0
imp 5332 89
spec 198 59 2167
= 0 59
imp 469 3013
spec 189 0 2167
spec 5336 59 5337
= 456 148
imp 5339 89
all 5340
imp 5341 89
imp 469 5342
imp 716 5343
spec 476 5 2167
spec 5344 1 5345
= 374 1513
imp 5347 89
all 5348
imp 5349 89
+ 1518 112
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 89
imp 1510 5359
imp 5360 89
imp 5361 89
imp 252 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 469
spec 1726 375 2167
spec 5371 5 5372
mp 1820 5373 2167
mp 465 5346 5374
= 374 340
imp 5376 89
all 5377
imp 5378 89
+ 345 112
= 17 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5379 5385
imp 5386 89
imp 5387 89
imp 334 5388
imp 5389 89
imp 5390 89
imp 252 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 469
spec 1726 112 2167
spec 5400 1 5401
mp 403 5402 2167
mp 469 5375 5403
mp 473 5338 5404
= 1 69
subst 5406 59 0 2167 2716
mp 5335 5405 5407
intro 5408
mp 5333 5334 5409
= 375 234
* 375 193
* 234 193
= 5412 5413
* 337 193
= 5415 5412
= 337 375
imp 5416 5417
* 298 193
= 5419 221
= 298 5
imp 5420 5421
all 5422
spec 229 375 2167
spec 5423 234 5424
spec 5418 1 5425
* 337 1
* 375 1
= 5427 5428
* 337 572
= 5430 1
* 69 375
* 234 69
* 572 337
= 5434 1
= 127 1
* 69 234
* 572 375
= 5438 1
* 17 234
* 5 5440
* 375 572
= 1 5442
= 5442 1
* 5 17
* 234 5445
* 17 112
* 375 5447
= 5448 1
* 234 17
* 5 5450
* 375 112
* 17 5452
= 5453 70
* 1 375
= 5428 5455
spec 66 234 2167
spec 5456 17 5457
refl 5451
law 5459
subst 5454 5450 5440 5458 5460
* 5 234
* 5462 17
* 17 375
* 5464 1
* 17 5428
= 5465 5466
* 148 1
* 112 59
= 5468 5469
all 5470
spec 86 5 2167
spec 5471 234 5472
spec 5467 17 5473
* 234 5
* 5475 17
* 375 17
* 5477 112
* 1 112
= 5478 5479
spec 5456 5 5457
refl 5476
law 5482
subst 5480 5475 5462 5481 5483
= 1 5478
* 5477 1
* 375 70
= 5486 5487
* 337 5
* 5489 1
* 337 59
= 5490 5491
all 5492
spec 86 234 2167
spec 5493 5 5494
spec 5488 17 5495
subst 5485 5476 5446 5496 5483
subst 5449 5476 5463 5484 5497
subst 5449 5463 5451 5474 5498
subst 5449 5451 5441 5461 5499
= 5442 5428
= 478 5479
spec 66 17 2167
spec 5502 5 5503
refl 5433
law 5505
subst 5501 69 5445 5504 5506
subst 5444 5446 5441 5500 5507
subst 5443 5433 5441 5508 5506
* 5445 234
* 5447 1
* 17 478
= 5511 5512
spec 5471 17 5472
spec 5513 234 5514
= 5438 5455
refl 5437
law 5517
subst 5516 69 5445 5504 5518
subst 5439 5510 5441 5515 5519
subst 5439 5441 5433 5509 5520
= 1 5438
= 2103 1478
imp 5523 89
all 5524
imp 5525 89
+ 1483 375
= 17 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5534 89
imp 1475 5535
imp 5536 89
imp 5537 89
imp 252 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
= 4130 298
= 2370 298
imp 5548 89
all 5549
imp 5550 89
= 234 0
imp 5551 5552
+ 298 1
= 5554 327
imp 5555 89
all 5556
imp 5557 89
+ 1035 112
= 5559 1156
= 336 2191
imp 5561 89
all 5562
imp 5563 89
+ 2196 127
= 17 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5564 5570
imp 5571 89
imp 5572 89
imp 2188 5573
imp 5574 89
imp 5575 89
imp 252 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
* 59 327
= 5585 17
imp 5586 89
imp 403 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
imp 5592 89
imp 2418 5593
imp 5594 89
imp 5595 89
imp 5560 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5558 5610
imp 5611 89
imp 5553 5612
imp 5613 89
+ 1511 1
= 5615 327
imp 5616 89
all 5617
imp 5618 89
= 375 0
imp 5619 5620
+ 327 1
= 5622 253
imp 5623 89
all 5624
imp 5625 89
+ 1156 112
= 5627 1119
v n18
= 169 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 292
all 5634
all 5635
* 3740 5
s 5637
= 297 5638
imp 5639 89
all 5640
imp 5641 89
* 1 5638
+ 5643 234
= 17 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 5642 5649
imp 5650 89
imp 5651 89
imp 5636 5652
imp 5653 89
imp 5654 89
imp 252 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
= 336 2393
imp 5664 89
all 5665
imp 5666 89
+ 2398 127
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5667 5673
imp 5674 89
imp 5675 89
imp 2390 5676
imp 5677 89
imp 5678 89
imp 252 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
* 59 253
= 5688 17
imp 5689 89
imp 403 5690
imp 5691 89
imp 5692 89
imp 5687 5693
imp 5694 89
imp 5695 89
imp 5663 5696
imp 5697 89
imp 5698 89
imp 5628 5699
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
imp 5710 89
all 5711
imp 5712 89
imp 5626 5713
imp 5714 89
imp 5621 5715
imp 5716 89
+ 298 234
= 5718 327
= 1097 1159
imp 5720 89
all 5721
imp 5722 89
+ 1164 337
= 17 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
imp 5731 89
imp 1155 5732
imp 5733 89
imp 5734 89
imp 252 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
* 478 375
= 5744 127
imp 5320 5745
imp 5546 5746
imp 5743 5747
imp 5719 5748
imp 5717 5749
+ 1476 1
= 5751 253
imp 5752 89
all 5753
imp 5754 89
= 337 0
imp 5755 5756
+ 253 1
= 5758 1035
imp 5759 89
all 5760
imp 5761 89
+ 1119 112
= 5763 1148
v n19
= 169 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 292
all 5770
all 5771
* 4492 5
s 5773
= 297 5774
imp 5775 89
all 5776
imp 5777 89
* 1 5774
+ 5779 234
= 17 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5778 5785
imp 5786 89
imp 5787 89
imp 5772 5788
imp 5789 89
imp 5790 89
imp 252 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
= 336 5638
imp 5800 89
all 5801
imp 5802 89
+ 5643 127
= 17 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5803 5809
imp 5810 89
imp 5811 89
imp 5636 5812
imp 5813 89
imp 5814 89
imp 252 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
* 59 1035
= 5824 17
imp 5825 89
imp 403 5826
imp 5827 89
imp 5828 89
imp 5823 5829
imp 5830 89
imp 5831 89
imp 5799 5832
imp 5833 89
imp 5834 89
imp 5764 5835
imp 5836 89
imp 5837 89
all 5838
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
imp 5762 5849
imp 5850 89
imp 5757 5851
imp 5852 89
+ 327 375
= 5854 253
= 2170 1122
imp 5856 89
all 5857
imp 5858 89
+ 1127 298
= 17 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5859 5865
imp 5866 89
imp 5867 89
imp 1118 5868
imp 5869 89
imp 5870 89
imp 252 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
= 374 1045
imp 5880 89
all 5881
imp 5882 89
+ 1050 112
= 17 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5883 5889
imp 5890 89
imp 5891 89
imp 1042 5892
imp 5893 89
imp 5894 89
imp 252 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
= 4062 234
imp 5903 5904
imp 1184 5905
imp 5879 5906
imp 5855 5907
imp 5853 5908
all 5909
+ 1157 1
= 5911 1035
imp 5912 89
all 5913
imp 5914 89
= 298 0
imp 5915 5916
+ 1035 1
= 5918 1156
imp 5919 89
all 5920
imp 5921 89
+ 1148 112
= 5923 1111
v n20
= 169 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 292
all 5930
all 5931
s 5629
* 5933 5
s 5934
= 297 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 234
= 17 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
imp 5948 89
imp 5932 5949
imp 5950 89
imp 5951 89
imp 252 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
= 336 5774
imp 5961 89
all 5962
imp 5963 89
+ 5779 127
= 17 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5964 5970
imp 5971 89
imp 5972 89
imp 5772 5973
imp 5974 89
imp 5975 89
imp 252 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
* 59 1156
= 5985 17
imp 5986 89
imp 403 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5992 89
imp 5960 5993
imp 5994 89
imp 5995 89
imp 5924 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 5922 6010
imp 6011 89
imp 5917 6012
imp 6013 89
+ 253 337
= 6015 1035
imp 5370 1186
imp 2442 6017
imp 2216 6018
imp 6016 6019
imp 6014 6020
all 6021
all 6022
+ 1120 1
= 6024 1156
imp 6025 89
all 6026
imp 6027 89
= 327 0
imp 6028 6029
+ 1156 1
= 6031 1119
imp 6032 89
all 6033
imp 6034 89
+ 1111 112
= 6036 2181
v n21
= 169 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 292
all 6043
all 6044
s 5765
* 6046 5
s 6047
= 297 6048
imp 6049 89
all 6050
imp 6051 89
* 1 6048
+ 6053 234
= 17 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
imp 6061 89
imp 6045 6062
imp 6063 89
imp 6064 89
imp 252 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
= 336 5935
imp 6074 89
all 6075
imp 6076 89
+ 5940 127
= 17 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
imp 6085 89
imp 5932 6086
imp 6087 89
imp 6088 89
imp 252 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
* 59 1119
= 6098 17
imp 6099 89
imp 403 6100
imp 6101 89
imp 6102 89
imp 6097 6103
imp 6104 89
imp 6105 89
imp 6073 6106
imp 6107 89
imp 6108 89
imp 6037 6109
imp 6110 89
imp 6111 89
all 6112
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
imp 6035 6123
imp 6124 89
imp 6030 6125
imp 6126 89
imp 403 5586
imp 5584 6128
imp 2418 6129
imp 5560 6130
imp 6127 6131
all 6132
all 6133
all 6134
+ 2189 1
= 6136 1119
imp 6137 89
all 6138
imp 6139 89
imp 6140 1102
+ 1119 1
= 6142 1148
imp 6143 89
all 6144
imp 6145 89
+ 2181 112
= 6147 2383
v n22
= 169 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 292
all 6154
all 6155
s 5925
* 6157 5
s 6158
= 297 6159
imp 6160 89
all 6161
imp 6162 89
* 1 6159
+ 6164 234
= 17 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6163 6170
imp 6171 89
imp 6172 89
imp 6156 6173
imp 6174 89
imp 6175 89
imp 252 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
= 336 6048
imp 6185 89
all 6186
imp 6187 89
+ 6053 127
= 17 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6188 6194
imp 6195 89
imp 6196 89
imp 6045 6197
imp 6198 89
imp 6199 89
imp 252 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 1190
imp 6209 89
imp 6210 89
imp 6184 6211
imp 6212 89
imp 6213 89
imp 6148 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6146 6228
imp 6229 89
imp 6141 6230
imp 6231 89
imp 5687 1443
imp 5663 6233
imp 5628 6234
imp 6232 6235
all 6236
all 6237
all 6238
all 6239
+ 2391 1
= 6241 375
imp 6242 89
all 6243
imp 6244 89
imp 6245 1102
= 1104 1111
imp 6247 89
all 6248
imp 6249 89
= 1109 5629
v n23
= 169 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 292
all 6257
all 6258
s 6038
* 6260 5
s 6261
= 297 6262
imp 6263 89
all 6264
imp 6265 89
* 1 6262
+ 6267 234
= 17 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6266 6273
imp 6274 89
imp 6275 89
imp 6259 6276
imp 6277 89
imp 6278 89
imp 252 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 1193
imp 6288 89
imp 6289 89
imp 6251 6290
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
imp 6250 6304
imp 6305 89
imp 6246 6306
imp 6307 89
= 1033 1148
imp 5799 1444
imp 6309 6310
imp 6308 6311
all 6312
all 6313
all 6314
all 6315
all 6316
spec 1453 298 2167
spec 6317 337 6318
spec 6240 234 6319
spec 6135 127 6320
spec 6023 112 6321
spec 5910 17 6322
spec 5750 5 6323
mp 5614 6324 2167
mp 5547 6325 2167
mp 5546 6326 2167
mp 1796 6327 2167
mp 365 6328 2167
subst 5522 5437 112 6329 5518
subst 5436 5437 5433 5521 6330
imp 5551 5620
imp 5584 5693
imp 6333 89
imp 6334 89
imp 2418 6335
imp 6336 89
imp 6337 89
imp 5560 6338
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
imp 6349 89
all 6350
imp 6351 89
imp 5558 6352
imp 6353 89
imp 6332 6354
imp 6355 89
imp 5619 5756
imp 5687 5829
imp 6358 89
imp 6359 89
imp 5663 6360
imp 6361 89
imp 6362 89
imp 5628 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 5626 6377
imp 6378 89
imp 6357 6379
imp 6380 89
* 478 337
= 6382 127
imp 5320 6383
imp 5546 6384
imp 5743 6385
imp 5719 6386
imp 6381 6387
imp 5755 5916
imp 5823 5990
imp 6390 89
imp 6391 89
imp 5799 6392
imp 6393 89
imp 6394 89
imp 5764 6395
imp 6396 89
imp 6397 89
all 6398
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
imp 5762 6409
imp 6410 89
imp 6389 6411
imp 6412 89
= 1185 234
imp 5903 6414
imp 1184 6415
imp 5879 6416
imp 5855 6417
imp 6413 6418
all 6419
imp 5915 6029
imp 5984 6103
imp 6422 89
imp 6423 89
imp 5960 6424
imp 6425 89
imp 6426 89
imp 5924 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 5922 6441
imp 6442 89
imp 6421 6443
imp 6444 89
imp 5370 5586
imp 2442 6446
imp 2216 6447
imp 6016 6448
imp 6445 6449
all 6450
all 6451
= 253 0
imp 6028 6453
* 59 1148
= 6455 17
imp 6456 89
imp 403 6457
imp 6458 89
imp 6459 89
imp 6097 6460
imp 6461 89
imp 6462 89
imp 6073 6463
imp 6464 89
imp 6465 89
imp 6037 6466
imp 6467 89
imp 6468 89
all 6469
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
imp 6035 6480
imp 6481 89
imp 6454 6482
imp 6483 89
imp 403 5689
imp 5584 6485
imp 2418 6486
imp 5560 6487
imp 6484 6488
all 6489
all 6490
all 6491
spec 6240 375 6319
spec 6492 127 6493
spec 6452 112 6494
spec 6420 17 6495
spec 6388 5 6496
mp 6356 6497 2167
mp 5547 6498 2167
mp 5546 6499 2167
mp 1796 6500 2167
mp 365 6501 2167
subst 5435 112 5433 6331 6502
* 5 5464
= 1 5434
* 5445 375
spec 5513 375 5514
* 1 337
= 5434 6508
refl 5432
law 6510
subst 6509 69 5445 5504 6511
subst 5435 6506 6504 6507 6512
subst 6505 5432 6504 6513 6511
* 375 5445
* 337 5447
= 6516 1
* 5 5477
* 337 112
* 17 6519
= 6520 70
= 5427 6508
spec 66 375 2167
spec 6522 17 6523
refl 6518
law 6525
subst 6521 5477 5464 6524 6526
* 5 375
* 6528 17
* 17 337
* 6530 1
* 17 5427
= 6531 6532
spec 5471 375 5472
spec 6533 17 6534
* 375 5
* 6536 17
* 337 17
* 6538 112
= 6539 5479
spec 6522 5 6523
refl 6537
law 6542
subst 6540 6536 6528 6541 6543
= 1 6539
* 6538 1
* 337 70
= 6546 6547
* 298 5
* 6549 1
* 298 59
= 6550 6551
all 6552
spec 86 375 2167
spec 6553 5 6554
spec 6548 17 6555
subst 6545 6537 6515 6556 6543
subst 6517 6537 6529 6544 6557
subst 6517 6529 6518 6535 6558
subst 6517 6518 6504 6527 6559
= 5430 5427
* 375 69
refl 6562
law 6563
subst 6561 69 5445 5504 6564
subst 5431 6515 6504 6560 6565
subst 5431 6504 5432 6514 6566
subst 5431 5432 5433 6503 6567
subst 5429 69 193 2167 6568
mp 5414 5426 6569
mp 5411 2167 6570
intro 6571
gen 6572
mp 5331 5410 6573
intro 6574
dne 6575
mp 5328 2167 6576
intro 6577
gen 6578
mp 5326 5327 6579
intro 6580
dne 6581
mp 5324 2167 6582
intro 6583
gen 6584
mp 5322 5323 6585
intro 6586
dne 6587
mp 3944 2167 6588
intro 6589
gen 6590
mp 5322 5323 6591
intro 6592
dne 6593
mp 37 2167 6594
intro 6595
gen 6596
mp 1769 3969 6597
intro 6598
dne 6599
mp 104 2167 6600
intro 6601
spec 4895 1 4896
mp 1765 6603 2167
mp 1869 6604 2167
subst 3052 1 0 6605 2838
subst 2245 0 1 6606 4899
mp 104 2167 6607
intro 6608
mp 3943 6602 6609
intro 6610
dne 6611
intro 6612
intro 6613
gen 6614
gen 6615
gen 6616
gen 6617
mp 1875 5296 6618
intro 6619
mp 1732 2167 2167
intro 6621
intro 6622
mp 1755 2167 6623
intro 6624
dne 6625
mp 1731 6626 2167
intro 6627
intro 6628
gen 6629
gen 6630
gen 6631
mp 1761 6620 6632
intro 6633
imp 1368 469
all 6635
imp 1726 6636
all 6637
imp 1341 469
all 6639
ind 1726
spec 1343 1 2167
mp 1341 6642 2167
subst 3052 1 51 6643 2838
spec 460 0 2167
subst 469 51 1 6644 6645
intro 6646
gen 6647
mp 6640 6641 6648
= 169 338
imp 6650 89
all 6651
imp 6652 89
imp 6653 292
all 6654
all 6655
* 1643 5
s 6657
= 374 6658
imp 6659 89
all 6660
imp 6661 89
* 1 6658
+ 6663 112
= 17 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6662 6669
imp 6670 89
imp 6671 89
imp 6656 6672
imp 6673 89
imp 6674 89
imp 252 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
= 5 527
imp 6684 89
imp 403 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6683 6690
spec 1412 5 2167
spec 6691 1 6692
mp 1368 6693 2167
subst 4595 5 1403 2167 4825
= 456 373
imp 6696 89
all 6697
imp 6698 89
= 456 335
imp 6700 89
all 6701
imp 6702 89
= 456 786
imp 6704 89
all 6705
imp 6706 89
imp 469 6707
imp 6703 6708
spec 476 168 2167
spec 6709 1 6710
spec 460 17 2167
mp 6699 6711 6712
imp 403 469
spec 6714 1 2167
mp 1402 6715 2167
mp 469 6713 6716
subst 469 1403 5 6695 6717
intro 6718
mp 1404 2167 2167
intro 6720
intro 6721
mp 1406 2167 6722
intro 6723
dne 6724
mp 1404 6719 6725
intro 6726
mp 1402 2167 2167
intro 6728
intro 6729
mp 1406 2167 6730
intro 6731
dne 6732
mp 1402 6727 6733
intro 6734
mp 1407 6735 2167
mp 465 2167 6736
intro 6737
gen 6738
mp 1409 6694 6739
intro 6740
dne 6741
intro 6742
gen 6743
intro 6744
gen 6745
mp 6638 6649 6746
mp 1727 6634 6747
intro 6748
imp 4122 3339
imp 3567 3352
imp 6751 89
imp 6752 89
imp 3284 6753
imp 6754 89
imp 6755 89
imp 4129 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 4128 6770
imp 6771 89
imp 6750 6772
imp 6773 89
+ 112 17
= 6775 0
imp 4249 6776
+ 337 375
* 59 6778
= 6779 17
imp 6780 89
imp 403 6781
imp 6782 89
imp 6783 89
imp 4221 6784
imp 6785 89
imp 6786 89
imp 3638 6787
imp 6788 89
imp 6789 89
imp 4255 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 4254 6804
imp 6805 89
imp 6777 6806
imp 6807 89
imp 4382 2987
+ 298 337
* 59 6810
= 6811 17
imp 6812 89
imp 403 6813
imp 6814 89
imp 6815 89
imp 4354 6816
imp 6817 89
imp 6818 89
imp 3775 6819
imp 6820 89
imp 6821 89
imp 4388 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 4387 6836
imp 6837 89
imp 6809 6838
imp 6839 89
* 296 1
* 377 6841
* 6842 233
* 338 17
= 6843 6844
* 299 112
s 6846
+ 6847 1
= 6848 3849
imp 6849 89
all 6850
imp 6851 89
+ 3854 6846
= 17 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6852 6858
imp 6859 89
imp 6860 89
imp 3847 6861
imp 6862 89
imp 6863 89
imp 252 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
* 1043 127
s 6873
+ 6874 1
= 6875 1923
imp 6876 89
all 6877
imp 6878 89
+ 1928 6873
= 17 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6879 6885
imp 6886 89
imp 6887 89
imp 1920 6888
imp 6889 89
imp 6890 89
imp 252 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
* 1511 234
s 6900
+ 6901 1
= 6902 1589
imp 6903 89
all 6904
imp 6905 89
+ 1594 6900
= 17 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6906 6912
imp 6913 89
imp 6914 89
imp 1586 6915
imp 6916 89
imp 6917 89
imp 252 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
+ 376 296
= 6927 338
+ 338 376
= 6929 299
* 1476 375
s 6931
+ 6932 1
= 6933 1660
imp 6934 89
all 6935
imp 6936 89
+ 1665 6931
= 17 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6937 6943
imp 6944 89
imp 6945 89
imp 1657 6946
imp 6947 89
imp 6948 89
imp 252 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
= 374 1923
imp 6958 89
all 6959
imp 6960 89
+ 1928 112
= 17 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6961 6967
imp 6968 89
imp 6969 89
imp 1920 6970
imp 6971 89
imp 6972 89
imp 252 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
* 6844 1
* 6982 1686
= 6983 6846
= 4481 299
imp 6985 89
all 6986
imp 6987 89
= 1686 0
imp 6988 6989
= 2170 1043
imp 6991 89
all 6992
imp 6993 89
+ 1476 112
= 6995 1157
= 336 3750
imp 6997 89
all 6998
imp 6999 89
+ 3755 127
= 17 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 7000 7006
imp 7007 89
imp 7008 89
imp 3747 7009
imp 7010 89
imp 7011 89
imp 252 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
+ 327 298
* 59 7021
= 7022 17
imp 7023 89
imp 403 7024
imp 7025 89
imp 7026 89
imp 7020 7027
imp 7028 89
imp 7029 89
imp 4527 7030
imp 7031 89
imp 7032 89
imp 6996 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 6994 7047
imp 7048 89
imp 6990 7049
imp 7050 89
imp 6984 7051
imp 6981 7052
imp 6926 7053
imp 6957 7054
imp 6930 7055
+ 299 338
= 7057 1043
* 1157 337
s 7059
+ 7060 1
= 7061 3259
imp 7062 89
all 7063
imp 7064 89
+ 3264 7059
= 17 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
imp 7073 89
imp 3256 7074
imp 7075 89
imp 7076 89
imp 252 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
= 374 1589
imp 7086 89
all 7087
imp 7088 89
+ 1594 112
= 17 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7089 7095
imp 7096 89
imp 7097 89
imp 1586 7098
imp 7099 89
imp 7100 89
imp 252 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
= 3347 6873
+ 1587 1
= 7111 1043
imp 7112 89
all 7113
imp 7114 89
= 3346 0
imp 7115 7116
= 2370 1511
imp 7118 89
all 7119
imp 7120 89
+ 1157 112
= 7122 1120
= 169 5933
imp 7124 89
all 7125
imp 7126 89
imp 7127 292
all 7128
all 7129
s 3740
* 7131 5
s 7132
= 297 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 234
= 17 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
imp 7146 89
imp 7130 7147
imp 7148 89
imp 7149 89
imp 252 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
= 336 4502
imp 7159 89
all 7160
imp 7161 89
+ 4507 127
= 17 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7162 7168
imp 7169 89
imp 7170 89
imp 4499 7171
imp 7172 89
imp 7173 89
imp 252 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
+ 253 327
* 59 7183
= 7184 17
imp 7185 89
imp 403 7186
imp 7187 89
imp 7188 89
imp 7182 7189
imp 7190 89
imp 7191 89
imp 7158 7192
imp 7193 89
imp 7194 89
imp 7123 7195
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
imp 7121 7209
imp 7210 89
imp 7117 7211
imp 7212 89
imp 7110 7213
imp 7109 7214
imp 3567 7215
imp 7085 7216
imp 7058 7217
all 7218
+ 1043 299
= 7220 1511
= 374 1660
imp 7222 89
all 7223
imp 7224 89
+ 1665 112
= 17 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7225 7231
imp 7232 89
imp 7233 89
imp 1657 7234
imp 7235 89
imp 7236 89
imp 252 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
+ 1658 1
= 7246 1511
imp 7247 89
all 7248
imp 7249 89
= 6778 0
imp 7250 7251
= 5615 1476
imp 7253 89
all 7254
imp 7255 89
+ 1120 112
= 7257 2189
= 169 6046
imp 7259 89
all 7260
imp 7261 89
imp 7262 292
all 7263
all 7264
s 4492
* 7266 5
s 7267
= 297 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 234
= 17 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
imp 7281 89
imp 7265 7282
imp 7283 89
imp 7284 89
imp 252 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
= 336 7133
imp 7294 89
all 7295
imp 7296 89
+ 7138 127
= 17 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7297 7303
imp 7304 89
imp 7305 89
imp 7130 7306
imp 7307 89
imp 7308 89
imp 252 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
+ 1035 253
* 59 7318
= 7319 17
imp 7320 89
imp 403 7321
imp 7322 89
imp 7323 89
imp 7317 7324
imp 7325 89
imp 7326 89
imp 7293 7327
imp 7328 89
imp 7329 89
imp 7258 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7256 7344
imp 7345 89
imp 7252 7346
imp 7347 89
imp 6780 7348
imp 7245 7349
imp 4221 7350
imp 3638 7351
imp 7221 7352
all 7353
all 7354
+ 3257 1
= 7356 1476
imp 7357 89
all 7358
imp 7359 89
= 6810 0
imp 7360 7361
= 5751 1157
imp 7363 89
all 7364
imp 7365 89
+ 2189 112
= 7367 2391
= 169 6157
imp 7369 89
all 7370
imp 7371 89
imp 7372 292
all 7373
all 7374
s 5933
* 7376 5
s 7377
= 297 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 234
= 17 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
imp 7391 89
imp 7375 7392
imp 7393 89
imp 7394 89
imp 252 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
= 336 7268
imp 7404 89
all 7405
imp 7406 89
+ 7273 127
= 17 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7407 7413
imp 7414 89
imp 7415 89
imp 7265 7416
imp 7417 89
imp 7418 89
imp 252 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
+ 1156 1035
* 59 7428
= 7429 17
imp 7430 89
imp 403 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
imp 7436 89
imp 7403 7437
imp 7438 89
imp 7439 89
imp 7368 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7366 7454
imp 7455 89
imp 7362 7456
imp 7457 89
imp 6812 7458
imp 403 7459
imp 4354 7460
imp 3775 7461
imp 4388 7462
all 7463
all 7464
all 7465
+ 3611 1
= 7467 1157
imp 7468 89
all 7469
imp 7470 89
imp 7471 1102
= 5911 1120
imp 7473 89
all 7474
imp 7475 89
+ 2391 112
= 7477 3740
= 169 6260
imp 7479 89
all 7480
imp 7481 89
imp 7482 292
all 7483
all 7484
s 6046
* 7486 5
s 7487
= 297 7488
imp 7489 89
all 7490
imp 7491 89
* 1 7488
+ 7493 234
= 17 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7492 7499
imp 7500 89
imp 7501 89
imp 7485 7502
imp 7503 89
imp 7504 89
imp 252 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
= 336 7378
imp 7514 89
all 7515
imp 7516 89
+ 7383 127
= 17 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 7525 89
imp 7375 7526
imp 7527 89
imp 7528 89
imp 252 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 1190
imp 7538 89
imp 7539 89
imp 7513 7540
imp 7541 89
imp 7542 89
imp 7478 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7476 7557
imp 7558 89
imp 7472 7559
imp 7560 89
imp 1096 7561
imp 403 7562
imp 7020 7563
imp 4527 7564
imp 6996 7565
all 7566
all 7567
all 7568
all 7569
= 1033 1120
+ 3748 1
= 7572 375
imp 7573 89
all 7574
imp 7575 89
imp 7576 1102
= 1104 2189
imp 7578 89
all 7579
imp 7580 89
= 1109 4492
s 6149
= 169 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 292
all 7588
all 7589
s 6157
* 7591 5
s 7592
= 297 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 234
= 17 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
imp 7606 89
imp 7590 7607
imp 7608 89
imp 7609 89
imp 252 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 1193
imp 7619 89
imp 7620 89
imp 7582 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7581 7635
imp 7636 89
imp 7577 7637
imp 7638 89
imp 1096 7639
imp 403 7640
imp 1094 7641
imp 7158 7642
imp 7571 7643
all 7644
all 7645
all 7646
all 7647
all 7648
spec 1225 338 2167
spec 7649 376 7650
spec 7570 233 7651
spec 7466 296 7652
spec 7355 6844 7653
spec 7219 377 7654
spec 7056 6841 7655
= 6929 1
+ 376 234
s 7658
+ 338 375
s 7660
= 7661 193
refl 7659
law 7663
subst 7662 7658 337 2167 7664
+ 234 375
+ 51 7666
+ 51 7667
= 1 7661
= 7661 1
+ 7667 51
+ 375 337
+ 51 7672
+ 7673 51
= 7674 1
+ 7666 51
+ 51 7676
+ 7672 51
+ 51 7678
= 7679 456
= 7678 1
+ 51 375
+ 234 7682
+ 375 456
+ 51 1104
= 7684 7685
+ 337 8
+ 5 2376
= 7687 7688
all 7689
spec 34 234 2167
spec 7690 51 7691
spec 7686 375 7692
+ 375 51
+ 234 7694
+ 337 51
+ 375 7696
= 7697 1104
+ 1 337
= 2376 7699
spec 15 375 2167
spec 7700 51 7701
refl 7695
law 7703
subst 7698 7694 7682 7702 7704
+ 7672 1
+ 375 2376
= 7706 7707
+ 337 5
+ 7709 1
= 7710 7687
all 7711
spec 23 234 2167
spec 7712 375 7713
spec 7708 51 7714
subst 7681 7695 7683 7705 7715
subst 7681 7683 7667 7693 7716
refl 7677
law 7718
subst 7680 7676 7667 7717 7719
+ 7673 1
+ 51 7706
= 7721 7722
+ 51 5
+ 7724 1
+ 51 8
= 7725 7726
all 7727
spec 23 51 2167
spec 7728 7666 7729
spec 7723 51 7730
subst 7675 7677 7668 7720 7731
s 7667
= 1 7674
+ 7667 0
s 7735
+ 7673 0
s 7737
= 7738 193
add0 7667
law 7740
refl 7736
law 7742
subst 7739 7735 7667 7741 7743
addS 7667 0
law 7745
subst 7675 7736 7733 7744 7746
refl 7671
law 7748
subst 7734 7671 7733 7747 7749
= 7660 1
+ 7682 234
+ 51 337
+ 7753 375
= 7754 1
+ 51 3346
+ 51 6778
= 7757 456
spec 7700 234 7701
refl 7756
law 7760
subst 7758 3346 7666 7759 7761
+ 7753 1
+ 51 2376
= 7763 7764
spec 7728 375 7729
spec 7765 234 7766
subst 7755 7756 7667 7762 7767
+ 1 375
= 7660 7769
= 338 1
= 1 7696
= 7696 1
+ 375 0
s 7774
+ 337 0
s 7776
= 7777 193
add0 375
law 7779
refl 7775
law 7781
subst 7778 7774 375 7780 7782
addS 375 0
law 7784
subst 7773 7775 376 7783 7785
refl 7694
law 7787
subst 7772 7694 376 7786 7788
subst 7771 7694 7682 7702 7789
refl 7658
law 7791
subst 7770 376 7682 7790 7792
subst 7751 7752 7667 7768 7793
subst 7662 7658 7667 7794 7664
subst 7670 7733 7671 7750 7795
subst 7670 7671 7668 7732 7796
subst 7669 7659 7668 7797 7664
+ 51 234
+ 7682 7799
+ 7753 7682
= 7801 1
+ 375 7799
+ 51 7803
+ 337 7682
+ 51 7805
= 7806 456
= 7805 1
+ 337 456
= 7809 7764
+ 298 8
+ 5 5554
= 7811 7812
all 7813
spec 34 375 2167
spec 7814 51 7815
spec 7810 234 7816
subst 7808 7756 7667 7762 7817
refl 7804
law 7819
subst 7807 7803 7667 7818 7820
spec 7765 7799 7766
subst 7802 7804 7668 7821 7822
+ 7682 296
+ 7753 376
= 7825 7763
= 376 1
+ 234 51
= 1104 7769
spec 15 234 2167
spec 7829 51 7830
= 1 7694
= 7694 1
+ 234 0
s 7834
= 7775 193
add0 234
law 7837
refl 7835
law 7839
subst 7836 7834 234 7838 7840
addS 234 0
law 7842
subst 7833 7835 296 7841 7843
refl 7828
law 7845
subst 7832 7828 296 7844 7846
subst 7827 7828 7799 7831 7847
refl 7824
law 7849
subst 7826 296 7799 7848 7850
+ 1 376
= 6929 7852
refl 6927
law 7854
subst 7853 376 7682 7790 7855
subst 7657 7824 7800 7851 7856
subst 7657 7800 7668 7823 7857
subst 7657 7668 7659 7798 7858
subst 7657 7659 338 7665 7859
mp 6928 7656 7860
= 374 1478
imp 7862 89
all 7863
imp 7864 89
+ 1483 112
= 17 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7865 7871
imp 7872 89
imp 7873 89
imp 1475 7874
imp 7875 89
imp 7876 89
imp 252 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
* 1476 112
s 7886
+ 7887 1
= 7888 1660
imp 7889 89
all 7890
imp 7891 89
+ 1665 7886
= 17 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7892 7898
imp 7899 89
imp 7900 89
imp 1657 7901
imp 7902 89
imp 7903 89
imp 252 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7885 7912
spec 1027 337 2167
spec 7913 17 7914
mp 1796 7915 2167
mp 6926 7861 7916
* 1511 112
s 7918
+ 7919 1
= 7920 1589
imp 7921 89
all 7922
imp 7923 89
+ 1594 7918
= 17 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7924 7930
imp 7931 89
imp 7932 89
imp 1586 7933
imp 7934 89
imp 7935 89
imp 252 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 5370 7944
spec 1027 375 2167
spec 7945 5 7946
mp 1820 7947 2167
mp 6899 7917 7948
* 1043 112
s 7950
+ 7951 1
= 7952 1923
imp 7953 89
all 7954
imp 7955 89
+ 1928 7950
= 17 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7956 7962
imp 7963 89
imp 7964 89
imp 1920 7965
imp 7966 89
imp 7967 89
imp 252 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 5903 7976
spec 1027 234 2167
spec 7977 1 7978
mp 5320 7979 2167
mp 6872 7949 7980
* 6844 377
* 7982 1686
= 7983 1
* 5 6841
* 7985 127
* 376 7986
* 377 1
* 7988 112
* 296 7989
+ 7987 7990
* 17 377
* 7992 234
* 338 7993
* 6844 5
* 7995 127
* 376 7996
+ 7994 7997
= 7998 1
* 376 17
* 296 17
+ 8000 8001
* 338 112
* 376 112
+ 8003 8004
* 193 112
= 8005 8006
= 1 298
= 1 7660
subst 8009 7658 337 2167 7792
refl 337
law 8011
subst 8008 337 7658 8010 8012
= 8005 1
+ 5440 5464
+ 17 8015
+ 17 8016
* 7659 17
* 7661 112
= 1 8019
= 8019 1
* 7668 17
+ 51 7673
* 8023 112
= 8024 1
* 51 17
* 7667 17
+ 8026 8027
* 51 112
* 7673 112
+ 8029 8030
= 8031 1
+ 17 8027
+ 112 8030
= 8034 113
= 8030 1
* 7666 17
+ 8026 8037
* 7672 112
+ 8029 8039
= 8040 1
+ 17 8037
+ 112 8039
= 8043 113
= 8039 1
+ 5450 5477
+ 5452 6519
= 8047 1
+ 5440 5477
* 112 375
+ 8050 6519
+ 8050 1
= 8051 8052
refl 8049
law 8054
subst 8053 5477 5464 6524 8055
+ 1 6519
= 8047 8057
refl 8046
law 8059
subst 8058 5450 5440 5458 8060
subst 8048 8049 8015 8056 8061
* 7672 1
+ 5428 5427
= 8063 8064
* 7709 1
+ 5427 59
= 8066 8067
all 8068
spec 80 234 2167
spec 8069 375 8070
spec 8065 17 8071
subst 8045 8046 8015 8062 8072
refl 8042
law 8074
subst 8044 8037 8015 8073 8075
+ 1 8039
= 8040 8077
spec 56 17 2167
refl 8038
law 8080
subst 8078 8026 17 8079 8081
subst 8041 8042 8016 8076 8082
* 7673 1
+ 55 8063
= 8084 8085
* 7724 1
+ 55 59
= 8087 8088
all 8089
spec 80 51 2167
spec 8090 7666 8091
spec 8086 17 8092
subst 8036 8038 8016 8083 8093
refl 8033
law 8095
subst 8035 8027 8016 8094 8096
+ 1 8030
= 8031 8098
refl 8028
law 8100
subst 8099 8026 17 8079 8101
subst 8032 8033 8017 8097 8102
* 8023 1
+ 55 8084
= 8104 8105
spec 8090 7667 8091
spec 8106 17 8107
subst 8025 8028 8017 8103 8108
= 8019 5479
refl 8018
law 8111
subst 8110 7659 7668 7797 8112
subst 8021 8022 8017 8109 8113
subst 8020 8018 8017 8114 8112
+ 17 5464
+ 17 5440
+ 8116 8117
* 112 337
+ 112 8119
+ 112 8050
+ 8120 8121
= 8122 1
+ 5464 8117
+ 17 8124
+ 8119 8121
+ 112 8126
= 8127 113
= 8126 1
+ 5464 5440
+ 17 8130
+ 8119 8050
+ 112 8132
= 8133 113
+ 8119 1
+ 1 8119
= 8135 8136
spec 15 5464 2167
spec 8137 5440 8138
refl 8131
law 8140
subst 8134 8130 8015 8139 8141
+ 8119 113
+ 112 8135
= 8143 8144
* 127 298
+ 8146 8
+ 8146 1
+ 5 8148
= 8147 8149
all 8150
spec 34 5464 2167
spec 8151 17 8152
spec 8145 5440 8153
subst 8129 8131 8016 8142 8154
refl 8125
law 8156
subst 8128 8124 8016 8155 8157
+ 8120 1
= 8159 8144
+ 127 5
+ 8161 1
+ 127 8
= 8162 8163
all 8164
spec 23 17 2167
spec 8165 5464 8166
spec 8160 8117 8167
subst 8123 8125 8017 8158 8168
+ 8116 8001
+ 8120 8004
= 8171 8159
= 8004 1
* 7799 17
* 7682 112
= 8175 1
+ 8026 5450
+ 8029 5452
= 8178 1
+ 17 5450
+ 112 5452
= 8181 113
refl 8180
law 8183
subst 8182 5450 5440 5458 8184
+ 1 5452
= 8178 8186
refl 8177
law 8188
subst 8187 8026 17 8079 8189
subst 8179 8180 8117 8185 8190
* 7682 1
+ 55 5428
= 8192 8193
spec 8090 234 8091
spec 8194 17 8195
subst 8176 8177 8117 8191 8196
= 8004 5479
refl 8001
law 8199
subst 8198 296 7799 7848 8200
subst 8173 8174 8117 8197 8201
refl 8170
law 8203
subst 8172 8001 8117 8202 8204
+ 1 8004
= 8005 8206
= 8003 1
* 7682 17
* 7753 112
= 8210 1
+ 8026 5477
+ 8029 6519
= 8213 1
+ 17 5477
+ 112 6519
= 8216 113
refl 8215
law 8218
subst 8217 5477 5464 6524 8219
= 8213 8057
refl 8212
law 8222
subst 8221 8026 17 8079 8223
subst 8214 8215 8116 8220 8224
* 7753 1
+ 55 5427
= 8226 8227
spec 8090 375 8091
spec 8228 17 8229
subst 8211 8212 8116 8225 8230
= 8003 5479
refl 8000
law 8233
subst 8232 376 7682 7790 8234
subst 8208 8209 8116 8231 8235
refl 8002
law 8237
subst 8207 8000 8116 8236 8238
subst 8014 8170 8118 8205 8239
subst 8014 8118 8017 8169 8240
subst 8014 8017 8018 8115 8241
subst 8007 7658 337 8013 8242
* 338 1
+ 8244 7997
= 8245 8005
= 1 7993
+ 375 296
= 8248 337
imp 4289 1102
imp 2216 5202
imp 8251 89
imp 8252 89
imp 4295 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 4294 8267
imp 8268 89
imp 8250 8269
imp 8270 89
+ 337 376
= 8272 298
* 70 234
= 8274 112
imp 6981 8275
imp 1796 8276
imp 5546 8277
imp 8273 8278
imp 5614 8279
+ 298 338
= 8281 327
= 3404 127
imp 7109 8283
imp 2577 8284
imp 5743 8285
imp 8282 8286
imp 5717 8287
all 8288
+ 327 299
= 8290 253
imp 7245 4063
imp 1184 8292
imp 1147 8293
imp 8291 8294
imp 5853 8295
all 8296
all 8297
imp 403 1186
imp 2442 8299
imp 2216 8300
imp 4295 8301
imp 6014 8302
all 8303
all 8304
all 8305
imp 6028 1102
imp 6097 1190
imp 8308 89
imp 8309 89
imp 6073 8310
imp 8311 89
imp 8312 89
imp 6037 8313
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
imp 8324 89
all 8325
imp 8326 89
imp 6035 8327
imp 8328 89
imp 8307 8329
imp 8330 89
imp 5584 1443
imp 2418 8332
imp 5560 8333
imp 8331 8334
all 8335
all 8336
all 8337
all 8338
= 6136 375
imp 8340 89
all 8341
imp 8342 89
imp 8343 1102
= 1104 1148
imp 8345 89
all 8346
imp 8347 89
= 1109 2383
imp 6184 1193
imp 8350 89
imp 8351 89
imp 8349 8352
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
imp 8348 8366
imp 8367 89
imp 8344 8368
imp 8369 89
= 1033 1119
imp 5663 1444
imp 8371 8372
imp 8370 8373
all 8374
all 8375
all 8376
all 8377
all 8378
spec 1453 337 2167
spec 8379 375 8380
spec 8339 127 8381
spec 8306 296 8382
spec 8298 17 8383
spec 8289 5 8384
spec 8280 6841 8385
mp 8271 8386 2167
= 8272 1
subst 8009 7658 7667 7794 7792
= 8272 2376
refl 8248
law 8391
subst 8390 296 7799 7848 8392
subst 8388 7803 7667 7818 8393
subst 8388 7667 7658 8389 8394
subst 8388 7658 337 2167 8395
mp 8249 8387 8396
mp 1796 8397 2167
mp 1820 8398 2167
mp 6872 8399 7980
refl 7986
law 8401
subst 8247 7986 17 8400 8402
* 376 1
+ 8003 8404
= 8405 8005
= 1 7996
= 7658 337
imp 4323 2609
imp 4354 4067
imp 8410 89
imp 8411 89
imp 2216 8412
imp 8413 89
imp 8414 89
imp 4330 8415
imp 8416 89
imp 8417 89
all 8418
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
imp 4328 8429
imp 8430 89
imp 8409 8431
imp 8432 89
= 2370 299
imp 8434 89
all 8435
imp 8436 89
imp 8437 1102
= 2170 327
imp 8439 89
all 8440
imp 8441 89
= 6995 1156
imp 7020 1190
imp 8444 89
imp 8445 89
imp 2418 8446
imp 8447 89
imp 8448 89
imp 8443 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8442 8463
imp 8464 89
imp 8438 8465
imp 8466 89
= 7660 298
* 6982 127
= 8469 112
imp 5903 8470
imp 6926 8471
imp 5546 8472
imp 8468 8473
imp 8467 8474
= 5615 1043
imp 8476 89
all 8477
imp 8478 89
imp 8479 5552
= 2370 253
imp 8481 89
all 8482
imp 8483 89
= 7122 1119
imp 7182 5590
imp 8486 89
imp 8487 89
imp 5663 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8484 8505
imp 8506 89
imp 8480 8507
imp 8508 89
+ 299 337
= 8510 327
= 1539 127
imp 5370 8512
imp 3567 8513
imp 5743 8514
imp 8511 8515
imp 8509 8516
all 8517
= 5751 1511
imp 8519 89
all 8520
imp 8521 89
imp 8522 5620
= 5615 1035
imp 8524 89
all 8525
imp 8526 89
= 7257 1148
imp 7317 5693
imp 8529 89
imp 8530 89
imp 5799 8531
imp 8532 89
imp 8533 89
imp 8528 8534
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
imp 8545 89
all 8546
imp 8547 89
imp 8527 8548
imp 8549 89
imp 8523 8550
imp 8551 89
+ 1043 298
= 8553 253
imp 7885 3405
imp 4221 8555
imp 1147 8556
imp 8554 8557
imp 8552 8558
all 8559
all 8560
= 5911 1476
imp 8562 89
all 8563
imp 8564 89
imp 8565 5756
= 5751 1156
imp 8567 89
all 8568
imp 8569 89
= 7367 1111
imp 7427 5829
imp 8572 89
imp 8573 89
imp 5960 8574
imp 8575 89
imp 8576 89
imp 8571 8577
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
imp 8588 89
all 8589
imp 8590 89
imp 8570 8591
imp 8592 89
imp 8566 8593
imp 8594 89
imp 403 4063
imp 4354 8596
imp 2216 8597
imp 4330 8598
imp 8595 8599
all 8600
all 8601
all 8602
= 6024 1157
imp 8604 89
all 8605
imp 8606 89
imp 8607 1102
= 5911 1119
imp 8609 89
all 8610
imp 8611 89
= 7477 2181
imp 6073 7540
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
imp 7020 1443
imp 2418 8635
imp 8443 8636
imp 8634 8637
all 8638
all 8639
all 8640
all 8641
spec 8379 376 8380
spec 8642 112 8643
spec 8603 234 8644
spec 8561 17 8645
spec 8518 377 8646
spec 8475 1 8647
mp 8433 8648 2167
mp 8408 8649 2167
mp 1796 8650 2167
mp 6899 8651 7948
mp 5320 8652 2167
refl 7989
law 8654
subst 8407 7989 17 8653 8655
subst 8406 17 7989 8656 8238
subst 8246 17 7986 8403 8657
subst 7999 8002 6844 8243 8658
* 5 112
* 1 8660
* 112 234
* 5 8662
* 1 8663
* 234 375
* 112 8665
* 5 8666
* 1 8667
* 5 8050
* 1 8669
* 5 127
* 1 8671
* 127 234
* 5 8673
* 1 8674
* 127 8665
* 5 8676
* 1 8677
* 127 375
* 5 8679
* 1 8680
+ 8678 8681
+ 8675 8682
+ 8672 8683
+ 8670 8684
+ 8668 8685
+ 8664 8686
+ 8661 8687
= 1 7998
+ 8668 8670
+ 8664 8690
+ 8661 8691
+ 8684 8692
* 17 8665
* 5 8694
* 375 337
* 234 8696
* 17 8697
* 5 8698
* 234 337
* 17 8700
* 5 8701
+ 8699 8702
+ 8695 8703
+ 5441 8704
* 17 127
* 5 8706
* 17 8679
* 5 8708
* 127 8696
* 17 8710
* 5 8711
* 127 337
* 17 8713
* 5 8714
+ 8712 8715
+ 8709 8716
+ 8707 8717
+ 8705 8718
= 8719 1
+ 8670 8683
+ 8668 8721
+ 8664 8722
+ 8661 8723
+ 8672 8724
+ 8715 8704
+ 8712 8726
+ 8709 8727
+ 8707 8728
+ 5441 8729
= 8730 1
+ 8672 8723
+ 8661 8732
+ 5441 8728
+ 8707 8734
+ 8707 1
= 8735 8736
= 8734 1
+ 8672 8722
+ 8664 8739
+ 5441 8727
+ 8709 8741
+ 8709 1
= 8742 8743
= 8741 1
+ 8672 8721
+ 8668 8746
+ 5441 8726
+ 8712 8748
+ 8712 1
= 8749 8750
+ 8715 1
+ 5441 8752
+ 5441 1
+ 8715 8754
= 8753 8755
* 17 8050
+ 8757 8
+ 8757 1
+ 5 8759
= 8758 8760
all 8761
spec 34 8672 2167
spec 8762 8670 8763
spec 8756 8683 8764
refl 8747
law 8766
subst 8751 8746 8685 8765 8767
+ 5441 8750
+ 8712 8754
= 8769 8770
spec 8762 8668 8763
spec 8771 8721 8772
subst 8745 8747 8686 8768 8773
refl 8740
law 8775
subst 8744 8739 8686 8774 8776
+ 5441 8743
+ 8709 8754
= 8778 8779
spec 8762 8664 8763
spec 8780 8722 8781
subst 8738 8740 8687 8777 8782
refl 8733
law 8784
subst 8737 8732 8687 8783 8785
+ 5441 8736
+ 8707 8754
= 8787 8788
spec 8762 8661 8763
spec 8789 8723 8790
subst 8731 8733 8688 8786 8791
+ 8683 8692
+ 8672 8793
+ 8704 8718
+ 5441 8795
= 8796 8754
= 8795 1
+ 8670 8682
+ 8668 8799
+ 8664 8800
+ 8661 8801
+ 8675 8802
+ 8715 8703
+ 8712 8804
+ 8709 8805
+ 8707 8806
+ 8695 8807
= 8808 1
+ 8675 8801
+ 8661 8810
+ 8695 8806
+ 8707 8812
= 8813 8736
= 8812 1
+ 8675 8800
+ 8664 8816
+ 8695 8805
+ 8709 8818
= 8819 8743
= 8818 1
+ 8675 8799
+ 8668 8822
+ 8695 8804
+ 8712 8824
= 8825 8750
+ 8695 8752
+ 8695 1
+ 8715 8828
= 8827 8829
* 112 8696
* 17 8831
+ 8832 8
+ 8832 1
+ 5 8834
= 8833 8835
all 8836
spec 34 8675 2167
spec 8837 8670 8838
spec 8830 8682 8839
refl 8823
law 8841
subst 8826 8822 8721 8840 8842
+ 8695 8750
+ 8712 8828
= 8844 8845
spec 8837 8668 8838
spec 8846 8799 8847
subst 8821 8823 8722 8843 8848
refl 8817
law 8850
subst 8820 8816 8722 8849 8851
+ 8695 8743
+ 8709 8828
= 8853 8854
spec 8837 8664 8838
spec 8855 8800 8856
subst 8815 8817 8723 8852 8857
refl 8811
law 8859
subst 8814 8810 8723 8858 8860
+ 8695 8736
+ 8707 8828
= 8862 8863
spec 8837 8661 8838
spec 8864 8801 8865
subst 8809 8811 8724 8861 8866
+ 8682 8692
+ 8675 8868
+ 8703 8718
+ 8695 8870
= 8871 8828
= 8870 1
+ 8670 8681
+ 8668 8874
+ 8664 8875
+ 8661 8876
+ 8678 8877
+ 8715 8702
+ 8712 8879
+ 8709 8880
+ 8707 8881
+ 8699 8882
= 8883 1
+ 8678 8876
+ 8661 8885
+ 8699 8881
+ 8707 8887
= 8888 8736
= 8887 1
+ 8678 8875
+ 8664 8891
+ 8699 8880
+ 8709 8893
= 8894 8743
= 8893 1
+ 8678 8874
+ 8668 8897
+ 8699 8879
+ 8712 8899
= 8900 8750
+ 8699 8752
+ 8699 1
+ 8715 8903
= 8902 8904
* 337 298
* 375 8906
* 112 8907
* 17 8908
+ 8909 8
+ 8909 1
+ 5 8911
= 8910 8912
all 8913
spec 34 8678 2167
spec 8914 8670 8915
spec 8905 8681 8916
refl 8898
law 8918
subst 8901 8897 8799 8917 8919
+ 8699 8750
+ 8712 8903
= 8921 8922
spec 8914 8668 8915
spec 8923 8874 8924
subst 8896 8898 8800 8920 8925
refl 8892
law 8927
subst 8895 8891 8800 8926 8928
+ 8699 8743
+ 8709 8903
= 8930 8931
spec 8914 8664 8915
spec 8932 8875 8933
subst 8890 8892 8801 8929 8934
refl 8886
law 8936
subst 8889 8885 8801 8935 8937
+ 8699 8736
+ 8707 8903
= 8939 8940
spec 8914 8661 8915
spec 8941 8876 8942
subst 8884 8886 8802 8938 8943
+ 8681 8692
+ 8678 8945
+ 8702 8718
+ 8699 8947
= 8948 8903
= 8947 1
+ 8681 8691
+ 8661 8951
+ 8702 8717
+ 8707 8953
= 8954 8736
= 8953 1
+ 8681 8690
+ 8664 8957
+ 8702 8716
+ 8709 8959
= 8960 8743
= 8959 1
+ 8681 8670
+ 8668 8963
+ 8702 8715
+ 8712 8965
= 8966 8750
+ 8702 1
+ 1 8702
= 8968 8969
spec 15 8681 2167
spec 8970 8670 8971
refl 8964
law 8973
subst 8967 8963 8874 8972 8974
+ 8702 8750
+ 8712 8968
= 8976 8977
* 375 298
* 112 8979
* 17 8980
+ 8981 8
+ 8981 1
+ 5 8983
= 8982 8984
all 8985
spec 34 8681 2167
spec 8986 8668 8987
spec 8978 8670 8988
subst 8962 8964 8875 8975 8989
refl 8958
law 8991
subst 8961 8957 8875 8990 8992
+ 8702 8743
+ 8709 8968
= 8994 8995
spec 8986 8664 8987
spec 8996 8690 8997
subst 8956 8958 8876 8993 8998
refl 8952
law 9000
subst 8955 8951 8876 8999 9001
+ 8702 8736
+ 8707 8968
= 9003 9004
spec 8986 8661 8987
spec 9005 8691 9006
subst 8950 8952 8877 9002 9007
refl 8946
law 9009
subst 8949 8945 8877 9008 9010
+ 8703 1
+ 8699 8968
= 9012 9013
+ 8909 5
+ 9015 1
= 9016 8910
all 9017
spec 23 8678 2167
spec 9018 8681 9019
spec 9014 8692 9020
subst 8873 8946 8878 9011 9021
subst 8873 8878 8802 8944 9022
refl 8869
law 9024
subst 8872 8868 8802 9023 9025
+ 8704 1
+ 8695 9012
= 9027 9028
+ 8832 5
+ 9030 1
= 9031 8833
all 9032
spec 23 8675 2167
spec 9033 8682 9034
spec 9029 8692 9035
subst 8798 8869 8803 9026 9036
subst 8798 8803 8724 8867 9037
refl 8794
law 9039
subst 8797 8793 8724 9038 9040
+ 8705 1
+ 5441 9027
= 9042 9043
+ 8757 5
+ 9045 1
= 9046 8758
all 9047
spec 23 8672 2167
spec 9048 8683 9049
spec 9044 8692 9050
subst 8720 8794 8725 9041 9051
subst 8720 8725 8688 8792 9052
+ 8684 7990
+ 8705 7997
= 9055 9042
= 7997 1
+ 8661 8670
* 7799 9058
+ 8707 8715
* 7682 9060
= 9061 1
+ 8664 8668
+ 9058 9063
+ 8709 8712
+ 9060 9065
= 9066 1
+ 8670 9063
+ 8661 9068
+ 8715 9065
+ 8707 9070
= 9071 8736
= 9070 1
+ 8670 8668
+ 8664 9074
+ 8715 8712
+ 8709 9076
= 9077 8743
+ 1 8715
= 8752 9079
spec 15 8670 2167
spec 9080 8668 9081
refl 9075
law 9083
subst 9078 9074 8690 9082 9084
+ 8715 8743
+ 8709 8752
= 9086 9087
* 234 298
* 112 9089
* 17 9090
+ 9091 8
+ 9091 1
+ 5 9093
= 9092 9094
all 9095
spec 34 8670 2167
spec 9096 8664 9097
spec 9088 8668 9098
subst 9073 9075 8691 9085 9099
refl 9069
law 9101
subst 9072 9068 8691 9100 9102
+ 9060 1
+ 8707 8752
= 9104 9105
* 17 8662
+ 9107 5
+ 9108 1
+ 9107 8
= 9109 9110
all 9111
spec 23 8661 2167
spec 9112 8670 9113
spec 9106 9063 9114
subst 9067 9069 8692 9103 9115
* 51 9058
* 234 9058
+ 9117 9118
* 51 9060
* 375 9060
+ 9120 9121
= 9122 1
+ 9058 9118
+ 9060 9121
= 9125 9104
= 9121 1
* 234 8661
* 234 8670
+ 9128 9129
* 375 8707
* 375 8715
+ 9131 9132
= 9133 1
+ 8664 9129
+ 8709 9132
= 9136 8743
= 9132 1
* 234 8669
* 1 9139
* 375 8714
* 5 9141
= 9142 59
= 9141 1
* 234 8050
* 5 9145
* 375 8713
* 17 9147
= 9148 70
= 9147 1
* 8662 375
* 8679 1
* 127 5428
= 9152 9153
* 5475 1
* 234 59
= 9155 9156
all 9157
spec 86 112 2167
spec 9158 234 9159
spec 9154 375 9160
* 234 112
* 9162 375
* 375 127
* 9164 337
= 9165 6508
spec 5456 112 5457
refl 9163
law 9168
subst 9166 9162 8662 9167 9169
= 1 9165
* 9164 1
* 127 1
* 375 9173
= 9172 9174
spec 5493 112 5494
spec 9175 375 9176
subst 9171 9163 9145 9177 9169
subst 9150 9163 9151 9170 9178
subst 9150 9151 8666 9161 9179
refl 9146
law 9181
subst 9149 9145 8666 9180 9182
* 5462 8050
spec 5467 8050 5473
* 5475 8050
* 5477 8713
* 1 8713
= 9187 9188
refl 9186
law 9190
subst 9189 5475 5462 5481 9191
= 1 9187
spec 5488 8050 5495
subst 9193 9186 9139 9194 9191
subst 9144 9186 9184 9192 9195
subst 9144 9184 9146 9185 9196
subst 9144 9146 8667 9183 9197
refl 9140
law 9199
subst 9143 9139 8667 9198 9200
* 1 234
* 9202 8669
* 6528 1
* 5 5428
= 9204 9205
spec 86 1 2167
spec 85 234 9207
spec 9206 8669 9208
* 234 1
* 9210 8669
* 6536 8714
* 1 8714
= 9212 9213
spec 5456 1 5457
refl 9211
law 9216
subst 9214 9210 9202 9215 9217
= 1 9212
* 6536 1
* 375 59
= 9220 9221
spec 5493 1 5494
spec 9222 8669 9223
subst 9219 9211 9129 9224 9217
subst 9138 9211 9203 9218 9225
subst 9138 9203 9140 9209 9226
subst 9138 9140 8668 9201 9227
refl 9135
law 9229
subst 9137 9129 8668 9228 9230
+ 1 9132
= 9133 9232
= 9131 1
* 234 8660
* 1 9235
* 375 8706
* 5 9237
= 9238 59
= 9237 1
* 5 9162
* 17 9164
= 9242 70
refl 9241
law 9244
subst 9243 9162 8662 9167 9245
* 5462 112
spec 5467 112 5473
* 5475 112
* 5477 127
* 1 127
= 9250 9251
refl 9249
law 9253
subst 9252 5475 5462 5481 9254
= 1 9250
spec 5488 112 5495
subst 9256 9249 9235 9257 9254
subst 9240 9249 9247 9255 9258
subst 9240 9247 9241 9248 9259
subst 9240 9241 8663 9246 9260
refl 9236
law 9262
subst 9239 9235 8663 9261 9263
* 9202 8660
spec 9206 8660 9208
* 9210 8660
* 6536 8706
* 1 8706
= 9268 9269
refl 9267
law 9271
subst 9270 9210 9202 9215 9272
= 1 9268
spec 9222 8660 9223
subst 9274 9267 9128 9275 9272
subst 9234 9267 9265 9273 9276
subst 9234 9265 9236 9266 9277
subst 9234 9236 8664 9264 9278
refl 9130
law 9280
subst 9233 9128 8664 9279 9281
subst 9134 9135 9063 9231 9282
* 375 8736
+ 9131 5428
= 9284 9285
* 337 8
+ 5489 5427
= 9287 9288
all 9289
spec 74 234 2167
spec 9290 8661 9291
spec 9286 8670 9292
subst 9127 9130 9063 9283 9293
refl 9124
law 9295
subst 9126 9118 9063 9294 9296
+ 1 9121
= 9122 9298
= 9120 1
* 51 8661
* 51 8670
+ 9301 9302
* 51 8707
* 51 8715
+ 9304 9305
= 9306 1
+ 8661 9302
+ 8707 9305
= 9309 8736
spec 56 8670 2167
refl 9308
law 9312
subst 9310 9302 8670 9311 9313
+ 1 9305
= 9306 9315
spec 56 8661 2167
refl 9303
law 9318
subst 9316 9301 8661 9317 9319
subst 9307 9308 9058 9314 9320
* 51 8736
+ 9304 55
= 9322 9323
* 51 8
+ 238 55
= 9325 9326
all 9327
spec 74 51 2167
spec 9328 8661 9329
spec 9324 8670 9330
subst 9300 9303 9058 9321 9331
refl 9119
law 9333
subst 9299 9117 9058 9332 9334
subst 9123 9124 9064 9297 9335
spec 8194 9058 8195
subst 9062 9119 9064 9336 9337
subst 9062 9064 8692 9116 9338
* 7799 7989
* 7682 7996
= 9341 8192
= 7996 1
* 1 6528
+ 64 9344
* 9345 112
* 5 6530
+ 5445 9347
* 9348 127
= 9349 1
* 64 112
* 9344 112
+ 9351 9352
* 5445 127
* 9347 127
+ 9354 9355
= 9356 1
+ 8661 9352
+ 8707 9355
= 9359 8736
= 9355 1
* 6528 112
* 1 9362
* 6530 127
* 5 9364
= 9365 59
= 9364 1
* 5 5452
* 337 127
* 17 9369
= 9370 70
spec 6522 112 6523
refl 9368
law 9373
subst 9371 5452 8050 9372 9374
spec 6533 112 6534
subst 9367 9368 8669 9375 9376
refl 9363
law 9378
subst 9366 9362 8669 9377 9379
* 9347 1
* 5 6531
= 9381 9382
spec 85 6528 9207
spec 9383 112 9384
subst 9361 9363 8670 9380 9385
refl 9358
law 9387
subst 9360 9352 8670 9386 9388
+ 1 9355
= 9356 9390
* 5445 1
* 5 70
= 9392 9393
spec 85 5 9207
spec 9394 112 9395
refl 9353
law 9397
subst 9391 9351 8661 9396 9398
subst 9357 9358 9058 9389 9399
* 9348 1
+ 9392 9381
= 9401 9402
+ 5447 5
* 9404 1
+ 5511 59
= 9405 9406
all 9407
spec 80 64 2167
spec 9408 9344 9409
spec 9403 112 9410
subst 9350 9353 9058 9400 9411
= 7996 9251
= 7995 1
+ 5 6528
* 9415 1
+ 17 6530
* 9417 5
= 9418 1
+ 59 9204
* 6530 5
+ 69 9421
= 9422 1
+ 64 9204
+ 5445 9421
+ 5445 1
= 9425 9426
= 9421 1
* 5 5455
* 5 337
* 17 9430
= 9431 1
* 64 375
spec 9394 375 9395
* 69 337
= 9435 6508
* 1 17
= 70 9437
spec 66 5 2167
spec 9438 1 9439
refl 3404
law 9441
subst 9436 59 64 9440 9442
= 1 9435
spec 5471 1 5472
spec 84 375 9445
subst 9444 3404 9429 9446 9442
subst 9432 3404 9433 9443 9447
subst 9432 9433 9344 9434 9448
* 17 5489
= 9450 70
spec 6522 1 6523
refl 9205
law 9453
subst 9451 5428 5455 9452 9454
spec 6533 1 6534
subst 9428 9205 9429 9455 9456
subst 9428 9429 9344 9449 9457
refl 9424
law 9459
subst 9427 9204 9344 9458 9460
+ 1 9421
= 9422 9462
refl 9420
law 9464
subst 9463 59 64 9440 9465
subst 9423 9424 9345 9461 9466
* 9417 1
+ 70 6531
= 9468 9469
* 135 1
+ 478 59
= 9471 9472
all 9473
spec 80 5 2167
spec 9474 6528 9475
spec 9470 1 9476
subst 9419 9420 9345 9467 9477
= 7995 64
= 6844 1
* 7682 5
* 7753 17
= 9482 1
+ 238 6536
+ 8026 6538
= 9485 1
+ 5 6536
+ 17 6538
= 9488 25
refl 9487
law 9490
subst 9489 6536 6528 6541 9491
+ 1 6538
= 9485 9493
spec 56 5 2167
refl 9484
law 9496
subst 9494 238 5 9495 9497
subst 9486 9487 9415 9492 9498
spec 8228 5 8229
subst 9483 9484 9415 9499 9500
= 6844 9437
refl 377
law 9503
subst 9502 376 7682 7790 9504
subst 9480 9481 9415 9501 9505
refl 7988
law 9507
subst 9479 377 9415 9506 9508
subst 9414 9416 9345 9478 9509
subst 9413 7988 9345 9510 8655
subst 9343 9346 9058 9412 9511
refl 9340
law 9513
subst 9342 7989 9058 9512 9514
* 1 7996
= 7997 9516
refl 7990
law 9518
subst 9517 296 7799 7848 9519
subst 9057 9340 9059 9515 9520
subst 9057 9059 8692 9339 9521
refl 9054
law 9523
subst 9056 7990 8692 9522 9524
+ 1 7997
= 7998 9526
= 7994 1
+ 8672 8675
* 7682 9529
+ 5441 8695
* 7753 9531
= 9532 1
+ 9529 8682
+ 9531 1
+ 5441 8828
= 9535 9536
spec 9048 8675 9049
spec 9537 8682 9538
* 51 9529
* 375 9529
+ 9540 9541
* 51 9531
* 337 9531
+ 9543 9544
= 9545 1
+ 9529 9541
+ 9531 9544
= 9548 9535
= 9544 1
+ 8681 8678
spec 8970 8678 8971
* 375 8672
* 375 8675
+ 9553 9554
* 337 5441
* 337 8695
+ 9556 9557
= 9558 1
+ 8681 9554
+ 8702 9557
= 9561 8968
= 9557 1
* 375 8674
* 1 9564
* 337 8694
* 5 9566
= 9567 59
= 9566 1
* 375 8673
* 5 9570
* 337 8665
* 17 9572
= 9573 70
= 9572 1
* 375 234
* 127 9576
* 337 375
* 234 9578
= 9579 9210
spec 6522 234 6523
refl 9577
law 9582
subst 9580 9576 8665 9581 9583
* 8679 234
* 8700 1
* 234 5427
= 9586 9587
all 9222
spec 86 127 2167
spec 9589 375 9590
spec 9588 234 9591
* 9164 234
* 337 234
* 9594 375
= 9595 5455
spec 6522 127 6523
refl 9593
law 9598
subst 9596 9164 8679 9597 9599
= 1 9595
* 9594 1
* 337 9210
= 9602 9603
spec 6553 127 6554
spec 9604 234 9605
subst 9601 9593 9570 9606 9599
subst 9575 9593 9585 9600 9607
subst 9575 9585 9577 9592 9608
subst 9575 9577 8676 9584 9609
refl 9571
law 9611
subst 9574 9570 8676 9610 9612
* 6528 8673
spec 6533 8673 6534
* 6536 8673
* 6538 8665
* 1 8665
= 9617 9618
refl 9616
law 9620
subst 9619 6536 6528 6541 9621
= 1 9617
spec 6548 8673 6555
subst 9623 9616 9564 9624 9621
subst 9569 9616 9614 9622 9625
subst 9569 9614 9571 9615 9626
subst 9569 9571 8677 9613 9627
refl 9565
law 9629
subst 9568 9564 8677 9628 9630
* 5455 8674
* 9430 1
* 5 5427
= 9633 9634
spec 85 375 9207
spec 9635 8674 9636
* 5428 8674
* 5489 8694
* 1 8694
= 9639 9640
refl 9638
law 9642
subst 9641 5428 5455 9452 9643
= 1 9639
spec 6553 1 6554
spec 5492 8674 9646
subst 9645 9638 9554 9647 9643
subst 9563 9638 9632 9644 9648
subst 9563 9632 9565 9637 9649
subst 9563 9565 8678 9631 9650
refl 9560
law 9652
subst 9562 9554 8678 9651 9653
+ 1 9557
= 9558 9655
= 9556 1
* 375 8671
* 1 9658
* 337 5440
* 5 9660
= 9661 59
= 9660 1
* 5 9164
* 17 9594
= 9665 70
refl 9664
law 9667
subst 9666 9164 8679 9597 9668
* 6528 127
spec 6533 127 6534
* 6536 127
* 6538 234
= 9673 9202
refl 9672
law 9675
subst 9674 6536 6528 6541 9676
= 1 9673
spec 6548 127 6555
subst 9678 9672 9658 9679 9676
subst 9663 9672 9670 9677 9680
subst 9663 9670 9664 9671 9681
subst 9663 9664 8680 9669 9682
refl 9659
law 9684
subst 9662 9658 8680 9683 9685
* 5455 8671
spec 9635 8671 9636
* 5428 8671
* 5489 5440
* 1 5440
= 9690 9691
refl 9689
law 9693
subst 9692 5428 5455 9452 9694
= 1 9690
spec 5492 8671 9646
subst 9696 9689 9553 9697 9694
subst 9657 9689 9687 9695 9698
subst 9657 9687 9659 9688 9699
subst 9657 9659 8681 9686 9700
refl 9555
law 9702
subst 9656 9553 8681 9701 9703
subst 9559 9560 9551 9654 9704
* 337 8754
+ 9556 5427
= 9706 9707
* 298 8
* 298 1
+ 6549 9710
= 9709 9711
all 9712
spec 74 375 2167
spec 9713 8672 9714
spec 9708 8675 9715
subst 9550 9555 9551 9705 9716
subst 9550 9551 8682 9552 9717
refl 9547
law 9719
subst 9549 9541 8682 9718 9720
+ 1 9544
= 9545 9722
= 9543 1
* 51 8672
* 51 8675
+ 9725 9726
* 51 5441
* 51 8695
+ 9728 9729
= 9730 1
+ 8672 9726
+ 5441 9729
= 9733 8754
spec 56 8675 2167
refl 9732
law 9736
subst 9734 9726 8675 9735 9737
+ 1 9729
= 9730 9739
spec 56 8672 2167
refl 9727
law 9742
subst 9740 9725 8672 9741 9743
subst 9731 9732 9529 9738 9744
* 51 8754
+ 9728 55
= 9746 9747
spec 9328 8672 9329
spec 9748 8675 9749
subst 9724 9727 9529 9745 9750
refl 9542
law 9752
subst 9723 9540 9529 9751 9753
subst 9546 9547 9534 9721 9754
spec 8228 9529 8229
subst 9533 9542 9534 9755 9756
subst 9533 9534 8684 9539 9757
* 7682 7986
* 7753 7993
= 9760 8226
= 7993 1
* 1 5462
+ 64 9763
* 9764 127
+ 5445 6504
* 9766 234
= 9767 1
* 64 127
* 9763 127
+ 9769 9770
* 6504 234
+ 5510 9772
= 9773 1
+ 8672 9770
+ 5441 9772
= 9776 8754
= 9772 1
* 5462 127
* 1 9779
* 5464 234
* 5 9781
= 9782 59
= 9781 1
* 234 127
* 5 9785
* 17 9576
= 9787 70
spec 5456 127 5457
refl 9786
law 9790
subst 9788 9785 8673 9789 9791
spec 5467 127 5473
subst 9784 9786 8674 9792 9793
refl 9780
law 9795
subst 9783 9779 8674 9794 9796
* 6504 1
* 5 5465
= 9798 9799
spec 85 5462 9207
spec 9800 127 9801
subst 9778 9780 8675 9797 9802
refl 9775
law 9804
subst 9777 9770 8675 9803 9805
+ 1 9772
= 9773 9807
spec 9394 127 9395
refl 9771
law 9810
subst 9808 9769 8672 9809 9811
subst 9774 9775 9529 9806 9812
* 9766 1
+ 9392 9798
= 9814 9815
spec 9408 9763 9409
spec 9816 127 9817
subst 9768 9771 9529 9813 9818
= 7993 9202
= 7992 1
+ 1 9202
* 5 9822
* 17 9415
= 9824 1
* 5 9202
+ 59 9826
* 17 6528
+ 69 9828
= 9829 1
+ 64 9826
+ 5445 9828
= 9832 9426
= 9828 1
* 64 234
spec 9394 234 9395
= 5432 5455
refl 1539
law 9838
subst 9837 59 64 9440 9839
= 1 5432
spec 84 234 9445
subst 9841 1539 9826 9842 9839
subst 9834 1539 9835 9840 9843
subst 9834 9835 9763 9836 9844
refl 9831
law 9846
subst 9833 9826 9763 9845 9847
+ 1 9828
= 9829 9849
refl 9827
law 9851
subst 9850 59 64 9440 9852
subst 9830 9831 9764 9848 9853
* 112 8
+ 148 478
= 9855 9856
all 9857
spec 74 5 2167
spec 9858 1 9859
spec 72 9202 9860
subst 9825 9827 9764 9854 9861
= 7992 70
= 377 1
* 7799 1
= 9481 1
+ 55 9210
= 9484 1
+ 1 9210
= 9487 8
refl 9869
law 9871
subst 9870 9210 9202 9215 9872
+ 1 6536
= 9484 9874
spec 56 1 2167
refl 9867
law 9877
subst 9875 55 1 9876 9878
subst 9868 9869 9822 9873 9879
spec 8194 1 8195
subst 9866 9867 9822 9880 9881
= 377 64
refl 6841
law 9884
subst 9883 296 7799 7848 9885
subst 9864 9865 9822 9882 9886
refl 7985
law 9888
subst 9863 6841 9822 9887 9889
subst 9821 9823 9764 9862 9890
subst 9820 7985 9764 9891 8402
subst 9762 9765 9529 9819 9892
refl 9759
law 9894
subst 9761 7986 9529 9893 9895
* 1 7993
= 7994 9897
refl 7987
law 9899
subst 9898 376 7682 7790 9900
subst 9528 9759 9530 9896 9901
subst 9528 9530 8684 9758 9902
refl 7991
law 9904
subst 9527 7987 8684 9903 9905
subst 7999 9054 8693 9525 9906
subst 7999 8693 8688 9053 9907
subst 8689 7991 8688 9908 9905
* 5 8665
* 1 9910
+ 9911 9344
+ 9763 9912
+ 64 9913
+ 112 127
* 9914 9915
* 17 8696
* 5 9917
+ 9918 9347
+ 6504 9919
+ 5445 9920
+ 127 234
* 9921 9922
= 9923 1
+ 8661 8672
+ 9925 8723
+ 8707 5441
+ 9927 8728
= 9928 1
+ 9927 1
= 9930 8788
spec 9112 8672 9113
spec 9931 8723 9932
subst 9929 8733 8688 8786 9933
* 64 9915
* 9913 9915
+ 9935 9936
* 5445 9922
* 9920 9922
+ 9938 9939
= 9940 1
+ 9925 9936
+ 9927 9939
= 9943 9930
= 9939 1
+ 8664 8675
+ 9946 8800
+ 8709 8695
+ 9948 8805
= 9949 1
+ 9948 1
= 9951 8854
* 112 8700
* 17 9953
+ 9954 5
+ 9955 1
+ 9954 8
= 9956 9957
all 9958
spec 23 8664 2167
spec 9959 8675 9960
spec 9952 8800 9961
subst 9950 8817 8723 8852 9962
* 9763 9915
* 9912 9915
+ 9964 9965
* 6504 9922
* 9919 9922
+ 9967 9968
= 9969 1
+ 9946 9965
+ 9948 9968
= 9972 9951
= 9968 1
+ 8668 8678
+ 9975 8874
+ 8712 8699
+ 9977 8879
= 9978 1
+ 9977 1
= 9980 8922
* 234 8906
* 112 9982
* 17 9983
+ 9984 5
+ 9985 1
+ 9984 8
= 9986 9987
all 9988
spec 23 8668 2167
spec 9989 8678 9990
spec 9981 8874 9991
subst 9979 8898 8800 8920 9992
* 9911 9915
* 9344 9915
+ 9994 9995
* 9918 9922
* 9347 9922
+ 9997 9998
= 9999 1
+ 9975 9995
+ 9977 9998
= 10002 9980
= 9998 1
* 9344 127
+ 9352 10005
* 9347 234
+ 9355 10007
= 10008 1
+ 8670 10005
+ 8715 10007
= 10011 8752
= 10007 1
* 1 9670
* 6530 234
* 5 10015
= 10016 59
= 10015 1
subst 10018 9664 8680 9669 9671
refl 10014
law 10020
subst 10017 9670 8680 10019 10021
spec 9383 127 9384
subst 10013 10014 8681 10022 10023
refl 10010
law 10025
subst 10012 10005 8681 10024 10026
+ 1 10007
= 10008 10028
refl 10006
law 10030
subst 10029 9352 8670 9386 10031
subst 10009 10010 8874 10027 10032
* 9347 128
+ 9355 9381
= 10034 10035
* 112 298
* 17 10037
* 10038 8
* 10038 5
* 10038 1
+ 10040 10041
= 10039 10042
all 10043
spec 74 9344 2167
spec 10044 112 10045
spec 10036 127 10046
subst 10004 10006 8874 10033 10047
refl 10001
law 10049
subst 10003 9995 8874 10048 10050
+ 1 9998
= 9999 10052
= 9997 1
* 9911 112
* 9911 127
+ 10055 10056
* 9918 127
* 9918 234
+ 10058 10059
= 10060 1
+ 8668 10056
+ 8712 10059
= 10063 8750
= 10059 1
* 9910 127
* 1 10066
* 9917 234
* 5 10068
= 10069 59
= 10068 1
* 8665 127
* 5 10072
* 8696 234
* 17 10074
= 10075 70
= 10074 1
* 234 8679
* 375 8700
= 10079 1
* 8673 375
* 8665 1
* 234 5428
= 10082 10083
spec 9589 234 9590
spec 10084 375 10085
* 9785 375
* 9576 337
= 10088 6508
refl 10087
law 10090
subst 10089 9785 8673 9789 10091
= 1 10088
* 9576 1
* 375 9210
= 10094 10095
spec 5493 127 5494
spec 10096 375 10097
subst 10093 10087 10078 10098 10091
subst 10080 10087 10081 10092 10099
subst 10080 10081 8676 10086 10100
* 234 9164
* 375 9594
= 10103 5428
refl 10102
law 10105
subst 10104 9164 8679 9597 10106
* 8696 1
* 375 5427
= 10108 10109
spec 5493 375 5494
spec 10110 127 10111
subst 10077 10102 10078 10107 10112
subst 10077 10078 8676 10101 10113
refl 10073
law 10115
subst 10076 10072 8676 10114 10116
* 9917 1
* 17 10108
= 10118 10119
spec 5471 8665 5472
spec 10120 127 10121
subst 10071 10073 8677 10117 10122
refl 10067
law 10124
subst 10070 10066 8677 10123 10125
* 9918 1
* 5 10118
= 10127 10128
spec 85 9910 9207
spec 10129 127 10130
subst 10065 10067 8678 10126 10131
refl 10062
law 10133
subst 10064 10056 8678 10132 10134
+ 1 10059
= 10060 10136
= 10058 1
* 9910 112
* 1 10139
* 9917 127
* 5 10141
= 10142 59
= 10141 1
* 8665 112
* 5 10145
* 8696 127
* 17 10147
= 10148 70
= 10147 1
* 234 5452
* 375 9369
= 10152 5428
refl 10151
law 10154
subst 10153 5452 8050 9372 10155
spec 10110 112 10111
subst 10150 10151 9145 10156 10157
subst 10150 9145 8666 9180 10158
refl 10146
law 10160
subst 10149 10145 8666 10159 10161
spec 10120 112 10121
subst 10144 10146 8667 10162 10163
refl 10140
law 10165
subst 10143 10139 8667 10164 10166
spec 10129 112 10130
subst 10138 10140 8668 10167 10168
refl 10057
law 10170
subst 10137 10055 8668 10169 10171
subst 10061 10062 9975 10135 10172
* 9918 128
+ 10058 10127
= 10174 10175
* 112 8906
* 17 10177
* 10178 8
* 10178 5
* 10178 1
+ 10180 10181
= 10179 10182
all 10183
spec 74 9911 2167
spec 10184 112 10185
spec 10176 127 10186
subst 10054 10057 9975 10173 10187
refl 9996
law 10189
subst 10053 9994 9975 10188 10190
subst 10000 10001 9976 10051 10191
* 9919 1
+ 10127 9381
= 10193 10194
+ 10178 5
* 10196 1
+ 10181 59
= 10197 10198
all 10199
spec 80 9911 2167
spec 10200 9344 10201
spec 10195 9915 10202
subst 9974 9996 9976 10192 10203
subst 9974 9976 8800 9993 10204
refl 9971
law 10206
subst 9973 9965 8800 10205 10207
+ 1 9968
= 9969 10209
= 9967 1
* 9763 112
+ 10212 9770
* 6504 127
+ 10214 9772
= 10215 1
+ 8664 9770
+ 8709 9772
= 10218 8743
refl 10217
law 10220
subst 10219 9770 8675 9803 10221
= 10215 9807
= 10214 1
* 1 9247
* 5464 127
* 5 10226
= 10227 59
= 10226 1
subst 10229 9241 8663 9246 9248
refl 10225
law 10231
subst 10228 9247 8663 10230 10232
spec 9800 112 9801
subst 10224 10225 8664 10233 10234
refl 10213
law 10236
subst 10223 10212 8664 10235 10237
subst 10216 10217 9946 10222 10238
* 6504 128
+ 10214 9798
= 10240 10241
* 17 8119
* 10243 8
* 10243 5
* 10243 1
+ 10245 10246
= 10244 10247
all 10248
spec 74 9763 2167
spec 10249 112 10250
spec 10242 127 10251
subst 10211 10213 9946 10239 10252
refl 9966
law 10254
subst 10210 9964 9946 10253 10255
subst 9970 9971 9947 10208 10256
* 9920 1
+ 9798 10193
= 10258 10259
+ 10243 5
* 10261 1
+ 10246 59
= 10262 10263
all 10264
spec 80 9763 2167
spec 10265 9912 10266
spec 10260 9915 10267
subst 9945 9966 9947 10257 10268
subst 9945 9947 8723 9963 10269
refl 9942
law 10271
subst 9944 9936 8723 10270 10272
+ 1 9939
= 9940 10274
= 9938 1
+ 9351 9769
+ 9354 5510
= 10278 1
+ 8661 9769
+ 8707 5510
= 10281 8736
refl 10280
law 10283
subst 10282 9769 8672 9809 10284
+ 1 5510
= 10278 10286
refl 10277
law 10288
subst 10287 9351 8661 9396 10289
subst 10279 10280 9925 10285 10290
* 5445 128
+ 9354 9392
= 10292 10293
* 5447 8
* 5447 5
+ 10296 5511
= 10295 10297
all 10298
spec 74 64 2167
spec 10299 112 10300
spec 10294 127 10301
subst 10276 10277 9925 10291 10302
refl 9937
law 10304
subst 10275 9935 9925 10303 10305
subst 9941 9942 9926 10273 10306
* 9921 1
+ 9392 10258
= 10308 10309
spec 9408 9913 9409
spec 10310 9915 10311
subst 9924 9937 9926 10307 10312
subst 9924 9926 8688 9934 10313
* 9914 233
* 9921 1686
= 10316 10308
+ 1 234
= 2547 10318
spec 15 127 2167
spec 10319 112 10320
refl 10315
law 10322
subst 10317 233 9915 10321 10323
* 1 1686
= 7983 10325
= 7982 1
* 9415 9822
* 9417 9415
= 10329 1
+ 9764 9912
+ 9766 1
+ 6504 1
+ 5445 10333
= 10332 10334
+ 9404 1
+ 5447 8
= 10336 10337
all 10338
spec 23 64 2167
spec 10339 9763 10340
spec 10335 9912 10341
* 6528 9822
+ 9823 10343
* 6530 9415
+ 9824 10345
= 10346 1
+ 9764 10343
+ 9766 10345
= 10349 10332
= 10345 1
+ 9344 9911
+ 9347 1
+ 1 9347
= 10353 10354
spec 15 9344 2167
spec 10355 9911 10356
* 6528 9202
+ 9204 10358
* 6530 6528
+ 9421 10360
= 10361 1
+ 9344 10358
+ 9347 10360
= 10364 10353
= 10360 1
* 5 9618
* 5 8696
* 17 10368
= 10369 1
* 64 8665
spec 9394 8665 9395
* 59 8665
* 69 8696
* 1 8696
= 10374 10375
refl 10373
law 10377
subst 10376 59 64 9440 10378
= 1 10374
spec 84 8665 9445
subst 10380 10373 10367 10381 10378
subst 10370 10373 10371 10379 10382
subst 10370 10371 9911 10372 10383
* 375 9202
* 5 10385
* 337 6528
* 17 10387
= 10388 70
= 10387 1
* 1 9576
* 5 9578
= 10392 59
refl 10391
law 10394
subst 10393 9576 8665 9581 10395
* 5455 234
spec 9635 234 9636
* 5428 234
* 5489 375
= 10400 5455
refl 10399
law 10402
subst 10401 5428 5455 9452 10403
= 1 10400
spec 5492 234 9646
subst 10405 10399 10385 10406 10403
subst 10390 10399 10397 10404 10407
subst 10390 10397 10391 10398 10408
subst 10390 10391 9618 10396 10409
refl 10386
law 10411
subst 10389 10385 9618 10410 10412
spec 6533 9202 6534
subst 10366 10386 10367 10413 10414
subst 10366 10367 9911 10384 10415
refl 10363
law 10417
subst 10365 10358 9911 10416 10418
+ 1 10360
= 10361 10420
refl 10359
law 10422
subst 10421 9204 9344 9458 10423
subst 10362 10363 10352 10419 10424
* 6530 8
+ 9421 6531
= 10426 10427
* 10037 8
* 10037 5
* 10037 1
+ 10430 10431
= 10429 10432
all 10433
spec 74 6528 2167
spec 10434 1 10435
spec 10428 9202 10436
subst 10351 10359 10352 10425 10437
subst 10351 10352 9912 10357 10438
refl 10348
law 10440
subst 10350 10343 9912 10439 10441
+ 1 10345
= 10346 10443
refl 10344
law 10445
subst 10444 9823 9764 9862 10446
subst 10347 10348 10331 10442 10447
spec 9470 9822 9476
subst 10330 10344 10331 10448 10449
subst 10330 10331 9914 10342 10450
* 9415 6841
* 9417 377
= 10453 9468
refl 10452
law 10455
subst 10454 6841 9822 9887 10456
* 1 377
= 7982 10458
refl 6842
law 10460
subst 10459 377 9415 9506 10461
subst 10327 10452 10328 10457 10462
subst 10327 10328 9914 10451 10463
refl 6843
law 10465
subst 10326 6842 9914 10464 10466
subst 7984 10315 9916 10324 10467
subst 7984 9916 8688 10314 10468
subst 7984 8688 7991 9909 10469
subst 7984 7991 6844 8659 10470
mp 6845 7981 10471
mp 6840 2167 10472
intro 10473
gen 10474
mp 5322 5323 10475
intro 10476
dne 10477
mp 6808 2167 10478
intro 10479
gen 10480
mp 5322 5323 10481
intro 10482
dne 10483
mp 6774 2167 10484
intro 10485
gen 10486
mp 5322 5323 10487
intro 10488
dne 10489
intro 10490
intro 10491
intro 10492
gen 10493
gen 10494
gen 10495
gen 10496
gen 10497
mp 1724 6749 10498
intro 10499
mp 1211 2167 2167
intro 10501
intro 10502
mp 1213 2167 10503
intro 10504
dne 10505
spec 1106 112 2167
mp 1034 10507 2167
intro 10508
mp 1108 10506 10509
= 5437 112
= 5438 127
* 127 112
* 10513 337
= 10514 234
* 9785 298
= 10516 375
* 9576 327
= 10518 1
= 1 337
= 2370 1122
imp 10521 89
all 10522
imp 10523 89
+ 1127 327
= 17 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10524 10530
imp 10531 89
imp 10532 89
imp 1118 10533
imp 10534 89
imp 10535 89
imp 252 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
= 5615 2191
imp 10545 89
all 10546
imp 10547 89
+ 2196 253
= 17 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10548 10554
imp 10555 89
imp 10556 89
imp 2188 10557
imp 10558 89
imp 10559 89
imp 252 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
= 374 2191
imp 10569 89
all 10570
imp 10571 89
+ 2196 112
= 17 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10572 10578
imp 10579 89
imp 10580 89
imp 2188 10581
imp 10582 89
imp 10583 89
imp 252 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
= 337 1
imp 10592 10593
imp 10568 10594
= 374 2393
imp 10596 89
all 10597
imp 10598 89
+ 2398 112
= 17 10600
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 10599 10605
imp 10606 89
imp 10607 89
imp 2390 10608
imp 10609 89
imp 10610 89
imp 252 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 104
imp 5687 10620
all 10621
spec 1441 253 2167
spec 10622 375 10623
spec 10595 17 10624
mp 10544 10625 2167
mp 1147 10626 2167
refl 375
law 10628
subst 10520 375 17 10627 10629
* 9202 327
= 10631 112
= 1 375
= 2170 1159
imp 10634 89
all 10635
imp 10636 89
+ 1164 298
= 17 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 10637 10643
imp 10644 89
imp 10645 89
imp 1155 10646
imp 10647 89
imp 10648 89
imp 252 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
= 374 1122
imp 10658 89
all 10659
imp 10660 89
+ 1127 112
= 17 10662
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 10661 10667
imp 10668 89
imp 10669 89
imp 1118 10670
imp 10671 89
imp 10672 89
imp 252 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
= 375 1
imp 10681 10682
imp 10544 10683
imp 10592 104
imp 5584 10685
all 10686
spec 1441 327 2167
spec 10687 234 10688
spec 10684 5 10689
mp 10657 10690 2167
mp 1184 10691 2167
refl 234
law 10693
subst 10633 234 5 10692 10694
* 70 327
= 10696 112
= 1 234
= 1097 1513
imp 10699 89
all 10700
imp 10701 89
+ 1518 337
= 17 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10702 10708
imp 10709 89
imp 10710 89
imp 1510 10711
imp 10712 89
imp 10713 89
imp 252 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
= 2170 1478
imp 10723 89
all 10724
imp 10725 89
+ 1483 298
= 17 10727
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 10726 10732
imp 10733 89
imp 10734 89
imp 1475 10735
imp 10736 89
imp 10737 89
imp 252 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
= 234 1
imp 7885 10747
imp 10746 10748
= 374 1159
imp 10750 89
all 10751
imp 10752 89
+ 1164 112
= 17 10754
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 10753 10759
imp 10760 89
imp 10761 89
imp 1155 10762
imp 10763 89
imp 10764 89
imp 252 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 104
imp 1184 10774
all 10775
spec 1441 337 2167
spec 10776 127 10777
spec 10749 1 10778
mp 10722 10779 2167
imp 734 292
all 10781
all 10782
* 373 5
s 10784
= 336 10785
imp 10786 89
all 10787
imp 10788 89
* 1 10785
+ 10790 127
= 17 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10789 10796
imp 10797 89
imp 10798 89
imp 10783 10799
imp 10800 89
imp 10801 89
imp 252 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
+ 327 337
= 1109 10811
+ 1 127
+ 1 298
= 10813 10814
= 127 298
imp 10815 10816
= 10318 13
= 234 5
imp 10818 10819
all 10820
spec 46 112 2167
spec 10821 337 10822
spec 10817 327 10823
+ 253 127
= 10825 1
+ 253 298
= 1 10827
refl 10811
law 10829
subst 10828 10811 253 2167 10830
subst 10826 253 10811 10831 2167
mp 10812 10824 10832
subst 10810 112 337 10833 2167
mp 5370 10780 10834
refl 127
law 10836
subst 10698 127 1 10835 10837
subst 10697 1 127 10838 2167
subst 10632 5 234 10695 10839
subst 10519 17 375 10630 10840
intro 10841
mp 1186 2167 2167
intro 10843
intro 10844
mp 1188 2167 10845
intro 10846
dne 10847
mp 1186 10842 10848
intro 10849
mp 403 2167 2167
intro 10851
intro 10852
mp 1188 2167 10853
intro 10854
dne 10855
mp 403 10850 10856
intro 10857
mp 1189 2167 2167
intro 10859
intro 10860
mp 1191 2167 10861
intro 10862
dne 10863
mp 1189 10858 10864
intro 10865
mp 1184 2167 2167
intro 10867
intro 10868
mp 1191 2167 10869
intro 10870
dne 10871
mp 1184 10866 10872
intro 10873
mp 1192 2167 2167
intro 10875
intro 10876
mp 1194 2167 10877
intro 10878
dne 10879
mp 1192 10874 10880
intro 10881
mp 1147 2167 2167
intro 10883
intro 10884
mp 1194 2167 10885
intro 10886
dne 10887
mp 1147 10882 10888
intro 10889
mp 1195 2167 2167
intro 10891
intro 10892
mp 1197 2167 10893
intro 10894
dne 10895
mp 1195 10890 10896
intro 10897
mp 1110 2167 2167
intro 10899
intro 10900
mp 1197 2167 10901
intro 10902
dne 10903
mp 1110 10898 10904
intro 10905
mp 1198 10906 2167
mp 10517 2167 10907
intro 10908
gen 10909
mp 1200 2167 10910
intro 10911
dne 10912
mp 10515 2167 10913
intro 10914
gen 10915
mp 1203 2167 10916
intro 10917
dne 10918
mp 10512 2167 10919
intro 10920
gen 10921
mp 1206 2167 10922
intro 10923
dne 10924
mp 10511 2167 10925
intro 10926
gen 10927
mp 1209 10510 10928
intro 10929
dne 10930
intro 10931
intro 10932
intro 10933
intro 10934
intro 10935
gen 10936
gen 10937
gen 10938
gen 10939
gen 10940
gen 10941
gen 10942
mp 1454 10500 10943
intro 10944
= 336 6658
imp 10946 89
all 10947
imp 10948 89
+ 6663 127
= 17 10950
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
imp 10949 10955
imp 10956 89
imp 10957 89
imp 6656 10958
imp 10959 89
imp 10960 89
imp 252 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 6683 104
imp 10969 10970
all 10971
all 10972
imp 1441 10973
all 10974
imp 1341 104
imp 1282 10976
all 10977
all 10978
ind 1441
spec 1343 5 2167
mp 1282 10981 2167
subst 2245 51 1 6644 10982
intro 10983
intro 10984
gen 10985
gen 10986
mp 10979 10980 10987
= 17 527
imp 10989 89
imp 403 10990
imp 10991 89
imp 10992 89
all 10993
= 169 299
imp 10995 89
all 10996
imp 10997 89
imp 10998 292
all 10999
all 11000
* 3238 5
s 11002
= 374 11003
imp 11004 89
all 11005
imp 11006 89
* 1 11003
+ 11008 112
= 17 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11007 11014
imp 11015 89
imp 11016 89
imp 11001 11017
imp 11018 89
imp 11019 89
imp 252 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
= 5 789
imp 11029 89
imp 5399 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11028 11035
spec 1412 17 2167
spec 11036 5 11037
mp 10969 11038 2167
= 17 789
imp 11040 89
imp 5399 11041
imp 11042 89
imp 11043 89
all 11044
= 336 11003
imp 11046 89
all 11047
imp 11048 89
+ 11008 127
= 17 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11049 11055
imp 11056 89
imp 11057 89
imp 11001 11058
imp 11059 89
imp 11060 89
imp 252 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
= 169 1043
imp 11070 89
all 11071
imp 11072 89
imp 11073 292
all 11074
all 11075
* 3592 5
s 11077
= 374 11078
imp 11079 89
all 11080
imp 11081 89
* 1 11078
+ 11083 112
= 17 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11082 11089
imp 11090 89
imp 11091 89
imp 11076 11092
imp 11093 89
imp 11094 89
imp 252 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
= 5 6841
imp 11104 89
imp 5320 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11103 11110
spec 1412 112 2167
spec 11111 5 11112
mp 11069 11113 2167
= 8001 1
mp 11040 2167 2167
intro 11116
intro 11117
mp 11042 2167 11118
intro 11119
dne 11120
subst 3971 17 789 11121 3973
= 8001 6841
imp 5320 2245
imp 326 11124
imp 5903 104
imp 1820 11126
all 11127
spec 11128 5 2167
spec 11125 1 11129
= 112 786
imp 11131 89
imp 365 11132
mp 365 2167 2167
intro 11134
intro 11135
mp 11133 2167 11136
intro 11137
dne 11138
mp 365 11130 11139
mp 5399 2167 2167
intro 11141
intro 11142
mp 11042 2167 11143
intro 11144
dne 11145
mp 5399 11140 11146
refl 786
law 11148
subst 11123 5 1 11147 11149
subst 11115 789 17 11122 11150
mp 11131 2167 2167
intro 11152
intro 11153
mp 11133 2167 11154
intro 11155
dne 11156
subst 5436 786 17 11151 11157
mp 3944 2167 11158
intro 11159
gen 11160
mp 11045 11114 11161
intro 11162
dne 11163
mp 37 2167 11164
intro 11165
gen 11166
mp 10994 11039 11167
intro 11168
dne 11169
intro 11170
intro 11171
gen 11172
gen 11173
intro 11174
gen 11175
mp 10975 10988 11176
mp 1442 10945 11177
intro 11178
imp 10994 89
= 112 789
imp 11181 89
imp 5399 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
s 8001
= 7 11188
imp 11189 89
all 11190
imp 11191 89
* 1 11188
+ 11193 5
= 112 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 11192 11199
imp 11200 89
imp 11201 89
all 11202
= 234 265
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 263 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
all 11213
spec 559 5 2167
spec 11214 1 11215
spec 557 112 11216
= 127 6841
imp 11218 89
imp 5320 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
spec 11222 1 2167
= 127 245
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 243 11230
imp 11231 89
= 375 265
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 263 11237
imp 11238 89
= 375 284
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 282 11244
imp 11245 89
imp 11239 11246
imp 369 11247
all 11248
all 11249
= 169 378
imp 11251 89
all 11252
imp 11253 89
+ 383 17
= 127 11255
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 11254 11260
imp 11261 89
imp 11262 89
imp 11250 11263
imp 11264 89
imp 11265 89
imp 11232 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
spec 5397 17 2167
s 8026
= 237 11273
imp 11274 89
all 11275
imp 11276 89
* 1 11273
+ 11278 51
= 112 11279
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 11277 11284
imp 11285 89
* 276 127
s 11287
= 275 11288
imp 11289 89
all 11290
imp 11291 89
* 1 11288
+ 11293 273
= 234 11294
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 11292 11299
imp 11300 89
imp 962 11301
imp 1372 11302
all 11303
all 11304
imp 11305 11202
imp 11306 89
imp 11307 89
imp 11286 11308
imp 11309 89
spec 11269 5 2167
mp 11286 2167 2167
= 7 607
imp 11313 89
all 11314
imp 11315 89
* 1 607
+ 11317 5
= 375 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11316 11323
imp 11324 89
+ 10785 1
* 2864 234
s 11327
= 11326 11328
imp 11329 89
all 11330
imp 11331 89
* 1 11328
+ 11333 10784
= 375 11334
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 11332 11339
imp 11340 89
imp 11325 11341
imp 3738 11342
* 276 375
s 11344
= 275 11345
imp 11346 89
all 11347
imp 11348 89
* 1 11345
+ 11350 273
= 337 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11349 11356
imp 11357 89
imp 749 11358
imp 11073 11359
all 11360
spec 11361 5 2167
spec 11343 1 11362
= 2376 338
imp 11364 89
all 11365
imp 11366 89
= 5554 5
imp 11368 89
all 11369
imp 11370 89
= 374 5
imp 11372 89
all 11373
imp 11374 89
imp 11371 11375
imp 3705 11376
imp 108 3952
imp 2337 11378
all 11379
spec 125 6 2167
spec 11380 375 11381
spec 11377 376 11382
mp 1372 11383 2167
spec 102 375 2167
mp 11367 11384 11385
mp 6653 11363 11386
mp 962 11387 2167
intro 11388
intro 11389
gen 11390
gen 11391
mp 11305 2167 11392
mp 11201 11393 2167
intro 11394
mp 11307 11312 11395
intro 11396
mp 11310 11311 11397
intro 11398
mp 11271 11272 11399
intro 11400
mp 5399 2167 11401
+ 1377 1
* 1643 17
s 11404
= 11403 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 1376
= 112 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
= 336 11405
imp 11419 89
all 11420
imp 11421 89
+ 11410 127
= 112 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 11422 11428
imp 11429 89
* 3238 112
s 11431
= 297 11432
imp 11433 89
all 11434
imp 11435 89
* 1 11432
+ 11437 234
= 127 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11436 11443
imp 11444 89
= 7 11432
imp 11446 89
all 11447
imp 11448 89
+ 11437 5
= 127 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 11449 11455
imp 11456 89
imp 11457 5436
imp 11445 11458
* 3592 127
s 11460
= 169 11461
imp 11462 89
all 11463
imp 11464 89
* 1 11461
+ 11466 17
= 234 11467
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 11465 11472
imp 11473 89
= 7 11461
imp 11475 89
all 11476
imp 11477 89
+ 11466 5
= 234 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11478 11484
imp 11485 89
imp 11486 104
imp 11474 11487
all 11488
= 169 607
imp 11490 89
all 11491
imp 11492 89
+ 11317 17
= 375 11494
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
imp 11493 11499
imp 11500 89
imp 11325 104
imp 11501 11502
all 11503
all 11504
= 337 685
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 683 11510
imp 11511 89
= 337 835
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 834 11517
imp 11518 89
imp 11519 104
imp 11512 11520
all 11521
all 11522
all 11523
spec 848 17 2167
spec 11524 5 11525
spec 11505 335 11526
spec 11489 112 11527
spec 11459 789 11528
mp 11430 11529 2167
= 297 296
imp 11531 89
all 11532
imp 11533 89
= 2103 376
imp 11535 89
all 11536
imp 11537 89
s 8004
= 7 11539
imp 11540 89
all 11541
imp 11542 89
* 1 11539
+ 11544 5
= 127 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11543 11550
imp 11551 89
+ 378 1
= 11553 11432
imp 11554 89
all 11555
imp 11556 89
+ 11437 377
= 127 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 11557 11563
imp 11564 89
imp 11552 11565
imp 11538 11566
imp 6653 11302
all 11568
spec 11569 127 2167
spec 11567 1 11570
spec 92 335 2167
mp 11534 11571 11572
mp 11201 11573 2167
mp 11418 11530 11574
mp 11181 11402 11575
intro 11576
mp 11184 11225 11577
intro 11578
mp 11224 2167 11579
intro 11580
gen 11581
mp 11203 11217 11582
intro 11583
dne 11584
intro 11585
mp 1356 2167 2167
intro 11587
intro 11588
mp 1358 2167 11589
intro 11590
dne 11591
mp 1356 11586 11592
intro 11593
mp 994 2167 2167
intro 11595
intro 11596
mp 1358 2167 11597
intro 11598
dne 11599
mp 994 11594 11600
intro 11601
mp 1359 2167 2167
intro 11603
intro 11604
mp 1361 2167 11605
intro 11606
dne 11607
mp 1359 11602 11608
intro 11609
mp 252 2167 2167
intro 11611
intro 11612
mp 1361 2167 11613
intro 11614
dne 11615
mp 252 11610 11616
intro 11617
mp 1362 11618 2167
mp 11187 2167 11619
intro 11620
gen 11621
mp 1364 2167 11622
intro 11623
dne 11624
mp 11180 2167 11625
intro 11626
gen 11627
mp 1367 2167 11628
intro 11629
dne 11630
intro 11631
gen 11632
gen 11633
mp 1413 11179 11634
intro 11635
= 5 51
= 17 51
= 336 11273
imp 11639 89
all 11640
imp 11641 89
+ 11278 127
= 112 11643
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 11642 11648
imp 11649 89
= 7 11273
imp 11651 89
all 11652
imp 11653 89
+ 11278 5
= 112 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 11654 11660
imp 11661 89
imp 11662 2606
imp 11650 11663
s 8029
= 169 11665
imp 11666 89
all 11667
imp 11668 89
* 1 11665
+ 11670 17
= 127 11671
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
imp 11669 11676
imp 11677 89
= 7 11665
imp 11679 89
all 11680
imp 11681 89
+ 11670 5
= 127 11683
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
imp 11682 11688
imp 11689 89
imp 11690 104
imp 11678 11691
all 11692
= 375 685
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 683 11698
imp 11699 89
= 375 835
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 834 11705
imp 11706 89
imp 11707 104
imp 11700 11708
all 11709
all 11710
all 11711
spec 848 5 2167
spec 11712 1 11713
spec 846 0 11714
spec 11693 17 11715
spec 11664 51 11716
mp 1329 11717 2167
mp 252 11718 2167
intro 11719
mp 1329 2167 2167
intro 11721
intro 11722
mp 1331 2167 11723
intro 11724
dne 11725
mp 1329 11720 11726
intro 11727
mp 443 2167 2167
intro 11729
intro 11730
mp 1331 2167 11731
intro 11732
dne 11733
mp 443 11728 11734
intro 11735
mp 1332 2167 2167
intro 11737
intro 11738
mp 1334 2167 11739
intro 11740
dne 11741
mp 1332 11736 11742
intro 11743
mp 1334 2167 11613
intro 11745
dne 11746
mp 252 11744 11747
intro 11748
mp 1335 11749 2167
mp 11638 2167 11750
intro 11751
gen 11752
mp 1337 2167 11753
intro 11754
dne 11755
mp 11637 2167 11756
intro 11757
gen 11758
mp 1340 2167 11759
intro 11760
dne 11761
intro 11762
gen 11763
mp 1344 11636 11764
intro 11765
imp 204 89
spec 780 1 2167
spec 779 5 11768
mp 11767 11769 2167
mp 186 2167 11770
intro 11771
dne 11772
intro 11773
gen 11774
gen 11775
mp 1317 11766 11776
intro 11777
imp 440 1231
= 2 17
imp 11780 89
all 11781
imp 11782 89
= 1233 234
imp 326 1291
imp 11785 89
imp 11786 89
imp 11784 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11783 11801
imp 11802 89
imp 11779 11803
imp 11804 89
* 55 51
= 11806 1
+ 0 5
= 11808 5
+ 0 17
= 11810 17
= 11806 5
= 374 0
imp 11813 89
all 11814
imp 11815 89
imp 11816 1231
= 2 112
imp 11818 89
all 11819
imp 11820 89
= 1233 375
imp 1070 1291
imp 11823 89
imp 11824 89
imp 11822 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11821 11839
imp 11840 89
imp 11817 11841
imp 11842 89
imp 11812 11843
imp 1402 11844
imp 455 11845
imp 1437 11846
imp 11811 11847
= 1233 112
= 336 0
imp 11850 89
all 11851
imp 11852 89
imp 11853 1231
= 2 127
imp 11855 89
all 11856
imp 11857 89
= 1233 337
imp 1796 1291
imp 11860 89
imp 11861 89
imp 11859 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11858 11876
imp 11877 89
imp 11854 11878
imp 11879 89
imp 1284 11880
imp 403 11881
imp 1282 11882
imp 5058 11883
imp 11849 11884
all 11885
+ 0 127
= 11887 127
= 297 0
imp 11889 89
all 11890
imp 11891 89
imp 11892 1231
= 2 234
imp 11894 89
all 11895
imp 11896 89
= 1233 298
imp 1503 1291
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
imp 11897 11915
imp 11916 89
imp 11893 11917
imp 11918 89
imp 1284 11919
imp 5399 11920
imp 1282 11921
imp 1258 11922
imp 11888 11923
all 11924
all 11925
= 2103 0
imp 11927 89
all 11928
imp 11929 89
imp 11930 1231
= 2 375
imp 11932 89
all 11933
imp 11934 89
= 1233 327
imp 2137 1291
imp 11937 89
imp 11938 89
imp 11936 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11935 11953
imp 11954 89
imp 11931 11955
imp 11956 89
imp 1284 11957
imp 403 11958
imp 1282 11959
imp 326 11960
imp 11784 11961
all 11962
all 11963
all 11964
= 1097 0
imp 11966 89
all 11967
imp 11968 89
imp 11969 1102
= 2 337
imp 11971 89
all 11972
imp 11973 89
= 1233 253
imp 1282 1190
imp 11976 89
imp 11977 89
imp 1147 11978
imp 11979 89
imp 11980 89
imp 11975 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11974 11995
imp 11996 89
imp 11970 11997
imp 11998 89
imp 1096 11999
imp 403 12000
imp 1282 12001
imp 1070 12002
imp 11822 12003
all 12004
all 12005
all 12006
all 12007
spec 5264 0 5265
spec 12008 51 12009
spec 11965 5 12010
spec 11926 1 12011
spec 11886 51 12012
spec 11848 1 12013
spec 3 5 2167
mp 11809 12014 12015
mp 987 12016 2167
mp 455 12017 2167
mp 987 12018 2167
* 238 51
= 12020 1
= 12020 52
refl 11806
law 12023
subst 12022 55 1 9876 12024
subst 12021 52 1 5281 12025
mp 11807 12019 12026
mp 11805 2167 12027
intro 12028
gen 12029
mp 1030 4986 12030
intro 12031
dne 12032
gen 12033
mp 1313 11778 12034
intro 12035
spec 181 375 2167
= 2376 5
imp 12038 89
all 12039
imp 12040 89
= 2170 5
imp 12042 89
all 12043
imp 12044 89
imp 12041 12045
imp 4289 12046
= 2370 17
imp 12048 89
all 12049
imp 12050 89
= 2370 5
imp 12052 89
all 12053
imp 12054 89
imp 108 12055
imp 12051 12056
all 12057
spec 125 376 2167
spec 12058 234 12059
spec 12047 375 12060
mp 1101 12061 2167
mp 1108 12062 10509
mp 5193 12037 12063
intro 12064
dne 12065
intro 12066
mp 1103 2167 12067
+ 298 375
= 12069 327
imp 5903 4064
imp 12071 89
imp 12072 89
imp 2577 12073
imp 12074 89
imp 12075 89
imp 2137 12076
imp 12077 89
imp 12078 89
imp 12070 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
spec 1208 112 2167
+ 337 234
= 12092 298
= 1097 1478
imp 12094 89
all 12095
imp 12096 89
+ 1483 337
= 17 12098
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 12097 12103
imp 12104 89
imp 12105 89
imp 1475 12106
imp 12107 89
imp 12108 89
imp 252 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 8283 89
imp 5320 12118
imp 12119 89
imp 12120 89
imp 1538 12121
imp 12122 89
imp 12123 89
imp 12117 12124
imp 12125 89
imp 12126 89
imp 12093 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
spec 12088 17 2167
= 3475 337
= 2103 1513
imp 12138 89
all 12139
imp 12140 89
+ 1518 375
= 17 12142
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 12141 12147
imp 12148 89
imp 12149 89
imp 1510 12150
imp 12151 89
imp 12152 89
imp 252 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 8275 89
imp 5399 12162
imp 12163 89
imp 12164 89
imp 1070 12165
imp 12166 89
imp 12167 89
imp 12161 12168
imp 12169 89
imp 12170 89
imp 12137 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
spec 12133 5 2167
spec 12174 1 2167
mp 1034 2167 2167
mp 1070 2167 2167
mp 1094 2167 2167
mp 1096 10851 2167
intro 12182
mp 1617 12181 12183
intro 12184
mp 1734 12180 12185
intro 12186
mp 1737 12179 12187
intro 12188
mp 1740 12178 12189
intro 12190
mp 12176 12177 12191
intro 12192
mp 12135 12136 12193
intro 12194
mp 12090 12091 12195
intro 12196
intro 12197
mp 1211 12068 12198
intro 12199
intro 12200
intro 12201
intro 12202
intro 12203
intro 12204
gen 12205
gen 12206
gen 12207
gen 12208
gen 12209
gen 12210
gen 12211
mp 1226 12036 12212
intro 12213
imp 1368 89
all 12215
imp 12216 89
imp 1031 12217
all 12218
imp 1341 89
all 12220
imp 12221 89
ind 1031
spec 12220 51 2167
mp 455 12224 2167
intro 12225
mp 12222 12223 12226
imp 6683 89
all 12228
imp 12229 89
spec 12228 58 2167
* 296 112
s 12232
+ 12233 1
= 12234 6658
imp 12235 89
all 12236
imp 12237 89
+ 6663 12232
= 17 12239
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 12238 12244
imp 12245 89
imp 12246 89
imp 6656 12247
imp 12248 89
imp 12249 89
imp 252 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 1402 12258
spec 1027 5 2167
spec 12259 1 12260
mp 987 12261 2167
mp 1025 12231 12262
intro 12263
mp 12230 2167 12264
intro 12265
gen 12266
mp 1030 2167 12267
intro 12268
dne 12269
intro 12270
gen 12271
mp 12219 12227 12272
mp 1032 12214 12273
intro 12274
* 296 127
s 12276
+ 12277 1
= 12278 6658
imp 12279 89
all 12280
imp 12281 89
+ 6663 12276
= 17 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 12282 12288
imp 12289 89
imp 12290 89
imp 6656 12291
imp 12292 89
imp 12293 89
imp 252 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
* 376 234
s 12303
+ 12304 1
= 12305 11003
imp 12306 89
all 12307
imp 12308 89
+ 11008 12303
= 17 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12309 12315
imp 12316 89
imp 12317 89
imp 11001 12318
imp 12319 89
imp 12320 89
imp 252 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
= 7 604
imp 12330 89
all 12331
imp 12332 89
* 1 604
+ 12334 5
= 375 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 12333 12340
imp 12341 89
imp 12342 272
imp 10998 12343
all 12344
all 12345
imp 12346 89
imp 12317 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 749 272
imp 11073 12355
all 12356
all 12357
imp 12358 89
imp 11091 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
* 373 17
= 327 908
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 906 12373
imp 12374 89
imp 12375 272
imp 900 12376
all 12377
all 12378
imp 12379 89
imp 896 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
all 12388
all 12389
spec 931 5 2167
spec 12390 1 12391
spec 929 373 12392
spec 12367 12368 12393
* 338 375
s 12395
+ 12396 1
= 12397 11078
imp 12398 89
all 12399
imp 12400 89
+ 11083 12395
= 17 12402
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 12401 12407
imp 12408 89
imp 12409 89
imp 11076 12410
imp 12411 89
imp 12412 89
imp 252 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
* 299 337
s 12422
+ 12423 1
= 12424 3849
imp 12425 89
all 12426
imp 12427 89
+ 3854 12422
= 17 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12428 12434
imp 12435 89
imp 12436 89
imp 3847 12437
imp 12438 89
imp 12439 89
imp 252 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
= 112 245
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 243 12453
imp 12454 89
= 234 284
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 282 12460
imp 12461 89
imp 11210 12462
imp 11073 12463
all 12464
all 12465
= 112 12402
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 12401 12471
imp 12472 89
imp 12473 89
imp 12466 12474
imp 12475 89
imp 12476 89
imp 12455 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
spec 12446 5 2167
spec 12480 1 2167
= 237 11665
imp 12485 89
all 12486
imp 12487 89
+ 11670 51
= 127 12489
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 12488 12494
imp 12495 89
= 456 376
imp 12497 89
all 12498
imp 12499 89
= 456 338
imp 12501 89
all 12502
imp 12503 89
* 51 127
s 12505
= 7 12506
imp 12507 89
all 12508
imp 12509 89
* 1 12506
+ 12511 5
= 234 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12510 12517
imp 12518 89
imp 12519 11662
imp 12504 12520
spec 12345 0 2167
spec 12521 51 12522
spec 460 234 2167
mp 12500 12523 12524
mp 12496 12525 2167
mp 252 2167 12526
= 5 337
imp 12528 89
* 276 234
s 12530
= 275 12531
imp 12532 89
all 12533
imp 12534 89
* 1 12531
+ 12536 273
= 375 12537
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 12535 12542
imp 12543 89
= 3830 299
imp 12545 89
all 12546
imp 12547 89
= 2865 1043
imp 12549 89
all 12550
imp 12551 89
* 2864 375
s 12553
= 7 12554
imp 12555 89
all 12556
imp 12557 89
* 1 12554
+ 12559 5
= 337 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12558 12565
imp 12566 89
* 2864 127
s 12568
= 7 12569
imp 12570 89
all 12571
imp 12572 89
* 1 12569
+ 12574 5
= 234 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12573 12580
imp 12581 89
imp 12567 12582
imp 12552 12583
imp 915 12342
imp 3844 12585
all 12586
spec 12587 6 2167
spec 12584 58 12588
= 2865 6
imp 12590 89
all 12591
imp 12592 89
imp 11375 12593
spec 175 6 2167
spec 12594 337 12595
mp 369 12596 2167
mp 12548 12589 12597
= 374 327
imp 12599 89
all 12600
imp 12601 89
* 373 375
s 12603
= 7 12604
imp 12605 89
all 12606
imp 12607 89
* 1 12604
+ 12609 5
= 337 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 12608 12615
imp 12616 89
= 11326 12554
imp 12618 89
all 12619
imp 12620 89
+ 12559 10784
= 337 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12621 12627
imp 12628 89
imp 12617 12629
imp 12602 12630
* 276 337
s 12632
= 275 12633
imp 12634 89
all 12635
imp 12636 89
* 1 12633
+ 12638 273
= 298 12639
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 12637 12644
imp 12645 89
imp 915 12646
imp 257 12647
all 12648
spec 12649 5 2167
spec 12631 1 12650
mp 369 12651 2167
all 12587
imp 1917 948
all 12654
all 12655
= 374 1043
imp 12657 89
all 12658
imp 12659 89
imp 842 12617
imp 12660 12661
imp 12656 12662
* 168 327
s 12664
= 7 12665
imp 12666 89
all 12667
imp 12668 89
* 1 12665
+ 12670 5
= 253 12671
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
imp 12669 12676
imp 12677 89
imp 12678 915
imp 1583 12679
all 12680
all 12681
imp 12342 915
imp 3844 12683
imp 12682 12684
all 12685
* 168 253
s 12687
= 7 12688
imp 12689 89
all 12690
imp 12691 89
* 1 12688
+ 12693 5
= 1035 12694
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
imp 12692 12699
imp 12700 89
imp 12701 947
imp 734 12702
all 12703
all 12704
imp 749 947
imp 955 12706
imp 12705 12707
all 12708
all 12709
* 168 1035
s 12711
= 7 12712
imp 12713 89
all 12714
imp 12715 89
* 1 12712
+ 12717 5
= 1156 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 12716 12723
imp 12724 89
= 253 742
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 740 12730
imp 12731 89
imp 12725 12732
imp 734 12733
all 12734
all 12735
= 298 861
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
imp 859 12741
imp 12742 89
imp 12743 12678
imp 955 12744
imp 12736 12745
all 12746
all 12747
all 12748
* 168 1156
s 12750
= 7 12751
imp 12752 89
all 12753
imp 12754 89
* 1 12751
+ 12756 5
= 1119 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12755 12762
imp 12763 89
imp 12764 749
imp 734 12765
all 12766
all 12767
imp 962 12701
imp 955 12769
imp 12768 12770
all 12771
all 12772
all 12773
all 12774
= 1148 940
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 938 12780
imp 12781 89
imp 12782 749
imp 734 12783
all 12784
all 12785
= 1156 742
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 740 12791
imp 12792 89
imp 962 12793
imp 955 12794
imp 12786 12795
all 12796
all 12797
all 12798
all 12799
all 12800
spec 971 234 2167
spec 12801 127 12802
spec 12775 112 12803
spec 12749 17 12804
spec 12710 338 12805
spec 12686 5 12806
spec 12663 1 12807
mp 12653 12808 2167
mp 10998 12809 2167
mp 272 12810 2167
mp 12342 12652 12811
mp 12544 12598 12812
intro 12813
= 25 298
imp 12815 89
all 12816
imp 12817 89
imp 2245 89
imp 12819 11375
imp 121 12820
spec 210 5 2167
spec 12821 337 12822
= 374 6
imp 12824 89
all 12825
imp 12826 89
imp 12827 121
spec 492 5 2167
spec 12828 337 12829
mp 10998 12830 2167
mp 12818 12823 12831
mp 12529 12832 2167
mp 369 12814 12833
mp 291 2167 12834
intro 12835
* 6 17
s 12837
+ 12838 1
s 6
* 12840 127
s 12841
= 12839 12842
imp 12843 89
all 12844
imp 12845 89
* 1 12842
+ 12847 12837
= 234 12848
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
imp 12846 12853
imp 12854 89
subst 4595 5 337 2167 4825
+ 1045 1
* 1921 127
s 12858
= 12857 12859
imp 12860 89
all 12861
imp 12862 89
* 1 12859
+ 12864 1044
= 234 12865
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 12863 12870
imp 12871 89
= 7 6847
imp 12873 89
all 12874
imp 12875 89
* 1 6847
+ 12877 5
= 127 12878
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 12876 12883
imp 12884 89
= 1097 6847
imp 12886 89
all 12887
imp 12888 89
+ 12877 337
= 127 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12889 12895
imp 12896 89
= 2170 6874
imp 12898 89
all 12899
imp 12900 89
* 1 6874
+ 12902 298
= 234 12903
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 12901 12908
imp 12909 89
= 7 6874
imp 12911 89
all 12912
imp 12913 89
+ 12902 5
= 234 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12914 12920
imp 12921 89
imp 12922 10593
imp 12910 12923
= 169 6901
imp 12925 89
all 12926
imp 12927 89
* 1 6901
+ 12929 17
= 375 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 12928 12935
imp 12936 89
= 7 6901
imp 12938 89
all 12939
imp 12940 89
+ 12929 5
= 375 12942
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 12941 12947
imp 12948 89
imp 12949 104
imp 12937 12950
all 12951
= 169 12604
imp 12953 89
all 12954
imp 12955 89
+ 12609 17
= 337 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12956 12962
imp 12963 89
imp 12617 104
imp 12964 12965
all 12966
all 12967
= 298 685
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 683 12973
imp 12974 89
= 298 835
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 834 12980
imp 12981 89
imp 12982 104
imp 12975 12983
all 12984
all 12985
all 12986
spec 848 112 2167
spec 12987 17 12988
spec 12968 337 12989
spec 12952 375 12990
spec 12924 1 12991
* 299 234
s 12993
= 1097 12994
imp 12995 89
all 12996
imp 12997 89
* 1 12994
+ 12999 337
= 375 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 12998 13005
imp 13006 89
= 2170 299
imp 13008 89
all 13009
imp 13010 89
= 2370 1043
imp 13012 89
all 13013
imp 13014 89
* 1043 375
s 13016
= 7 13017
imp 13018 89
all 13019
imp 13020 89
* 1 13017
+ 13022 5
= 337 13023
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 13021 13028
imp 13029 89
imp 13030 12922
imp 13015 13031
spec 12587 337 2167
spec 13032 375 13033
spec 92 338 2167
mp 13011 13034 13035
mp 13007 13036 2167
mp 12897 12992 13037
= 169 648
imp 13039 89
all 13040
imp 13041 89
* 1 648
+ 13043 17
= 234 13044
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 13042 13049
imp 13050 89
subst 13051 5 337 2167 2167
mp 12885 13038 13052
subst 12872 375 1 13053 2167
subst 12855 337 5 12856 13054
mp 291 2167 13055
intro 13056
mp 12529 12836 13057
intro 13058
dne 13059
intro 13060
intro 13061
gen 13062
gen 13063
mp 11001 2167 13064
mp 12317 13065 2167
intro 13066
mp 12320 12527 13067
intro 13068
mp 12323 12484 13069
intro 13070
mp 12482 12483 13071
intro 13072
intro 13073
mp 12346 2167 2167
intro 13075
intro 13076
mp 12348 2167 13077
intro 13078
dne 13079
mp 12346 13074 13080
intro 13081
mp 12317 2167 2167
intro 13083
intro 13084
mp 12348 2167 13085
intro 13086
dne 13087
mp 12317 13082 13088
intro 13089
mp 12349 13090 2167
mp 12448 2167 13091
intro 13092
gen 13093
mp 12351 2167 13094
intro 13095
dne 13096
mp 12421 2167 13097
intro 13098
gen 13099
mp 12354 12394 13100
intro 13101
dne 13102
intro 13103
mp 896 2167 2167
intro 13105
intro 13106
mp 977 2167 13107
intro 13108
dne 13109
mp 896 13104 13110
intro 13111
mp 975 2167 2167
intro 13113
intro 13114
mp 977 2167 13115
intro 13116
dne 13117
mp 975 13112 13118
intro 13119
mp 978 2167 2167
intro 13121
intro 13122
mp 980 2167 13123
intro 13124
dne 13125
mp 978 13120 13126
intro 13127
mp 980 2167 11613
intro 13129
dne 13130
mp 252 13128 13131
intro 13132
mp 981 13133 2167
mp 12329 2167 13134
intro 13135
gen 13136
mp 983 2167 13137
intro 13138
dne 13139
mp 12302 2167 13140
intro 13141
gen 13142
mp 986 2167 13143
intro 13144
dne 13145
intro 13146
gen 13147
gen 13148
mp 1028 12275 13149
intro 13150
* 373 337
s 13152
= 7 13153
imp 13154 89
all 13155
imp 13156 89
* 1 13153
+ 13158 5
= 298 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 13157 13164
imp 13165 89
imp 13166 89
all 13167
imp 947 89
all 13169
imp 13170 89
= 253 265
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
imp 263 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
all 13181
spec 559 375 2167
spec 13182 234 13183
spec 13171 5 13184
= 169 13153
imp 13186 89
all 13187
imp 13188 89
+ 13158 17
= 298 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13189 13195
imp 13196 89
* 335 298
s 13198
= 7 13199
imp 13200 89
all 13201
imp 13202 89
* 1 13199
+ 13204 5
= 327 13205
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 13203 13210
imp 13211 89
* 335 375
s 13213
= 169 13214
imp 13215 89
all 13216
imp 13217 89
* 1 13214
+ 13219 17
= 337 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13218 13225
imp 13226 89
= 7 13214
imp 13228 89
all 13229
imp 13230 89
+ 13219 5
= 337 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 13231 13237
imp 13238 89
imp 13239 104
imp 13227 13240
* 296 337
s 13242
= 169 13243
imp 13244 89
all 13245
imp 13246 89
* 1 13243
+ 13248 17
= 298 13249
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
imp 13247 13254
imp 13255 89
= 7 13243
imp 13257 89
all 13258
imp 13259 89
+ 13248 5
= 298 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13260 13266
imp 13267 89
imp 13268 104
imp 13256 13269
all 13270
* 373 298
s 13272
= 169 13273
imp 13274 89
all 13275
imp 13276 89
* 1 13273
+ 13278 17
= 327 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13277 13284
imp 13285 89
= 7 13273
imp 13287 89
all 13288
imp 13289 89
+ 13278 5
= 327 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13290 13296
imp 13297 89
imp 13298 104
imp 13286 13299
all 13300
all 13301
= 253 685
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 683 13307
imp 13308 89
= 253 835
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 834 13314
imp 13315 89
imp 13316 104
imp 13309 13317
all 13318
all 13319
all 13320
spec 848 234 2167
spec 13321 127 13322
spec 13302 17 13323
spec 13271 1 13324
spec 13241 5 13325
imp 13212 13239
imp 1577 13327
imp 900 12679
all 13329
spec 13330 17 2167
spec 13328 1 13331
mp 1911 13332 2167
mp 13166 13333 2167
mp 11325 13326 13334
mp 11501 13335 2167
subst 13212 1 5 13336 2167
mp 13197 2167 13337
intro 13338
gen 13339
mp 13168 13185 13340
intro 13341
dne 13342
intro 13343
intro 13344
intro 13345
gen 13346
gen 13347
gen 13348
gen 13349
gen 13350
gen 13351
gen 13352
mp 972 13151 13353
intro 13354
imp 587 508
imp 469 13356
all 13357
+ 234 17
+ 13359 1
= 13360 5
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13358 13365
imp 13366 89
imp 13367 89
imp 469 13368
imp 13369 89
imp 13370 89
all 13371
+ 1771 1
= 13373 5
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 511 13378
imp 13379 89
imp 13380 89
imp 469 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
spec 521 113 2167
spec 13386 5 13387
imp 947 272
imp 1372 13389
all 13390
all 13391
imp 13392 89
imp 1425 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 915 868
imp 900 13402
all 13403
all 13404
imp 13405 89
all 13406
= 2547 5
imp 13408 89
all 13409
imp 13410 89
imp 3965 508
imp 469 13412
all 13413
= 1104 5
imp 13415 89
all 13416
imp 13417 89
imp 947 868
imp 1372 13419
all 13420
all 13421
imp 13422 89
all 13423
imp 13424 89
imp 13418 13425
imp 13414 13426
imp 469 13427
imp 12678 868
imp 734 13429
all 13430
all 13431
imp 13432 89
all 13433
imp 13434 89
imp 12041 13435
imp 511 13436
imp 469 13437
all 13438
= 1035 742
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 740 13444
imp 13445 89
imp 13446 868
imp 734 13447
all 13448
all 13449
imp 13450 89
all 13451
imp 13452 89
imp 11371 13453
imp 511 13454
imp 469 13455
all 13456
all 13457
spec 881 127 2167
spec 13458 112 13459
spec 13439 17 13460
spec 13428 1 13461
mp 469 13462 2167
mp 13358 13463 2167
= 2547 13359
imp 13465 89
all 13466
imp 13467 89
= 1104 1771
imp 13469 89
all 13470
imp 13471 89
imp 13377 13418
imp 13472 13473
= 2376 17
imp 13475 89
all 13476
imp 13477 89
imp 108 12041
imp 13478 13479
all 13480
spec 125 127 2167
spec 13481 8161 13482
spec 13474 1 13483
= 8161 8161
spec 13466 5 2167
refl 8161
law 13487
mp 13485 13486 13488
intro 13489
mp 13468 13484 13490
mp 13364 13491 2167
mp 13411 13464 13492
imp 12678 272
imp 369 13494
all 13495
all 13496
imp 13497 89
imp 5046 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
= 336 12233
imp 13507 89
all 13508
imp 13509 89
* 1 12233
+ 13511 127
= 5 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13510 13517
imp 13518 89
= 127 12335
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 12333 13524
imp 13525 89
= 112 12335
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 12333 13531
imp 13532 89
imp 13526 13533
imp 1372 13534
all 13535
all 13536
imp 13537 89
imp 13519 13538
imp 13539 89
imp 13540 89
all 13541
imp 3965 639
imp 469 13543
all 13544
= 8 375
imp 13546 89
all 13547
imp 13548 89
imp 13549 720
imp 469 13550
all 13551
* 376 127
s 13553
= 169 13554
imp 13555 89
all 13556
imp 13557 89
* 1 13554
+ 13559 17
= 5 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13558 13565
imp 13566 89
= 234 742
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 740 13572
imp 13573 89
imp 13574 756
imp 369 13575
all 13576
all 13577
imp 13578 89
imp 13567 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 504 13584
imp 13552 13585
imp 716 13586
imp 504 591
imp 469 13588
all 13589
= 5 11494
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
imp 11493 13595
imp 13596 89
= 375 908
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 906 13602
imp 13603 89
= 112 908
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 906 13609
imp 13610 89
imp 13604 13611
imp 734 13612
all 13613
all 13614
imp 13615 89
imp 13597 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 587 13621
imp 13590 13622
imp 583 13623
all 13624
spec 772 1 2167
spec 771 5 13626
spec 13625 112 13627
spec 13587 17 13628
mp 465 13629 2167
mp 13545 13630 2167
= 13373 17
imp 13632 89
all 13633
imp 13634 89
= 113 1771
imp 13636 89
all 13637
imp 13638 89
= 128 4130
imp 13640 89
all 13641
imp 13642 89
+ 4130 1
= 13644 5
imp 13645 89
all 13646
imp 13647 89
imp 13648 853
imp 13643 13649
= 2547 17
imp 13651 89
all 13652
imp 13653 89
imp 108 13411
imp 13654 13655
all 13656
spec 125 17 2167
spec 13657 13359 13658
spec 13650 5 13659
+ 17 234
= 13661 13359
spec 13637 234 2167
+ 1 112
= 113 13664
spec 15 17 2167
spec 13665 234 13666
mp 13662 13663 13667
intro 13668
mp 13639 13660 13669
mp 13635 13670 2167
mp 117 13631 13671
= 2103 340
imp 13673 89
all 13674
imp 13675 89
+ 345 375
= 17 13677
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13676 13682
imp 13683 89
imp 12701 272
imp 331 13685
all 13686
all 13687
imp 13688 89
imp 13684 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
spec 13695 1 2167
imp 947 13533
imp 1372 13699
all 13700
all 13701
imp 13702 89
imp 13519 13703
imp 13704 89
spec 13501 17 2167
mp 13519 2167 2167
= 234 12610
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 12608 13712
imp 13713 89
= 127 12610
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 12608 13719
imp 13720 89
imp 13714 13721
imp 3705 13722
= 234 908
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
imp 906 13728
imp 13729 89
imp 13604 13730
imp 331 13731
all 13732
spec 13733 5 2167
spec 13723 1 13734
mp 1372 13735 2167
* 373 327
s 13737
= 7 13738
imp 13739 89
all 13740
imp 13741 89
* 1 13738
+ 13743 5
= 253 13744
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 13742 13749
imp 13750 89
imp 13751 13714
imp 3705 13752
imp 12701 13604
imp 331 13754
all 13755
spec 13756 5 2167
spec 13753 1 13757
mp 1372 13758 2167
mp 947 13759 2167
mp 13526 13736 13760
intro 13761
intro 13762
gen 13763
gen 13764
mp 13702 13707 13765
intro 13766
mp 13705 13706 13767
intro 13768
mp 13503 13698 13769
intro 13770
intro 13771
mp 13537 2167 2167
intro 13773
intro 13774
mp 13539 2167 13775
intro 13776
dne 13777
mp 13537 13772 13778
intro 13779
intro 13707
intro 13781
mp 13539 2167 13782
intro 13783
dne 13784
mp 13519 13780 13785
intro 13786
mp 13540 13787 2167
mp 13697 2167 13788
intro 13789
gen 13790
mp 13542 13672 13791
intro 13792
dne 13793
mp 13506 2167 13794
intro 13795
gen 13796
mp 13407 13493 13797
intro 13798
dne 13799
intro 13800
mp 13364 2167 2167
intro 13802
intro 13803
mp 13366 2167 13804
intro 13805
dne 13806
mp 13364 13801 13807
intro 13808
mp 13358 2167 2167
intro 13810
intro 13811
mp 13366 2167 13812
intro 13813
dne 13814
mp 13358 13809 13815
intro 13816
mp 13367 2167 2167
intro 13818
intro 13819
mp 13369 2167 13820
intro 13821
dne 13822
mp 13367 13817 13823
intro 13824
mp 469 2167 2167
intro 13826
intro 13827
mp 13369 2167 13828
intro 13829
dne 13830
mp 469 13825 13831
intro 13832
mp 13370 13833 2167
mp 13401 2167 13834
intro 13835
gen 13836
mp 13372 13388 13837
intro 13838
dne 13839
gen 13840
gen 13841
gen 13842
gen 13843
mp 932 13355 13844
intro 13845
= 169 127
imp 13847 89
all 13848
imp 13849 89
imp 915 13533
imp 13850 13851
all 13852
all 13853
imp 13854 89
all 13855
imp 13856 89
imp 504 13857
all 13858
spec 13858 5 2167
spec 92 5 2167
mp 4995 13860 13861
intro 13862
= 169 335
imp 13864 89
all 13865
imp 13866 89
imp 13867 13851
all 13868
all 13869
imp 13870 89
all 13871
imp 13872 89
imp 646 13873
imp 13858 13874
all 13875
imp 440 869
all 13877
all 13878
imp 13879 89
all 13880
imp 13881 89
imp 11783 13882
ind 13858
= 0 265
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
imp 263 13889
imp 13890 89
imp 12342 13891
imp 440 13892
all 13893
all 13894
spec 13880 0 2167
spec 181 5 2167
imp 97 11375
imp 11816 13898
spec 11380 0 11381
spec 13899 5 13900
mp 440 13901 2167
spec 97 5 2167
mp 11783 13902 13903
mp 4990 13897 13904
intro 13905
dne 13906
intro 13907
intro 13908
gen 13909
gen 13910
mp 13895 13896 13911
intro 13912
intro 13913
mp 13883 13884 13914
mp 504 2167 2167
= 169 296
imp 13917 89
all 13918
imp 13919 89
imp 947 756
imp 13920 13921
all 13922
all 13923
imp 13924 89
all 13925
imp 13926 89
imp 12617 89
all 13928
imp 915 89
all 13930
imp 13931 89
= 327 265
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 263 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
all 13942
spec 559 234 2167
spec 13943 127 13944
spec 13932 5 13945
imp 12678 13611
imp 991 13947
all 13948
all 13949
imp 13950 89
all 13951
imp 13952 89
* 335 234
s 13954
= 169 13955
imp 13956 89
all 13957
imp 13958 89
* 1 13955
+ 13960 17
= 5 13961
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 13959 13966
imp 13967 89
imp 13730 13611
imp 900 13969
all 13970
all 13971
imp 13972 89
imp 13968 13973
imp 13974 89
imp 13975 89
all 13976
= 456 234
imp 13978 89
all 13979
imp 13980 89
= 59 375
imp 13982 89
all 13983
imp 13984 89
imp 3965 13985
imp 469 13986
all 13987
* 296 375
s 13989
= 169 13990
imp 13991 89
all 13992
imp 13993 89
* 1 13990
+ 13995 17
= 5 13996
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
imp 13994 14001
imp 14002 89
= 375 940
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 938 14008
imp 14009 89
= 112 940
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 938 14015
imp 14016 89
imp 14010 14017
imp 1372 14018
all 14019
all 14020
imp 14021 89
imp 14003 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
imp 3965 14027
imp 13988 14028
imp 13981 14029
= 456 375
imp 14031 89
all 14032
imp 14033 89
= 59 337
imp 14035 89
all 14036
imp 14037 89
imp 504 14038
imp 469 14039
all 14040
= 5 13190
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 13189 14046
imp 14047 89
= 337 12671
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 12669 14053
imp 14054 89
= 112 12671
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 12669 14060
imp 14061 89
imp 14055 14062
imp 734 14063
all 14064
all 14065
imp 14066 89
imp 14048 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
imp 13549 14072
imp 14041 14073
imp 14034 14074
all 14075
= 298 742
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 740 14081
imp 14082 89
imp 14083 756
imp 734 14084
all 14085
all 14086
imp 14087 89
imp 730 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 504 14093
imp 723 14094
imp 716 14095
all 14096
all 14097
spec 772 5 2167
spec 14098 112 14099
spec 14076 17 14100
spec 14030 1 14101
mp 583 14102 2167
= 8 337
imp 14104 89
all 14105
imp 14106 89
imp 14107 13985
imp 469 14108
spec 14109 1 2167
mp 469 14110 2167
imp 13411 108
imp 3109 14112
spec 125 1 2167
spec 124 112 14114
spec 14113 234 14115
mp 587 14116 2167
mp 2666 14117 2167
mp 13549 14111 14118
intro 14119
intro 14120
gen 14121
mp 594 14103 14122
= 2376 127
imp 14124 89
all 14125
imp 14126 89
imp 11371 108
imp 12818 14128
spec 124 375 14114
spec 14129 112 14130
* 335 337
s 14132
= 7 14133
imp 14134 89
all 14135
imp 14136 89
* 1 14133
+ 14138 5
= 298 14139
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14137 14144
imp 14145 89
= 8 298
imp 14147 89
all 14148
imp 14149 89
imp 14146 14150
= 8 327
imp 14152 89
all 14153
imp 14154 89
imp 947 14155
all 14156
= 8 253
imp 14158 89
all 14159
imp 14160 89
imp 13178 14161
all 14162
all 14163
spec 777 375 2167
spec 14164 234 14165
spec 14157 17 14166
spec 14151 1 14167
mp 12617 14168 2167
mp 14107 14131 14169
mp 14127 14170 2167
mp 587 14123 14171
imp 12701 14017
imp 6653 14173
all 14174
all 14175
imp 14176 89
all 14177
imp 14178 89
spec 14177 1 2167
= 5 234
imp 14181 89
= 374 337
imp 14183 89
all 14184
imp 14185 89
= 375 13291
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 13290 14191
imp 14192 89
= 127 13291
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 13290 14198
imp 14199 89
imp 14193 14200
imp 14186 14201
= 234 12671
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 12669 14207
imp 14208 89
imp 14055 14209
imp 369 14210
all 14211
spec 14212 5 2167
spec 14202 1 14213
mp 900 14214 2167
* 373 253
s 14216
= 7 14217
imp 14218 89
all 14219
imp 14220 89
* 1 14217
+ 14222 5
= 1035 14223
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 14221 14228
imp 14229 89
imp 14230 14193
imp 14186 14231
imp 12725 14055
imp 369 14233
all 14234
spec 14235 5 2167
spec 14232 1 14236
mp 900 14237 2167
mp 12678 14238 2167
mp 13730 14215 14239
intro 14240
spec 12821 234 12822
spec 12828 234 12829
mp 991 14243 2167
mp 3211 14242 14244
mp 14182 14245 2167
mp 900 14241 14246
mp 13611 2167 14247
intro 14248
* 6 298
s 14250
= 169 14251
imp 14252 89
all 14253
imp 14254 89
* 1 14251
+ 14256 17
= 127 14257
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 14255 14262
imp 14263 89
subst 4595 5 234 2167 4825
* 376 327
s 14266
= 7 14267
imp 14268 89
all 14269
imp 14270 89
* 1 14267
+ 14272 5
= 253 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14271 14278
imp 14279 89
* 338 298
s 14281
= 7 14282
imp 14283 89
all 14284
imp 14285 89
* 1 14282
+ 14287 5
= 127 14288
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 14286 14293
imp 14294 89
= 336 14267
imp 14296 89
all 14297
imp 14298 89
+ 14272 127
= 253 14300
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
imp 14299 14305
imp 14306 89
* 338 253
s 14308
= 297 14309
imp 14310 89
all 14311
imp 14312 89
* 1 14309
+ 14314 234
= 1035 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14313 14320
imp 14321 89
= 7 14309
imp 14323 89
all 14324
imp 14325 89
+ 14314 5
= 1035 14327
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 14326 14332
imp 14333 89
imp 14334 5436
imp 14322 14335
* 299 1035
s 14337
= 169 14338
imp 14339 89
all 14340
imp 14341 89
* 1 14338
+ 14343 17
= 1156 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14342 14349
imp 14350 89
= 7 14338
imp 14352 89
all 14353
imp 14354 89
+ 14343 5
= 1156 14356
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 14355 14361
imp 14362 89
imp 14363 104
imp 14351 14364
all 14365
* 373 1156
s 14367
= 169 14368
imp 14369 89
all 14370
imp 14371 89
* 1 14368
+ 14373 17
= 1119 14374
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 14372 14379
imp 14380 89
= 7 14368
imp 14382 89
all 14383
imp 14384 89
+ 14373 5
= 1119 14386
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 14385 14391
imp 14392 89
imp 14393 104
imp 14381 14394
all 14395
all 14396
= 1148 685
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 683 14402
imp 14403 89
= 1148 835
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 834 14409
imp 14410 89
imp 14411 104
imp 14404 14412
all 14413
all 14414
all 14415
spec 848 327 2167
spec 14416 298 14417
spec 14397 234 14418
spec 14366 112 14419
spec 14336 1 14420
mp 14307 14421 2167
mp 14280 14422 2167
subst 14295 112 1 14423 2167
intro 14424
* 6 253
s 14426
= 169 14427
imp 14428 89
all 14429
imp 14430 89
* 1 14427
+ 14432 17
= 1035 14433
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 14431 14438
imp 14439 89
subst 10633 234 5 14265 10694
subst 14440 5 234 14441 2167
mp 14280 14425 14442
subst 14264 234 5 14265 14443
mp 13611 2167 14444
intro 14445
mp 14182 14249 14446
intro 14447
dne 14448
intro 14449
intro 14450
gen 14451
gen 14452
mp 13950 14180 14453
intro 14454
intro 14455
mp 13972 2167 2167
intro 14457
intro 14458
mp 13974 2167 14459
intro 14460
dne 14461
mp 13972 14456 14462
intro 14463
mp 13968 2167 2167
intro 14465
intro 14466
mp 13974 2167 14467
intro 14468
dne 14469
mp 13968 14464 14470
intro 14471
mp 13975 14472 2167
mp 14179 2167 14473
intro 14474
gen 14475
mp 13977 14172 14476
intro 14477
dne 14478
mp 13953 2167 14479
intro 14480
gen 14481
mp 13929 13946 14482
intro 14483
dne 14484
mp 13927 2167 14485
intro 14486
gen 14487
mp 13856 13916 14488
intro 14489
dne 14490
intro 14491
= 25 168
imp 14493 89
all 14494
imp 14495 89
imp 186 108
imp 14496 14497
spec 124 193 14114
spec 14498 17 14499
spec 102 1 2167
mp 102 14500 14501
mp 646 14502 2167
mp 504 14492 14503
intro 14504
intro 14505
gen 14506
mp 13876 13915 14507
mp 13859 13863 14508
intro 14509
intro 14510
intro 14511
gen 14512
gen 14513
gen 14514
gen 14515
mp 882 13846 14516
intro 14517
+ 693 5
= 14519 234
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 834 14524
imp 14525 89
+ 693 17
= 14527 234
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 683 14532
imp 14533 89
= 374 13955
imp 14535 89
all 14536
imp 14537 89
* 13955 1
+ 14539 112
= 14540 375
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 14538 14545
imp 14546 89
= 7 13955
imp 14548 89
all 14549
imp 14550 89
+ 14539 5
= 14552 375
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14551 14557
imp 14558 89
imp 14559 2245
imp 14547 14560
* 13990 1
+ 14562 17
= 14563 337
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
imp 13994 14568
imp 14569 89
= 7 13990
imp 14571 89
all 14572
imp 14573 89
+ 14562 5
= 14575 337
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
imp 14574 14580
imp 14581 89
imp 14582 104
imp 14570 14583
all 14584
= 805 298
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 804 14590
imp 14591 89
= 528 298
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 526 14597
imp 14598 89
imp 14599 104
imp 14592 14600
all 14601
all 14602
spec 824 127 2167
spec 14603 258 14604
spec 14585 5 14605
spec 14561 1 14606
+ 13960 5
= 375 14608
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 14551 14613
imp 14614 89
imp 14615 14559
* 736 1
+ 14617 5
= 14618 337
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 740 14623
imp 14624 89
imp 749 14625
all 14626
= 298 265
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 263 14632
imp 14633 89
= 542 298
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 263 14639
imp 14640 89
imp 14634 14641
all 14642
all 14643
spec 829 127 2167
spec 14644 112 14645
spec 14627 17 14646
spec 14616 5 14647
mp 692 14648 2167
mp 14534 14607 14649
spec 14616 1 14647
mp 842 14651 2167
mp 14526 14650 14652
intro 14653
intro 14654
gen 14655
gen 14656
gen 14657
gen 14658
gen 14659
mp 849 14518 14660
intro 14661
mp 263 2167 2167
intro 14663
intro 14664
mp 271 2167 14665
intro 14666
dne 14667
mp 263 2167 14668
mp 269 2167 2167
intro 14670
intro 14671
mp 271 2167 14672
intro 14673
dne 14674
spec 14529 1 2167
* 651 5
+ 14677 17
= 14678 1
subst 10698 127 265 2167 10837
= 14678 42
= 693 684
spec 66 259 2167
spec 14682 1 14683
refl 542
law 14685
subst 14681 541 264 14684 14686
subst 14679 265 127 14680 14687
mp 543 14676 14688
intro 14689
mp 14531 2167 14690
intro 14691
gen 14692
mp 268 14675 14693
intro 14694
dne 14695
mp 546 14669 14696
intro 14697
intro 14698
gen 14699
gen 14700
gen 14701
gen 14702
mp 830 14662 14703
intro 14704
imp 791 89
all 14706
+ 786 17
= 787 14708
= 10813 13664
imp 14710 5324
spec 10821 17 10822
spec 14711 786 14712
+ 8001 127
= 14714 1
+ 6841 112
+ 8001 112
= 14716 14717
imp 504 2245
imp 121 14719
spec 214 5 2167
spec 14720 1 14721
= 374 296
imp 14723 89
all 14724
imp 14725 89
+ 1376 112
= 14727 375
+ 6841 127
= 14729 375
imp 14730 204
imp 14728 14731
imp 3473 14732
+ 377 127
= 14734 337
+ 8404 234
= 14736 337
imp 14737 204
imp 14735 14738
imp 3602 14739
all 14740
= 2103 299
imp 14742 89
all 14743
imp 14744 89
+ 339 234
= 14746 298
+ 8244 17
= 14748 298
imp 14749 204
imp 14747 14750
imp 14745 14751
all 14752
all 14753
+ 300 112
= 14755 327
* 299 1
+ 14757 17
= 14758 327
imp 14759 204
imp 14756 14760
imp 4490 14761
all 14762
all 14763
all 14764
= 787 253
= 790 253
imp 14767 204
imp 14766 14768
imp 785 14769
all 14770
all 14771
all 14772
all 14773
spec 799 234 2167
spec 14774 127 14775
spec 14765 17 14776
spec 14754 112 14777
spec 14741 1 14778
spec 14733 5 14779
mp 14726 14780 2167
mp 791 14781 2167
mp 788 14782 2167
mp 108 14722 14783
= 14714 375
= 14716 375
imp 14786 504
imp 14785 14787
imp 4128 14788
+ 377 234
= 14790 337
+ 8404 127
= 14792 337
imp 14793 204
imp 14791 14794
imp 4254 14795
all 14796
+ 339 375
= 14798 298
imp 14799 14750
imp 4387 14800
all 14801
all 14802
spec 14765 112 14776
spec 14803 17 14804
spec 14797 5 14805
spec 14789 1 14806
mp 785 14807 2167
mp 788 14808 2167
mp 791 14809 2167
mp 204 14784 14810
subst 4595 5 1 14811 4825
subst 3052 1 5 14812 2838
refl 14708
law 14814
subst 14718 5 1 14813 14815
= 1 14727
refl 790
law 14818
subst 14817 790 234 2167 14819
subst 10682 790 14708 14816 14820
subst 14715 234 14708 14821 2167
mp 14709 14713 14822
mp 3944 2167 14823
intro 14824
gen 14825
mp 14707 2167 14826
intro 14827
dne 14828
mp 37 2167 14829
intro 14830
gen 14831
mp 808 2167 14832
intro 14833
dne 14834
intro 14835
mp 816 2167 2167
intro 14837
intro 14838
mp 818 2167 14839
intro 14840
dne 14841
mp 816 14836 14842
intro 14843
mp 526 2167 2167
intro 14845
intro 14846
mp 818 2167 14847
intro 14848
dne 14849
mp 526 14844 14850
intro 14851
mp 819 14852 2167
intro 14853
mp 809 2167 2167
intro 14855
intro 14856
mp 811 2167 14857
intro 14858
dne 14859
mp 809 14854 14860
intro 14861
mp 804 2167 2167
intro 14863
intro 14864
mp 811 2167 14865
intro 14866
dne 14867
mp 804 14862 14868
intro 14869
mp 812 14870 2167
intro 14871
intro 14872
gen 14873
gen 14874
gen 14875
gen 14876
mp 825 14705 14877
intro 14878
s 14714
+ 14880 1
= 14881 14714
imp 14882 89
all 14883
imp 14884 89
spec 181 787 2167
+ 14727 1
= 14887 14714
imp 14888 89
all 14889
imp 14890 89
= 14881 14727
imp 14892 89
all 14893
imp 14894 89
+ 8004 234
s 14896
+ 14897 1
+ 8000 127
= 14898 14899
imp 14900 89
all 14901
imp 14902 89
+ 14899 1
= 14904 5
imp 14905 89
all 14906
imp 14907 89
= 14898 5
imp 14909 89
all 14910
imp 14911 89
imp 14908 14912
imp 14903 14913
* 338 127
+ 14915 375
s 14916
+ 14917 1
= 14918 17
imp 14919 89
all 14920
imp 14921 89
= 14918 5
imp 14923 89
all 14924
imp 14925 89
imp 108 14926
imp 14922 14927
all 14928
s 787
spec 125 14930 2167
spec 14929 790 14931
spec 14914 787 14932
+ 8001 296
+ 14934 1
= 14935 14727
imp 14936 89
all 14937
imp 14938 89
= 14881 14934
imp 14940 89
all 14941
imp 14942 89
+ 8004 376
= 14898 14944
imp 14945 89
all 14946
imp 14947 89
+ 14944 1
= 14949 5
imp 14950 89
all 14951
imp 14952 89
imp 14953 14912
imp 14948 14954
+ 786 335
spec 14929 14956 14931
spec 14955 790 14957
+ 8001 335
+ 14959 1
= 14960 14934
imp 14961 89
all 14962
imp 14963 89
= 14881 14959
imp 14965 89
all 14966
imp 14967 89
+ 8004 296
= 14898 14969
imp 14970 89
all 14971
imp 14972 89
+ 14969 1
= 14974 5
imp 14975 89
all 14976
imp 14977 89
imp 14978 14912
imp 14973 14979
+ 786 373
spec 14929 14981 14931
spec 14980 14956 14982
= 14930 14981
= 14880 1
imp 14985 14912
spec 110 14930 2167
spec 14986 14981 14987
= 1 14959
addS 786 112
law 14990
refl 14981
law 14992
subst 14989 14981 14930 14991 14993
mp 14984 14988 14994
mp 14968 14983 14995
+ 8001 1
= 14997 8001
imp 14998 89
all 14999
imp 15000 89
+ 8004 1
= 15002 8004
imp 15003 89
all 15004
imp 15005 89
+ 8004 5
= 14974 15007
imp 15008 89
all 15009
imp 15010 89
imp 3960 15011
imp 15006 15012
+ 14915 1
= 15014 14915
imp 15015 89
all 15016
imp 15017 89
+ 14915 17
+ 15019 1
+ 14915 5
= 15020 15021
imp 15022 89
all 15023
imp 15024 89
imp 108 15025
imp 15018 15026
all 15027
+ 12993 1
= 15029 112
imp 15030 89
all 15031
imp 15032 89
+ 12993 17
+ 15034 1
= 15035 135
imp 15036 89
all 15037
imp 15038 89
imp 108 15039
imp 15033 15040
all 15041
all 15042
spec 144 786 2167
spec 15043 786 15044
spec 15028 373 15045
spec 15013 335 15046
spec 92 786 2167
mp 15001 15047 15048
mp 785 15049 2167
mp 14964 14996 15050
mp 14943 14958 15051
+ 1376 1
= 15053 14727
imp 15054 89
all 15055
imp 15056 89
= 14935 1376
imp 15058 89
all 15059
imp 15060 89
= 14949 8000
imp 15062 89
all 15063
imp 15064 89
+ 8000 1
= 15066 5
imp 15067 89
all 15068
imp 15069 89
imp 15070 14953
imp 15065 15071
+ 14915 338
+ 15073 1
= 15074 17
imp 15075 89
all 15076
imp 15077 89
= 15074 5
imp 15079 89
all 15080
imp 15081 89
imp 108 15082
imp 15078 15083
all 15084
spec 125 14956 2167
spec 15085 789 15086
spec 15072 790 15087
* 296 168
+ 15089 1
= 15090 1376
imp 15091 89
all 15092
imp 15093 89
= 14935 15089
imp 15095 89
all 15096
imp 15097 89
* 376 373
= 14949 15099
imp 15100 89
all 15101
imp 15102 89
+ 15099 1
= 15104 5
imp 15105 89
all 15106
imp 15107 89
imp 15108 14953
imp 15103 15109
* 335 6
spec 15085 15111 15086
spec 15110 789 15112
= 14956 15111
= 14934 1
imp 15115 14953
spec 110 14956 2167
spec 15116 15111 15117
= 1 15089
mulS 335 5
law 15120
refl 15111
law 15122
subst 15119 15111 14956 15121 15123
mp 15114 15118 15124
mp 15098 15113 15125
= 15104 377
imp 15127 89
all 15128
imp 15129 89
imp 11375 15130
imp 11538 15131
= 1097 338
imp 15133 89
all 15134
imp 15135 89
+ 6844 1
= 15137 339
imp 15138 89
all 15139
imp 15140 89
imp 108 15141
imp 15136 15142
all 15143
* 299 17
+ 15145 1
= 15146 148
imp 15147 89
all 15148
imp 15149 89
imp 108 15150
imp 3669 15151
all 15152
all 15153
spec 157 335 2167
spec 15154 335 15155
spec 15144 6 15156
spec 15132 1 15157
mp 11534 15158 11572
mp 186 15159 2167
mp 15094 15126 15160
mp 15061 15088 15161
= 790 790
spec 15055 17 2167
mp 15163 15164 14819
intro 15165
mp 15057 15162 15166
mp 14939 15052 15167
mp 14895 14933 15168
= 790 787
= 14727 1
imp 15171 14908
spec 110 790 2167
spec 15172 787 15173
= 1 14714
refl 787
law 15176
subst 15175 787 234 2167 15177
subst 15171 234 787 15178 2167
mp 15170 15174 15179
mp 14891 15169 15180
mp 14885 14886 15181
intro 15182
mp 186 15183 11770
intro 15184
dne 15185
intro 15186
intro 15187
intro 15188
gen 15189
gen 15190
gen 15191
gen 15192
gen 15193
gen 15194
mp 800 14879 15195
intro 15196
imp 3052 89
spec 210 1 2167
spec 209 5 15199
imp 512 504
spec 206 5 2167
spec 15201 1 15202
mp 200 15203 2167
mp 204 15200 15204
imp 2245 121
spec 110 5 2167
spec 15206 1 15207
subst 3052 1 5 2167 2838
mp 104 15208 15209
mp 108 2167 15210
intro 15211
mp 15198 15205 15212
intro 15213
gen 15214
gen 15215
mp 781 15197 15216
intro 15217
+ 5 264
= 15219 127
spec 3107 264 2167
* 5 651
+ 17 15222
= 15223 1
= 25 42
spec 15 5 2167
spec 15225 264 15226
subst 15224 265 127 14680 15227
mp 15220 15221 15228
intro 15229
mp 3109 2167 15230
intro 15231
gen 15232
mp 268 14675 15233
intro 15234
dne 15235
intro 15236
gen 15237
gen 15238
gen 15239
gen 15240
mp 778 15218 15241
intro 15242
* 6 234
s 15244
* 15245 1
* 13955 17
s 15247
= 15246 15248
imp 15249 89
all 15250
imp 15251 89
imp 4796 15252
all 15253
imp 15254 89
all 15255
imp 204 591
imp 469 15257
all 15258
* 6 375
s 15260
* 15261 1
* 12604 17
s 15263
= 15262 15264
imp 15265 89
all 15266
imp 15267 89
imp 646 15268
all 15269
imp 15270 89
all 15271
imp 15272 89
imp 15259 15273
imp 583 15274
spec 665 17 2167
spec 15275 5 15276
mp 716 15277 2167
mp 723 15278 2167
+ 13960 112
= 5 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 14538 15285
imp 15286 89
imp 915 13611
imp 900 15288
all 15289
all 15290
imp 15291 89
imp 15287 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
s 14677
* 650 234
+ 15299 17
* 15298 15300
+ 234 15301
= 15302 685
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
imp 683 15307
imp 15308 89
* 13990 112
s 15310
* 13989 337
+ 15312 127
* 15311 15313
+ 337 15314
= 15315 742
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 740 15320
imp 15321 89
imp 749 15322
imp 734 15323
all 15324
all 15325
imp 15326 89
imp 15309 15327
imp 15328 89
s 541
* 258 127
+ 15331 5
* 15330 15332
+ 127 15333
spec 15295 15334 2167
= 25 650
imp 15336 89
all 15337
imp 15338 89
imp 121 12827
spec 175 5 2167
spec 15340 258 15341
= 128 650
imp 15343 89
all 15344
imp 15345 89
imp 13411 121
imp 2073 15347
= 128 17
imp 15349 89
all 15350
imp 15351 89
imp 108 853
imp 15352 15353
all 15354
spec 125 5 2167
spec 15355 112 15356
spec 15348 258 15357
mp 2342 15358 2167
+ 12505 1
= 15360 650
imp 15361 89
all 15362
imp 15363 89
= 128 12505
imp 15365 89
all 15366
imp 15367 89
* 51 234
= 2547 15369
imp 15370 89
all 15371
imp 15372 89
+ 15369 1
= 15374 5
imp 15375 89
all 15376
imp 15377 89
imp 15378 13411
imp 15373 15379
= 1104 17
imp 15381 89
all 15382
imp 15383 89
imp 108 13418
imp 15384 15385
all 15386
spec 125 112 2167
spec 15387 8029 15388
spec 15380 258 15389
= 112 8029
imp 5436 13411
spec 110 112 2167
spec 15392 8029 15393
= 1 12505
spec 56 112 2167
refl 8029
law 15397
subst 15395 8029 112 15396 15398
mp 15391 15394 15399
mp 15368 15390 15400
= 15374 786
imp 15402 89
all 15403
imp 15404 89
imp 13411 15405
imp 6703 15406
= 456 296
imp 15408 89
all 15409
imp 15410 89
+ 8026 1
= 15412 1376
imp 15413 89
all 15414
imp 15415 89
imp 108 15416
imp 15411 15417
all 15418
= 15412 148
imp 15420 89
all 15421
imp 15422 89
imp 108 15423
imp 716 15424
all 15425
all 15426
spec 157 51 2167
spec 15427 168 15428
spec 15419 112 15429
spec 15407 112 15430
mp 6699 15431 6712
spec 92 112 2167
mp 4660 15432 15433
mp 15364 15401 15434
mp 15346 15359 15435
mp 15339 15342 15436
mp 683 2167 15437
* 1 15332
+ 15439 127
* 15440 259
+ 15441 5
= 15334 15442
spec 15304 15440 2167
s 693
* 15445 15300
+ 234 15446
* 1 15300
+ 15448 234
* 15449 651
+ 15450 17
= 15447 15451
s 14539
* 13954 375
+ 15454 5
* 15453 15455
+ 375 15456
* 1 15455
+ 15458 375
* 15459 13955
+ 15460 5
= 15457 15461
all 15462
s 14562
* 13989 17
+ 15465 5
* 15464 15466
+ 17 15467
* 1 15466
+ 15469 17
* 15470 13990
+ 15471 5
= 15468 15472
all 15473
all 15474
spec 678 258 2167
spec 15475 127 15476
spec 15463 5 15477
spec 15452 1 15478
mp 15443 15444 15479
intro 15480
mp 15306 15438 15481
intro 15482
mp 15309 2167 15483
= 14617 15314
imp 15485 89
all 15486
imp 15487 89
* 13153 1
= 15489 5
imp 15490 89
all 15491
imp 15492 89
+ 298 5
= 15494 13190
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 13189 15499
imp 15500 89
imp 15493 15501
imp 13197 15502
+ 15454 112
* 15248 15504
= 169 13199
imp 15506 89
all 15507
imp 15508 89
+ 13204 17
= 327 15510
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
imp 15509 15515
imp 15516 89
* 13199 1
= 15518 5
imp 15519 89
all 15520
imp 15521 89
+ 327 5
= 15523 15510
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 15509 15528
imp 15529 89
imp 15522 15530
imp 15517 15531
all 15532
= 169 13738
imp 15534 89
all 15535
imp 15536 89
+ 13743 17
= 253 15538
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
imp 15537 15543
imp 15544 89
* 13738 1
= 15546 5
imp 15547 89
all 15548
imp 15549 89
+ 253 5
= 15551 15538
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
imp 15537 15556
imp 15557 89
imp 15550 15558
imp 15545 15559
all 15560
all 15561
= 1035 685
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 683 15567
imp 15568 89
+ 1035 5
= 15570 685
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
imp 683 15575
imp 15576 89
imp 697 15577
imp 15569 15578
all 15579
all 15580
all 15581
spec 711 375 2167
spec 15582 234 15583
spec 15562 5 15584
spec 15533 1 15585
spec 15503 15505 15586
mp 749 15587 2167
= 14617 15311
imp 15589 89
all 15590
imp 15591 89
* 376 337
s 15593
* 15594 127
s 15595
= 15489 15596
imp 15597 89
all 15598
imp 15599 89
* 15596 5
= 15489 15601
imp 15602 89
all 15603
imp 15604 89
imp 15600 15605
= 15518 17
imp 15607 89
all 15608
imp 15609 89
= 15518 69
imp 15611 89
all 15612
imp 15613 89
imp 15610 15614
all 15615
spec 489 15245 2167
spec 15616 15248 15617
spec 15606 15504 15618
= 7 375
imp 15620 89
all 15621
imp 15622 89
* 6 337
s 15624
* 15625 1
= 15626 15596
imp 15627 89
all 15628
imp 15629 89
imp 15623 15630
spec 15631 5 2167
mp 734 15632 2167
mp 15592 15619 15633
mp 15488 15588 15634
intro 15635
intro 15636
gen 15637
gen 15638
mp 15326 15484 15639
intro 15640
mp 15329 15335 15641
intro 15642
mp 15297 2167 15643
intro 15644
gen 15645
mp 15256 15279 15646
intro 15647
dne 15648
intro 15649
intro 15650
intro 15651
gen 15652
gen 15653
gen 15654
gen 15655
mp 773 15243 15656
intro 15657
mp 683 2167 2167
intro 15659
intro 15660
mp 691 2167 15661
intro 15662
dne 15663
mp 683 2167 15664
mp 689 2167 2167
intro 15666
intro 15667
mp 691 2167 15668
intro 15669
dne 15670
+ 375 17
= 15672 15280
imp 15673 89
all 15674
imp 15675 89
= 14539 17
imp 15677 89
all 15678
+ 13995 127
= 1467 15680
imp 15681 89
all 15682
imp 15683 89
* 8 13955
+ 15685 112
= 15672 15686
spec 15682 8 2167
* 18 13990
+ 15689 127
= 13664 15690
* 5 13955
+ 15692 112
subst 10520 375 15693 2167 10629
* 17 13990
+ 15695 127
+ 15696 1
= 15697 15690
* 13990 5
= 1 15699
refl 14539
law 15701
subst 15700 14539 17 2167 15702
subst 3971 17 14539 15703 3973
+ 15696 15699
= 15705 1
* 1 8673
+ 5462 112
+ 8674 15708
+ 5 15709
+ 9202 15710
+ 15707 15711
+ 1 15712
= 1 15690
= 15690 1
+ 8674 5462
+ 5 15716
+ 9202 15717
+ 15707 15718
+ 1 15719
+ 15720 112
+ 8694 5464
+ 17 15722
+ 6528 15723
+ 9910 15724
+ 5 15725
+ 15726 127
= 15727 1
+ 15719 112
+ 1 15729
+ 15725 127
+ 5 15731
= 15732 8
= 15731 1
+ 15718 112
+ 15707 15735
+ 15724 127
+ 9910 15737
+ 9910 1
= 15738 15739
= 15737 1
+ 15717 112
+ 9202 15742
+ 15723 127
+ 6528 15744
+ 6528 1
= 15745 15746
= 15744 1
+ 15716 112
+ 5 15749
+ 15722 127
+ 17 15751
= 15752 25
+ 15722 1
+ 5464 1
+ 8694 15755
= 15754 15756
+ 8831 5
+ 15758 1
+ 8831 8
= 15759 15760
all 15761
spec 23 8674 2167
spec 15762 5462 15763
spec 15757 112 15764
refl 15750
law 15766
subst 15753 15749 15709 15765 15767
+ 15723 1
+ 17 15754
= 15769 15770
+ 112 8
= 159 15772
all 15773
spec 23 5 2167
spec 15774 15716 15775
spec 15771 112 15776
subst 15748 15750 15710 15768 15777
refl 15743
law 15779
subst 15747 15742 15710 15778 15780
+ 15724 1
+ 6528 15769
= 15782 15783
+ 6530 5
+ 15785 1
+ 6530 8
= 15786 15787
all 15788
spec 23 9202 2167
spec 15789 15717 15790
spec 15784 112 15791
subst 15741 15743 15711 15781 15792
refl 15736
law 15794
subst 15740 15735 15711 15793 15795
+ 15725 1
+ 9910 15782
= 15797 15798
+ 9917 5
+ 15800 1
+ 9917 8
= 15801 15802
all 15803
spec 23 15707 2167
spec 15804 15718 15805
spec 15799 112 15806
subst 15734 15736 15712 15796 15807
refl 15730
law 15809
subst 15733 15729 15712 15808 15810
+ 15726 1
+ 5 15797
= 15812 15813
spec 23 1 2167
spec 22 15719 15815
spec 15814 112 15816
subst 15728 15730 15713 15811 15817
= 15690 10813
= 15689 1
+ 8673 234
+ 51 15821
* 13 15822
+ 5 17
+ 8665 375
+ 51 15825
* 15824 15826
= 15827 1
+ 15707 9202
+ 1 15829
+ 15830 15717
+ 9910 6528
+ 5 15832
+ 15833 15723
= 15834 1
+ 15829 15717
+ 1 15836
+ 15832 15723
+ 5 15838
= 15839 8
+ 15832 1
+ 9910 15746
= 15841 15842
spec 15804 9202 15805
spec 15843 15717 15844
refl 15837
law 15846
subst 15840 15836 15719 15845 15847
+ 15833 1
+ 5 15841
= 15849 15850
spec 22 15829 15815
spec 15851 15717 15852
subst 15835 15837 15720 15848 15853
* 1 15822
* 5 15822
+ 15855 15856
* 5 15826
* 17 15826
+ 15858 15859
= 15860 1
+ 15830 15856
+ 15833 15859
= 15863 15849
= 15859 1
* 5 15821
+ 5278 15866
* 17 51
* 17 15825
+ 15868 15869
= 15870 1
+ 5 15866
+ 17 15869
= 15873 25
+ 8665 1
* 17 15875
+ 8694 70
= 15876 15877
spec 9858 8673 9859
spec 15878 234 15879
refl 15872
law 15881
subst 15874 15866 15716 15880 15882
+ 1 15869
= 15870 15884
spec 53 5 2167
refl 15867
law 15887
subst 15885 5278 5 15886 15888
subst 15871 15872 15717 15883 15889
* 17 456
+ 15868 70
= 15891 15892
spec 9858 51 9859
spec 15893 15821 15894
subst 15865 15867 15717 15890 15895
refl 15862
law 15897
subst 15864 15856 15717 15896 15898
+ 1 15859
= 15860 15900
= 15858 1
* 1 15821
+ 52 15903
* 5 15825
+ 5278 15905
= 15906 1
+ 1 15903
+ 5 15905
= 15909 8
* 5 15875
+ 9910 59
= 15911 15912
spec 74 1 2167
spec 73 8673 15914
spec 15913 234 15915
refl 15908
law 15917
subst 15910 15903 15829 15916 15918
+ 1 15905
= 15906 15920
refl 15904
law 15922
subst 15921 52 1 5281 15923
subst 15907 15908 15830 15919 15924
* 5 456
+ 5278 59
= 15926 15927
spec 73 51 15914
spec 15928 15821 15929
subst 15902 15904 15830 15925 15930
refl 15857
law 15932
subst 15901 15855 15830 15931 15933
subst 15861 15862 15831 15899 15934
* 15824 1
+ 59 70
= 15936 15937
spec 80 1 2167
spec 79 5 15939
spec 15938 15822 15940
subst 15828 15857 15831 15935 15941
subst 15828 15831 15720 15854 15942
* 13 13955
* 15824 13990
= 15945 15936
= 13990 1
+ 15821 51
+ 15825 51
= 15949 1
+ 8673 7799
+ 8665 456
+ 51 15875
= 15952 15953
+ 8696 8
+ 8696 1
+ 5 15956
= 15955 15957
all 15958
spec 34 8673 2167
spec 15959 51 15960
spec 15954 234 15961
+ 8673 7828
+ 8665 7694
= 15964 15875
refl 15963
law 15966
subst 15965 7828 7799 7831 15967
+ 15825 1
+ 8665 1104
= 15969 15970
+ 8696 5
+ 15972 1
= 15973 15955
all 15974
spec 23 8673 2167
spec 15975 234 15976
spec 15971 51 15977
subst 15950 15963 15951 15968 15978
subst 15950 15951 15822 15962 15979
s 15821
= 1 15949
+ 15821 0
s 15983
+ 15825 0
s 15985
= 15986 193
add0 15821
law 15988
refl 15984
law 15990
subst 15987 15983 15821 15989 15991
addS 15821 0
law 15993
subst 15950 15984 15981 15992 15994
refl 15948
law 15996
subst 15982 15948 15981 15995 15997
= 13990 193
= 13989 1
+ 51 127
* 16001 234
* 7799 375
= 16003 1
+ 234 8673
spec 7829 8673 7830
+ 15369 8673
* 51 375
+ 16008 8665
+ 1 8665
= 16009 16010
spec 56 234 2167
refl 16007
law 16013
subst 16011 15369 234 16012 16014
= 9865 9867
spec 8090 127 8091
spec 16016 234 16017
subst 16004 16007 16005 16015 16018
subst 16004 16005 15821 16006 16019
= 13989 5455
= 296 1
+ 127 51
spec 10319 51 10320
= 1 7828
= 7828 1
s 5114
= 7835 193
add0 127
law 16029
refl 16027
law 16031
subst 16028 5114 127 16030 16032
addS 127 0
law 16034
subst 16026 16027 335 16033 16035
refl 16023
law 16037
subst 16025 16023 335 16036 16038
subst 16022 16023 16001 16024 16039
refl 13954
law 16041
subst 16021 335 16001 16040 16042
subst 16000 16002 15821 16020 16043
refl 13955
law 16045
subst 15999 13954 15821 16044 16046
subst 15947 15981 15948 15998 16047
subst 15947 15948 15822 15980 16048
refl 15944
law 16050
subst 15946 13955 15822 16049 16051
= 15689 13995
spec 15225 1 15226
refl 15685
law 16055
subst 16053 8 13 16054 16056
subst 15820 15944 15823 16052 16057
subst 15820 15823 15720 15943 16058
refl 15686
law 16060
subst 15819 15685 15720 16059 16061
subst 15715 15721 15713 15818 16062
subst 15714 15686 15713 16063 16061
+ 15710 15830
+ 5464 127
+ 8694 16066
+ 17 16067
+ 16068 15833
= 16069 1
+ 9202 15709
+ 15707 16071
+ 1 16072
+ 5 16073
+ 6528 16067
+ 9910 16075
+ 5 16076
+ 17 16077
= 16078 1
+ 5 16072
+ 1 16080
+ 17 16076
+ 5 16082
= 16083 8
= 16082 1
+ 5 16071
+ 15707 16086
+ 17 16075
+ 9910 16088
= 16089 15739
+ 17 15746
+ 6528 25
= 16091 16092
+ 5 113
= 15772 16094
all 16095
spec 34 5 2167
spec 16096 9202 16097
spec 16093 15709 16098
refl 16087
law 16100
subst 16090 16086 15711 16099 16101
+ 17 15739
+ 9910 25
= 16103 16104
spec 16096 15707 16097
spec 16105 16071 16106
subst 16085 16087 15712 16102 16107
refl 16081
law 16109
subst 16084 16080 15712 16108 16110
spec 16096 1 16097
spec 32 16072 16112
subst 16079 16081 15713 16111 16113
+ 15709 15830
+ 5 16115
+ 16067 15833
+ 17 16117
= 16118 25
= 16117 1
+ 9202 15708
+ 15707 16121
+ 1 16122
+ 8674 16123
+ 6528 16066
+ 9910 16125
+ 5 16126
+ 8694 16127
= 16128 1
+ 8674 16122
+ 1 16130
+ 8694 16126
+ 5 16132
= 16133 8
= 16132 1
+ 8674 16121
+ 15707 16136
+ 8694 16125
+ 9910 16138
= 16139 15739
+ 8694 15746
+ 8694 1
+ 6528 16142
= 16141 16143
+ 8831 1
+ 5 16145
= 15760 16146
all 16147
spec 34 8674 2167
spec 16148 9202 16149
spec 16144 15708 16150
refl 16137
law 16152
subst 16140 16136 16071 16151 16153
+ 8694 15739
+ 9910 16142
= 16155 16156
spec 16148 15707 16149
spec 16157 16121 16158
subst 16135 16137 16072 16154 16159
refl 16131
law 16161
subst 16134 16130 16072 16160 16162
+ 8694 8
+ 5 16142
= 16164 16165
spec 16148 1 16149
spec 16166 16122 16167
subst 16129 16131 16073 16163 16168
+ 15708 15830
+ 8674 16170
+ 16066 15833
+ 8694 16172
= 16173 16142
= 16172 1
+ 9202 112
+ 15707 16176
+ 1 16177
+ 5462 16178
+ 6528 127
+ 9910 16180
+ 5 16181
+ 5464 16182
= 16183 1
+ 5462 16177
+ 1 16185
+ 5464 16181
+ 5 16187
= 16188 8
= 16187 1
+ 5462 16176
+ 15707 16191
+ 5464 16180
+ 9910 16193
= 16194 15739
+ 5464 15746
+ 6528 15755
= 16196 16197
+ 8119 8
+ 5 8135
= 16199 16200
all 16201
spec 34 5462 2167
spec 16202 9202 16203
spec 16198 112 16204
refl 16192
law 16206
subst 16195 16191 16121 16205 16207
+ 5464 15739
+ 9910 15755
= 16209 16210
spec 16202 15707 16203
spec 16211 16176 16212
subst 16190 16192 16122 16208 16213
refl 16186
law 16215
subst 16189 16185 16122 16214 16216
+ 5464 8
+ 5 15755
= 16218 16219
spec 16202 1 16203
spec 16220 16177 16221
subst 16184 16186 16123 16217 16222
+ 112 15830
+ 5462 16224
+ 127 15833
+ 5464 16226
= 16227 15755
= 16226 1
+ 112 15829
+ 1 16230
+ 127 15832
+ 5 16232
= 16233 8
= 16232 1
+ 112 9202
+ 15707 16236
+ 127 6528
+ 9910 16238
= 16239 15739
= 128 10813
spec 15 112 2167
spec 16241 9202 16242
refl 16237
law 16244
subst 16240 16236 16176 16243 16245
+ 127 15739
+ 9910 128
= 16247 16248
+ 234 8
+ 5 2547
= 16250 16251
all 16252
spec 34 112 2167
spec 16253 15707 16254
spec 16249 9202 16255
subst 16235 16237 16177 16246 16256
refl 16231
law 16258
subst 16234 16230 16177 16257 16259
+ 5 128
= 8163 16261
spec 16253 1 16254
spec 16262 15829 16263
subst 16229 16231 16178 16260 16264
refl 16225
law 16266
subst 16228 16224 16178 16265 16267
+ 16066 1
+ 5464 128
= 16269 16270
+ 8119 5
+ 16272 1
= 16273 16199
all 16274
spec 23 5462 2167
spec 16275 112 16276
spec 16271 15830 16277
subst 16175 16225 16179 16268 16278
subst 16175 16179 16123 16223 16279
refl 16171
law 16281
subst 16174 16170 16123 16280 16282
+ 16067 1
+ 8694 16269
= 16284 16285
spec 15762 15708 15763
spec 16286 15830 16287
subst 16120 16171 16124 16283 16288
subst 16120 16124 16073 16169 16289
refl 16116
law 16291
subst 16119 16115 16073 16290 16292
+ 16068 1
+ 17 16284
= 16294 16295
spec 15774 15709 15775
spec 16296 15830 16297
subst 16070 16116 16074 16293 16298
subst 16070 16074 15713 16114 16299
+ 15710 14539
+ 16068 15699
= 16302 16294
= 15699 1
* 15822 1
* 15826 5
= 16306 1
* 15821 1
+ 55 16308
* 15825 5
+ 238 16310
= 16311 1
+ 1 16308
+ 5 16310
= 16314 8
= 16310 1
* 8673 1
+ 16317 9210
* 8665 5
+ 16319 6536
= 16320 1
+ 15707 9210
+ 9910 6536
= 16323 15739
refl 16322
law 16325
subst 16324 9210 9202 9215 16326
= 16320 9874
= 16319 1
* 127 9202
* 234 6528
= 16331 1
* 9251 234
* 5462 1
* 5 9210
= 16334 16335
spec 85 127 9207
spec 16336 234 16337
* 9173 234
* 5475 375
= 16340 5455
= 9210 9202
spec 66 127 2167
spec 16342 1 16343
refl 16339
law 16345
subst 16341 9173 9251 16344 16346
= 1 16340
spec 9589 1 9590
spec 9157 234 16349
subst 16348 16339 16330 16350 16346
subst 16332 16339 16333 16347 16351
subst 16332 16333 15707 16338 16352
* 127 9210
* 234 6536
= 16355 9210
refl 16354
law 16357
subst 16356 9210 9202 9215 16358
spec 10084 1 10085
subst 16329 16354 16330 16359 16360
subst 16329 16330 15707 16353 16361
refl 16318
law 16363
subst 16328 16317 15707 16362 16364
subst 16321 16322 15829 16327 16365
* 15825 1
+ 10082 5428
= 16367 16368
* 15972 1
+ 10108 59
= 16370 16371
all 16372
spec 80 8673 2167
spec 16373 234 16374
spec 16369 1 16375
subst 16316 16318 15829 16366 16376
refl 16313
law 16378
subst 16315 16308 15829 16377 16379
+ 1 16310
= 16311 16381
refl 16309
law 16383
subst 16382 55 1 9876 16384
subst 16312 16313 15830 16380 16385
* 15826 1
+ 55 16367
= 16387 16388
spec 8090 15821 8091
spec 16389 1 16390
subst 16307 16309 15830 16386 16391
= 15699 64
subst 16393 13955 15822 16049 15702
subst 16304 16305 15830 16392 16394
refl 16301
law 16396
subst 16303 14539 15830 16395 16397
+ 1 15699
= 15705 16399
= 15696 1
= 15696 10813
= 15695 1
= 15695 70
refl 15692
law 16405
subst 16404 13955 15822 16049 16406
subst 16403 15856 15717 15896 16407
refl 15693
law 16409
subst 16402 15692 15717 16408 16410
subst 16401 15742 15710 15778 16411
+ 15693 14539
refl 16413
law 16414
subst 16400 15693 15710 16412 16415
subst 15706 16301 16065 16398 16416
subst 15706 16065 15713 16300 16417
subst 15706 15713 15686 16064 16418
subst 15698 14539 17 15704 16419
subst 15691 15693 375 15694 16420
mp 15687 15688 16421
intro 16422
mp 15684 2167 16423
intro 16424
gen 16425
mp 15679 2167 16426
intro 16427
dne 16428
mp 15676 2167 16429
intro 16430
gen 16431
mp 688 15671 16432
intro 16433
dne 16434
mp 702 15665 16435
intro 16436
intro 16437
intro 16438
gen 16439
gen 16440
gen 16441
gen 16442
gen 16443
mp 712 15658 16444
intro 16445
+ 10513 17
* 883 16447
+ 112 16448
= 16449 1
* 1 5447
* 112 112
* 17 16452
* 1 16453
+ 17 5447
+ 5 16455
+ 16454 16456
+ 16451 16457
+ 8661 16458
+ 64 16459
* 5 16447
+ 16461 112
* 16462 335
+ 16463 17
= 1 16464
= 16464 1
+ 16454 16455
+ 16451 16467
+ 8661 16468
+ 64 16469
+ 16470 5
* 112 127
* 5 16472
* 127 127
* 112 16474
* 5 16475
+ 112 16472
+ 16476 16477
+ 16473 16478
+ 8707 16479
+ 5445 16480
+ 16481 17
= 16482 1
+ 16469 5
+ 64 16484
+ 16480 17
+ 5445 16486
= 16487 9426
= 16486 1
+ 16468 5
+ 8661 16490
+ 16479 17
+ 8707 16492
= 16493 8736
= 16492 1
+ 16467 5
+ 16451 16496
+ 16478 17
+ 16473 16498
+ 16473 1
= 16499 16500
= 16498 1
+ 16455 5
+ 16454 16503
+ 16477 17
+ 16476 16505
+ 16476 1
= 16506 16507
= 16505 1
+ 5 5447
+ 17 16510
+ 112 25
+ 17 113
= 16512 16513
all 16262
spec 34 17 2167
spec 16515 5 16516
spec 16514 5447 16517
+ 17 9404
+ 16472 17
+ 112 16520
= 16521 113
+ 16472 1
+ 1 16472
= 16523 16524
spec 15 5447 2167
spec 16525 5 16526
refl 16519
law 16528
subst 16522 9404 16510 16527 16529
+ 16477 1
+ 112 16523
= 16531 16532
spec 8165 5447 8166
spec 16533 5 16534
subst 16509 16519 16511 16530 16535
subst 16509 16511 16456 16518 16536
refl 16504
law 16538
subst 16508 16503 16456 16537 16539
+ 16478 1
+ 16476 16531
= 16541 16542
* 234 234
* 127 16544
* 17 16545
+ 16546 5
+ 16547 1
+ 16546 8
= 16548 16549
all 16550
spec 23 16454 2167
spec 16551 16455 16552
spec 16543 5 16553
subst 16502 16504 16457 16540 16554
refl 16497
law 16556
subst 16501 16496 16457 16555 16557
+ 16479 1
+ 16473 16541
= 16559 16560
* 17 8673
+ 16562 5
+ 16563 1
+ 16562 8
= 16564 16565
all 16566
spec 23 16451 2167
spec 16567 16467 16568
spec 16561 5 16569
subst 16495 16497 16458 16558 16570
refl 16491
law 16572
subst 16494 16490 16458 16571 16573
+ 16480 1
+ 8707 16559
= 16575 16576
spec 9112 16468 9113
spec 16577 5 16578
subst 16489 16491 16459 16574 16579
refl 16485
law 16581
subst 16488 16484 16459 16580 16582
+ 16481 1
+ 5445 16575
= 16584 16585
spec 10339 16469 10340
spec 16586 5 16587
subst 16483 16485 16460 16583 16588
= 16464 42
= 16463 1
+ 16451 17
+ 64 16592
+ 51 112
* 16593 16594
+ 16473 112
+ 5445 16596
* 16597 16001
= 16598 1
+ 64 8661
+ 16600 16468
+ 5445 8707
+ 16602 1
+ 5445 8736
= 16603 16604
spec 10339 8661 10340
spec 16605 16468 16606
* 64 16594
* 16592 16594
+ 16608 16609
* 5445 16001
* 16596 16001
+ 16611 16612
= 16613 1
+ 16600 16609
+ 16602 16612
= 16616 16603
= 16612 1
+ 16451 16454
+ 16619 16455
+ 16473 16476
+ 16621 1
+ 16473 16507
= 16622 16623
spec 16567 16454 16568
spec 16624 16455 16625
* 16451 16594
* 17 16594
+ 16627 16628
* 16473 16001
* 112 16001
+ 16630 16631
= 16632 1
+ 16619 16628
+ 16621 16631
= 16635 16622
= 16631 1
+ 15868 5447
* 112 51
+ 16639 16472
= 16640 16524
spec 53 17 2167
refl 16638
law 16643
subst 16641 15868 17 16642 16644
* 112 456
+ 16639 478
= 16646 16647
* 127 8
* 127 5
+ 16650 9173
= 16649 16651
all 16652
spec 74 17 2167
spec 16653 51 16654
spec 16648 112 16655
subst 16637 16638 16455 16645 16656
refl 16634
law 16658
subst 16636 16628 16455 16657 16659
+ 1 16631
= 16632 16661
= 16630 1
* 16451 51
* 16451 112
+ 16664 16665
* 16473 51
* 16473 127
+ 16667 16668
= 16669 1
+ 16451 16665
+ 16473 16668
= 16672 16500
= 16668 1
* 5447 112
* 1 16675
* 16472 127
* 5 16677
= 16678 59
* 16472 1
* 112 9173
= 16680 16681
* 16650 1
* 127 59
= 16683 16684
all 16685
spec 86 17 2167
spec 16686 112 16687
spec 16682 112 16688
refl 16676
law 16690
subst 16679 16675 16453 16689 16691
* 16473 1
* 5 16680
= 16693 16694
spec 85 5447 9207
spec 16695 112 16696
subst 16674 16676 16454 16692 16697
refl 16671
law 16699
subst 16673 16665 16454 16698 16700
+ 1 16668
= 16669 16702
spec 53 16451 2167
refl 16666
law 16705
subst 16703 16664 16451 16704 16706
subst 16670 16671 16619 16701 16707
* 16473 456
+ 16667 16693
= 16709 16710
* 16562 8
* 16562 5
* 16562 1
+ 16713 16714
= 16712 16715
all 16716
spec 74 16451 2167
spec 16717 51 16718
spec 16711 112 16719
subst 16663 16666 16619 16708 16720
refl 16629
law 16722
subst 16662 16627 16619 16721 16723
subst 16633 16634 16620 16660 16724
* 16596 1
+ 16693 478
= 16726 16727
* 16563 1
+ 16714 59
= 16729 16730
all 16731
spec 80 16451 2167
spec 16732 17 16733
spec 16728 16594 16734
subst 16618 16629 16620 16725 16735
subst 16618 16620 16468 16626 16736
refl 16615
law 16738
subst 16617 16609 16468 16737 16739
+ 1 16612
= 16613 16741
= 16611 1
* 64 51
+ 16744 9351
* 5445 51
+ 16746 9354
= 16747 1
+ 64 9351
+ 5445 9354
= 16750 9426
refl 16749
law 16752
subst 16751 9351 8661 9396 16753
+ 1 9354
= 16747 16755
spec 53 64 2167
refl 16745
law 16758
subst 16756 16744 64 16757 16759
subst 16748 16749 16600 16754 16760
* 5445 456
+ 16746 9392
= 16762 16763
spec 10299 51 10300
spec 16764 112 16765
subst 16743 16745 16600 16761 16766
refl 16610
law 16768
subst 16742 16608 16600 16767 16769
subst 16614 16615 16601 16740 16770
* 16597 1
+ 9392 16726
= 16772 16773
spec 9408 16592 9409
spec 16774 16594 16775
subst 16599 16610 16601 16771 16776
subst 16599 16601 16470 16607 16777
* 16593 373
* 16597 335
= 16780 16772
= 335 1
+ 112 51
spec 16241 51 16242
= 1 16023
= 16023 1
s 5033
= 16027 193
add0 112
law 16789
refl 16787
law 16791
subst 16788 5033 112 16790 16792
addS 112 0
law 16794
subst 16786 16787 373 16793 16795
refl 16783
law 16797
subst 16785 16783 373 16796 16798
subst 16782 16783 16594 16784 16799
refl 16779
law 16801
subst 16781 373 16594 16800 16802
* 1 335
= 16463 16804
= 16462 1
+ 64 16451
+ 16807 17
+ 5445 16473
+ 16809 1
+ 5445 16500
= 16810 16811
spec 10339 16451 10340
spec 16812 17 16813
= 16462 13664
= 16461 1
* 1 16510
* 5 25
+ 5445 59
= 16818 16819
spec 73 5 15914
spec 16820 5447 16821
= 16461 59
= 16447 1
= 16447 42
= 9173 9251
spec 66 112 2167
spec 16826 17 16827
refl 668
law 16829
subst 16825 572 5447 16828 16830
subst 16824 9404 16510 16527 16831
refl 671
law 16833
subst 16823 668 16510 16832 16834
subst 16816 16817 16807 16822 16835
refl 672
law 16837
subst 16815 671 16807 16836 16838
subst 16806 16808 16593 16814 16839
refl 673
law 16841
subst 16805 672 16593 16840 16842
subst 16591 16779 16595 16803 16843
subst 16591 16595 16470 16778 16844
refl 674
law 16846
subst 16590 673 16470 16845 16847
subst 16466 16471 16460 16589 16848
subst 16465 674 16460 16849 16847
+ 16454 16510
+ 16451 16851
+ 8661 16852
+ 64 16853
+ 17 16854
+ 17 16472
+ 16476 16856
+ 16473 16857
+ 8707 16858
+ 5445 16859
+ 112 16860
= 16861 1
+ 17 16853
+ 64 16863
+ 112 16859
+ 5445 16865
= 16866 9426
= 16865 1
+ 17 16852
+ 8661 16869
+ 112 16858
+ 8707 16871
= 16872 8736
= 16871 1
+ 17 16851
+ 16451 16875
+ 112 16857
+ 16473 16877
= 16878 16500
= 16877 1
+ 16454 16511
+ 112 16856
+ 16476 16882
= 16883 16507
refl 16881
law 16885
subst 16884 16511 16456 16518 16886
+ 112 16507
+ 16476 113
= 16888 16889
spec 16515 16454 16516
spec 16890 16510 16891
subst 16880 16881 16457 16887 16892
refl 16876
law 16894
subst 16879 16875 16457 16893 16895
+ 112 16500
+ 16473 113
= 16897 16898
spec 16515 16451 16516
spec 16899 16851 16900
subst 16874 16876 16458 16896 16901
refl 16870
law 16903
subst 16873 16869 16458 16902 16904
+ 112 8736
+ 8707 113
= 16906 16907
spec 16515 8661 16516
spec 16908 16852 16909
subst 16868 16870 16459 16905 16910
refl 16864
law 16912
subst 16867 16863 16459 16911 16913
+ 112 9426
+ 5445 113
= 16915 16916
spec 16515 64 16516
spec 16917 16853 16918
subst 16862 16864 16460 16914 16919
= 16449 113
= 16448 1
+ 1 5479
+ 51 16923
* 16924 16510
+ 5 8671
+ 51 16926
* 16927 16856
= 16928 1
+ 8661 16619
+ 64 16930
+ 16510 16931
+ 8707 16621
+ 5445 16933
+ 16856 16934
= 16935 1
+ 16454 5447
+ 16451 16937
+ 8661 16938
+ 64 16939
+ 5 16940
+ 16476 16472
+ 16473 16942
+ 8707 16943
+ 5445 16944
+ 17 16945
= 16946 1
+ 5 16939
+ 64 16948
+ 17 16944
+ 5445 16950
= 16951 9426
= 16950 1
+ 5 16938
+ 8661 16954
+ 17 16943
+ 8707 16956
= 16957 8736
= 16956 1
+ 5 16937
+ 16451 16960
+ 17 16942
+ 16473 16962
= 16963 16500
+ 17 16507
+ 16476 25
= 16965 16966
spec 16096 16454 16097
spec 16967 5447 16968
refl 16961
law 16970
subst 16964 16960 16851 16969 16971
+ 17 16500
+ 16473 25
= 16973 16974
spec 16096 16451 16097
spec 16975 16937 16976
subst 16959 16961 16852 16972 16977
refl 16955
law 16979
subst 16958 16954 16852 16978 16980
+ 17 8736
+ 8707 25
= 16982 16983
spec 16096 8661 16097
spec 16984 16938 16985
subst 16953 16955 16853 16981 16986
refl 16949
law 16988
subst 16952 16948 16853 16987 16989
+ 17 9426
+ 5445 25
= 16991 16992
spec 16096 64 16097
spec 16993 16939 16994
subst 16947 16949 16854 16990 16995
+ 5447 16931
+ 5 16997
+ 16472 16934
+ 17 16999
= 17000 25
= 16999 1
+ 5447 16930
+ 64 17003
+ 16472 16933
+ 5445 17005
= 17006 9426
= 17005 1
+ 5447 16619
+ 8661 17009
+ 16472 16621
+ 8707 17011
= 17012 8736
= 17011 1
+ 5447 16454
+ 16451 17015
+ 16472 16476
+ 16473 17017
= 17018 16500
spec 16525 16454 16526
refl 17016
law 17021
subst 17019 17015 16937 17020 17022
+ 16472 16500
+ 16473 16523
= 17024 17025
+ 8673 8
+ 8673 1
+ 5 17028
= 17027 17029
all 17030
spec 34 5447 2167
spec 17031 16451 17032
spec 17026 16454 17033
subst 17014 17016 16938 17023 17034
refl 17010
law 17036
subst 17013 17009 16938 17035 17037
+ 16472 8736
+ 8707 16523
= 17039 17040
spec 17031 8661 17032
spec 17041 16619 17042
subst 17008 17010 16939 17038 17043
refl 17004
law 17045
subst 17007 17003 16939 17044 17046
+ 16472 9426
+ 5445 16523
= 17048 17049
spec 17031 64 17032
spec 17050 16930 17051
subst 17002 17004 16940 17047 17052
refl 16998
law 17054
subst 17001 16997 16940 17053 17055
+ 16856 1
+ 17 16523
= 17057 17058
spec 15774 5447 15775
spec 17059 16931 17060
subst 16936 16998 16941 17056 17061
subst 16936 16941 16854 16996 17062
* 51 16510
* 16923 16510
+ 17064 17065
* 51 16856
* 16926 16856
+ 17067 17068
= 17069 1
+ 16510 17065
+ 16856 17068
= 17072 17057
= 17068 1
+ 8661 16454
+ 16807 17075
+ 8707 16476
+ 16809 17077
= 17078 1
+ 16451 17075
+ 64 17080
+ 16473 17077
+ 5445 17082
= 17083 9426
+ 16473 8736
+ 8707 16500
= 17085 17086
+ 16562 1
+ 5 17088
= 16565 17089
all 17090
spec 34 16451 2167
spec 17091 8661 17092
spec 17087 16454 17093
refl 17081
law 17095
subst 17084 17080 16930 17094 17096
spec 16812 17075 16813
subst 17079 17081 16931 17097 17098
* 5479 16510
+ 16817 17100
* 5 16856
* 8671 16856
+ 17102 17103
= 17104 1
+ 16807 17100
+ 16809 17103
= 17107 16810
= 17103 1
* 5479 5
* 5479 5447
+ 17110 17111
* 8671 17
* 8671 16472
+ 17113 17114
= 17115 1
+ 8661 17111
+ 8707 17114
= 17118 8736
= 17114 1
* 112 5447
* 1 17121
* 127 16472
* 5 17123
= 17124 59
= 17123 1
* 572 112
* 10513 127
= 17128 9251
refl 17127
law 17130
subst 17129 572 5447 16828 17131
= 1 17128
* 10513 1
* 127 478
= 17134 17135
spec 9158 17 9159
spec 17136 112 17137
subst 17133 17127 17121 17138 17131
subst 17126 17127 16675 17132 17139
subst 17126 16675 16453 16689 17140
refl 17122
law 17142
subst 17125 17121 16453 17141 17143
* 8671 1
* 5 9173
= 17145 17146
spec 85 112 9207
spec 17147 5447 17148
subst 17120 17122 16454 17144 17149
refl 17117
law 17151
subst 17119 17111 16454 17150 17152
+ 1 17114
= 17115 17154
= 17113 1
* 1 148
* 5 146
= 17158 59
spec 16826 5 16827
refl 17157
law 17161
subst 17159 148 8660 17160 17162
spec 17147 5 17148
subst 17156 17157 8661 17163 17164
refl 17112
law 17166
subst 17155 17110 8661 17165 17167
subst 17116 17117 17075 17153 17168
* 8671 25
+ 17113 17145
= 17170 17171
* 5440 8
* 5440 5
* 5440 1
+ 17174 17175
= 17173 17176
all 17177
spec 74 5479 2167
spec 17178 5 17179
spec 17172 5447 17180
subst 17109 17112 17075 17169 17181
refl 17106
law 17183
subst 17108 17100 17075 17182 17184
+ 1 17103
= 17104 17186
refl 17101
law 17188
subst 17187 16817 16807 16822 17189
subst 17105 17106 17076 17185 17190
* 16926 1
+ 59 17145
= 17192 17193
spec 79 5479 15939
spec 17194 16510 17195
subst 17074 17101 17076 17191 17196
subst 17074 17076 16931 17099 17197
refl 17071
law 17199
subst 17073 17065 16931 17198 17200
+ 1 17068
= 17069 17202
= 17067 1
* 51 5447
+ 238 17205
* 51 16472
+ 8026 17207
= 17208 1
+ 5 17205
+ 17 17207
= 17211 25
spec 56 5447 2167
refl 17210
law 17214
subst 17212 17205 5447 17213 17215
+ 1 17207
= 17208 17217
refl 17206
law 17219
subst 17218 238 5 9495 17220
subst 17209 17210 16510 17216 17221
* 51 25
+ 8026 55
= 17223 17224
spec 9328 5 9329
spec 17225 5447 17226
subst 17204 17206 16510 17222 17227
refl 17066
law 17229
subst 17203 17064 16510 17228 17230
subst 17070 17071 16932 17201 17231
* 16927 1
+ 55 17192
= 17233 17234
spec 8090 16923 8091
spec 17235 16510 17236
subst 16929 17066 16932 17232 17237
subst 16929 16932 16854 17063 17238
* 16924 668
* 16927 16447
= 17241 17233
refl 17240
law 17243
subst 17242 668 16510 16832 17244
* 1 16447
= 16448 17246
= 883 1
+ 16923 51
+ 16926 51
= 17250 1
+ 51 5479
+ 1 17252
+ 5 456
= 17254 7726
spec 34 1 2167
spec 33 51 17256
spec 17255 5479 17257
+ 5479 51
+ 1 17259
+ 8671 51
+ 5 17261
= 17262 8
+ 8671 1
+ 1 8671
= 17264 17265
spec 15 5479 2167
spec 17266 51 17267
refl 17260
law 17269
subst 17263 17259 17252 17268 17270
+ 16926 1
+ 5 17264
= 17272 17273
spec 22 5479 15815
spec 17274 51 17275
subst 17251 17260 17253 17271 17276
subst 17251 17253 16924 17258 17277
s 16923
= 1 17250
+ 16923 0
s 17281
+ 16926 0
s 17283
= 17284 193
add0 16923
law 17286
refl 17282
law 17288
subst 17285 17281 16923 17287 17289
addS 16923 0
law 17291
subst 17251 17282 17279 17290 17292
refl 17249
law 17294
subst 17280 17249 17279 17293 17295
= 883 193
= 786 1
* 16594 1
* 16001 5
= 17300 1
+ 55 478
+ 238 16650
= 17303 1
+ 1 478
+ 5 16650
= 17306 8
spec 16826 1 16827
refl 17305
law 17309
subst 17307 478 5479 17308 17310
+ 1 16650
= 17303 17312
refl 17302
law 17314
subst 17313 55 1 9876 17315
subst 17304 17305 16923 17311 17316
* 16001 1
+ 55 9173
= 17318 17319
spec 8090 112 8091
spec 17320 1 17321
subst 17301 17302 16923 17317 17322
= 786 64
refl 527
law 17325
subst 17324 373 16594 16800 17326
subst 17298 17299 16923 17323 17327
refl 667
law 17329
subst 17297 527 16923 17328 17330
subst 17248 17279 17249 17296 17331
subst 17248 17249 16924 17278 17332
refl 669
law 17334
subst 17247 667 16924 17333 17335
subst 16922 17240 16925 17245 17336
subst 16922 16925 16854 17239 17337
refl 670
law 17339
subst 16921 669 16854 17338 17340
subst 16450 16855 16460 16920 17341
subst 16450 16460 674 16850 17342
gen 17343
gen 17344
gen 17345
gen 17346
mp 679 16446 17347
intro 17348
imp 646 15252
all 17350
imp 17351 89
all 17352
imp 17353 89
imp 204 17354
all 17355
spec 17355 1 2167
spec 92 1 2167
mp 92 17357 17358
intro 17359
imp 526 15252
all 17361
imp 17362 89
all 17363
imp 17364 89
imp 602 17365
imp 17355 17366
all 17367
imp 1230 657
all 17369
imp 17370 89
all 17371
imp 17372 89
imp 97 17373
ind 17355
* 6 112
s 17376
* 17377 1
* 259 0
s 17379
= 17378 17380
imp 17381 89
all 17382
imp 17383 89
imp 1230 17384
all 17385
spec 17371 0 2167
spec 181 1 2167
imp 97 186
imp 440 17389
imp 108 11375
imp 1731 17391
all 17392
spec 125 193 2167
spec 17393 0 17394
spec 17390 1 17395
mp 1230 17396 2167
mp 97 17397 3018
mp 180 17388 17398
intro 17399
dne 17400
intro 17401
gen 17402
mp 17386 17387 17403
intro 17404
intro 17405
mp 17374 17375 17406
spec 14498 5 14499
mp 102 17408 14501
mp 602 17409 2167
mp 204 2167 17410
* 13990 17
s 17412
= 15262 17413
imp 17414 89
all 17415
imp 17416 89
imp 4839 17417
all 17418
imp 17419 89
all 17420
imp 17421 89
* 607 5
= 17423 15453
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
all 17428
* 736 5
= 17430 15464
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 4796 17437
imp 4660 17438
imp 13988 17439
imp 13981 17440
imp 13549 14038
imp 469 17442
all 17443
* 902 5
s 15489
= 17445 17446
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 602 17453
imp 3109 17454
imp 17444 17455
imp 14034 17456
all 17457
= 456 337
imp 17459 89
all 17460
imp 17461 89
= 59 298
imp 17463 89
all 17464
imp 17465 89
imp 587 17466
imp 469 17467
all 17468
* 934 5
* 13273 1
s 17471
= 17470 17472
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
imp 602 17479
imp 598 17480
imp 17469 17481
imp 17462 17482
all 17483
all 17484
spec 623 112 2167
spec 17485 17 17486
spec 17458 17 17487
spec 17441 5 17488
mp 583 17489 2167
mp 594 17490 2167
spec 92 17 2167
mp 4604 17491 17492
mp 955 17493 2167
= 7 296
imp 17495 89
all 17496
imp 17497 89
* 15594 17
s 17499
= 15626 17500
imp 17501 89
all 17502
imp 17503 89
imp 17498 17504
all 17505
imp 17506 89
all 17507
imp 17508 89
= 7 376
imp 17510 89
all 17511
imp 17512 89
* 14251 1
* 14282 17
s 17515
= 17514 17516
imp 17517 89
all 17518
imp 17519 89
imp 17513 17520
all 17521
imp 17522 89
all 17523
imp 17524 89
* 127 17500
+ 17526 17
* 15594 17527
s 17528
= 15626 17529
imp 17530 89
all 17531
imp 17532 89
imp 17498 17533
all 17534
* 17 15453
+ 17536 1
spec 17523 17537 2167
* 934 1
= 17539 5
imp 17540 89
all 17541
imp 17542 89
s 15699
* 15311 17544
* 112 17544
+ 17546 5
* 13990 17547
s 17548
= 1 17529
* 15594 1
s 17551
* 127 17552
+ 17553 1
* 15594 17554
s 17555
* 15596 17552
= 17556 17557
* 14282 1
s 17559
* 5 17560
+ 17561 1
* 14282 17562
s 17563
* 14282 5
s 17565
* 17566 17560
= 17564 17567
all 17568
spec 634 13990 2167
spec 17569 112 17570
spec 17558 5 17571
refl 17549
law 17573
subst 17550 17549 17545 17572 17574
imp 3377 89
* 15596 17500
= 15626 17577
imp 17578 89
all 17579
imp 17580 89
* 14282 234
s 17582
= 17539 17583
imp 17584 89
all 17585
imp 17586 89
* 17583 5
= 17539 17588
imp 17589 89
all 17590
imp 17591 89
imp 17587 17592
= 15546 17
imp 17594 89
all 17595
imp 17596 89
= 15546 69
imp 17598 89
all 17599
imp 17600 89
imp 17597 17601
all 17602
* 193 375
s 17604
spec 489 17605 2167
spec 17603 15311 17606
spec 17593 17544 17607
= 7 234
imp 17609 89
all 17610
imp 17611 89
= 17514 17583
imp 17613 89
all 17614
imp 17615 89
imp 15623 17616
spec 17617 1 2167
spec 209 127 15199
spec 492 1 2167
spec 491 127 17620
mp 17498 17621 2167
mp 3965 17619 17622
mp 17576 17623 2167
mp 17612 17618 17624
mp 15630 17608 17625
mp 17581 2167 17626
intro 17627
* 14282 112
s 17629
* 17583 17630
= 17514 17631
imp 17632 89
all 17633
imp 17634 89
subst 3052 1 127 2167 2838
* 376 298
s 17637
* 17638 1
= 17639 5
imp 17640 89
all 17641
imp 17642 89
* 17544 15311
= 1 17577
* 15596 1
* 1 15596
= 17646 17647
spec 66 15311 2167
spec 17648 17544 17649
refl 17545
law 17651
subst 17645 17545 17644 17650 17652
* 13243 1
= 17654 17500
imp 17655 89
all 17656
imp 17657 89
= 17639 17630
imp 17659 89
all 17660
imp 17661 89
* 17630 5
= 17639 17663
imp 17664 89
all 17665
imp 17666 89
imp 17662 17667
* 338 327
s 17669
* 17670 1
= 17671 17
imp 17672 89
all 17673
imp 17674 89
= 17671 69
imp 17676 89
all 17677
imp 17678 89
imp 17675 17679
all 17680
spec 489 13214 2167
spec 17681 17544 17682
spec 17668 15311 17683
* 13214 17
= 17685 17544
spec 17656 17 2167
mp 17686 17687 2167
intro 17688
mp 17658 17684 17689
subst 17643 17644 17545 17653 17690
subst 17635 127 1 17636 17691
mp 17581 2167 17692
intro 17693
mp 17576 17628 17694
intro 17695
dne 17696
subst 17543 17545 17549 17575 17697
intro 17698
gen 17699
mp 17535 17538 17700
intro 17701
mp 17525 2167 17702
intro 17703
gen 17704
mp 17426 2167 17705
intro 17706
dne 17707
mp 17509 2167 17708
intro 17709
gen 17710
mp 17429 17494 17711
intro 17712
dne 17713
mp 17422 2167 17714
intro 17715
gen 17716
mp 17353 17411 17717
intro 17718
dne 17719
intro 17720
intro 17721
gen 17722
mp 17368 17407 17723
mp 17356 17360 17724
intro 17725
intro 17726
gen 17727
gen 17728
mp 666 17349 17729
intro 17730
s 148
* 17 17732
+ 17733 5
* 112 17734
s 17735
= 17736 1
* 17 17
* 5 17738
* 1 17739
+ 9437 5445
+ 17740 17741
+ 51 17742
s 572
* 17744 17732
= 1 17745
= 17745 1
+ 51 5445
+ 51 9437
* 17748 17749
+ 51 5447
+ 51 8660
* 17751 17752
= 17753 1
+ 17740 5445
+ 17749 17755
* 5 16453
+ 17757 5447
+ 17752 17758
= 17759 1
+ 9437 17755
+ 51 17761
+ 8660 17758
+ 51 17763
= 17764 456
+ 17757 1
+ 8660 17766
+ 8660 1
+ 17757 17768
= 17767 17769
+ 8706 8
+ 8706 1
+ 5 17772
= 17771 17773
all 17774
spec 34 9437 2167
spec 17775 17740 17776
spec 17770 5445 17777
refl 17762
law 17779
subst 17765 17761 17742 17778 17780
+ 17752 1
+ 51 17768
= 17782 17783
spec 7728 9437 7729
spec 17784 17755 17785
subst 17760 17762 17743 17781 17786
* 51 17749
* 5445 17749
+ 17788 17789
* 51 17752
* 5447 17752
+ 17791 17792
= 17793 1
+ 17749 17789
+ 17752 17792
= 17796 17782
= 17792 1
+ 5445 17740
+ 5447 1
+ 1 5447
= 17800 17801
spec 15 5445 2167
spec 17802 17740 17803
* 5445 9437
+ 16746 17805
* 5447 51
* 5447 8660
+ 17807 17808
= 17809 1
+ 5445 17805
+ 5447 17808
= 17812 17800
= 17808 1
* 1 17738
* 5 17815
* 5 16452
* 17 17817
= 17818 1
* 64 17738
spec 9394 17738 9395
* 59 17738
* 69 16452
* 1 16452
= 17823 17824
refl 17822
law 17826
subst 17825 59 64 9440 17827
= 1 17823
spec 84 17738 9445
subst 17829 17822 17816 17830 17827
subst 17819 17822 17820 17828 17831
subst 17819 17820 17740 17821 17832
* 17 9437
* 5 17834
* 112 8660
* 17 17836
= 17837 70
= 17836 1
* 9437 17
* 8660 1
* 5 478
= 17841 17842
spec 85 17 9207
spec 17843 17 17844
* 70 17
* 148 112
= 17847 5479
spec 5502 1 5503
refl 17846
law 17850
subst 17848 70 9437 17849 17851
= 1 17847
spec 16686 1 16687
spec 5470 17 17854
subst 17853 17846 17834 17855 17851
subst 17839 17846 17840 17852 17856
subst 17839 17840 17815 17845 17857
refl 17835
law 17859
subst 17838 17834 17815 17858 17860
spec 5513 9437 5514
subst 17814 17835 17816 17861 17862
subst 17814 17816 17740 17833 17863
refl 17811
law 17865
subst 17813 17805 17740 17864 17866
+ 1 17808
= 17809 17868
spec 53 5445 2167
refl 17806
law 17871
subst 17869 16746 5445 17870 17872
subst 17810 17811 17799 17867 17873
* 5447 456
+ 17807 5511
= 17875 17876
* 16472 8
* 16472 5
+ 17879 16680
= 17878 17880
all 17881
spec 74 5445 2167
spec 17882 51 17883
spec 17877 9437 17884
subst 17798 17806 17799 17874 17885
subst 17798 17799 17755 17804 17886
refl 17795
law 17888
subst 17797 17789 17755 17887 17889
+ 1 17792
= 17793 17891
= 17791 1
* 51 51
* 51 9437
+ 17894 17895
* 51 8660
+ 17894 17897
= 17898 1
+ 51 17895
+ 51 17897
= 17901 456
spec 56 9437 2167
refl 17900
law 17904
subst 17902 17895 9437 17903 17905
+ 1 17897
= 17898 17907
spec 56 51 2167
refl 17896
law 17910
subst 17908 17894 51 17909 17911
subst 17899 17900 17749 17906 17912
* 51 456
+ 17894 55
= 17914 17915
spec 9328 51 9329
spec 17916 9437 17917
subst 17893 17896 17749 17913 17918
refl 17790
law 17920
subst 17892 17788 17749 17919 17921
subst 17794 17795 17756 17890 17922
* 17751 1
+ 55 5511
= 17924 17925
spec 8090 5445 8091
spec 17926 17749 17927
subst 17754 17790 17756 17923 17928
subst 17754 17756 17743 17787 17929
* 17748 625
* 17751 17732
= 17932 17924
= 17732 1
+ 9437 51
+ 1 8660
= 17768 17936
spec 15 9437 2167
spec 17937 51 17938
s 9437
+ 8660 51
= 1 17941
= 17941 1
+ 9437 0
s 17944
+ 8660 0
s 17946
= 17947 193
add0 9437
law 17949
refl 17945
law 17951
subst 17948 17944 9437 17950 17952
addS 9437 0
law 17954
subst 17943 17945 17940 17953 17955
refl 17935
law 17957
subst 17942 17935 17940 17956 17958
= 17732 193
refl 625
law 17961
subst 17960 70 9437 17849 17962
subst 17934 17940 17935 17959 17963
subst 17934 17935 17749 17939 17964
refl 17931
law 17966
subst 17933 625 17749 17965 17967
* 1 17732
= 17745 17969
= 17744 1
+ 5445 51
spec 17802 51 17803
s 5445
+ 5447 51
= 1 17975
= 17975 1
+ 5445 0
s 17978
+ 5447 0
s 17980
= 17981 193
add0 5445
law 17983
refl 17979
law 17985
subst 17982 17978 5445 17984 17986
addS 5445 0
law 17988
subst 17977 17979 17974 17987 17989
refl 17972
law 17991
subst 17976 17972 17974 17990 17992
= 17744 193
refl 630
law 17995
subst 17994 69 5445 5504 17996
subst 17971 17974 17972 17993 17997
subst 17971 17972 17748 17973 17998
refl 631
law 18000
subst 17970 630 17748 17999 18001
subst 17747 17931 17750 17968 18002
subst 17747 17750 17743 17930 18003
subst 17746 631 17743 18004 18001
+ 17742 51
+ 8660 5447
+ 17757 18007
+ 18008 51
= 18009 1
+ 51 17741
+ 17740 18011
+ 17757 456
+ 51 17766
= 18013 18014
* 17 16475
+ 18016 8
+ 18016 1
+ 5 18018
= 18017 18019
all 18020
spec 34 17740 2167
spec 18021 51 18022
spec 18015 17741 18023
+ 17741 51
+ 17740 18025
+ 18007 51
+ 17757 18027
= 18028 17766
= 18027 1
+ 9437 17748
+ 8660 456
= 18032 17783
spec 17775 51 17776
spec 18033 5445 18034
+ 9437 17972
+ 8660 17975
= 18037 17768
refl 18036
law 18039
subst 18038 17972 17748 17973 18040
+ 18007 1
+ 8660 17800
= 18042 18043
+ 8706 5
+ 18045 1
= 18046 17771
all 18047
spec 23 9437 2167
spec 18048 5445 18049
spec 18044 51 18050
subst 18030 18036 18031 18041 18051
subst 18030 18031 18011 18035 18052
refl 18026
law 18054
subst 18029 18025 18011 18053 18055
+ 18008 1
+ 17757 18042
= 18057 18058
+ 18016 5
+ 18060 1
= 18061 18017
all 18062
spec 23 17740 2167
spec 18063 17741 18064
spec 18059 51 18065
subst 18010 18026 18012 18056 18066
subst 18010 18012 17743 18024 18067
s 17742
= 1 18009
+ 17742 0
s 18071
+ 18008 0
s 18073
= 18074 193
add0 17742
law 18076
refl 18072
law 18078
subst 18075 18071 17742 18077 18079
addS 17742 0
law 18081
subst 18010 18072 18069 18080 18082
refl 18006
law 18084
subst 18070 18006 18069 18083 18085
= 17736 193
= 17735 1
* 1 5445
+ 18089 5
+ 1 18090
* 17 18091
* 5 5447
+ 18093 17
+ 5 18094
* 112 18095
= 18096 1
* 17 18090
+ 70 18098
* 112 18094
+ 148 18100
= 18101 1
+ 9437 18098
+ 8660 18100
= 18104 17768
= 18100 1
* 17 18089
+ 18107 69
* 112 18093
+ 18109 572
= 18110 1
+ 17740 69
+ 17757 572
= 18113 17766
refl 18112
law 18115
subst 18114 69 5445 5504 18116
+ 1 572
= 18110 18118
= 18109 1
* 17 5445
* 1 18121
* 5 17121
= 18123 59
= 17121 1
* 5445 17
spec 5513 17 5514
* 69 17
= 17127 5479
refl 18128
law 18130
subst 18129 69 5445 5504 18131
= 1 17127
* 572 1
* 112 70
= 18134 18135
spec 16686 5 16687
spec 18136 17 18137
subst 18133 18128 18121 18138 18131
subst 18125 18128 18126 18132 18139
subst 18125 18126 17739 18127 18140
refl 18122
law 18142
subst 18124 18121 17739 18141 18143
* 9437 5445
spec 17843 5445 17844
* 70 5445
* 148 5447
= 18148 16451
refl 18147
law 18150
subst 18149 70 9437 17849 18151
= 1 18148
spec 5470 5445 17854
subst 18153 18147 18107 18154 18151
subst 18120 18147 18145 18152 18155
subst 18120 18145 18122 18146 18156
subst 18120 18122 17740 18144 18157
refl 18108
law 18159
subst 18119 18107 17740 18158 18160
subst 18111 18112 17755 18117 18161
+ 18093 1
* 112 18163
+ 18109 478
= 18164 18165
spec 16653 18089 16654
spec 18166 5 18167
subst 18106 18108 17755 18162 18168
refl 18103
law 18170
subst 18105 18098 17755 18169 18171
+ 1 18100
= 18101 18173
refl 18099
law 18175
subst 18174 70 9437 17849 18176
subst 18102 18103 17761 18172 18177
spec 16653 1 16654
spec 9857 18090 18179
subst 18097 18099 17761 18178 18180
subst 18097 17761 17742 17778 18181
= 17735 478
= 17734 1
+ 18090 1
+ 18094 5
= 18186 1
+ 18089 13
+ 18093 8
+ 5 18163
= 18189 18190
* 17 16472
+ 18192 8
+ 18192 1
+ 5 18194
= 18193 18195
all 18196
spec 34 18089 2167
spec 18197 1 18198
spec 18191 5 18199
+ 18089 8
+ 18093 18
= 18202 18163
refl 18201
law 18204
subst 18203 8 13 16054 18205
+ 18094 1
+ 18093 25
= 18207 18208
+ 18192 5
+ 18210 1
= 18211 18193
all 18212
spec 23 18089 2167
spec 18213 5 18214
spec 18209 1 18215
subst 18187 18201 18188 18206 18216
subst 18187 18188 18091 18200 18217
= 17734 13
= 17733 1
* 5 17749
* 17 17752
= 18222 1
+ 5 18089
spec 15225 18089 15226
* 5 9437
+ 5278 18226
* 17 8660
+ 15868 18228
= 18229 1
+ 5 18226
+ 17 18228
= 18232 25
= 18228 1
* 64 17
spec 9394 17 9395
* 59 17
* 69 112
= 18238 5479
refl 18237
law 18240
subst 18239 59 64 9440 18241
= 1 18238
spec 84 17 9445
subst 18243 18237 18226 18244 18241
subst 18234 18237 18235 18242 18245
subst 18234 18235 18089 18236 18246
refl 18231
law 18248
subst 18233 18226 18089 18247 18249
+ 1 18228
= 18229 18251
refl 18227
law 18253
subst 18252 5278 5 15886 18254
subst 18230 18231 18224 18250 18255
spec 15893 9437 15894
subst 18223 18227 18224 18256 18257
subst 18223 18224 18090 18225 18258
= 17733 70
refl 626
law 18261
subst 18260 625 17749 17965 18262
subst 18220 18221 18090 18259 18263
refl 627
law 18265
subst 18219 626 18090 18264 18266
subst 18184 18185 18091 18218 18267
refl 628
law 18269
subst 18183 627 18091 18268 18270
subst 18088 18092 17742 18182 18271
refl 629
law 18273
subst 18087 628 17742 18272 18274
subst 17737 18069 18006 18086 18275
subst 17737 18006 17743 18068 18276
subst 17737 17743 631 18005 18277
gen 18278
gen 18279
gen 18280
mp 635 17731 18281
intro 18282
* 12604 5
* 13214 1
s 18285
= 18284 18286
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
= 58 234
imp 18294 89
all 18295
spec 13987 193 2167
spec 460 1 2167
mp 460 18297 18298
imp 853 186
imp 13850 18300
spec 17393 17 17394
spec 18301 112 18302
+ 193 5
= 18304 17
spec 644 5 2167
+ 6 17
= 18307 1
+ 51 13
+ 168 5
= 1 18310
= 18310 1
+ 51 17
+ 18313 5
= 18314 1
+ 51 18
= 18316 456
refl 7726
law 18318
subst 18317 8 13 16054 18319
+ 18313 1
+ 51 25
= 18321 18322
spec 7728 5 7729
spec 18323 1 18324
subst 18315 7726 18309 18320 18325
= 18310 13
= 168 1
+ 5 51
spec 15225 51 15226
+ 17 51
= 1 18331
= 18331 1
s 5023
s 5025
= 18335 193
refl 18334
law 18337
subst 18336 5023 5 5273 18338
addS 5 0
law 18340
subst 18333 18334 6 18339 18341
refl 18329
law 18343
subst 18332 18329 6 18342 18344
subst 18328 18329 7724 18330 18345
refl 7
law 18347
subst 18327 6 7724 18346 18348
subst 18312 7725 18309 18326 18349
subst 18311 7 18309 18350 18348
+ 456 5
spec 7728 1 7729
spec 7727 5 18353
= 18307 42
= 6 1
+ 1 51
spec 15 1 2167
spec 14 51 18358
= 1 18329
= 18329 1
+ 1 0
s 18362
= 18334 193
add0 1
law 18365
refl 18363
law 18367
subst 18364 18362 1 18366 18368
addS 1 0
law 18370
subst 18361 18363 193 18369 18371
refl 18357
law 18373
subst 18360 18357 193 18372 18374
subst 18356 18357 456 18359 18375
refl 18304
law 18377
subst 18355 193 456 18376 18378
subst 18308 18352 18309 18354 18379
subst 18308 18309 7 18351 18380
subst 18308 7 17 2167 18381
mp 18305 18306 18382
intro 18383
mp 646 18303 18384
mp 1770 18385 2167
mp 4796 18299 18386
* 14133 5
s 17654
= 18388 18389
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
* 12604 1
* 12603 12603
* 12603 18398
s 18399
= 18397 18400
imp 18401 89
all 18402
= 456 12603
imp 18404 89
all 18405
imp 18406 89
spec 570 603 2167
spec 6709 234 6710
mp 6699 18409 6712
mp 14034 18410 2167
mp 18407 18408 18411
* 296 298
s 18413
* 18414 5
s 17639
= 18415 18416
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
* 335 17
* 335 14132
* 18424 18425
+ 18426 5
* 14133 18427
= 18428 18389
imp 18429 89
all 18430
imp 18431 89
* 373 12603
* 10784 18433
+ 18434 1
spec 18421 18435 2167
* 12604 18435
* 13214 18434
s 18438
= 18437 18439
spec 18430 18434 2167
= 18428 1
* 12604 18434
+ 18443 18397
* 14133 18426
+ 18445 18388
= 18446 1
+ 18443 18400
* 14132 14132
* 14132 18449
s 18450
+ 18445 18451
= 18452 1
* 735 18434
s 18454
+ 18443 18455
* 13152 18426
s 18457
+ 18445 18458
= 18459 1
+ 12604 735
* 18461 18434
s 18462
+ 14133 13152
* 18464 18426
s 18465
* 1 18426
s 18467
= 18466 18468
= 1 13243
= 13243 1
+ 373 168
* 18472 375
s 18473
+ 335 373
* 18475 337
s 18476
= 18477 1
+ 12603 735
s 18479
= 1 18464
+ 14133 1
+ 14132 1
s 18483
= 18482 18484
spec 11 12603 2167
spec 18485 735 18486
refl 18461
law 18488
subst 18481 18461 18480 18487 18489
= 18477 193
* 18475 1
+ 789 527
= 18492 18493
+ 296 5
* 18495 1
+ 6841 59
= 18496 18497
all 18498
spec 80 373 2167
spec 18499 168 18500
spec 18494 375 18501
refl 18474
law 18503
subst 18491 18473 18479 18502 18504
subst 18478 18480 18461 18490 18505
s 6508
= 13243 18507
s 1455
= 1 18475
addS 373 17
law 18511
refl 18472
law 18513
subst 18510 18472 18509 18512 18514
= 296 193
+ 335 112
= 1 18517
refl 1455
law 18519
subst 18518 1455 127 2167 18520
refl 335
law 18522
subst 18516 127 1455 18521 18523
subst 16022 18509 18472 18515 18524
refl 13214
law 18526
subst 18508 335 18472 18525 18527
subst 18471 18474 18461 18506 18528
subst 18470 13214 18461 18529 18527
refl 18463
law 18531
subst 18469 18461 13214 18530 18532
+ 18443 18454
s 18534
+ 18445 18457
s 18536
= 18537 193
= 1 18465
* 18464 1
* 14133 1
* 13152 1
+ 18541 18542
= 18540 18543
+ 18414 5
* 18545 1
* 18414 1
+ 18547 59
= 18546 18548
all 18549
spec 80 12604 2167
spec 18550 735 18551
spec 18544 18434 18552
refl 18462
law 18554
subst 18539 18462 18534 18553 18555
refl 18535
law 18557
subst 18538 18534 18462 18556 18558
addS 18443 18454
law 18560
subst 18460 18535 18463 18559 18561
subst 18460 18463 18439 18533 18562
+ 18445 193
= 18452 18564
= 1 18457
= 18457 1
* 168 10784
* 375 18433
* 18568 18569
* 337 18425
* 1 18571
= 18572 18450
* 373 18424
= 1 18574
= 18574 1
* 373 273
* 335 12368
= 18578 789
refl 18577
law 18580
subst 18579 273 375 2167 18581
+ 18093 8660
+ 5445 18583
+ 5 18584
= 1 18578
= 18578 1
+ 5 5445
* 16594 18588
* 16001 16455
= 18590 1
+ 18588 18583
+ 16455 1
+ 17 17800
= 18593 18594
spec 15774 5445 15775
spec 18595 18583 18596
* 51 18588
* 112 18588
+ 18598 18599
* 51 16455
* 127 16455
+ 18601 18602
= 18603 1
+ 18588 18599
+ 16455 18602
= 18606 18593
= 18602 1
+ 8660 18093
+ 1 8706
= 17772 18610
spec 15 8660 2167
spec 18611 18093 18612
* 112 5445
+ 148 18614
* 127 5447
+ 146 18616
= 18617 1
+ 8660 18614
+ 8706 18616
= 18620 17772
= 18616 1
* 5 572
* 17 10513
= 18624 70
refl 18623
law 18626
subst 18625 572 5447 16828 18627
* 8660 17
* 8706 1
* 17 9173
= 18630 18631
spec 5471 112 5472
spec 18632 17 18633
* 148 17
* 146 112
= 18636 5479
refl 18635
law 18638
subst 18637 148 8660 17160 18639
= 1 18636
* 146 1
* 127 70
= 18642 18643
spec 9158 5 9159
spec 18644 17 18645
subst 18641 18635 18614 18646 18639
subst 18622 18635 18629 18640 18647
subst 18622 18629 18623 18634 18648
subst 18622 18623 18093 18628 18649
refl 18619
law 18651
subst 18621 18614 18093 18650 18652
+ 1 18616
= 18617 18654
refl 18615
law 18656
subst 18655 148 8660 17160 18657
subst 18618 18619 18609 18653 18658
* 127 25
+ 146 9173
= 18660 18661
* 234 8
+ 5475 9210
= 18663 18664
all 18665
spec 74 112 2167
spec 18666 5 18667
spec 18662 5445 18668
subst 18608 18615 18609 18659 18669
subst 18608 18609 18583 18613 18670
refl 18605
law 18672
subst 18607 18599 18583 18671 18673
+ 1 18602
= 18603 18675
= 18601 1
* 51 5445
+ 238 18678
+ 8026 17205
= 18680 1
+ 5 18678
+ 17 17205
= 18683 25
spec 56 5445 2167
refl 18682
law 18686
subst 18684 18678 5445 18685 18687
+ 1 17205
= 18680 18689
refl 18679
law 18691
subst 18690 238 5 9495 18692
subst 18681 18682 18588 18688 18693
spec 17225 5445 17226
subst 18677 18679 18588 18694 18695
refl 18600
law 18697
subst 18676 18598 18588 18696 18698
subst 18604 18605 18592 18674 18699
spec 17320 18588 17321
subst 18591 18600 18592 18700 18701
subst 18591 18592 18585 18597 18702
* 16594 273
* 16001 12368
= 18705 17318
= 12368 1
* 18313 5
* 16594 17
= 18709 1
+ 238 69
+ 8026 572
= 18712 1
+ 5 69
+ 17 572
= 18715 25
refl 18714
law 18717
subst 18716 69 5445 5504 18718
= 18712 18118
refl 18711
law 18721
subst 18720 238 5 9495 18722
subst 18713 18714 18588 18719 18723
= 17299 17302
spec 8090 17 8091
spec 18725 5 18726
subst 18710 18711 18588 18724 18727
= 12368 9437
= 373 1
spec 13665 51 13666
= 1 16783
= 16783 1
= 16787 193
add0 17
law 18735
refl 18335
law 18737
subst 18734 5025 17 18736 18738
addS 17 0
law 18740
subst 18733 18335 168 18739 18741
refl 18331
law 18743
subst 18732 18331 168 18742 18744
subst 18730 18331 18313 18731 18745
refl 273
law 18747
subst 18729 168 18313 18746 18748
subst 18707 18708 18588 18728 18749
refl 18704
law 18751
subst 18706 273 18588 18750 18752
* 1 12368
= 18578 18754
subst 18755 373 16594 16800 18581
subst 18587 18704 18589 18753 18756
subst 18587 18589 18585 18703 18757
subst 18586 18577 18585 18758 18581
+ 5 8660
* 18313 18760
+ 17 8706
* 16594 18762
= 18763 1
+ 5445 18093
+ 18760 18765
+ 5447 18192
+ 18762 18767
= 18768 1
+ 8660 18765
+ 5 18770
+ 8706 18767
+ 17 18772
= 18773 25
= 18772 1
+ 5445 18609
+ 8706 18192
+ 5447 18777
= 18778 17800
refl 18776
law 18780
subst 18779 18609 18583 18613 18781
+ 8706 17800
+ 5447 17772
= 18783 18784
+ 8662 8
+ 8662 1
+ 5 18787
= 18786 18788
all 18789
spec 34 8660 2167
spec 18790 5445 18791
spec 18785 18093 18792
subst 18775 18776 18584 18782 18793
refl 18771
law 18795
subst 18774 18770 18584 18794 18796
+ 18762 1
+ 17 17772
= 18798 18799
spec 15774 8660 15775
spec 18800 18765 18801
subst 18769 18771 18585 18797 18802
* 51 18760
* 17 18760
+ 18804 18805
* 51 18762
* 112 18762
+ 18807 18808
= 18809 1
+ 18760 18805
+ 18762 18808
= 18812 18798
= 18808 1
+ 69 18228
* 112 8706
+ 572 18816
= 18817 1
+ 5445 18228
+ 5447 18816
= 18820 17800
= 18816 1
* 5445 112
spec 5513 112 5514
* 572 127
= 18825 9251
refl 18238
law 18827
subst 18826 69 5445 5504 18828
= 1 18825
spec 18136 112 18137
subst 18830 18238 18228 18831 18828
subst 18822 18238 18823 18829 18832
subst 18822 18823 18093 18824 18833
refl 18819
law 18835
subst 18821 18228 18093 18834 18836
+ 1 18816
= 18817 18838
refl 18815
law 18840
subst 18839 69 5445 5504 18841
subst 18818 18819 18765 18837 18842
* 112 25
+ 572 478
= 18844 18845
spec 16653 5 16654
spec 18846 8660 18847
subst 18814 18815 18765 18843 18848
refl 18811
law 18850
subst 18813 18805 18765 18849 18851
+ 1 18808
= 18809 18853
= 18807 1
+ 238 17897
* 51 8706
+ 8026 18857
= 18858 1
+ 5 17897
+ 17 18857
= 18861 25
spec 56 8660 2167
refl 18860
law 18864
subst 18862 17897 8660 18863 18865
+ 1 18857
= 18858 18867
refl 18856
law 18869
subst 18868 238 5 9495 18870
subst 18859 18860 18760 18866 18871
spec 17225 8660 17226
subst 18855 18856 18760 18872 18873
refl 18806
law 18875
subst 18854 18804 18760 18874 18876
subst 18810 18811 18766 18852 18877
spec 18725 18760 18726
subst 18764 18806 18766 18878 18879
subst 18764 18766 18585 18803 18880
* 18313 10784
* 16594 18424
= 18883 17299
= 18424 1
* 16594 5
* 16001 17
= 18887 1
+ 238 148
+ 8026 146
= 18890 1
+ 5 148
+ 17 146
= 18893 25
refl 18892
law 18895
subst 18894 148 8660 17160 18896
+ 1 146
= 18890 18898
refl 18889
law 18900
subst 18899 238 5 9495 18901
subst 18891 18892 18760 18897 18902
spec 17320 5 17321
subst 18888 18889 18760 18903 18904
= 18424 9437
refl 10784
law 18907
subst 18906 373 16594 16800 18908
subst 18885 18886 18760 18905 18909
refl 18882
law 18911
subst 18884 10784 18760 18910 18912
* 1 18424
= 18574 18914
refl 18568
law 18916
subst 18915 168 18313 18746 18917
subst 18576 18882 18761 18913 18918
subst 18576 18761 18585 18881 18919
subst 18576 18585 18577 18759 18920
subst 18576 18577 12603 18582 18921
subst 18575 18568 12603 18922 18917
* 14132 1
= 18924 18450
= 1 18571
= 18571 1
* 375 373
* 18928 12603
* 337 335
* 18930 14132
* 1 14132
= 18931 18932
spec 6522 373 6523
refl 18929
law 18935
subst 18933 18928 12603 18934 18936
= 1 18931
* 18930 1
* 337 789
= 18939 18940
spec 6553 373 6554
spec 18941 12603 18942
subst 18938 18929 18569 18943 18936
subst 18927 18929 18398 18937 18944
refl 18569
law 18946
subst 18926 18569 18398 18945 18947
refl 18399
law 18949
subst 18925 18398 18569 18948 18950
subst 18573 12603 18568 18923 18951
* 18424 1
* 13152 18953
* 18574 5427
= 18954 18955
* 13198 59
* 786 9710
= 18957 18958
all 18959
* 8001 59
* 1376 70
= 18961 18962
all 18963
all 18964
spec 578 168 2167
spec 18965 375 18966
spec 18960 10784 18967
spec 18956 18433 18968
subst 18567 18570 18399 18952 18969
refl 18454
law 18971
subst 18566 18454 18399 18970 18972
refl 18448
law 18974
subst 18565 18399 18454 18973 18975
subst 18453 18456 18439 18563 18976
+ 18445 1
= 18446 18978
refl 18444
law 18980
subst 18979 18397 18400 2167 18981
subst 18447 18448 18439 18977 18982
+ 18426 1
* 14133 18984
+ 18445 18541
= 18985 18986
* 18414 8
+ 18415 18547
= 18988 18989
all 18990
spec 74 12604 2167
spec 18991 18434 18992
spec 18987 1 18993
subst 18442 18444 18439 18983 18994
mp 18440 18441 18995
intro 18996
mp 18432 18436 18997
intro 18998
mp 18423 2167 18999
intro 19000
gen 19001
mp 18403 18412 19002
intro 19003
dne 19004
mp 18396 2167 19005
intro 19006
gen 19007
mp 18296 18387 19008
intro 19009
dne 19010
mp 18293 2167 19011
intro 19012
gen 19013
mp 601 2167 19014
intro 19015
dne 19016
intro 19017
intro 19018
intro 19019
intro 19020
gen 19021
gen 19022
gen 19023
gen 19024
mp 624 18283 19025
intro 19026
* 10513 69
= 19028 1
* 112 83
* 112 69
* 127 19031
= 19032 1
* 112 9393
* 146 148
= 1 19035
spec 18644 70 18645
refl 574
law 19038
subst 19036 574 19034 19037 19039
= 19032 9173
= 19031 1
* 17 148
= 1 19043
= 19043 1
= 19043 70
refl 9393
law 19047
subst 19046 70 9437 17849 19048
subst 19045 18226 18089 18247 19049
subst 19044 9393 18089 19050 19048
* 17 64
= 18614 1
* 1 69
= 18623 59
refl 19054
law 19056
subst 19055 69 5445 5504 19057
* 9437 5
spec 17843 5 17844
* 70 5
= 18635 9437
refl 19061
law 19063
subst 19062 70 9437 17849 19064
= 1 18635
spec 5470 5 17854
subst 19066 19061 19052 19067 19064
subst 19053 19061 19059 19065 19068
subst 19053 19059 19054 19060 19069
subst 19053 19054 18089 19058 19070
= 19031 478
refl 83
law 19073
subst 19072 59 64 9440 19074
subst 19042 19052 18089 19071 19075
subst 19042 18089 9393 19051 19076
refl 19030
law 19078
subst 19041 83 9393 19077 19079
subst 19033 19034 574 19040 19080
spec 17136 59 17137
subst 19029 19030 574 19081 19082
gen 19083
gen 19084
gen 19085
gen 19086
mp 579 19027 19087
intro 19088
spec 561 1 2167
mp 469 19090 2167
* 17 17738
s 19092
= 1403 19093
imp 19094 89
all 19095
imp 19096 89
s 59
* 6 19098
= 19099 565
spec 19095 19098 2167
s 64
* 193 19102
* 1 1
* 1 19104
s 19105
= 19103 19106
subst 4595 5 193 2167 4825
* 6 5
s 19109
* 12840 19110
= 19111 1
+ 19104 19105
+ 19104 19113
+ 19104 19114
+ 1 19115
+ 1 19116
+ 1 19117
+ 51 19118
+ 51 19119
* 193 193
* 193 19121
s 19122
* 6 6
* 6 19124
s 19125
= 1 19126
= 19126 1
+ 19119 51
+ 563 564
+ 563 19130
+ 563 19131
+ 5 19132
+ 5 19133
+ 5 19134
+ 51 19135
+ 19136 51
= 19137 1
+ 19118 51
+ 51 19139
+ 19135 51
+ 51 19141
= 19142 456
= 19141 1
+ 51 19117
+ 1 19145
spec 17255 19117 17257
+ 19117 51
+ 1 19148
+ 19134 51
+ 5 19150
= 19151 8
= 19150 1
+ 51 19116
+ 1 19154
spec 17255 19116 17257
+ 19116 51
+ 1 19157
+ 19133 51
+ 5 19159
= 19160 8
= 19159 1
+ 51 19115
+ 1 19163
spec 17255 19115 17257
+ 19115 51
+ 1 19166
+ 19132 51
+ 5 19168
= 19169 8
= 19168 1
+ 51 19114
+ 19104 19172
+ 563 456
+ 563 1
+ 51 19175
= 19174 19176
+ 17738 8
+ 17738 1
+ 5 19179
= 19178 19180
all 19181
spec 34 19104 2167
spec 19182 51 19183
spec 19177 19114 19184
+ 19114 51
+ 19104 19186
+ 19131 51
+ 563 19188
= 19189 19175
= 19188 1
+ 51 19113
+ 19104 19192
spec 19177 19113 19184
+ 19113 51
+ 19104 19195
+ 19130 51
+ 563 19197
= 19198 19175
= 19197 1
+ 51 19105
+ 19104 19201
spec 19177 19105 19184
+ 19105 51
+ 19104 19204
+ 564 51
+ 563 19206
= 19207 19175
+ 564 1
+ 1 564
= 19209 19210
spec 15 19105 2167
spec 19211 51 19212
refl 19205
law 19214
subst 19208 19204 19201 19213 19215
+ 19130 1
+ 563 19209
= 19217 19218
+ 17738 5
+ 19220 1
= 19221 19178
all 19222
spec 23 19104 2167
spec 19223 19105 19224
spec 19219 51 19225
subst 19200 19205 19202 19216 19226
subst 19200 19202 19192 19203 19227
refl 19196
law 19229
subst 19199 19195 19192 19228 19230
+ 19131 1
+ 563 19217
= 19232 19233
spec 19223 19113 19224
spec 19234 51 19235
subst 19191 19196 19193 19231 19236
subst 19191 19193 19172 19194 19237
refl 19187
law 19239
subst 19190 19186 19172 19238 19240
+ 19132 1
+ 563 19232
= 19242 19243
spec 19223 19114 19224
spec 19244 51 19245
subst 19171 19187 19173 19241 19246
subst 19171 19173 19163 19185 19247
refl 19167
law 19249
subst 19170 19166 19163 19248 19250
+ 19133 1
+ 5 19242
= 19252 19253
spec 22 19115 15815
spec 19254 51 19255
subst 19162 19167 19164 19251 19256
subst 19162 19164 19154 19165 19257
refl 19158
law 19259
subst 19161 19157 19154 19258 19260
+ 19134 1
+ 5 19252
= 19262 19263
spec 22 19116 15815
spec 19264 51 19265
subst 19153 19158 19155 19261 19266
subst 19153 19155 19145 19156 19267
refl 19149
law 19269
subst 19152 19148 19145 19268 19270
+ 19135 1
+ 5 19262
= 19272 19273
spec 22 19117 15815
spec 19274 51 19275
subst 19144 19149 19146 19271 19276
subst 19144 19146 19119 19147 19277
refl 19140
law 19279
subst 19143 19139 19119 19278 19280
+ 19136 1
+ 51 19272
= 19282 19283
spec 7728 19118 7729
spec 19284 51 19285
subst 19138 19140 19120 19281 19286
s 19119
= 1 19137
+ 19119 0
s 19290
+ 19136 0
s 19292
= 19293 193
add0 19119
law 19295
refl 19291
law 19297
subst 19294 19290 19119 19296 19298
addS 19119 0
law 19300
subst 19138 19291 19288 19299 19301
refl 19129
law 19303
subst 19289 19129 19288 19302 19304
= 19126 193
= 19125 1
+ 1 19104
+ 1 19308
+ 51 19309
* 456 19310
+ 5 563
+ 5 19312
+ 51 19313
* 7724 19314
= 19315 1
+ 1 19114
+ 19310 19317
+ 5 19131
+ 19314 19319
= 19320 1
+ 19309 19317
+ 51 19322
+ 19313 19319
+ 51 19324
= 19325 456
= 19324 1
+ 19308 19317
+ 1 19328
+ 19312 19319
+ 5 19330
= 19331 8
= 19330 1
+ 19104 19317
+ 1 19334
+ 563 19319
+ 5 19336
= 19337 8
+ 563 8
+ 5 19175
= 19339 19340
spec 19182 1 19183
spec 19341 19114 19342
refl 19335
law 19344
subst 19338 19334 19116 19343 19345
+ 19312 1
= 19347 19340
spec 22 19104 15815
spec 19348 19317 19349
subst 19333 19335 19117 19346 19350
refl 19329
law 19352
subst 19332 19328 19117 19351 19353
+ 19313 1
+ 5 19347
= 19355 19356
spec 22 19308 15815
spec 19357 19317 19358
subst 19327 19329 19118 19354 19359
refl 19323
law 19361
subst 19326 19322 19118 19360 19362
+ 19314 1
+ 51 19355
= 19364 19365
spec 7728 19309 7729
spec 19366 19317 19367
subst 19321 19323 19119 19363 19368
* 51 19310
* 1 19310
+ 19370 19371
* 51 19314
* 5 19314
+ 19373 19374
= 19375 1
+ 19310 19371
+ 19314 19374
= 19378 19364
= 19374 1
* 1 19309
+ 52 19381
* 5 19313
+ 5278 19383
= 19384 1
+ 1 19381
+ 5 19383
= 19387 8
= 19383 1
* 1 19308
+ 19104 19390
* 5 19312
+ 563 19392
= 19393 19175
* 5 8
+ 563 59
= 19395 19396
spec 73 1 15914
spec 19397 19104 19398
refl 19391
law 19400
subst 19394 19390 19113 19399 19401
spec 19397 19308 19398
subst 19389 19391 19114 19402 19403
refl 19386
law 19405
subst 19388 19381 19114 19404 19406
+ 1 19383
= 19384 19408
refl 19382
law 19410
subst 19409 52 1 5281 19411
subst 19385 19386 19317 19407 19412
spec 15928 19309 15929
subst 19380 19382 19317 19413 19414
refl 19377
law 19416
subst 19379 19371 19317 19415 19417
+ 1 19374
= 19375 19419
= 19373 1
* 51 19309
+ 17894 19422
* 51 19313
+ 17894 19424
= 19425 1
+ 51 19422
+ 51 19424
= 19428 456
= 19424 1
* 51 19308
+ 55 19431
* 51 19312
+ 238 19433
= 19434 1
+ 1 19431
+ 5 19433
= 19437 8
= 19433 1
* 51 19104
+ 55 19440
* 51 563
+ 238 19442
= 19443 1
+ 1 19440
+ 5 19442
= 19446 8
spec 56 19104 2167
refl 19445
law 19449
subst 19447 19440 19104 19448 19450
+ 1 19442
= 19443 19452
refl 19441
law 19454
subst 19453 55 1 9876 19455
subst 19444 19445 19308 19451 19456
spec 9328 1 9329
spec 9327 19104 19458
subst 19439 19441 19308 19457 19459
refl 19436
law 19461
subst 19438 19431 19308 19460 19462
+ 1 19433
= 19434 19464
refl 19432
law 19466
subst 19465 55 1 9876 19467
subst 19435 19436 19309 19463 19468
spec 9327 19308 19458
subst 19430 19432 19309 19469 19470
refl 19427
law 19472
subst 19429 19422 19309 19471 19473
+ 1 19424
= 19425 19475
refl 19423
law 19477
subst 19476 17894 51 17909 19478
subst 19426 19427 19310 19474 19479
spec 17916 19309 17917
subst 19421 19423 19310 19480 19481
refl 19372
law 19483
subst 19420 19370 19310 19482 19484
subst 19376 19377 19318 19418 19485
spec 8090 1 8091
spec 8089 19310 19487
subst 19316 19372 19318 19486 19488
subst 19316 19318 19119 19369 19489
* 456 19121
* 7724 19124
= 19492 8087
= 19124 1
* 456 456
* 7724 7724
= 19496 1
+ 456 19308
spec 7727 19308 18353
* 1 456
+ 17914 19500
* 51 7724
* 5 7724
+ 19502 19503
= 19504 1
+ 456 19500
+ 7724 19503
= 19507 7725
= 19503 1
+ 52 19104
+ 5278 563
+ 1 563
= 19511 19512
refl 19510
law 19514
subst 19513 52 1 5281 19515
spec 15928 1 15929
subst 19509 19510 19308 19516 19517
refl 19506
law 19519
subst 19508 19500 19308 19518 19520
+ 1 19503
= 19504 19522
= 19502 1
+ 17894 238
= 19525 1
+ 51 55
+ 51 238
= 19528 456
refl 19527
law 19530
subst 19529 55 1 9876 19531
+ 1 238
= 19525 19533
refl 17915
law 19535
subst 19534 17894 51 17909 19536
subst 19526 19527 456 19532 19537
spec 17916 1 17917
subst 19524 17915 456 19538 19539
refl 19501
law 19541
subst 19523 17914 456 19540 19542
subst 19505 19506 19498 19521 19543
spec 8089 456 19487
subst 19497 19501 19498 19544 19545
subst 19497 19498 19310 19499 19546
* 456 193
* 7724 6
= 19549 8087
refl 19548
law 19551
subst 19550 193 456 18376 19552
* 1 6
= 19124 19554
refl 19121
law 19556
subst 19555 193 456 18376 19557
subst 19494 19548 19495 19553 19558
subst 19494 19495 19310 19547 19559
refl 19491
law 19561
subst 19493 19121 19310 19560 19562
* 1 19124
= 19125 19564
refl 19122
law 19566
subst 19565 193 456 18376 19567
subst 19307 19491 19311 19563 19568
subst 19307 19311 19119 19490 19569
refl 19123
law 19571
subst 19306 19122 19119 19570 19572
subst 19128 19288 19129 19305 19573
subst 19128 19129 19120 19287 19574
subst 19127 19123 19120 19575 19572
+ 51 456
+ 51 19308
* 19577 19578
+ 51 7724
+ 51 19312
* 19580 19581
= 19582 1
+ 1 19317
+ 51 19584
+ 19578 19585
+ 5 19319
+ 51 19587
+ 19581 19588
= 19589 1
+ 19308 19585
+ 51 19591
+ 19312 19588
+ 51 19593
= 19594 456
= 19593 1
+ 19104 19585
+ 1 19597
+ 563 19588
+ 5 19599
= 19600 8
= 19599 1
+ 19104 19584
+ 51 19603
+ 563 19587
+ 51 19605
= 19606 456
= 19605 1
spec 19341 19317 19342
subst 19608 19335 19117 19346 19609
refl 19604
law 19611
subst 19607 19603 19117 19610 19612
spec 19177 19584 19184
subst 19602 19604 19145 19613 19614
refl 19598
law 19616
subst 19601 19597 19145 19615 19617
spec 19348 19585 19349
subst 19596 19598 19146 19618 19619
subst 19596 19146 19119 19147 19620
refl 19592
law 19622
subst 19595 19591 19119 19621 19623
+ 19581 1
+ 51 19347
= 19625 19626
spec 7728 19308 7729
spec 19627 19585 19628
subst 19590 19592 19120 19624 19629
* 51 19578
* 456 19578
+ 19631 19632
* 51 19581
* 7724 19581
+ 19634 19635
= 19636 1
+ 19578 19632
+ 19581 19635
= 19639 19625
= 19635 1
+ 1 19113
+ 19578 19642
+ 5 19130
+ 19581 19644
= 19645 1
+ 19308 19642
+ 51 19647
+ 19312 19644
+ 51 19649
= 19650 456
= 19649 1
+ 19104 19642
+ 1 19653
+ 563 19644
+ 5 19655
= 19656 8
spec 19341 19113 19342
refl 19654
law 19659
subst 19657 19653 19317 19658 19660
spec 19348 19642 19349
subst 19652 19654 19584 19661 19662
refl 19648
law 19664
subst 19651 19647 19584 19663 19665
spec 19627 19642 19628
subst 19646 19648 19585 19666 19667
* 1 19578
+ 19631 19669
* 5 19581
+ 19634 19671
= 19672 1
+ 19578 19669
+ 19581 19671
= 19675 19625
= 19671 1
+ 52 19390
+ 5278 19392
= 19679 1
+ 1 19390
+ 5 19392
= 19682 8
refl 19681
law 19684
subst 19683 19390 19113 19399 19685
+ 1 19392
= 19679 19687
refl 19678
law 19689
subst 19688 52 1 5281 19690
subst 19680 19681 19642 19686 19691
spec 15928 19308 15929
subst 19677 19678 19642 19692 19693
refl 19674
law 19695
subst 19676 19669 19642 19694 19696
+ 1 19671
= 19672 19698
= 19634 1
+ 17894 19431
+ 17894 19433
= 19702 1
+ 51 19431
+ 51 19433
= 19705 456
refl 19704
law 19707
subst 19706 19431 19308 19460 19708
= 19702 19464
refl 19701
law 19711
subst 19710 17894 51 17909 19712
subst 19703 19704 19578 19709 19713
spec 17916 19308 17917
subst 19700 19701 19578 19714 19715
refl 19670
law 19717
subst 19699 19631 19578 19716 19718
subst 19673 19674 19643 19697 19719
spec 8089 19578 19487
subst 19641 19670 19643 19720 19721
subst 19641 19643 19585 19668 19722
refl 19638
law 19724
subst 19640 19632 19585 19723 19725
+ 1 19635
= 19636 19727
refl 19633
law 19729
subst 19728 19631 19578 19716 19730
subst 19637 19638 19586 19726 19731
* 19580 1
+ 55 8087
= 19733 19734
spec 8090 456 8091
spec 19735 19578 19736
subst 19583 19633 19586 19732 19737
subst 19583 19586 19120 19630 19738
* 193 1
s 19740
* 19577 19741
* 19580 19110
= 19743 19733
= 19110 1
+ 19308 51
+ 19312 51
= 19747 1
+ 51 19104
+ 1 19749
spec 17255 19104 17257
+ 19104 51
+ 1 19752
+ 563 51
+ 5 19754
= 19755 8
= 19175 19512
spec 15 19104 2167
spec 19757 51 19758
refl 19753
law 19760
subst 19756 19752 19749 19759 19761
spec 19348 51 19349
subst 19748 19753 19750 19762 19763
subst 19748 19750 19578 19751 19764
s 19308
= 1 19747
+ 19308 0
s 19768
+ 19312 0
s 19770
= 19771 193
add0 19308
law 19773
refl 19769
law 19775
subst 19772 19768 19308 19774 19776
addS 19308 0
law 19778
subst 19748 19769 19766 19777 19779
refl 19746
law 19781
subst 19767 19746 19766 19780 19782
= 19110 193
= 19109 1
* 456 1
* 7724 5
= 19787 1
+ 55 19104
+ 238 563
= 19790 19512
refl 19789
law 19792
subst 19791 55 1 9876 19793
spec 8089 1 19487
subst 19788 19789 19308 19794 19795
= 19109 64
refl 19740
law 19798
subst 19797 193 456 18376 19799
subst 19785 19786 19308 19796 19800
refl 19741
law 19802
subst 19784 19740 19308 19801 19803
subst 19745 19766 19746 19783 19804
subst 19745 19746 19578 19765 19805
refl 19742
law 19807
subst 19744 19741 19578 19806 19808
* 1 19110
= 19111 19810
s 193
= 12840 1
+ 456 51
+ 7724 51
= 19815 1
+ 51 18357
+ 51 18329
= 19818 456
refl 19817
law 19820
subst 19819 18357 456 18359 19821
spec 7727 51 18353
subst 19816 19817 19577 19822 19823
s 456
= 1 19815
+ 456 0
s 19827
+ 7724 0
s 19829
= 19830 193
add0 456
law 19832
refl 19828
law 19834
subst 19831 19827 456 19833 19835
addS 456 0
law 19837
subst 19816 19828 19825 19836 19838
refl 19814
law 19840
subst 19826 19814 19825 19839 19841
= 12840 193
refl 19812
law 19844
subst 19843 193 456 18376 19845
subst 19813 19825 19814 19842 19846
subst 19813 19814 19577 19824 19847
* 19812 19741
refl 19849
law 19850
subst 19811 19812 19577 19848 19851
subst 19112 19742 19579 19809 19852
subst 19112 19579 19120 19739 19853
subst 19112 19120 19123 19576 19854
subst 19107 193 5 19108 19855
mp 19100 19101 19856
intro 19857
mp 19097 2167 19858
intro 19859
gen 19860
mp 196 19091 19861
intro 19862
dne 19863
intro 19864
gen 19865
mp 571 19089 19866
intro 19867
spec 5336 1 5337
mp 469 19869 2167
mp 2785 19870 3053
intro 19871
mp 192 3065 19872
intro 19873
gen 19874
mp 562 19868 19875
intro 19876
imp 549 89
all 19878
= 14519 17
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
imp 834 19884
imp 19885 89
imp 19886 89
all 19887
imp 19888 89
* 193 5
spec 539 19890 2167
spec 19889 17 19891
imp 842 89
all 19893
imp 19894 89
spec 19893 1 2167
imp 14526 842
* 604 1
+ 19898 5
= 19899 375
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
imp 12333 19904
imp 19905 89
imp 19906 12342
all 19907
= 542 337
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
imp 263 19913
imp 19914 89
= 337 265
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
imp 263 19920
imp 19921 89
imp 19915 19922
all 19923
all 19924
spec 553 112 2167
spec 19925 17 19926
spec 19908 5 19927
spec 19897 1 19928
mp 549 19929 2167
mp 272 19896 19930
intro 19931
mp 19895 2167 19932
intro 19933
gen 19934
mp 19879 19892 19935
intro 19936
dne 19937
gen 19938
gen 19939
gen 19940
mp 560 19877 19941
intro 19942
mp 548 2167 14665
intro 19944
dne 19945
mp 263 2167 19946
mp 546 2167 2167
intro 19948
intro 19949
mp 548 2167 19950
intro 19951
dne 19952
spec 687 1 2167
= 1 14678
subst 19955 542 127 2167 14686
subst 10747 542 265 14687 19956
mp 266 19954 19957
intro 19958
mp 689 2167 19959
intro 19960
gen 19961
mp 545 19953 19962
intro 19963
dne 19964
mp 269 19947 19965
intro 19966
intro 19967
gen 19968
gen 19969
gen 19970
gen 19971
mp 554 19943 19972
intro 19973
= 528 168
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
imp 526 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 538 19984
all 19985
= 7 168
imp 19987 89
all 19988
imp 19989 89
+ 1403 5
= 19991 0
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 19990 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
ind 538
+ 58 0
= 20003 0
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
imp 460 20008
imp 20009 89
spec 19999 0 2167
mp 460 2167 18298
* 193 0
+ 20013 0
= 20014 0
spec 20005 0 2167
* 6 0
+ 20017 0
= 20018 1
mul0 193
law 20020
add0 20013
law 20022
subst 20019 20013 0 20021 20023
mp 20015 20016 20024
intro 20025
mp 20007 20012 20026
intro 20027
mp 20010 20011 20028
intro 20029
mp 20001 20002 20030
+ 789 5
= 20032 373
imp 20033 89
all 20034
imp 20035 89
imp 20036 89
imp 4839 20037
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
mp 532 2167 2167
intro 20043
intro 20044
mp 534 2167 20045
intro 20046
dne 20047
+ 6841 5
= 20049 335
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
imp 17498 20054
imp 20055 89
imp 20056 89
all 20057
imp 20058 89
= 6 373
imp 20060 89
= 3830 335
imp 20062 89
all 20063
imp 20064 89
+ 789 168
= 20066 373
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 20065 20071
imp 20072 89
spec 20057 6 2167
imp 18328 89
imp 20075 3900
imp 11375 20076
spec 210 6 2167
spec 20077 373 20078
mp 13867 20079 2167
mp 20061 20080 2167
mp 20065 2167 20081
+ 527 6
= 20083 168
spec 20068 1 2167
+ 786 168
= 20086 1
s 528
s 14708
= 20089 193
refl 20088
law 20091
subst 20090 528 17 2167 20092
addS 527 5
law 20094
subst 20087 20088 168 20093 20095
mp 20084 20085 20096
intro 20097
mp 20070 20082 20098
intro 20099
mp 20073 20074 20100
intro 20101
mp 20059 2167 20102
intro 20103
+ 789 0
= 20105 373
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
imp 6703 20110
imp 20111 89
spec 20057 0 2167
spec 460 112 2167
mp 6703 2167 20114
* 373 193
+ 20116 0
= 20117 168
spec 20107 193 2167
+ 15111 0
= 20120 1
+ 527 373
= 14956 1
+ 64 1
+ 64 168
= 20124 20125
= 1 335
= 1 168
refl 6
law 20129
subst 20128 6 373 2167 20130
refl 373
law 20132
subst 20127 373 6 20131 20133
+ 58 6
refl 20135
law 20136
subst 20126 6 373 20134 20137
subst 20123 20083 168 20096 20138
mulS 373 1
law 20140
add0 20116
law 20142
subst 20121 20116 20122 20141 20143
subst 20121 20122 168 20139 20144
mp 20118 20119 20145
intro 20146
mp 20109 20115 20147
intro 20148
mp 20112 20113 20149
intro 20150
mp 20059 2167 20151
intro 20152
mp 20061 20104 20153
intro 20154
dne 20155
mp 20059 2167 20156
intro 20157
gen 20158
mp 531 20048 20159
intro 20160
dne 20161
intro 20162
mp 534 2167 14847
intro 20164
dne 20165
mp 526 20163 20166
mp 20042 2167 20167
intro 20168
gen 20169
mp 537 2167 20170
intro 20171
dne 20172
intro 20173
gen 20174
mp 19986 20031 20175
gen 20176
mp 540 19974 20177
intro 20178
imp 3905 508
imp 469 20180
all 20181
imp 20182 512
imp 20183 89
imp 20184 89
imp 469 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 520 20190
all 20191
imp 2986 508
imp 469 20193
all 20194
imp 20195 200
imp 20196 89
imp 20197 89
imp 469 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
ind 520
= 59 168
imp 20205 89
all 20206
imp 20207 89
imp 2986 20208
imp 469 20209
all 20210
imp 102 89
imp 20211 20212
imp 20213 89
imp 20214 89
imp 460 20215
imp 20216 89
spec 20201 193 2167
= 456 0
imp 20219 89
all 20220
imp 20221 89
spec 181 0 2167
imp 108 469
imp 465 20224
all 20225
spec 125 51 2167
spec 20226 1 20227
spec 20225 0 20228
mp 469 20229 2167
mp 2986 20230 2167
mp 20222 20223 20231
intro 20232
dne 20233
intro 20234
intro 20235
gen 20236
mp 20211 2167 20237
mp 102 20238 14501
intro 20239
mp 20214 20012 20240
intro 20241
mp 20217 20218 20242
intro 20243
mp 20203 20204 20244
= 8 335
imp 20246 89
all 20247
imp 20248 89
imp 20249 508
imp 469 20250
all 20251
imp 853 89
imp 20252 20253
imp 20254 89
imp 20255 89
imp 469 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
* 5 168
= 456 20262
imp 20263 89
all 20264
imp 20265 89
* 17 373
= 59 20267
imp 20268 89
all 20269
imp 20270 89
imp 3905 20271
imp 469 20272
all 20273
= 113 20262
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
imp 20274 20279
imp 20280 89
imp 20281 89
imp 20266 20282
imp 20283 89
spec 20259 19554 2167
= 456 168
imp 20286 89
all 20287
imp 20288 89
spec 476 1 2167
spec 475 6 20290
mp 469 20291 2167
spec 460 5 2167
mp 20289 20292 20293
mp 20266 2167 20294
imp 20128 89
= 70 112
imp 20297 89
all 20298
imp 20299 89
= 70 148
imp 20301 89
all 20302
imp 20303 89
imp 20300 20304
spec 489 1 2167
spec 488 5 20306
spec 20305 168 20307
imp 587 639
imp 469 20309
spec 20310 1 2167
mp 469 20311 2167
spec 491 17 17620
spec 209 168 15199
mp 3905 20314 2167
mp 20296 20315 2167
mp 526 20313 20316
mp 504 20312 20317
mp 508 20308 20318
mp 20271 2167 20319
intro 20320
= 64 20262
spec 20269 5 2167
= 9437 20267
subst 3052 1 168 2167 2838
* 1 373
= 527 20326
spec 66 168 2167
spec 20327 5 20328
subst 20324 168 1 20325 20329
mp 20322 20323 20330
intro 20331
mp 20271 2167 20332
intro 20333
mp 20296 20321 20334
intro 20335
dne 20336
intro 20337
intro 20338
gen 20339
mp 20274 2167 20340
= 8 20262
imp 20342 89
all 20343
imp 20344 89
spec 13657 1 13658
spec 15354 19554 20346
mp 121 20347 2167
spec 499 1 2167
spec 498 6 20349
mp 20289 20350 20293
mp 20345 20348 20351
mp 20278 20341 20352
intro 20353
mp 20281 20295 20354
intro 20355
mp 20284 20285 20356
intro 20357
intro 20358
mp 121 2167 2167
intro 20360
intro 20361
mp 513 2167 20362
intro 20363
dne 20364
mp 121 20359 20365
intro 20366
mp 511 2167 2167
intro 20368
intro 20369
mp 513 2167 20370
intro 20371
dne 20372
mp 511 20367 20373
intro 20374
mp 514 2167 2167
intro 20376
intro 20377
mp 516 2167 20378
intro 20379
dne 20380
mp 514 20375 20381
intro 20382
mp 516 2167 13828
intro 20384
dne 20385
mp 469 20383 20386
intro 20387
mp 517 20388 2167
mp 20261 2167 20389
intro 20390
gen 20391
mp 519 2167 20392
intro 20393
dne 20394
intro 20395
gen 20396
mp 20192 20245 20397
gen 20398
mp 522 20179 20399
intro 20400
+ 15868 1
= 20402 69
imp 20403 89
all 20404
imp 20405 89
= 25 15868
imp 20407 89
all 20408
imp 20409 89
= 113 16639
imp 20411 89
all 20412
imp 20413 89
+ 16639 1
= 20415 5
imp 20416 89
all 20417
imp 20418 89
imp 20419 121
imp 20414 20420
spec 15355 5278 15356
spec 20421 59 20422
= 5 5278
spec 15206 5278 15207
= 1 15868
refl 5278
law 20427
subst 20426 5278 5 15886 20428
mp 20424 20425 20429
mp 20410 20423 20430
= 20415 148
imp 20432 89
all 20433
imp 20434 89
imp 469 20435
imp 4604 20436
= 147 16650
imp 20438 89
all 20439
imp 20440 89
imp 108 20441
imp 4660 20442
all 20443
= 2547 112
imp 20445 89
all 20446
imp 20447 89
+ 5450 1
= 20449 148
imp 20450 89
all 20451
imp 20452 89
imp 108 20453
imp 20448 20454
all 20455
all 20456
spec 157 5 2167
spec 20457 5 20458
spec 20444 51 20459
spec 20437 1 20460
mp 4995 20461 13861
mp 469 20462 2167
mp 20406 20431 20463
intro 20464
gen 20465
gen 20466
mp 500 20401 20467
intro 20468
+ 18331 1
= 20470 18329
imp 20471 89
all 20472
imp 20473 89
= 8162 18
imp 20475 89
all 20476
imp 20477 89
imp 20478 15352
all 20479
spec 166 5 2167
spec 20480 1 20481
spec 164 51 20482
= 169 18329
imp 20484 89
all 20485
imp 20486 89
= 20470 168
imp 20488 89
all 20489
imp 20490 89
+ 16783 1
= 20492 373
imp 20493 89
all 20494
imp 20495 89
= 20492 5
imp 20497 89
all 20498
imp 20499 89
imp 11375 20500
imp 20496 20501
+ 16023 1
= 20503 17
imp 20504 89
all 20505
imp 20506 89
= 20503 5
imp 20508 89
all 20509
imp 20510 89
imp 108 20511
imp 20507 20512
all 20513
spec 125 18329 2167
spec 20514 6 20515
spec 20502 18357 20516
= 18329 6
imp 18333 20500
spec 110 18329 2167
spec 20519 6 20520
subst 20128 6 7724 18346 20130
subst 18333 7724 6 20522 18330
mp 20518 20521 20523
mp 20491 20517 20524
= 7 18329
imp 20526 89
all 20527
imp 20528 89
= 374 168
imp 20530 89
all 20531
imp 20532 89
imp 186 11375
imp 20533 20534
spec 11380 193 11381
spec 20535 18357 20536
mp 173 20537 2167
= 193 18357
imp 18356 186
spec 110 193 2167
spec 20540 18357 20541
subst 18360 18357 456 18359 18374
subst 18356 456 18357 20543 18376
mp 20539 20542 20544
mp 20529 20538 20545
mp 20487 20525 20546
mp 20474 20483 20547
intro 20548
gen 20549
gen 20550
mp 493 20469 20551
intro 20552
= 9173 572
imp 20554 89
all 20555
imp 20556 89
* 112 64
= 20558 69
spec 20555 64 2167
* 127 5445
= 20561 1
* 478 5
* 16650 17
= 20564 9437
refl 20563
law 20566
subst 20565 478 17 2167 20567
= 1 20564
spec 9158 1 9159
spec 16685 5 20570
subst 20569 20563 20558 20571 20567
subst 20562 20563 69 20568 20572
mp 20559 20560 20573
intro 20574
mp 20557 2167 20575
intro 20576
gen 20577
mp 481 2167 20578
intro 20579
dne 20580
intro 20581
gen 20582
gen 20583
gen 20584
mp 490 20553 20585
intro 20586
+ 17894 1
= 20588 69
imp 20589 89
all 20590
imp 20591 89
= 456 17894
imp 20593 89
all 20594
imp 20595 89
= 20588 5
imp 20597 89
all 20598
imp 20599 89
imp 20600 469
imp 20596 20601
spec 20226 17894 20227
spec 20602 59 20603
= 51 17894
= 51 1
imp 20606 469
spec 110 51 2167
spec 20607 17894 20608
= 1 17894
refl 17894
law 20611
subst 20610 17894 51 17909 20612
mp 20605 20609 20613
mp 20596 20604 20614
= 20588 148
imp 20616 89
all 20617
imp 20618 89
imp 469 20619
imp 716 20620
= 15412 16650
imp 20622 89
all 20623
imp 20624 89
imp 108 20625
imp 583 20626
all 20627
spec 15427 5 15428
spec 20628 51 20629
spec 20621 1 20630
mp 465 20631 2167
mp 469 20632 2167
mp 20592 20615 20633
intro 20634
intro 20635
gen 20636
gen 20637
mp 477 20587 20638
intro 20639
imp 97 460
spec 175 0 2167
spec 20641 1 20642
mp 97 20643 3018
gen 20644
mp 461 20640 20645
intro 20646
= 51 245
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
imp 243 20652
imp 20653 89
= 51 265
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
imp 263 20659
imp 20660 89
= 51 284
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 282 20666
imp 20667 89
imp 20661 20668
imp 440 20669
all 20670
all 20671
imp 20654 89
imp 20672 20673
imp 20674 89
imp 20675 89
imp 20654 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
spec 453 51 2167
s 17894
= 237 20683
imp 20684 89
all 20685
imp 20686 89
* 1 20683
+ 20688 51
= 51 20689
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
imp 20687 20694
imp 20695 89
* 168 51
s 20697
= 7 20698
imp 20699 89
all 20700
imp 20701 89
* 1 20698
+ 20703 5
= 51 20704
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
imp 20702 20709
imp 20710 89
* 276 51
s 20712
= 275 20713
imp 20714 89
all 20715
imp 20716 89
* 1 20713
+ 20718 273
= 51 20719
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 20717 20724
imp 20725 89
imp 20711 20726
imp 440 20727
all 20728
all 20729
imp 20696 89
imp 20730 20731
imp 20732 89
imp 20733 89
imp 20696 20734
imp 20735 89
spec 20679 51 2167
+ 236 0
= 20738 20683
spec 20685 0 2167
= 20738 1
+ 51 51
= 1 20683
= 20683 1
= 1 20742
= 20742 1
+ 51 0
s 20747
= 20748 193
refl 20748
law 20750
subst 20749 20747 51 4847 20751
addS 51 0
law 20753
subst 20746 20748 236 20752 20754
refl 20742
law 20756
subst 20745 20742 236 20755 20757
= 20683 193
refl 20683
law 20760
subst 20759 17894 51 17909 20761
subst 20744 236 20742 20758 20762
subst 20743 20683 20742 20763 20761
+ 20742 0
add0 20742
law 20766
= 20738 18362
refl 20738
law 20769
subst 20768 236 20742 20758 20770
subst 20741 20765 20742 20767 20771
subst 20741 20742 20683 20764 20772
mp 20739 20740 20773
intro 20774
mp 20687 2167 20775
* 0 20683
+ 20777 51
= 51 20778
spec 20691 0 2167
= 1 20778
= 20778 1
+ 0 51
spec 3 51 2167
= 20778 18357
= 20777 1
* 0 20742
spec 49 20742 2167
= 20777 48
refl 20777
law 20790
subst 20789 20683 20742 20763 20791
subst 20786 20787 0 20788 20792
refl 20778
law 20794
subst 20785 20777 0 20793 20795
subst 20782 20783 51 20784 20796
subst 20781 20778 51 20797 20795
mp 20779 20780 20798
intro 20799
mp 20693 20776 20800
intro 20801
mp 20696 2167 20802
mp 20730 2167 13911
mp 20696 20804 20802
intro 20805
mp 20733 20803 20806
intro 20807
mp 20736 20737 20808
intro 20809
mp 20681 20682 20810
intro 20811
mp 455 20647 20812
intro 20813
mp 232 2167 2815
spec 11380 1 11381
spec 17392 5 20816
mp 186 20817 2167
mp 204 20818 2167
mp 4990 13897 20819
intro 20820
dne 20821
intro 20822
mp 430 20815 20823
intro 20824
intro 20825
gen 20826
gen 20827
mp 436 20814 20828
intro 20829
imp 117 89
= 221 220
* 112 193
= 220 20833
imp 20834 3946
imp 1770 20835
= 20833 221
= 112 5
imp 20837 20838
imp 15352 20839
all 20840
spec 226 5 2167
spec 20841 17 20842
spec 20836 1 20843
imp 20253 587
spec 206 17 2167
spec 20845 5 20846
mp 20831 20847 2167
mp 598 20844 20848
* 112 6
= 1 20850
refl 220
law 20852
subst 20851 220 221 2167 20853
mp 20832 20849 20854
subst 4595 5 17 20855 4825
mp 37 2167 20856
intro 20857
= 20833 220
imp 20859 3944
imp 132 20860
* 127 193
= 20862 221
= 127 5
imp 20863 20864
imp 13654 20865
all 20866
spec 226 17 2167
spec 20867 5 20868
spec 20861 1 20869
mp 117 20870 2167
mp 222 20871 2167
mp 37 2167 20872
intro 20873
mp 20831 20858 20874
intro 20875
dne 20876
intro 20877
gen 20878
gen 20879
gen 20880
mp 230 20830 20881
intro 20882
= 19554 0
= 127 128
= 1 5114
refl 5033
law 20887
subst 20886 5033 112 16790 20888
subst 20885 0 1 3053 20889
subst 5436 113 17 2167 20890
intro 20891
= 20124 0
= 9426 0
imp 20894 191
spec 218 64 2167
spec 20895 1 20896
+ 5445 5
= 20898 1
= 1 20262
mulS 1 5
law 20901
refl 19554
law 20903
subst 20900 19554 20124 20902 20904
subst 20899 19554 0 2167 20905
mp 20893 20897 20906
mp 191 20892 20907
intro 20908
+ 20850 19554
+ 20850 0
= 20910 20911
+ 1 20262
= 20913 18362
= 20262 0
imp 20914 20915
+ 1 20267
= 20917 13
= 20267 5
imp 20918 20919
all 20920
spec 46 19554 2167
spec 20921 0 20922
spec 20916 20850 20923
* 127 168
+ 20925 20262
= 20926 1
* 113 6
* 8161 168
= 20929 1
* 17 6
* 112 168
= 20932 1
+ 20925 0
= 1 20934
add0 20850
law 20936
refl 20911
law 20938
subst 20935 20911 20850 20937 20939
= 1 20925
refl 20850
law 20942
subst 20941 20850 20931 2167 20943
subst 20933 20850 20911 20940 20944
* 1 168
= 20929 20946
refl 20928
law 20948
subst 20947 113 17 2167 20949
subst 20930 20931 20911 20945 20950
+ 8660 112
+ 64 20952
+ 1 20953
= 1 20929
* 13664 7724
+ 5 127
* 20957 18313
= 20958 1
+ 1 64
+ 20960 20952
+ 18588 1
+ 5 9426
= 20962 20963
spec 22 64 15815
spec 20964 20952 20965
* 1 7724
* 112 7724
+ 20967 20968
* 5 18313
* 127 18313
+ 20970 20971
= 20972 1
+ 20960 20968
+ 18588 20971
= 20975 20962
= 20971 1
+ 112 8660
spec 16241 8660 16242
+ 16639 148
* 127 51
+ 20981 146
= 20982 1
+ 112 148
+ 127 146
= 20985 128
refl 20984
law 20987
subst 20986 148 8660 17160 20988
= 20982 18898
spec 53 112 2167
refl 20980
law 20992
subst 20990 16639 112 20991 20993
subst 20983 20984 20978 20989 20994
* 127 456
+ 20981 9173
= 20996 20997
spec 18666 51 18667
spec 20998 5 20999
subst 20977 20980 20978 20995 21000
subst 20977 20978 20952 20979 21001
refl 20974
law 21003
subst 20976 20968 20952 21002 21004
+ 1 20971
= 20972 21006
= 20970 1
+ 52 64
+ 5278 5445
+ 1 5445
= 21010 21011
refl 21009
law 21013
subst 21012 52 1 5281 21014
spec 15928 5 15929
subst 21008 21009 20960 21015 21016
refl 20969
law 21018
subst 21007 20967 20960 21017 21019
subst 20973 20974 20961 21005 21020
* 20957 1
+ 59 9173
= 21022 21023
spec 79 112 15939
spec 21024 7724 21025
subst 20959 20969 20961 21021 21026
subst 20959 20961 20954 20966 21027
* 13664 6
* 20957 168
= 21030 21022
refl 21029
law 21032
subst 21031 6 7724 18346 21033
spec 16241 1 16242
subst 20947 113 13664 21035 20949
subst 20930 21029 20956 21034 21036
subst 20930 20956 20954 21028 21037
subst 20955 20928 20954 21038 20949
+ 20952 20960
+ 8706 127
+ 21041 18588
= 21042 1
+ 64 112
+ 1 21044
+ 8660 21045
+ 5445 127
+ 5 21047
+ 8706 21048
= 21049 1
+ 8660 21044
+ 1 21051
+ 8706 21047
+ 5 21053
= 21054 8
+ 8706 9426
+ 5445 17772
= 21056 21057
spec 18790 64 18791
spec 21058 112 21059
refl 21052
law 21061
subst 21055 21051 20953 21060 21062
spec 18790 1 18791
spec 17774 21044 21064
subst 21050 21052 20954 21063 21065
+ 112 20960
+ 8660 21067
+ 127 18588
+ 8706 21069
= 21070 17772
= 21069 1
+ 112 64
+ 1 21073
+ 127 5445
+ 5 21075
= 21076 8
spec 16241 64 16242
refl 21074
law 21079
subst 21077 21073 21044 21078 21080
spec 16262 64 16263
subst 21072 21074 21045 21081 21082
refl 21068
law 21084
subst 21071 21067 21045 21083 21085
+ 21041 1
+ 8706 128
= 21087 21088
+ 8662 5
+ 21090 1
= 21091 18786
all 21092
spec 23 8660 2167
spec 21093 112 21094
spec 21089 20960 21095
subst 21043 21068 21046 21086 21096
subst 21043 21046 20954 21066 21097
+ 20952 19554
+ 21041 20262
= 21100 21087
= 20262 1
= 20262 59
subst 21103 6 7724 18346 20904
subst 21102 20967 20960 21017 21104
refl 21099
law 21106
subst 21101 19554 20960 21105 21107
= 20926 20913
= 20925 1
= 20925 9173
subst 21111 6 7724 18346 20943
subst 21110 20968 20952 21002 21112
refl 20910
law 21114
subst 21109 20850 20952 21113 21115
subst 20927 21099 21040 21108 21116
subst 20927 21040 20954 21098 21117
subst 20927 20954 20928 21039 21118
subst 20927 20928 20911 20951 21119
mp 20912 20924 21120
mp 20884 20909 21121
mp 3944 2167 21122
intro 21123
gen 21124
mp 116 2167 21125
intro 21126
dne 21127
intro 21128
intro 21129
gen 21130
gen 21131
gen 21132
mp 227 20883 21133
intro 21134
+ 5 193
= 21136 0
= 193 0
imp 21137 21138
imp 217 21139
all 21140
= 18362 0
imp 21142 231
ind 217
mp 21143 21144 2815
= 9 0
nz 8
law 21147
s 18
= 21149 1
+ 17 6
= 1 21151
addS 5 1
law 21153
refl 21136
law 21155
subst 21152 21136 9 21154 21156
subst 21150 21136 0 2167 21157
mp 21146 21148 21158
intro 21159
dne 21160
intro 21161
intro 21162
gen 21163
mp 21141 21145 21164
gen 21165
mp 219 21135 21166
intro 21167
spec 12821 1 12822
mp 108 21169 2167
mp 187 21170 2167
mp 186 20817 21171
mp 204 21172 2167
mp 4990 13897 21173
intro 21174
dne 21175
intro 21176
intro 21177
gen 21178
gen 21179
mp 215 21168 21180
intro 21181
spec 1763 1 2167
= 4050 1
= 1 133
refl 135
law 21186
subst 21185 135 17 2167 21187
subst 3971 17 135 21188 3973
= 4050 128
+ 51 13664
+ 112 193
+ 127 6
= 1 21193
= 21193 1
+ 112 456
+ 127 7724
= 21197 1
+ 51 113
+ 51 8161
= 21200 456
refl 21199
law 21202
subst 21201 113 13664 21035 21203
+ 127 456
+ 51 128
= 21205 21206
spec 16253 51 16254
spec 21207 1 21208
subst 21198 21199 21191 21204 21209
= 21193 128
refl 21192
law 21212
subst 21211 193 456 18376 21213
subst 21195 21196 21191 21210 21214
subst 21194 21192 21191 21215 21213
+ 16594 1
+ 16001 5
= 21218 1
+ 16001 1
= 21220 21206
spec 7728 112 7729
spec 21221 1 21222
subst 21219 21199 21191 21204 21223
= 4050 13
refl 374
law 21226
subst 21225 373 16594 16800 21227
subst 21184 21217 21191 21224 21228
subst 21184 21191 21192 21216 21229
subst 21190 193 5 19108 21230
subst 21184 135 17 21189 21231
mp 1728 21183 21232
intro 21233
mp 1765 2167 21234
intro 21235
gen 21236
mp 196 3066 21237
intro 21238
dne 21239
mp 1731 2167 21240
intro 21241
= 112 113
= 1 5033
refl 5025
law 21245
subst 21244 5025 17 18736 21246
subst 21243 0 1 3053 21247
subst 2606 25 5 2167 21248
mp 37 2167 21249
intro 21250
dne 21251
mp 1731 2167 21252
intro 21253
mp 192 21242 21254
intro 21255
dne 21256
mp 1731 2167 21257
intro 21258
gen 21259
mp 107 2167 21260
intro 21261
dne 21262
intro 21263
intro 21264
gen 21265
gen 21266
mp 211 21182 21267
intro 21268
imp 1314 3839
all 21270
imp 206 21271
all 21272
imp 97 89
imp 21274 2986
all 21275
ind 206
mp 97 2167 3018
intro 21278
dne 21279
intro 21280
gen 21281
mp 21276 21277 21282
spec 175 1 2167
spec 174 17 21284
spec 20845 1 2167
= 336 6
imp 21287 89
all 21288
imp 21289 89
imp 853 21290
spec 175 17 2167
spec 21291 1 21292
mp 121 21293 2167
subst 3952 193 5 19108 21294
mp 1731 2167 21295
intro 21296
mp 512 21286 21297
mp 504 21285 21298
subst 20249 193 5 19108 21299
mp 2874 2167 21300
intro 21301
gen 21302
mp 196 3066 21303
intro 21304
dne 21305
mp 3839 2167 21306
intro 21307
spec 97 6 2167
subst 3905 0 1 3053 21309
mp 3839 2167 21310
intro 21311
mp 192 21308 21312
intro 21313
dne 21314
intro 21315
gen 21316
intro 21317
gen 21318
mp 21273 21283 21319
mp 207 21269 21320
intro 21321
imp 21138 89
= 6 193
imp 21324 89
all 21325
imp 21326 89
imp 21323 21327
imp 198 21328
all 21329
imp 231 89
= 0 193
imp 21332 89
all 21333
imp 21334 89
imp 21331 21335
ind 198
mp 231 2167 2814
intro 21338
dne 21339
intro 21340
mp 21336 21337 21341
= 193 193
spec 21325 1 2167
refl 193
law 21345
mp 21343 21344 21346
intro 21347
intro 21348
intro 21349
gen 21350
mp 21330 21342 21351
mp 199 21322 21352
intro 21353
spec 110 1 2167
spec 109 5 21355
subst 4595 5 1 2167 4825
mp 3052 21356 21357
mp 204 20818 21358
mp 4990 13897 21359
intro 21360
intro 21361
gen 21362
gen 21363
mp 190 21354 21364
intro 21365
nz 1
law 21367
= 21136 5023
+ 1 6
= 21370 18362
= 6 0
imp 21371 21372
+ 1 168
= 21374 13
= 168 5
imp 21375 21376
all 21377
spec 46 193 2167
spec 21378 0 21379
spec 21373 5 21380
= 21151 1
= 1 5025
refl 5023
law 21384
subst 21383 5023 5 5273 21385
subst 18312 5 5023 21386 2167
+ 17 7724
= 21388 1
+ 17 456
= 21390 18322
spec 16096 51 16097
spec 21391 1 21392
subst 21389 7726 18309 18320 21393
= 21151 25
subst 21395 193 456 18376 21156
subst 21382 17254 18309 21394 21396
subst 21382 18309 7 18351 21397
subst 21382 7 5023 21387 21398
mp 21369 21381 21399
mp 21138 21368 21400
mp 89 2167 21401
intro 21402
gen 21403
mp 179 2167 21404
intro 21405
dne 21406
intro 21407
gen 21408
mp 182 21366 21409
intro 21410
spec 20531 1 2167
+ 373 5
= 21413 193
= 1 135
refl 25
law 21416
subst 21415 25 5 2167 21417
subst 4595 5 25 21418 4825
= 21413 1
+ 51 42
s 25
s 135
= 1 21423
= 21423 1
+ 42 51
+ 5 112
+ 21427 51
= 21428 1
+ 1 18313
spec 17255 17 17257
+ 1 18331
+ 5 16783
= 21433 8
refl 21432
law 21435
subst 21434 18331 18313 18731 21436
+ 21427 1
= 21438 16094
spec 22 17 15815
spec 21439 51 21440
subst 21429 21432 21430 21437 21441
subst 21429 21430 21421 21431 21442
s 42
= 1 21428
+ 42 0
s 21446
+ 21427 0
s 21448
= 21449 193
add0 42
law 21451
refl 21447
law 21453
subst 21450 21446 42 21452 21454
addS 42 0
law 21456
subst 21429 21447 21444 21455 21457
refl 21426
law 21459
subst 21445 21426 21444 21458 21460
= 21423 193
spec 13665 1 13666
refl 21422
law 21464
subst 21462 25 42 21463 21465
subst 21425 21444 21426 21461 21466
subst 21425 21426 21421 21443 21467
subst 21424 21422 21421 21468 21465
+ 16594 5
= 21470 1
+ 51 135
= 21472 456
refl 18322
law 21474
subst 21473 25 42 21463 21475
= 21217 21199
spec 7728 17 7729
spec 21477 1 21478
subst 21471 18322 21421 21476 21479
= 21413 13
refl 169
law 21482
subst 21481 168 18313 18746 21483
subst 21420 18321 21421 21480 21484
subst 21420 21421 21422 21469 21485
subst 21414 25 5 21419 21486
mp 170 21412 21487
intro 21488
mp 20533 2167 21489
intro 21490
gen 21491
mp 107 2167 21492
intro 21493
dne 21494
intro 21495
gen 21496
gen 21497
mp 176 21411 21498
intro 21499
spec 130 1 2167
+ 113 5
= 21502 18
= 8162 113
= 8161 112
imp 21504 21505
= 13360 8
= 13359 5
imp 21507 21508
all 21509
spec 40 113 2167
spec 21510 17 21511
spec 21506 5 21512
+ 8161 17
= 21514 1
+ 1 21427
+ 133 5
= 1 21517
= 21517 1
+ 17 127
+ 21520 5
= 21521 1
+ 5 13664
spec 32 112 16112
+ 17 8161
= 21525 25
refl 16094
law 21527
subst 21526 113 13664 21035 21528
+ 21520 1
+ 17 128
= 21530 21531
spec 15774 112 15775
spec 21532 1 21533
subst 21522 16094 21523 21529 21534
subst 21522 21523 21516 21524 21535
= 21517 13
spec 16241 5 16242
refl 159
law 21539
subst 21537 135 21427 21538 21540
subst 21519 21438 21516 21536 21541
subst 21518 159 21516 21542 21540
+ 13664 5
+ 20957 17
= 21545 1
+ 1 135
+ 5 133
= 21548 8
refl 21547
law 21550
subst 21549 135 21427 21538 21551
+ 20957 1
= 21553 16261
spec 22 112 15815
spec 21554 5 21555
subst 21546 21547 21516 21552 21556
= 21514 42
refl 21502
law 21559
subst 21558 113 13664 21035 21560
subst 21515 21544 21516 21557 21561
subst 21515 21516 159 21543 21562
subst 21515 159 18 2167 21563
mp 21503 21513 21564
mp 114 21501 21565
intro 21566
mp 132 2167 21567
intro 21568
gen 21569
mp 162 2167 21570
intro 21571
dne 21572
intro 21573
gen 21574
gen 21575
gen 21576
mp 167 21500 21577
intro 21578
+ 9162 1
= 21580 146
imp 21581 89
all 21582
imp 21583 89
+ 9164 1
= 21585 9162
imp 21586 89
all 21587
imp 21588 89
+ 8660 9173
+ 9162 21590
= 21591 146
spec 21587 21590 2167
+ 8706 64
+ 9164 21594
= 21595 5479
= 1 15672
refl 698
law 21598
subst 21597 698 127 2167 21599
subst 10698 127 698 21600 10837
* 15672 5
+ 8706 21602
+ 9164 21603
* 15672 1
= 21604 21605
= 1 8161
refl 113
law 21608
subst 21607 113 17 2167 21609
subst 3971 17 113 21610 3973
= 21604 1
+ 8660 8662
+ 9202 21613
+ 64 21614
* 698 113
* 15672 8161
= 1 21617
= 21617 1
+ 5 234
* 21620 13664
+ 17 375
* 21622 20957
= 21623 1
+ 64 8660
+ 9202 8662
+ 21625 21626
+ 5445 8706
+ 6528 8679
+ 21628 21629
= 21630 1
+ 8660 21626
+ 64 21632
+ 8706 21629
+ 5445 21634
= 21635 9426
+ 8706 15746
+ 6528 17772
= 21637 21638
spec 18790 9202 18791
spec 21639 8662 21640
refl 21633
law 21642
subst 21636 21632 21614 21641 21643
+ 21628 1
= 21645 21057
spec 10339 8660 10340
spec 21646 21626 21647
subst 21631 21633 21615 21644 21648
* 5 13664
* 234 13664
+ 21650 21651
* 17 20957
* 375 20957
+ 21653 21654
= 21655 1
+ 21625 21651
+ 21628 21654
= 21658 21645
= 21654 1
+ 9210 9162
+ 6536 9164
= 21662 1
+ 9202 9162
+ 6528 9164
= 21665 15746
refl 21664
law 21667
subst 21666 9162 8662 9167 21668
+ 1 9164
= 21662 21670
refl 21661
law 21672
subst 21671 9210 9202 9215 21673
subst 21663 21664 21626 21669 21674
* 375 8
+ 6536 5428
= 21676 21677
spec 9290 1 9291
spec 21678 112 21679
subst 21660 21661 21626 21675 21680
refl 21657
law 21682
subst 21659 21651 21626 21681 21683
+ 1 21654
= 21655 21685
= 21653 1
+ 59 8660
+ 69 8706
= 21689 18610
refl 21688
law 21691
subst 21690 59 64 9440 21692
spec 72 112 9860
subst 21687 21688 21625 21693 21694
refl 21652
law 21696
subst 21686 21650 21625 21695 21697
subst 21656 21657 21627 21684 21698
* 21622 1
+ 70 5428
= 21700 21701
spec 9474 234 9475
spec 21702 13664 21703
subst 21624 21652 21627 21699 21704
subst 21624 21627 21615 21649 21705
* 21620 113
* 21622 8161
= 21708 21700
refl 21707
law 21710
subst 21709 113 13664 21035 21711
* 1 8161
= 21617 21713
spec 7829 5 7830
refl 21616
law 21716
subst 21714 698 21620 21715 21717
subst 21619 21707 21621 21712 21718
subst 21619 21621 21615 21706 21719
subst 21618 21616 21615 21720 21717
+ 9202 8660
+ 64 21722
+ 8662 21723
+ 6528 8706
+ 5445 21725
+ 8679 21726
= 21727 1
+ 8662 21722
+ 64 21729
+ 8679 21725
+ 5445 21731
= 21732 9426
= 21731 1
+ 8662 8660
+ 9202 21735
+ 8679 8706
+ 6528 21737
= 21738 15746
+ 8679 1
+ 1 8679
= 21740 21741
spec 15 8662 2167
spec 21742 8660 21743
refl 21736
law 21745
subst 21739 21735 21613 21744 21746
+ 8679 15746
+ 6528 21740
= 21748 21749
+ 8700 8
+ 8700 1
+ 5 21752
= 21751 21753
all 21754
spec 34 8662 2167
spec 21755 9202 21756
spec 21750 8660 21757
subst 21734 21736 21614 21747 21758
refl 21730
law 21760
subst 21733 21729 21614 21759 21761
+ 8679 9426
+ 5445 21740
= 21763 21764
spec 21755 64 21756
spec 21765 21722 21766
subst 21728 21730 21615 21762 21767
* 698 1
+ 8660 21769
+ 8662 21770
+ 8679 21603
= 21772 21740
= 21603 1
+ 64 9202
+ 8660 21775
+ 5445 6528
+ 8706 21777
= 21778 1
+ 8660 9202
+ 64 21780
+ 8706 6528
+ 5445 21782
= 21783 9426
spec 18611 9202 18612
refl 21781
law 21786
subst 21784 21780 21722 21785 21787
spec 21058 9202 21059
subst 21779 21781 21723 21788 21789
= 21603 17772
= 21602 1
* 21620 1
* 21622 5
= 21794 1
+ 59 9210
+ 69 6536
= 21797 1
+ 64 9210
+ 5445 6536
= 21800 9426
refl 21799
law 21802
subst 21801 9210 9202 9215 21803
= 21797 9874
refl 21796
law 21806
subst 21805 59 64 9440 21807
subst 21798 21799 21775 21804 21808
spec 21702 1 21703
subst 21795 21796 21775 21809 21810
= 21602 64
refl 21769
law 21813
subst 21812 698 21620 21715 21814
subst 21792 21793 21775 21811 21815
refl 21770
law 21817
subst 21791 21769 21775 21816 21818
subst 21774 21776 21723 21790 21819
refl 21771
law 21821
subst 21773 21770 21723 21820 21822
+ 1 21603
= 21604 21824
+ 9162 21770
refl 21826
law 21827
subst 21825 9162 8662 9167 21828
subst 21612 21771 21724 21823 21829
subst 21612 21724 21615 21768 21830
subst 21612 21615 21616 21721 21831
subst 21606 113 17 21611 21832
subst 21596 698 127 21601 21833
mp 21592 21593 21834
intro 21835
mp 21589 2167 21836
intro 21837
gen 21838
mp 116 2167 21839
intro 21840
dne 21841
mp 21584 2167 21842
intro 21843
gen 21844
mp 131 2167 21845
intro 21846
dne 21847
intro 21848
intro 21849
gen 21850
gen 21851
gen 21852
gen 21853
mp 158 21579 21854
intro 21855
+ 1033 1
= 21857 133
imp 21858 89
all 21859
imp 21860 89
+ 3475 1
= 21862 1033
imp 21863 89
all 21864
imp 21865 89
+ 1033 8
= 21867 133
spec 21864 8 2167
+ 3475 18
= 21870 13664
+ 15672 1
= 21870 21872
= 21870 1
+ 112 234
+ 5 21875
+ 1 21876
+ 698 113
+ 15672 8161
= 1 21879
= 21879 1
+ 21620 13664
+ 21622 20957
= 21883 1
+ 1 21875
+ 5 21885
spec 32 21875 16112
+ 234 13664
+ 5 21888
+ 375 20957
+ 17 21890
= 21891 25
= 21890 1
+ 1 1033
+ 5 3475
= 21895 8
spec 7829 112 7830
refl 21894
law 21898
subst 21896 1033 21875 21897 21899
+ 375 8
+ 5 1104
= 21901 21902
spec 7690 1 7691
spec 21903 112 21904
subst 21893 21894 21885 21900 21905
refl 21889
law 21907
subst 21892 21888 21885 21906 21908
+ 21622 1
+ 17 1104
= 21910 21911
spec 15774 234 15775
spec 21912 13664 21913
subst 21884 21889 21886 21909 21914
subst 21884 21886 21877 21887 21915
+ 21620 113
+ 21622 8161
= 21918 21910
refl 21917
law 21920
subst 21919 113 13664 21035 21921
+ 1 8161
= 21879 21923
refl 21878
law 21925
subst 21924 698 21620 21715 21926
subst 21881 21917 21882 21922 21927
subst 21881 21882 21877 21916 21928
subst 21880 21878 21877 21929 21926
+ 21875 13
+ 127 375
+ 21932 15824
= 21933 1
+ 1 21620
+ 112 21935
+ 5 21622
+ 127 21937
= 21938 1
+ 112 21620
+ 1 21940
+ 127 21622
+ 5 21942
= 21943 8
+ 127 25
= 21945 21531
spec 16253 5 16254
spec 21946 234 21947
refl 21941
law 21949
subst 21944 21940 21876 21948 21950
spec 16262 21620 16263
subst 21939 21941 21877 21951 21952
+ 234 13
+ 112 21954
+ 375 15824
+ 127 21956
= 21957 128
= 21956 1
+ 1 698
+ 5 15672
= 21961 8
refl 21960
law 21963
subst 21962 698 21620 21715 21964
spec 21903 5 21904
subst 21959 21960 21935 21965 21966
refl 21955
law 21968
subst 21958 21954 21935 21967 21969
+ 21932 1
+ 127 1104
= 21971 21972
+ 698 1
= 21974 16250
all 21975
spec 23 112 2167
spec 21976 234 21977
spec 21973 13 21978
subst 21934 21955 21936 21970 21979
subst 21934 21936 21877 21953 21980
+ 21875 8
+ 21932 18
= 21983 21971
refl 21982
law 21985
subst 21984 8 13 16054 21986
+ 1 18
= 21870 21988
refl 21867
law 21990
subst 21989 1033 21875 21897 21991
subst 21874 21982 21931 21987 21992
subst 21874 21931 21877 21981 21993
subst 21874 21877 21878 21930 21994
subst 21873 113 17 21611 21995
subst 21871 698 127 21601 21996
mp 21868 21869 21997
intro 21998
mp 21866 2167 21999
intro 22000
gen 22001
mp 116 2167 22002
intro 22003
dne 22004
mp 21861 2167 22005
intro 22006
gen 22007
mp 131 2167 22008
intro 22009
dne 22010
intro 22011
intro 22012
gen 22013
gen 22014
gen 22015
gen 22016
mp 145 21856 22017
intro 22018
= 8163 17
spec 20446 8 2167
+ 234 18
= 22022 1
= 22022 13
= 1 13359
subst 22025 8161 112 2167 13488
subst 3377 112 8161 22026 3379
+ 1 20957
+ 13359 5
= 1 22029
= 22029 1
+ 13661 5
= 22032 1
+ 5 10813
spec 32 127 16112
+ 17 698
= 22036 25
spec 10319 1 10320
refl 16261
law 22039
subst 22037 128 10813 22038 22040
+ 13661 1
+ 17 2547
= 22042 22043
spec 15774 127 15775
spec 22044 1 22045
subst 22033 16261 22034 22041 22046
subst 22033 22034 22028 22035 22047
= 22029 13
spec 10319 5 10320
refl 8162
law 22051
subst 22049 8161 20957 22050 22052
subst 22031 21553 22028 22048 22053
subst 22030 8162 22028 22054 22052
+ 127 13
+ 234 15824
= 22057 1
+ 5 13359
= 22059 8
refl 21923
law 22061
subst 22060 8161 20957 22050 22062
all 21903
spec 34 127 2167
spec 22064 1 22065
spec 16252 5 22066
subst 22058 21923 22028 22063 22067
= 22022 2547
refl 8163
law 22070
subst 22069 8 13 16054 22071
subst 22023 22056 22028 22068 22072
subst 22023 22028 8162 22055 22073
subst 22024 8161 112 22027 22074
subst 22023 113 17 21611 22075
mp 22020 22021 22076
intro 22077
mp 20448 2167 22078
intro 22079
gen 22080
mp 116 2167 22081
intro 22082
dne 22083
mp 15352 2167 22084
intro 22085
gen 22086
mp 116 2167 22087
intro 22088
dne 22089
intro 22090
intro 22091
gen 22092
gen 22093
gen 22094
mp 126 22019 22095
intro 22096
= 5023 1
spec 106 0 2167
= 5025 1
subst 22100 5 1 2167 5273
mp 22098 22099 22101
intro 22102
intro 22103
gen 22104
gen 22105
mp 111 22097 22106
intro 22107
= 18357 193
spec 100 51 2167
= 1 6
subst 22111 193 456 18376 21346
subst 18361 456 193 22112 18359
mp 22109 22110 22113
intro 22114
gen 22115
mp 103 22108 22116
intro 22117
spec 95 1 2167
spec 3 1 2167
mp 3 22119 22120
intro 22121
gen 22122
mp 98 22118 22123
intro 22124
= 18362 1
spec 90 0 2167
mp 22126 22127 18366
intro 22128
gen 22129
mp 93 22125 22130
intro 22131
* 69 193
* 17 221
= 22133 22134
imp 84 22135
all 22136
* 1 0
* 5 22138
= 404 22139
ind 84
* 69 0
= 22142 1
* 5 0
* 17 0
= 22145 70
= 1 22144
mul0 1
law 22148
refl 22138
law 22150
subst 22147 22138 0 22149 22151
refl 22144
law 22153
subst 22146 0 22138 22152 22154
= 1 22145
mul0 5
law 22157
subst 22156 22144 0 22158 22154
subst 2785 22144 22139 22155 22159
mul0 59
law 22161
subst 22143 0 22139 22160 22162
mp 22140 22141 22163
* 572 6
= 22165 1
+ 82 69
* 572 5
+ 22168 572
= 22169 1
+ 83 69
+ 19031 572
= 22172 1
+ 59 5
* 17 22174
+ 69 17
* 112 22176
= 22177 478
= 1 20931
mulS 5 1
law 22180
refl 221
law 22182
subst 22179 221 22174 22181 22183
refl 22175
law 22185
subst 22178 22174 221 22184 22186
= 1 22177
+ 69 1
* 112 22189
+ 19031 478
= 22190 22191
spec 16653 59 16654
spec 22192 5 22193
subst 22188 22175 22171 22194 22186
subst 22173 22175 22134 22187 22195
= 22169 18118
refl 22167
law 22198
subst 22197 82 83 2167 22199
subst 22170 22171 22134 22196 22200
mulS 69 1
law 22202
subst 22166 22167 22134 22201 22203
intro 22204
gen 22205
mp 22137 22164 22206
gen 22207
gen 22208
mp 87 22132 22209
intro 22210
* 6775 5
= 22212 1
* 1 18
* 5 6775
= 22215 1
+ 9437 64
+ 8660 5445
= 22218 1
+ 70 64
+ 148 5445
+ 148 1
= 22221 22222
spec 66 1 2167
spec 65 5 22224
refl 22220
law 22226
subst 22223 64 59 22225 22227
= 22218 21011
spec 65 17 22224
refl 22217
law 22231
subst 22229 9437 70 22230 22232
subst 22219 22220 77 22228 22233
* 5 113
+ 8660 59
= 22235 22236
spec 73 17 15914
spec 22237 5 22238
subst 22216 22217 77 22234 22239
* 6775 1
* 1 6775
= 22241 22242
spec 66 18 2167
spec 22243 1 22244
subst 22213 22214 77 22240 22245
gen 22246
gen 22247
gen 22248
mp 81 22211 22249
intro 22250
* 17 21136
+ 69 220
= 22252 22253
imp 72 22254
all 22255
* 5 18362
+ 59 22144
= 22257 22258
ind 72
* 17 5023
= 22261 1
= 69 1
+ 59 0
+ 69 0
= 22265 22189
refl 22264
law 22267
subst 22266 0 22144 22159 22268
= 1 22265
add0 59
law 22271
subst 22270 22264 59 22272 22268
subst 22263 22264 22258 22269 22273
= 22261 70
refl 22257
law 22276
subst 22275 18362 1 18366 22277
subst 22262 59 22258 22274 22278
mp 22259 22260 22279
* 112 21151
= 22281 1
* 17 9
* 112 21149
= 22284 1
+ 68 17
* 112 18
+ 22287 112
= 22288 1
+ 71 17
+ 572 148
+ 22291 112
= 22292 1
+ 70 17
+ 69 22294
+ 148 112
+ 572 22296
+ 572 1
= 22297 22298
mulS 17 1
law 22300
subst 20851 220 22294 22301 20853
refl 22295
law 22303
subst 22299 22294 220 22302 22304
+ 22291 1
+ 572 22222
= 22306 22307
+ 10513 5
+ 22309 1
+ 10513 8
= 22310 22311
all 22312
spec 23 69 2167
spec 22313 70 22314
spec 22308 17 22315
subst 22293 22295 22253 22305 22316
= 22288 13664
refl 22286
law 22319
subst 22318 68 71 2167 22320
subst 22289 22290 22253 22317 22321
mulS 17 8
law 22323
subst 22285 22286 22253 22322 22324
= 22281 478
refl 22252
law 22327
subst 22326 21136 9 21154 22328
subst 22282 22283 22253 22325 22329
intro 22330
gen 22331
mp 22256 22280 22332
gen 22333
gen 22334
mp 75 22251 22335
intro 22336
= 221 19890
imp 65 22338
all 22339
= 22138 48
ind 65
= 22144 1
* 0 5
= 1 22344
spec 49 1 2167
refl 48
law 22347
subst 22345 48 0 22346 22348
subst 22343 0 48 22349 22149
mp 22341 22342 22350
= 20931 1
= 22176 1
+ 64 5
= 1 12837
spec 62 1 2167
spec 61 5 22356
refl 19890
law 22358
subst 22355 19890 22354 22357 22359
= 22176 42
refl 22174
law 22362
subst 22361 59 64 2167 22363
subst 22353 22354 19890 22360 22364
subst 22352 22174 19890 22365 22181
intro 22366
gen 22367
mp 22340 22351 22368
gen 22369
mp 67 22337 22370
intro 22371
* 6 193
+ 221 193
= 22373 22374
imp 61 22375
all 22376
+ 22138 0
= 20013 22378
ind 61
= 20017 1
+ 22144 0
= 1 22382
add0 22138
law 22384
refl 22378
law 22386
subst 22383 22378 22138 22385 22387
subst 2785 22138 22378 22388 22152
subst 22381 0 22378 22389 20021
mp 22379 22380 22390
* 168 6
= 22392 1
+ 273 168
= 22394 1
+ 60 6
+ 69 5
+ 22397 168
= 22398 1
+ 60 5
s 22400
+ 22397 17
s 22402
= 22403 1
+ 22174 1
s 22405
+ 22176 5
s 22407
= 22408 1
+ 22174 193
+ 22176 6
= 22411 21370
refl 22410
law 22413
subst 22412 22174 221 22184 22414
= 1 22411
addS 22174 1
law 22417
subst 22416 22410 22406 22418 22414
subst 22409 22410 22374 22415 22419
= 22403 193
+ 22397 1
+ 22189 5
= 22422 22423
+ 668 1
+ 22298 5
= 22425 22426
all 22427
spec 29 59 2167
spec 22428 1 22429
spec 22424 5 22430
refl 22401
law 22432
subst 22421 22400 22405 22431 22433
subst 22404 22406 22374 22420 22434
addS 60 5
law 22436
subst 22399 22401 22374 22435 22437
= 22394 21374
subst 22439 58 60 2167 20137
subst 22395 22396 22374 22438 22440
mulS 6 1
law 22442
subst 22393 20135 22374 22441 22443
intro 22444
gen 22445
mp 22377 22391 22446
gen 22447
mp 63 22372 22448
intro 22449
* 51 193
= 22451 193
imp 56 22452
all 22453
* 51 0
= 22455 0
ind 56
mul0 51
law 22458
mp 22456 22457 22459
* 51 6
= 22461 1
+ 55 51
+ 238 51
= 22464 1
+ 55 0
s 22466
+ 238 0
s 22468
= 22469 1
s 55
= 239 193
refl 22471
law 22473
subst 22472 55 1 2167 22474
= 22469 193
add0 55
law 22477
refl 22467
law 22479
subst 22476 22466 55 22478 22480
subst 22470 22471 193 22475 22481
addS 55 0
law 22483
subst 22465 22467 193 22482 22484
mulS 51 1
law 22486
subst 22462 22463 193 22485 22487
intro 22488
gen 22489
mp 22454 22460 22490
mp 57 22450 22491
intro 22492
= 5278 1
+ 22138 1
+ 22144 5
= 22496 1
= 22496 13
refl 22495
law 22499
subst 22498 22138 0 22149 22500
subst 22497 2 1 22120 22501
mulS 1 0
law 22503
subst 22494 22495 1 22502 22504
gen 22505
mp 54 22493 22506
intro 22507
* 0 193
= 22509 0
imp 49 22510
all 22511
* 0 0
= 22513 0
ind 49
mul0 0
law 22516
mp 22514 22515 22517
* 0 6
= 22519 1
+ 48 0
+ 22344 0
= 22522 1
add0 48
law 22524
subst 22523 48 0 2167 22525
mulS 0 1
law 22527
subst 22520 22521 0 22526 22528
intro 22529
gen 22530
mp 22512 22518 22531
mp 50 22508 22532
intro 22533
= 113 25
imp 22535 3944
= 128 8
imp 22537 20864
all 22538
spec 40 17 2167
spec 22539 5 22540
spec 22536 1 22541
= 135 1
= 21427 1
spec 14 5 18358
subst 22544 13 8 22545 2167
subst 22543 42 8 22546 21463
mp 36 22542 22547
intro 22548
gen 22549
gen 22550
gen 22551
mp 47 22534 22552
intro 22553
+ 17 193
= 22555 21136
imp 22556 37
imp 38 22557
all 22558
= 5023 18362
imp 22560 104
ind 38
subst 22100 18362 1 18366 2167
subst 2245 5023 1 22563 21386
intro 22564
mp 22561 22562 22565
= 21422 9
inj 25 8
law 22568
+ 112 6
= 22570 1
subst 22571 21136 9 21154 2167
= 1 22570
addS 17 1
law 22574
refl 22555
law 22576
subst 22573 22555 21422 22575 22577
subst 21425 22555 9 22572 22578
mp 22567 22569 22579
mp 36 2167 22580
intro 22581
intro 22582
gen 22583
mp 22559 22566 22584
gen 22585
gen 22586
mp 41 22554 22587
intro 22588
+ 112 18
= 22590 1
+ 6775 5
= 22592 1
+ 15824 1
+ 17 112
+ 22595 1
= 22596 16513
spec 15774 17 15775
spec 22597 1 22598
= 22592 13
spec 13665 5 13666
refl 19
law 22602
subst 22600 18 15824 22601 22603
subst 22593 22594 31 22599 22604
= 1 22592
+ 6775 1
= 22607 16512
spec 8165 5 8166
spec 22608 1 22609
subst 22606 19 20 22610 22603
subst 22591 19 31 22605 22611
gen 22612
gen 22613
gen 22614
mp 35 22589 22615
intro 22616
+ 17 13
+ 135 17
= 1 22619
spec 8165 1 8166
spec 15773 5 22621
refl 26
law 22623
subst 22620 26 22618 22622 22624
= 22590 113
refl 20
law 22627
subst 22626 8 13 16054 22628
subst 22591 22618 26 22625 22629
subst 22593 20 26 22630 22610
gen 22631
gen 22632
gen 22633
mp 30 22617 22634
intro 22635
+ 18 193
+ 17 21136
= 22637 22638
imp 21 22639
all 22640
+ 8 0
+ 5 18362
= 22642 22643
ind 21
+ 18 0
= 22646 1
= 18 25
= 1 5023
refl 18362
law 22650
subst 22649 18362 1 18366 22651
subst 22648 1 18362 22652 4851
add0 8
law 22654
subst 22647 8 22643 22653 22655
mp 22644 22645 22656
+ 6775 6
= 22658 1
s 19
s 22592
= 22661 1
s 20
s 22590
= 22664 1
+ 17 9
+ 112 21149
= 22667 113
refl 22666
law 22669
subst 22668 9 21136 21157 22670
= 1 22667
addS 17 8
law 22673
subst 22672 22666 22663 22674 22670
subst 22665 22666 22638 22671 22675
= 22661 193
refl 22660
law 22678
subst 22677 19 20 2167 22679
subst 22662 22663 22638 22676 22680
addS 18 1
law 22682
subst 22659 22660 22638 22681 22683
intro 22684
gen 22685
mp 22641 22657 22686
gen 22687
gen 22688
mp 24 22636 22689
intro 22690
= 21136 18304
imp 14 22692
all 22693
= 18362 2
ind 14
= 1 11808
refl 2
law 22698
subst 22697 2 1 22120 22699
subst 22098 1 2 22700 18366
mp 22695 22696 22701
s 13
= 1 18307
spec 11 1 2167
spec 10 5 22705
subst 22704 18304 22703 22706 18378
= 21149 193
refl 9
law 22709
subst 22708 8 13 2167 22710
subst 21150 22703 18304 22707 22711
subst 21382 9 18304 22712 21154
intro 22713
gen 22714
mp 22694 22702 22715
gen 22716
mp 16 22691 22717
intro 22718
+ 6 193
s 21136
= 22720 22721
imp 10 22722
all 22723
+ 193 0
= 22725 18363
ind 10
+ 6 0
= 22728 1
subst 21324 1 18362 22652 21346
add0 193
law 22731
subst 22729 193 18363 22730 22732
mp 22726 22727 22733
+ 168 6
= 22735 1
s 7
s 18310
= 22738 1
s 9
s 21149
= 22741 193
refl 22740
law 22743
subst 22742 9 21136 21157 22744
= 22738 193
refl 22737
law 22747
subst 22746 7 9 2167 22748
subst 22739 22740 22721 22745 22749
addS 6 1
law 22751
subst 22736 22737 22721 22750 22752
intro 22753
gen 22754
mp 22724 22734 22755
gen 22756
mp 12 22719 22757
intro 22758
+ 0 193
= 22760 193
imp 3 22761
all 22762
+ 0 0
= 22764 0
ind 3
mp 22765 22766 4925
+ 0 6
= 22768 1
s 2
s 11808
= 22771 193
refl 22770
law 22773
subst 22772 2 1 2167 22774
addS 0 1
law 22776
subst 22769 22770 193 22775 22777
intro 22778
gen 22779
mp 22763 22767 22780
mp 4 22759 22781"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n2) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n2 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n2 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n7 : Nat, ((n2 = (n7 + n7)) → False)) → False) → (n4 = n6)) → (((((∀ n7 : Nat, ((n2 = (n7 + n7)) → False)) → False) → False) → (n4 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n2) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n2)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n2 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (((∃ n7 : Nat, (n2 = (n7 + n7))) → (n4 = n6)) ∧ (((∃ n7 : Nat, (n2 = (n7 + n7))) → False) → (n4 = 0))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n2) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n2)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n2) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n3 = (n4 * n5)))))))))) :=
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
