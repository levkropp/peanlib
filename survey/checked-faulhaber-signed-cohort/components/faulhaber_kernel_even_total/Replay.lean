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
v n12
s 66
+ 67 2
v n6
= 68 69
imp 70 8
all 71
imp 72 8
= 2 0
imp 73 74
+ 69 2
= 76 66
imp 77 8
all 78
imp 79 8
v n9
+ 81 22
v n15
= 82 83
s 1
+ 85 2
= 86 6
imp 87 8
all 88
imp 89 8
+ 13 1
= 12 91
imp 92 8
all 93
imp 94 8
imp 95 8
imp 90 96
imp 97 8
v n20
= 50 99
imp 100 8
all 101
imp 102 8
* 49 22
s 104
= 43 105
imp 106 8
all 107
imp 108 8
* 2 105
+ 110 4
= 25 111
imp 112 8
all 113
imp 114 8
imp 115 8
imp 109 116
imp 117 8
* 49 4
s 119
+ 120 2
s 49
* 122 22
s 123
= 121 124
imp 125 8
all 126
imp 127 8
* 2 124
+ 129 119
= 25 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 128 135
imp 136 8
imp 118 137
imp 103 138
all 139
all 140
s 44
+ 142 2
v n18
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 44
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 141 161
imp 162 8
imp 163 8
imp 98 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
v n14
= 50 173
imp 174 8
all 175
imp 176 8
imp 177 138
all 178
all 179
+ 26 2
* 67 4
s 182
= 181 183
imp 184 8
all 185
imp 186 8
* 2 183
+ 188 25
= 12 189
imp 190 8
all 191
imp 192 8
imp 193 8
imp 187 194
imp 195 8
imp 196 8
imp 180 197
imp 198 8
imp 199 8
imp 98 200
imp 201 8
imp 202 8
all 203
imp 204 8
imp 205 8
all 206
imp 207 8
v n8
= 50 209
imp 210 8
all 211
imp 212 8
imp 213 138
all 214
all 215
s 69
* 217 4
s 218
= 24 219
imp 220 8
all 221
imp 222 8
* 2 219
+ 224 22
= 12 225
imp 226 8
all 227
imp 228 8
imp 229 8
imp 223 230
imp 231 8
imp 232 8
imp 216 233
imp 234 8
imp 235 8
imp 98 236
imp 237 8
imp 238 8
all 239
imp 240 8
imp 241 8
all 242
imp 243 8
* 4 2
* 245 25
= 246 12
imp 247 8
imp 244 248
imp 249 8
imp 250 8
imp 208 251
imp 252 8
imp 253 8
imp 172 254
imp 255 8
imp 256 8
imp 84 257
imp 258 8
imp 259 8
all 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 268 8
all 269
imp 270 8
imp 80 271
imp 272 8
imp 75 273
imp 274 8
+ 2 2
= 69 276
imp 277 8
all 278
imp 279 8
= 12 2
imp 280 281
imp 280 8
= 12 0
imp 283 284
imp 285 8
imp 282 286
imp 287 8
imp 288 8
imp 275 289
imp 290 8
imp 291 8
all 292
imp 293 8
v n10
= 143 295
imp 296 8
all 297
imp 298 8
imp 299 74
+ 295 2
= 301 44
imp 302 8
all 303
imp 304 8
v n13
+ 306 22
= 307 209
= 50 306
imp 309 8
all 310
imp 311 8
imp 312 138
all 313
all 314
v n11
s 316
* 317 4
s 318
= 143 319
imp 320 8
all 321
imp 322 8
* 2 319
+ 324 44
= 12 325
imp 326 8
all 327
imp 328 8
imp 329 8
imp 323 330
imp 331 8
imp 332 8
imp 315 333
imp 334 8
imp 335 8
imp 98 336
imp 337 8
imp 338 8
all 339
imp 340 8
imp 341 8
all 342
imp 343 8
= 50 144
imp 345 8
all 346
imp 347 8
imp 348 138
all 349
all 350
v n16
s 352
* 353 4
s 354
= 181 355
imp 356 8
all 357
imp 358 8
* 2 355
+ 360 25
= 12 361
imp 362 8
all 363
imp 364 8
imp 365 8
imp 359 366
imp 367 8
imp 368 8
imp 351 369
imp 370 8
imp 371 8
imp 98 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 377 8
all 378
imp 379 8
imp 380 251
imp 381 8
imp 382 8
imp 344 383
imp 384 8
imp 385 8
imp 308 386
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
imp 397 8
all 398
imp 399 8
imp 305 400
imp 401 8
imp 300 402
imp 403 8
= 12 245
imp 405 8
imp 404 406
imp 407 8
imp 408 8
imp 294 409
imp 410 8
imp 411 8
all 412
imp 413 8
imp 414 8
all 415
imp 416 8
+ 12 4
s 418
+ 419 2
s 23
* 421 25
s 422
= 420 423
imp 424 8
all 425
imp 426 8
* 2 423
+ 428 418
= 44 429
imp 430 8
all 431
imp 432 8
imp 433 8
imp 427 434
imp 435 8
imp 436 8
imp 417 437
imp 438 8
imp 439 8
imp 65 440
imp 441 8
imp 442 8
all 443
imp 444 8
imp 445 8
all 446
imp 447 8
imp 48 448
all 449
imp 450 8
imp 41 451
imp 452 8
imp 453 8
imp 21 454
imp 455 8
imp 456 8
all 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
all 465
all 466
all 467"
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
v n10
s 273
+ 274 1
v n6
= 275 276
imp 277 89
all 278
imp 279 89
imp 280 191
+ 276 1
= 282 273
imp 283 89
all 284
imp 285 89
v n9
+ 287 112
v n13
= 288 289
s 51
+ 291 1
= 292 238
imp 293 89
all 294
imp 295 89
+ 243 51
= 17 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 296 302
imp 303 89
v n18
= 169 305
imp 306 89
all 307
imp 308 89
* 168 112
s 310
= 7 311
imp 312 89
all 313
imp 314 89
* 1 311
+ 316 5
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 315 322
imp 323 89
* 168 5
s 325
+ 326 1
s 168
* 328 112
s 329
= 327 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 325
= 127 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
imp 324 343
imp 309 344
all 345
all 346
s 263
+ 348 1
v n16
s 350
* 351 5
s 352
= 349 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 263
= 17 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
imp 347 367
imp 368 89
imp 369 89
imp 304 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 375 89
all 376
imp 377 89
v n14
= 169 379
imp 380 89
all 381
imp 382 89
imp 383 344
all 384
all 385
s 127
+ 387 1
v n12
s 389
* 390 5
s 391
= 388 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 127
= 17 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
imp 405 89
imp 386 406
imp 407 89
imp 408 89
imp 304 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
v n8
= 169 418
imp 419 89
all 420
imp 421 89
imp 422 344
all 423
all 424
+ 256 1
s 276
* 427 5
s 428
= 426 429
imp 430 89
all 431
imp 432 89
* 1 429
+ 434 112
= 17 435
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 442 89
imp 425 443
imp 444 89
imp 445 89
imp 304 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
* 59 127
= 455 17
imp 456 89
imp 454 457
imp 458 89
imp 459 89
imp 417 460
imp 461 89
imp 462 89
imp 378 463
imp 464 89
imp 465 89
imp 290 466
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
imp 477 89
all 478
imp 479 89
imp 286 480
imp 481 89
imp 281 482
imp 483 89
+ 1 1
= 276 485
imp 486 89
all 487
imp 488 89
= 17 1
imp 489 490
imp 489 89
= 17 0
imp 492 493
imp 494 89
imp 491 495
imp 496 89
imp 497 89
imp 484 498
imp 499 89
imp 500 89
all 501
imp 502 89
= 349 418
imp 504 89
all 505
imp 506 89
imp 507 191
+ 418 1
= 509 263
imp 510 89
all 511
imp 512 89
v n11
+ 514 112
= 515 418
= 169 289
imp 517 89
all 518
imp 519 89
imp 520 344
all 521
all 522
s 514
* 524 5
s 525
= 349 526
imp 527 89
all 528
imp 529 89
* 1 526
+ 531 263
= 17 532
imp 533 89
all 534
imp 535 89
imp 536 89
imp 530 537
imp 538 89
imp 539 89
imp 523 540
imp 541 89
imp 542 89
imp 304 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
= 169 350
imp 552 89
all 553
imp 554 89
imp 555 344
all 556
all 557
s 379
* 559 5
s 560
= 388 561
imp 562 89
all 563
imp 564 89
* 1 561
+ 566 127
= 17 567
imp 568 89
all 569
imp 570 89
imp 571 89
imp 565 572
imp 573 89
imp 574 89
imp 558 575
imp 576 89
imp 577 89
imp 304 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 460
imp 587 89
imp 588 89
imp 551 589
imp 590 89
imp 591 89
imp 516 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 600 89
all 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 513 606
imp 607 89
imp 508 608
imp 609 89
= 17 59
imp 611 89
imp 610 612
imp 613 89
imp 614 89
imp 503 615
imp 616 89
imp 617 89
all 618
imp 619 89
imp 620 89
all 621
imp 622 89
s 18
+ 624 1
s 256
* 626 127
s 627
= 625 628
imp 629 89
all 630
imp 631 89
* 1 628
+ 633 18
= 263 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 632 639
imp 640 89
imp 641 89
imp 623 642
imp 643 89
imp 644 89
imp 272 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
imp 255 653
all 654
imp 655 89
imp 251 656
imp 657 89
imp 658 89
imp 251 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
all 667
all 668
= 0 0
imp 186 670
+ 127 112
= 672 263
= 169 273
imp 674 89
all 675
imp 676 89
imp 677 344
all 678
all 679
s 418
* 681 5
s 682
= 349 683
imp 684 89
all 685
imp 686 89
* 1 683
+ 688 263
= 17 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 687 694
imp 695 89
imp 696 89
imp 680 697
imp 698 89
imp 699 89
imp 304 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
= 169 287
imp 709 89
all 710
imp 711 89
imp 712 344
all 713
all 714
v n7
s 716
* 717 5
s 718
= 388 719
imp 720 89
all 721
imp 722 89
* 1 719
+ 724 127
= 17 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 723 730
imp 731 89
imp 732 89
imp 715 733
imp 734 89
imp 735 89
imp 304 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
* 59 0
= 745 17
imp 746 89
imp 454 747
imp 748 89
imp 749 89
imp 744 750
imp 751 89
imp 752 89
imp 708 753
imp 754 89
imp 755 89
imp 673 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 204 770
imp 771 89
imp 671 772
imp 773 89
imp 186 774
all 775
all 776
= 169 0
imp 778 89
all 779
imp 780 89
imp 781 344
all 782
all 783
imp 304 89
imp 784 785
imp 786 89
imp 787 89
imp 304 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 793 89
all 794
imp 795 89
= 231 17
imp 797 89
all 798
imp 799 89
= 231 5
imp 801 89
all 802
imp 803 89
= 231 69
imp 805 89
all 806
imp 807 89
imp 804 808
imp 800 809
all 810
all 811
* 112 1
= 813 17
imp 814 89
all 815
imp 816 89
= 813 69
imp 818 89
all 819
imp 820 89
imp 817 821
all 822
all 823
all 824
imp 173 108
all 826
all 827
= 25 69
imp 829 89
all 830
imp 831 89
imp 804 832
all 833
all 834
= 8 112
imp 836 89
all 837
imp 838 89
= 59 17
imp 840 89
all 841
imp 842 89
imp 839 843
imp 804 844
all 845
imp 121 89
imp 846 847
imp 848 89
imp 849 89
imp 804 850
imp 851 89
imp 852 89
all 853
imp 854 89
all 855
all 856
= 7 256
imp 858 89
all 859
imp 860 89
* 256 1
+ 862 5
= 863 17
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
all 871
imp 872 89
all 873
all 874
* 311 1
+ 876 5
= 877 127
imp 878 89
all 879
imp 880 89
imp 881 89
imp 315 882
imp 883 89
imp 884 324
all 885
all 886
all 887
all 888
imp 324 89
all 890
imp 891 89
all 892
all 893
all 894
imp 804 197
all 896
* 5 5
* 5 898
s 899
= 58 900
imp 901 89
all 902
imp 903 89
imp 804 904
all 905
* 112 17
* 907 59
* 148 70
= 908 909
all 910
all 911
all 912
all 913
= 231 127
imp 915 89
all 916
imp 917 89
= 8 127
imp 919 89
all 920
imp 921 89
= 59 263
imp 923 89
all 924
imp 925 89
imp 922 926
imp 804 927
all 928
= 25 112
imp 930 89
all 931
imp 932 89
= 7 17
imp 934 89
all 935
imp 936 89
* 168 263
s 938
* 939 5
* 256 263
s 941
* 942 1
s 943
= 940 944
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 937 951
imp 933 952
imp 929 953
imp 918 954
all 955
all 956
all 957
all 958
s 70
* 5 960
+ 961 1
* 17 962
s 963
s 69
* 965 960
= 964 966
all 967
all 968
all 969
= 59 112
imp 971 89
all 972
imp 973 89
imp 204 974
imp 804 975
all 976
= 7 112
imp 978 89
all 979
imp 980 89
* 6 127
s 982
* 983 1
* 258 17
s 985
= 984 986
imp 987 89
all 988
imp 989 89
imp 981 990
all 991
imp 992 89
all 993
imp 994 89
imp 977 995
imp 800 996
all 997
all 998
s 862
+ 907 5
* 1000 1001
+ 17 1002
* 1 1001
+ 1004 17
* 1005 256
+ 1006 5
= 1003 1007
all 1008
all 1009
all 1010
all 1011
* 258 1
= 1013 5
imp 1014 89
all 1015
imp 1016 89
+ 263 5
= 1018 265
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 262 1023
imp 1024 89
imp 1017 1025
imp 272 1026
all 1027
all 1028
all 1029
all 1030
all 1031
= 231 112
imp 1033 89
all 1034
imp 1035 89
= 59 127
imp 1037 89
all 1038
imp 1039 89
imp 839 1040
imp 804 1041
all 1042
= 5 265
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 262 1048
imp 1049 89
= 169 263
imp 1051 89
all 1052
imp 1053 89
* 168 276
s 1055
= 7 1056
imp 1057 89
all 1058
imp 1059 89
* 1 1056
+ 1061 5
= 716 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1060 1067
imp 1068 89
= 112 1062
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1060 1074
imp 1075 89
imp 1069 1076
imp 1054 1077
all 1078
all 1079
imp 1080 89
imp 1050 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 839 1086
imp 1043 1087
imp 1036 1088
all 1089
all 1090
all 1091
all 1092
imp 324 922
all 1094
all 1095
all 1096
all 1097
imp 200 937
all 1099
all 1100
= 388 348
imp 1102 89
all 1103
imp 1104 89
* 387 5
+ 1106 112
= 1107 263
* 387 1
+ 1109 17
= 1110 263
imp 1111 204
imp 1108 1112
imp 1105 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
= 169 256
imp 1121 89
all 1122
imp 1123 89
+ 862 17
= 1125 127
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
= 863 127
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 861 1137
imp 1138 89
imp 1139 104
imp 1132 1140
all 1141
all 1142
all 1143
all 1144
imp 324 884
all 1146
all 1147
all 1148
all 1149
= 7 258
imp 1151 89
all 1152
imp 1153 89
+ 264 5
= 263 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1154 1160
imp 1161 89
imp 1162 104
imp 272 1163
all 1164
all 1165
all 1166
all 1167
all 1168
= 128 5
imp 1170 89
all 1171
imp 1172 89
* 168 127
s 1174
= 7 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 5
= 112 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1069 1188
imp 1054 1189
all 1190
all 1191
imp 1192 89
all 1193
imp 1194 89
imp 1173 1195
imp 846 1196
imp 804 1197
all 1198
all 1199
all 1200
all 1201
s 1106
= 426 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 112
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
= 169 276
imp 1217 89
all 1218
imp 1219 89
* 168 716
s 1221
= 7 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 5
= 418 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
imp 1235 324
imp 1220 1236
all 1237
all 1238
imp 1239 89
imp 1216 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
all 1248
all 1249
all 1250
all 1251
* 168 418
s 1253
= 7 1254
imp 1255 89
all 1256
imp 1257 89
* 1 1254
+ 1259 5
= 287 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
imp 1267 1069
imp 1054 1268
all 1269
all 1270
= 169 112
imp 1272 89
all 1273
imp 1274 89
= 263 1181
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1179 1280
imp 1281 89
imp 1282 1069
imp 1275 1283
imp 1271 1284
all 1285
all 1286
all 1287
all 1288
all 1289
all 1290
all 1291
imp 1220 344
all 1293
all 1294
imp 1216 89
imp 1295 1296
imp 1297 89
imp 1298 89
imp 304 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
= 169 427
imp 1308 89
all 1309
imp 1310 89
imp 1311 344
all 1312
all 1313
* 387 112
s 1315
+ 1316 1
s 387
* 1318 5
s 1319
= 1317 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 1315
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
imp 1333 89
imp 1314 1334
imp 1335 89
imp 1336 89
imp 304 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1307 1345
all 1346
all 1347
imp 1307 89
all 1349
imp 1350 89
all 1351
+ 263 112
= 1353 276
= 169 514
imp 1355 89
all 1356
imp 1357 89
imp 1358 344
all 1359
all 1360
s 287
* 1362 5
s 1363
= 349 1364
imp 1365 89
all 1366
imp 1367 89
* 1 1364
+ 1369 263
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1368 1375
imp 1376 89
imp 1377 89
imp 1361 1378
imp 1379 89
imp 1380 89
imp 304 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
= 388 683
imp 1390 89
all 1391
imp 1392 89
+ 688 127
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1393 1399
imp 1400 89
imp 1401 89
imp 680 1402
imp 1403 89
imp 1404 89
imp 304 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
+ 717 1
= 1414 276
imp 1415 89
all 1416
imp 1417 89
= 127 0
imp 1418 1419
= 282 716
imp 1421 89
all 1422
imp 1423 89
= 288 273
v n15
= 169 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 344
all 1431
all 1432
s 289
* 1434 5
s 1435
= 349 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 263
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1433 1450
imp 1451 89
imp 1452 89
imp 304 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
* 59 418
= 1462 17
imp 1463 89
imp 454 1464
imp 1465 89
imp 1466 89
imp 417 1467
imp 1468 89
imp 1469 89
imp 1461 1470
imp 1471 89
imp 1472 89
imp 1425 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1424 1487
imp 1488 89
imp 1420 1489
imp 1490 89
imp 456 1491
imp 454 1492
imp 1413 1493
imp 1389 1494
imp 1354 1495
all 1496
all 1497
all 1498
all 1499
all 1500
all 1501
all 1502
= 51 0
imp 255 1504
+ 0 112
= 1506 127
= 349 719
imp 1508 89
all 1509
imp 1510 89
+ 724 263
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 715 1520
imp 1521 89
imp 1522 89
imp 304 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 388 238
imp 1532 89
all 1533
imp 1534 89
+ 243 127
= 17 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1535 1541
imp 1542 89
imp 1543 89
imp 784 1544
imp 1545 89
imp 1546 89
imp 304 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
* 59 51
= 1556 17
imp 1557 89
imp 454 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1562 89
imp 1563 89
imp 1531 1564
imp 1565 89
imp 1566 89
imp 1507 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 97 1581
imp 1582 89
imp 1505 1583
imp 1584 89
all 1585
imp 186 89
imp 1587 204
all 1588
all 1589
= 426 238
imp 1591 89
all 1592
imp 1593 89
+ 243 112
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 1602 89
imp 784 1603
imp 1604 89
imp 1605 89
imp 304 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
= 1 51
imp 1614 1615
all 1616
= 426 1320
imp 1618 89
all 1619
imp 1620 89
+ 1325 112
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1314 1630
imp 1631 89
imp 1632 89
imp 304 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
= 169 716
imp 1642 89
all 1643
imp 1644 89
imp 1645 344
all 1646
all 1647
* 348 5
s 1649
= 426 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 112
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1648 1664
imp 1665 89
imp 1666 89
imp 304 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
* 168 1
= 5 1676
imp 1677 89
imp 1675 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1641 1683
all 1684
all 1685
= 388 1650
imp 1687 89
all 1688
imp 1689 89
+ 1655 127
= 17 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1690 1696
imp 1697 89
imp 1698 89
imp 1648 1699
imp 1700 89
imp 1701 89
imp 304 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1675 104
imp 1710 1711
all 1712
all 1713
all 1714
imp 454 456
imp 1413 1716
imp 1389 1717
imp 1354 1718
imp 1491 1719
all 1720
all 1721
all 1722
all 1723
all 1724
all 1725
all 1726
+ 256 17
= 1728 127
= 349 127
imp 1730 89
all 1731
imp 1732 89
= 5 0
imp 1733 1734
= 128 263
imp 1736 89
all 1737
imp 1738 89
+ 716 112
= 1740 418
= 169 389
imp 1742 89
all 1743
imp 1744 89
imp 1745 344
all 1746
all 1747
* 274 5
s 1749
= 388 1750
imp 1751 89
all 1752
imp 1753 89
* 1 1750
+ 1755 127
= 17 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1754 1761
imp 1762 89
imp 1763 89
imp 1748 1764
imp 1765 89
imp 1766 89
imp 304 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
* 59 263
= 1776 17
imp 1777 89
imp 454 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
imp 1783 89
imp 551 1784
imp 1785 89
imp 1786 89
imp 1741 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1739 1801
imp 1802 89
imp 1735 1803
imp 1804 89
= 349 387
imp 1806 89
all 1807
imp 1808 89
imp 1809 191
= 388 263
imp 1811 89
all 1812
imp 1813 89
+ 717 112
= 1815 418
= 169 390
imp 1817 89
all 1818
imp 1819 89
imp 1820 344
all 1821
all 1822
s 274
* 1824 5
s 1825
= 388 1826
imp 1827 89
all 1828
imp 1829 89
* 1 1826
+ 1831 127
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
imp 304 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 460
imp 1852 89
imp 1853 89
imp 551 1854
imp 1855 89
imp 1856 89
imp 1816 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1814 1871
imp 1872 89
imp 1810 1873
imp 1874 89
s 348
+ 1876 1
= 1877 387
imp 1878 89
all 1879
imp 1880 89
imp 1881 216
= 1815 681
= 169 1434
imp 1884 89
all 1885
imp 1886 89
imp 1887 344
all 1888
all 1889
s 524
* 1891 5
s 1892
= 349 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 263
= 17 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
imp 1906 89
imp 1890 1907
imp 1908 89
imp 1909 89
imp 304 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
+ 263 127
* 59 1919
= 1920 17
imp 1921 89
imp 454 1922
imp 1923 89
imp 1924 89
imp 1851 1925
imp 1926 89
imp 1927 89
imp 1918 1928
imp 1929 89
imp 1930 89
imp 1883 1931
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
imp 1105 1945
imp 1946 89
imp 1882 1947
imp 1948 89
imp 1875 1949
imp 1805 1950
imp 1729 1951
all 1952
all 1953
all 1954
all 1955
all 1956
imp 1307 804
all 1958
all 1959
= 426 17
imp 1961 89
all 1962
imp 1963 89
imp 1964 191
imp 1413 460
imp 1966 89
imp 1967 89
imp 1389 1968
imp 1969 89
imp 1970 89
imp 1354 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 933 1985
imp 1986 89
imp 1965 1987
imp 1988 89
imp 1989 191
imp 1964 1990
all 1991
all 1992
all 1993
= 388 112
imp 1995 89
all 1996
imp 1997 89
imp 1998 1734
= 113 127
imp 2000 89
all 2001
imp 2002 89
+ 276 112
= 2004 716
= 349 1750
imp 2006 89
all 2007
imp 2008 89
+ 1755 263
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2009 2015
imp 2016 89
imp 2017 89
imp 1748 2018
imp 2019 89
imp 2020 89
imp 304 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
= 388 1364
imp 2030 89
all 2031
imp 2032 89
+ 1369 127
= 17 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2033 2039
imp 2040 89
imp 2041 89
imp 1361 2042
imp 2043 89
imp 2044 89
imp 304 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 1781
imp 2054 89
imp 2055 89
imp 2029 2056
imp 2057 89
imp 2058 89
imp 2005 2059
imp 2060 89
imp 2061 89
all 2062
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
imp 2003 2073
imp 2074 89
imp 1999 2075
imp 2076 89
imp 1998 191
imp 2053 460
imp 2079 89
imp 2080 89
imp 2029 2081
imp 2082 89
imp 2083 89
imp 2005 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2003 2098
imp 2099 89
imp 2078 2100
imp 2101 89
imp 2102 104
imp 2077 2103
all 2104
all 2105
all 2106
all 2107
imp 180 1504
= 672 127
imp 744 1561
imp 2111 89
imp 2112 89
imp 1531 2113
imp 2114 89
imp 2115 89
imp 2110 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 92 2130
imp 2131 89
imp 2109 2132
imp 2133 89
all 2134
= 388 256
imp 2136 89
all 2137
imp 2138 89
imp 2139 191
= 426 127
imp 2141 89
all 2142
imp 2143 89
+ 427 112
= 2145 716
= 169 524
imp 2147 89
all 2148
imp 2149 89
imp 2150 344
all 2151
all 2152
s 1362
* 2154 5
s 2155
= 388 2156
imp 2157 89
all 2158
imp 2159 89
* 1 2156
+ 2161 127
= 17 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2160 2167
imp 2168 89
imp 2169 89
imp 2153 2170
imp 2171 89
imp 2172 89
imp 304 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 460
imp 2182 89
imp 2183 89
imp 2029 2184
imp 2185 89
imp 2186 89
imp 2146 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2144 2201
imp 2202 89
imp 2140 2203
imp 2204 89
+ 1318 1
= 2206 256
imp 2207 89
all 2208
imp 2209 89
imp 2210 216
= 426 387
imp 2212 89
all 2213
imp 2214 89
= 2145 717
= 349 1826
imp 2217 89
all 2218
imp 2219 89
+ 1831 263
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
imp 1823 2229
imp 2230 89
imp 2231 89
imp 304 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2181 1925
imp 2241 89
imp 2242 89
imp 2240 2243
imp 2244 89
imp 2245 89
imp 2216 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2215 2260
imp 2261 89
imp 2211 2262
imp 2263 89
imp 2205 2264
imp 2077 2265
all 2266
all 2267
all 2268
all 2269
imp 1989 89
all 2271
imp 2272 89
all 2273
all 2274
= 112 485
imp 2276 89
all 2277
imp 2278 89
imp 2279 104
imp 2279 89
imp 2281 1734
imp 2282 89
imp 2280 2283
imp 2284 89
imp 2285 89
imp 2102 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
all 2294
all 2295
= 1414 263
imp 2297 89
all 2298
imp 2299 89
imp 2300 191
+ 263 1
= 2302 716
imp 2303 89
all 2304
imp 2305 89
+ 418 112
= 2307 273
= 388 526
imp 2309 89
all 2310
imp 2311 89
+ 531 127
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 2320 89
imp 523 2321
imp 2322 89
imp 2323 89
imp 304 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 460
imp 2333 89
imp 2334 89
imp 1461 2335
imp 2336 89
imp 2337 89
imp 2308 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2306 2352
imp 2353 89
imp 2301 2354
imp 2355 89
= 263 485
imp 2357 89
all 2358
imp 2359 89
imp 2360 490
imp 2360 89
imp 2362 493
imp 2363 89
imp 2361 2364
imp 2365 89
imp 2366 89
imp 2356 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 1814 191
= 2302 127
imp 2374 89
all 2375
imp 2376 89
= 2307 716
imp 2029 2335
imp 2379 89
imp 2380 89
imp 2378 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2377 2395
imp 2396 89
imp 2373 2397
imp 2398 89
imp 2399 612
imp 2400 89
imp 2401 89
imp 2372 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
all 2413
all 2414
all 2415
= 7 276
imp 2417 89
all 2418
imp 2419 89
+ 1434 1
= 2421 276
imp 2422 89
all 2423
imp 2424 89
imp 2425 191
= 282 289
imp 2427 89
all 2428
imp 2429 89
= 288 350
v n21
= 169 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 344
all 2437
all 2438
v n19
s 2440
* 2441 5
s 2442
= 349 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 263
= 17 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
imp 2456 89
imp 2439 2457
imp 2458 89
imp 2459 89
imp 304 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 463
imp 2469 89
imp 2470 89
imp 2431 2471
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
imp 2482 89
all 2483
imp 2484 89
imp 2430 2485
imp 2486 89
imp 2426 2487
imp 2488 89
imp 2489 498
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
= 349 514
imp 2495 89
all 2496
imp 2497 89
imp 2498 191
+ 514 1
= 2500 263
imp 2501 89
all 2502
imp 2503 89
+ 379 112
= 2505 418
= 169 2440
imp 2507 89
all 2508
imp 2509 89
imp 2510 344
all 2511
all 2512
v n17
s 2514
* 2515 5
s 2516
= 388 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 127
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2513 2531
imp 2532 89
imp 2533 89
imp 304 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 460
imp 2543 89
imp 2544 89
imp 551 2545
imp 2546 89
imp 2547 89
imp 2506 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2504 2562
imp 2563 89
imp 2499 2564
imp 2565 89
imp 2566 612
imp 2567 89
imp 2568 89
imp 2494 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 642
imp 2578 89
imp 2579 89
imp 272 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2420 2588
all 2589
imp 2590 89
imp 1698 2591
imp 2592 89
imp 2593 89
imp 251 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
+ 681 1
= 2603 276
imp 2604 89
all 2605
imp 2606 89
imp 2607 191
= 282 418
imp 2609 89
all 2610
imp 2611 89
= 288 514
= 349 561
imp 2614 89
all 2615
imp 2616 89
+ 566 263
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 89
imp 558 2626
imp 2627 89
imp 2628 89
imp 304 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 463
imp 2638 89
imp 2639 89
imp 2613 2640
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
imp 2651 89
all 2652
imp 2653 89
imp 2612 2654
imp 2655 89
imp 2608 2656
imp 2657 89
imp 2658 498
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
= 349 276
imp 2664 89
all 2665
imp 2666 89
imp 2667 191
= 282 263
imp 2669 89
all 2670
imp 2671 89
= 288 418
imp 551 463
imp 2674 89
imp 2675 89
imp 2673 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2672 2690
imp 2691 89
imp 2668 2692
imp 2693 89
imp 2694 612
imp 2695 89
imp 2696 89
imp 2663 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
s 672
+ 2706 1
* 1876 5
s 2708
= 2707 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 672
= 17 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
= 7 427
imp 2723 89
all 2724
imp 2725 89
imp 2726 2588
all 2727
imp 2728 89
imp 2722 2729
imp 2730 89
imp 2731 89
imp 251 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2705 2740
imp 2602 2741
all 2742
all 2743
all 2744
all 2745
all 2746
= 7 263
imp 2748 89
all 2749
imp 2750 89
+ 390 1
= 2752 276
imp 2753 89
all 2754
imp 2755 89
imp 2756 191
= 282 389
imp 2758 89
all 2759
imp 2760 89
= 288 1426
v n20
= 169 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 344
all 2768
all 2769
s 305
* 2771 5
s 2772
= 349 2773
imp 2774 89
all 2775
imp 2776 89
* 1 2773
+ 2778 263
= 17 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2777 2784
imp 2785 89
imp 2786 89
imp 2770 2787
imp 2788 89
imp 2789 89
imp 304 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 463
imp 2799 89
imp 2800 89
imp 2762 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2761 2815
imp 2816 89
imp 2757 2817
imp 2818 89
imp 2819 498
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
= 349 273
imp 2825 89
all 2826
imp 2827 89
imp 2828 191
+ 273 1
= 2830 263
imp 2831 89
all 2832
imp 2833 89
+ 289 112
= 2835 418
= 388 353
imp 2837 89
all 2838
imp 2839 89
+ 358 127
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2840 2846
imp 2847 89
imp 2848 89
imp 347 2849
imp 2850 89
imp 2851 89
imp 304 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 460
imp 2861 89
imp 2862 89
imp 551 2863
imp 2864 89
imp 2865 89
imp 2836 2866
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
imp 2834 2880
imp 2881 89
imp 2829 2882
imp 2883 89
imp 2884 612
imp 2885 89
imp 2886 89
imp 2824 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 642
imp 2896 89
imp 2897 89
imp 272 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2751 2906
all 2907
imp 2908 89
imp 1216 2909
imp 2910 89
imp 2911 89
imp 251 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
= 7 348
imp 2924 89
all 2925
imp 2926 89
imp 2927 2906
all 2928
imp 2929 89
imp 1629 2930
imp 2931 89
imp 2932 89
imp 251 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2923 2944
all 2945
+ 524 1
= 2947 276
imp 2948 89
all 2949
imp 2950 89
imp 2951 191
= 282 514
imp 2953 89
all 2954
imp 2955 89
= 288 379
= 349 2517
imp 2958 89
all 2959
imp 2960 89
+ 2522 263
= 17 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 2969 89
imp 2513 2970
imp 2971 89
imp 2972 89
imp 304 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 463
imp 2982 89
imp 2983 89
imp 2957 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2956 2998
imp 2999 89
imp 2952 3000
imp 3001 89
imp 3002 498
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
= 349 287
imp 3008 89
all 3009
imp 3010 89
imp 3011 191
+ 287 1
= 3013 263
imp 3014 89
all 3015
imp 3016 89
+ 389 112
= 3018 418
= 169 2514
imp 3020 89
all 3021
imp 3022 89
imp 3023 344
all 3024
all 3025
s 1426
* 3027 5
s 3028
= 388 3029
imp 3030 89
all 3031
imp 3032 89
* 1 3029
+ 3034 127
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3033 3040
imp 3041 89
imp 3042 89
imp 3026 3043
imp 3044 89
imp 3045 89
imp 304 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 460
imp 3055 89
imp 3056 89
imp 551 3057
imp 3058 89
imp 3059 89
imp 3019 3060
imp 3061 89
imp 3062 89
all 3063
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
imp 3017 3074
imp 3075 89
imp 3012 3076
imp 3077 89
imp 3078 612
imp 3079 89
imp 3080 89
imp 3007 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 642
imp 3090 89
imp 3091 89
imp 272 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 255 3100
all 3101
imp 3102 89
imp 1602 3103
imp 3104 89
imp 3105 89
imp 251 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
ind 2923
hyp
spec 3115 0 3119
imp 3007 615
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 642
imp 3129 89
imp 3130 89
imp 272 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 255 3139
all 3140
imp 3141 89
imp 251 3142
imp 3143 89
imp 3144 89
imp 251 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
spec 668 5 3119
spec 3153 1 3154
mp 667 3120 3155
intro 3156
mp 3117 3118 3157
= 426 2709
imp 3159 89
all 3160
imp 3161 89
+ 2714 112
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 3170 2729
imp 3171 89
imp 3172 89
imp 251 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 2705 89
all 3185
+ 1362 1
= 3187 263
imp 3188 89
all 3189
imp 3190 89
imp 3191 191
= 2302 287
imp 3193 89
all 3194
imp 3195 89
= 2307 389
= 349 3029
imp 3198 89
all 3199
imp 3200 89
+ 3034 263
= 17 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3201 3207
imp 3208 89
imp 3209 89
imp 3026 3210
imp 3211 89
imp 3212 89
imp 304 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 2335
imp 3222 89
imp 3223 89
imp 3197 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3196 3238
imp 3239 89
imp 3192 3240
imp 3241 89
imp 3242 2367
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
= 388 716
imp 3248 89
all 3249
imp 3250 89
imp 3251 191
+ 716 1
= 3253 127
imp 3254 89
all 3255
imp 3256 89
+ 273 112
= 3258 716
= 388 1436
imp 3260 89
all 3261
imp 3262 89
+ 1441 127
= 17 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3263 3269
imp 3270 89
imp 3271 89
imp 1433 3272
imp 3273 89
imp 3274 89
imp 304 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 460
imp 3284 89
imp 3285 89
imp 2029 3286
imp 3287 89
imp 3288 89
imp 3259 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3257 3303
imp 3304 89
imp 3252 3305
imp 3306 89
imp 3307 612
imp 3308 89
imp 3309 89
imp 3247 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
= 275 263
imp 3322 89
all 3323
imp 3324 89
imp 3325 191
= 2302 273
imp 3327 89
all 3328
imp 3329 89
= 2307 289
imp 378 2335
imp 3332 89
imp 3333 89
imp 3331 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3330 3348
imp 3349 89
imp 3326 3350
imp 3351 89
imp 3352 2367
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 2402
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
all 3368
spec 2415 112 3119
spec 3369 17 3370
spec 3321 5 3371
s 427
* 3373 5
s 3374
= 426 3375
imp 3376 89
all 3377
imp 3378 89
* 1 3375
+ 3380 112
= 17 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
= 7 717
imp 3389 89
all 3390
imp 3391 89
+ 559 1
= 3393 276
imp 3394 89
all 3395
imp 3396 89
imp 3397 191
= 282 379
imp 3399 89
all 3400
imp 3401 89
= 288 2514
v n22
= 169 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 344
all 3409
all 3410
s 2763
* 3412 5
s 3413
= 349 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 263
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
imp 304 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 463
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
imp 3460 498
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
= 349 389
imp 3466 89
all 3467
imp 3468 89
imp 3469 191
+ 389 1
= 3471 263
imp 3472 89
all 3473
imp 3474 89
+ 1426 112
= 3476 418
= 388 2773
imp 3478 89
all 3479
imp 3480 89
+ 2778 127
= 17 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3481 3487
imp 3488 89
imp 3489 89
imp 2770 3490
imp 3491 89
imp 3492 89
imp 304 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 460
imp 3502 89
imp 3503 89
imp 551 3504
imp 3505 89
imp 3506 89
imp 3477 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3475 3521
imp 3522 89
imp 3470 3523
imp 3524 89
imp 3525 612
imp 3526 89
imp 3527 89
imp 3465 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 642
imp 3537 89
imp 3538 89
imp 272 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3392 3547
all 3548
imp 3549 89
imp 3388 3550
imp 3551 89
imp 3552 89
imp 251 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
spec 3562 8 3119
= 349 429
imp 3566 89
all 3567
imp 3568 89
+ 434 263
= 17 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3569 3575
imp 3576 89
= 7 716
imp 3578 89
all 3579
imp 3580 89
imp 3581 3547
all 3582
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 251 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
= 3187 716
imp 3596 89
all 3597
imp 3598 89
imp 3599 191
= 3253 287
imp 3601 89
all 3602
imp 3603 89
= 3258 389
imp 3221 3286
imp 3606 89
imp 3607 89
imp 3605 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3604 3622
imp 3623 89
imp 3600 3624
imp 3625 89
= 716 485
imp 3627 89
all 3628
imp 3629 89
imp 3630 490
imp 3630 89
imp 3632 493
imp 3633 89
imp 3631 3634
imp 3635 89
imp 3636 89
imp 3626 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
+ 427 1
= 3643 716
imp 3644 89
all 3645
imp 3646 89
imp 3647 191
= 3253 276
imp 3649 89
all 3650
imp 3651 89
= 3258 287
= 349 392
imp 3654 89
all 3655
imp 3656 89
+ 397 263
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3657 3663
imp 3664 89
imp 3665 89
imp 386 3666
imp 3667 89
imp 3668 89
imp 304 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 3286
imp 3678 89
imp 3679 89
imp 3653 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3652 3694
imp 3695 89
imp 3648 3696
imp 3697 89
imp 3698 612
imp 3699 89
imp 3700 89
imp 3642 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
s 1353
+ 3710 1
= 3711 3375
imp 3712 89
all 3713
imp 3714 89
+ 3380 1353
= 17 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3715 3721
imp 3722 89
imp 3723 3550
imp 3724 89
imp 3725 89
imp 251 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3709 3734
imp 3595 3735
= 7 418
imp 3737 89
all 3738
imp 3739 89
+ 3027 1
= 3741 276
imp 3742 89
all 3743
imp 3744 89
imp 3745 191
= 282 1426
imp 3747 89
all 3748
imp 3749 89
= 288 305
v n23
= 169 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 344
all 3757
all 3758
s 2432
* 3760 5
s 3761
= 349 3762
imp 3763 89
all 3764
imp 3765 89
* 1 3762
+ 3767 263
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3766 3773
imp 3774 89
imp 3775 89
imp 3759 3776
imp 3777 89
imp 3778 89
imp 304 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 463
imp 3788 89
imp 3789 89
imp 3751 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3750 3804
imp 3805 89
imp 3746 3806
imp 3807 89
imp 3808 498
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
= 349 289
imp 3814 89
all 3815
imp 3816 89
imp 3817 191
+ 289 1
= 3819 263
imp 3820 89
all 3821
imp 3822 89
+ 350 112
= 3824 418
= 388 2443
imp 3826 89
all 3827
imp 3828 89
+ 2448 127
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3829 3835
imp 3836 89
imp 3837 89
imp 2439 3838
imp 3839 89
imp 3840 89
imp 304 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 460
imp 3850 89
imp 3851 89
imp 551 3852
imp 3853 89
imp 3854 89
imp 3825 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3823 3869
imp 3870 89
imp 3818 3871
imp 3872 89
imp 3873 612
imp 3874 89
imp 3875 89
imp 3813 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 642
imp 3885 89
imp 3886 89
imp 272 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3740 3895
all 3896
imp 3897 89
imp 732 3898
imp 3899 89
imp 3900 89
imp 251 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
= 275 418
imp 3910 89
all 3911
imp 3912 89
imp 3913 191
= 509 273
imp 3915 89
all 3916
imp 3917 89
= 515 289
imp 378 589
imp 3920 89
imp 3921 89
imp 3919 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3918 3936
imp 3937 89
imp 3914 3938
imp 3939 89
= 418 485
imp 3941 89
all 3942
imp 3943 89
imp 3944 490
imp 3944 89
imp 3946 493
imp 3947 89
imp 3945 3948
imp 3949 89
imp 3950 89
imp 3940 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
= 1414 418
imp 3957 89
all 3958
imp 3959 89
imp 3960 191
= 509 716
imp 3962 89
all 3963
imp 3964 89
= 515 273
imp 1461 589
imp 3967 89
imp 3968 89
imp 3966 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3965 3983
imp 3984 89
imp 3961 3985
imp 3986 89
imp 3987 612
imp 3988 89
imp 3989 89
imp 3956 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
s 717
* 3999 5
s 4000
= 2707 4001
imp 4002 89
all 4003
imp 4004 89
* 1 4001
+ 4006 672
= 17 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 4005 4012
imp 4013 89
= 7 681
imp 4015 89
all 4016
imp 4017 89
imp 4018 3895
all 4019
imp 4020 89
imp 4014 4021
imp 4022 89
imp 4023 89
imp 251 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 3998 4032
imp 3909 4033
all 4034
+ 351 1
= 4036 276
imp 4037 89
all 4038
imp 4039 89
imp 4040 191
= 282 350
imp 4042 89
all 4043
imp 4044 89
= 288 2440
v n24
= 169 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 344
all 4052
all 4053
s 3404
* 4055 5
s 4056
= 349 4057
imp 4058 89
all 4059
imp 4060 89
* 1 4057
+ 4062 263
= 17 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4061 4068
imp 4069 89
imp 4070 89
imp 4054 4071
imp 4072 89
imp 4073 89
imp 304 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 463
imp 4083 89
imp 4084 89
imp 4046 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4045 4099
imp 4100 89
imp 4041 4101
imp 4102 89
imp 4103 498
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
= 349 379
imp 4109 89
all 4110
imp 4111 89
imp 4112 191
+ 379 1
= 4114 263
imp 4115 89
all 4116
imp 4117 89
+ 2514 112
= 4119 418
= 388 3414
imp 4121 89
all 4122
imp 4123 89
+ 3419 127
= 17 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 89
imp 3411 4133
imp 4134 89
imp 4135 89
imp 304 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 460
imp 4145 89
imp 4146 89
imp 551 4147
imp 4148 89
imp 4149 89
imp 4120 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4118 4164
imp 4165 89
imp 4113 4166
imp 4167 89
imp 4168 612
imp 4169 89
imp 4170 89
imp 4108 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 642
imp 4180 89
imp 4181 89
imp 272 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 2420 4190
all 4191
imp 4192 89
imp 1698 4193
imp 4194 89
imp 4195 89
imp 251 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 2726 4190
all 4205
imp 4206 89
imp 2722 4207
imp 4208 89
imp 4209 89
imp 251 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 3089 4218
imp 4204 4219
all 4220
all 4221
+ 2515 1
= 4223 276
imp 4224 89
all 4225
imp 4226 89
imp 4227 191
= 282 2514
imp 4229 89
all 4230
imp 4231 89
= 288 2763
v n25
= 169 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 344
all 4239
all 4240
s 3752
* 4242 5
s 4243
= 349 4244
imp 4245 89
all 4246
imp 4247 89
* 1 4244
+ 4249 263
= 17 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
imp 4257 89
imp 4241 4258
imp 4259 89
imp 4260 89
imp 304 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 463
imp 4270 89
imp 4271 89
imp 4233 4272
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
imp 4283 89
all 4284
imp 4285 89
imp 4232 4286
imp 4287 89
imp 4228 4288
imp 4289 89
imp 4290 498
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 2569
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 642
imp 4304 89
imp 4305 89
imp 272 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 2420 4314
all 4315
imp 4316 89
imp 1698 4317
imp 4318 89
imp 4319 89
imp 251 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 2824 2697
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 2726 4314
all 4337
imp 4338 89
imp 2722 4339
imp 4340 89
imp 4341 89
imp 251 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4336 4350
imp 4328 4351
all 4352
all 4353
all 4354
spec 2746 127 3119
spec 4355 112 4356
spec 4222 17 4357
spec 4035 5 4358
spec 3736 1 4359
mp 2602 4360 3119
mp 2705 4361 3119
mp 2740 3565 4362
intro 4363
mp 3564 3119 4364
intro 4365
gen 4366
mp 3186 3372 4367
intro 4368
dne 4369
mp 3184 3119 4370
intro 4371
gen 4372
mp 2922 3119 4373
intro 4374
dne 4375
intro 4376
gen 4377
mp 2946 3158 4378
gen 4379
gen 4380
intro 4381
s 1919
+ 4383 1
= 4384 3375
imp 4385 89
all 4386
imp 4387 89
+ 3380 1919
= 17 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4388 4394
imp 4395 89
imp 4396 3550
imp 4397 89
imp 4398 89
imp 251 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
+ 276 263
s 4408
+ 4409 1
= 4410 4001
imp 4411 89
all 4412
imp 4413 89
+ 4006 4408
= 17 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4414 4420
imp 4421 89
imp 4422 4021
imp 4423 89
imp 4424 89
imp 251 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
= 169 1362
imp 4434 89
all 4435
imp 4436 89
= 7 939
imp 4438 89
all 4439
imp 4440 89
* 1 939
+ 4442 5
= 276 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4441 4448
imp 4449 89
imp 4450 324
imp 4437 4451
all 4452
all 4453
imp 4454 89
imp 4422 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
s 681
* 4463 5
s 4464
= 426 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 112
= 17 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
= 169 274
imp 4479 89
all 4480
imp 4481 89
imp 1069 324
imp 4482 4483
all 4484
all 4485
imp 4486 89
imp 4478 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
+ 112 17
= 287 1228
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 1226 4501
imp 4502 89
imp 4503 324
imp 1220 4504
all 4505
all 4506
imp 4507 89
imp 1216 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
all 4516
all 4517
spec 1251 5 3119
spec 4518 1 4519
spec 1249 387 4520
spec 4495 4496 4521
+ 716 276
s 4523
+ 4524 1
= 4525 4465
imp 4526 89
all 4527
imp 4528 89
+ 4470 4523
= 17 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4529 4535
imp 4536 89
= 7 1362
imp 4538 89
all 4539
imp 4540 89
imp 4541 4190
all 4542
imp 4543 89
imp 4537 4544
imp 4545 89
imp 4546 89
imp 251 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
+ 418 716
s 4556
+ 4557 1
= 4558 2156
imp 4559 89
all 4560
imp 4561 89
+ 2161 4556
= 17 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4562 4568
imp 4569 89
= 7 274
imp 4571 89
all 4572
imp 4573 89
= 349 1426
imp 4575 89
all 4576
imp 4577 89
imp 4578 191
+ 1426 1
= 4580 263
imp 4581 89
all 4582
imp 4583 89
+ 305 112
= 4585 418
= 388 3762
imp 4587 89
all 4588
imp 4589 89
+ 3767 127
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
imp 3759 4599
imp 4600 89
imp 4601 89
imp 304 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 460
imp 4611 89
imp 4612 89
imp 551 4613
imp 4614 89
imp 4615 89
imp 4586 4616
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
imp 4584 4630
imp 4631 89
imp 4579 4632
imp 4633 89
imp 4634 612
imp 4635 89
imp 4636 89
imp 4295 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 642
imp 4646 89
imp 4647 89
imp 272 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4574 4656
all 4657
imp 4658 89
imp 4570 4659
imp 4660 89
imp 4661 89
imp 251 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
= 112 244
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 242 4675
imp 4676 89
= 112 4530
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4529 4682
imp 4683 89
= 276 265
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 262 4689
imp 4690 89
= 276 634
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 632 4696
imp 4697 89
imp 4698 89
imp 4179 4699
imp 4700 89
imp 4701 89
imp 4691 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4541 4710
all 4711
imp 4712 89
imp 4684 4713
imp 4714 89
imp 4715 89
imp 4677 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
spec 4668 5 3119
spec 4719 1 3119
* 51 112
s 4724
= 231 4725
imp 4726 89
all 4727
imp 4728 89
* 1 4725
+ 4730 0
= 127 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4729 4736
imp 4737 89
= 231 717
imp 4739 89
all 4740
imp 4741 89
= 231 681
imp 4743 89
all 4744
imp 4745 89
* 51 127
s 4747
= 7 4748
imp 4749 89
all 4750
imp 4751 89
* 1 4748
+ 4753 5
= 263 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4752 4759
imp 4760 89
* 51 17
s 4762
= 7 4763
imp 4764 89
all 4765
imp 4766 89
* 1 4763
+ 4768 5
= 112 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
imp 4761 4776
imp 4746 4777
spec 4453 0 3119
spec 4778 0 4779
spec 235 276 3119
mp 4742 4780 4781
mp 4738 4782 3119
mp 251 3119 4783
mp 4422 3119 3119
= 1 716
imp 4786 89
* 256 276
s 4788
= 169 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 17
= 716 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
* 626 276
s 4803
= 625 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 18
= 716 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
imp 4817 89
imp 3884 4818
imp 4819 89
imp 4820 89
imp 4802 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
= 7 287
imp 4829 89
all 4830
imp 4831 89
* 256 716
s 4833
= 169 4834
imp 4835 89
all 4836
imp 4837 89
* 1 4834
+ 4839 17
= 418 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4838 4845
imp 4846 89
* 626 716
s 4848
= 625 4849
imp 4850 89
all 4851
imp 4852 89
* 1 4849
+ 4854 18
= 418 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4853 4860
imp 4861 89
imp 4862 89
imp 4179 4863
imp 4864 89
imp 4865 89
imp 4847 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4832 4874
spec 4875 1 3119
mp 3740 4876 3119
* 387 263
s 4878
= 169 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 17
= 276 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
= 4036 716
imp 4893 89
all 4894
imp 4895 89
imp 4896 191
= 3253 350
imp 4898 89
all 4899
imp 4900 89
= 3258 2440
imp 4082 3286
imp 4903 89
imp 4904 89
imp 4902 4905
imp 4906 89
imp 4907 89
all 4908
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
imp 4901 4919
imp 4920 89
imp 4897 4921
imp 4922 89
imp 4923 3637
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
= 3643 379
imp 4929 89
all 4930
imp 4931 89
imp 4932 191
= 4114 276
imp 4934 89
all 4935
imp 4936 89
= 4119 287
imp 3677 4147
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
imp 4959 612
imp 4960 89
imp 4961 89
imp 4928 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
* 1318 263
s 4971
= 625 4972
imp 4973 89
all 4974
imp 4975 89
* 1 4972
+ 4977 18
= 276 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4976 4983
imp 4984 89
imp 4985 89
imp 4970 4986
imp 4987 89
imp 4988 89
imp 4892 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
* 348 276
s 4998
= 169 4999
imp 5000 89
all 5001
imp 5002 89
* 1 4999
+ 5004 17
= 716 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5003 5010
imp 5011 89
= 4223 418
imp 5013 89
all 5014
imp 5015 89
imp 5016 191
= 509 2514
imp 5018 89
all 5019
imp 5020 89
= 515 2763
imp 4269 589
imp 5023 89
imp 5024 89
imp 5022 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5021 5039
imp 5040 89
imp 5017 5041
imp 5042 89
imp 5043 3951
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
= 1414 1426
imp 5049 89
all 5050
imp 5051 89
imp 5052 191
= 4580 716
imp 5054 89
all 5055
imp 5056 89
= 4585 273
imp 1461 4613
imp 5059 89
imp 5060 89
imp 5058 5061
imp 5062 89
imp 5063 89
all 5064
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
imp 5057 5075
imp 5076 89
imp 5053 5077
imp 5078 89
imp 5079 612
imp 5080 89
imp 5081 89
imp 5048 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
* 1876 276
s 5091
= 625 5092
imp 5093 89
all 5094
imp 5095 89
* 1 5092
+ 5097 18
= 716 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
imp 5105 89
imp 5090 5106
imp 5107 89
imp 5108 89
imp 5012 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
= 426 4879
imp 5118 89
all 5119
imp 5120 89
+ 4884 112
= 276 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
s 135
+ 5130 1
= 5131 4972
imp 5132 89
all 5133
imp 5134 89
+ 4977 135
= 276 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5135 5141
imp 5142 89
imp 5143 89
imp 4970 5144
imp 5145 89
imp 5146 89
imp 5129 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
spec 5115 5 3119
spec 5150 1 3119
= 426 274
imp 5155 89
all 5156
imp 5157 89
= 388 524
imp 5159 89
all 5160
imp 5161 89
* 387 716
s 5163
= 7 5164
imp 5165 89
all 5166
imp 5167 89
* 1 5164
+ 5169 5
= 418 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5168 5175
imp 5176 89
= 7 4879
imp 5178 89
all 5179
imp 5180 89
+ 4884 5
= 276 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 5177 5189
imp 5162 5190
imp 1820 1268
all 5192
spec 5193 17 3119
spec 5191 5 5194
mp 5158 5195 3119
mp 4802 5196 3119
mp 272 3119 5197
mp 3884 3119 3119
+ 626 1
= 5200 274
imp 5201 89
all 5202
imp 5203 89
= 2206 524
imp 5205 89
all 5206
imp 5207 89
* 1318 716
s 5209
= 7 5210
imp 5211 89
all 5212
imp 5213 89
* 1 5210
+ 5215 5
= 418 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5214 5221
imp 5222 89
= 7 4972
imp 5224 89
all 5225
imp 5226 89
+ 4977 5
= 276 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5227 5233
imp 5234 89
imp 5223 5235
imp 5208 5236
spec 5193 168 3119
spec 5237 8 5238
= 426 273
imp 5240 89
all 5241
imp 5242 89
= 388 5
imp 5244 89
all 5245
imp 5246 89
= 2206 6
imp 5248 89
all 5249
imp 5250 89
imp 5247 5251
spec 175 168 3119
spec 5252 287 5253
mp 5243 5254 3119
mp 5204 5239 5255
mp 4817 5256 3119
mp 641 5199 5257
intro 5258
mp 3886 5198 5259
intro 5260
mp 3889 5154 5261
intro 5262
mp 5152 5153 5263
intro 5264
intro 5265
mp 4817 3119 3119
intro 5267
intro 5268
mp 4819 3119 5269
intro 5270
dne 5271
mp 4817 5266 5272
intro 5273
intro 5199
intro 5275
mp 4819 3119 5276
intro 5277
dne 5278
mp 3884 5274 5279
intro 5280
mp 4820 3119 3119
intro 5282
intro 5283
mp 4822 3119 5284
intro 5285
dne 5286
mp 4820 5281 5287
intro 5288
mp 4802 3119 3119
intro 5290
intro 5291
mp 4822 3119 5292
intro 5293
dne 5294
mp 4802 5289 5295
intro 5296
mp 4823 5297 3119
mp 5117 3119 5298
intro 5299
gen 5300
mp 4825 3119 5301
intro 5302
dne 5303
mp 4997 3119 5304
intro 5305
gen 5306
mp 4828 4877 5307
intro 5308
dne 5309
intro 5310
= 8 418
imp 5312 89
all 5313
imp 5314 89
spec 210 1 3119
spec 209 716 5316
spec 827 1 3119
spec 826 716 5318
mp 4018 5319 3119
mp 5315 5317 5320
mp 4787 5321 3119
mp 3740 5311 5322
mp 3895 3119 5323
intro 5324
= 169 942
imp 5326 89
all 5327
imp 5328 89
* 1 942
+ 5330 17
= 276 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
* 626 263
s 5339
= 625 5340
imp 5341 89
all 5342
imp 5343 89
* 1 5340
+ 5345 18
= 276 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 5344 5351
imp 5352 89
imp 5353 89
imp 4179 5354
imp 5355 89
imp 5356 89
imp 5338 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
= 1 5
refl 1
law 5367
subst 5366 1 716 3119 5368
* 1362 112
s 5370
= 2603 5371
imp 5372 89
all 5373
imp 5374 89
* 1 5371
+ 5376 418
= 127 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5375 5382
imp 5383 89
= 3393 389
imp 5385 89
all 5386
imp 5387 89
imp 5388 191
= 3471 379
imp 5390 89
all 5391
imp 5392 89
= 3476 2514
imp 3439 3504
imp 5395 89
imp 5396 89
imp 5394 5397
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
imp 5393 5411
imp 5412 89
imp 5389 5413
imp 5414 89
= 389 485
imp 5416 89
all 5417
imp 5418 89
imp 5419 490
imp 5419 89
imp 5421 493
imp 5422 89
imp 5420 5423
imp 5424 89
imp 5425 89
imp 5415 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
= 2947 389
imp 5432 89
all 5433
imp 5434 89
imp 5435 191
= 3471 514
imp 5437 89
all 5438
imp 5439 89
= 3476 379
imp 2981 3504
imp 5442 89
imp 5443 89
imp 5441 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5440 5458
imp 5459 89
imp 5436 5460
imp 5461 89
imp 5462 612
imp 5463 89
imp 5464 89
imp 5431 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
+ 418 5
s 5474
+ 5475 1
* 2154 112
s 5477
= 5476 5478
imp 5479 89
all 5480
imp 5481 89
* 1 5478
+ 5483 5474
= 127 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5482 5489
imp 5490 89
imp 5491 89
imp 5473 5492
imp 5493 89
imp 5494 89
imp 5384 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
* 274 127
s 5501
= 169 5502
imp 5503 89
all 5504
imp 5505 89
* 1 5502
+ 5507 17
= 263 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5506 5513
imp 5514 89
= 3741 289
imp 5516 89
all 5517
imp 5518 89
imp 5519 191
= 3819 1426
imp 5521 89
all 5522
imp 5523 89
= 3824 305
imp 3787 3852
imp 5526 89
imp 5527 89
imp 5525 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5524 5542
imp 5543 89
imp 5520 5544
imp 5545 89
= 289 485
imp 5547 89
all 5548
imp 5549 89
imp 5550 490
imp 5550 89
imp 5552 493
imp 5553 89
imp 5551 5554
imp 5555 89
imp 5556 89
imp 5546 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
= 2752 289
imp 5563 89
all 5564
imp 5565 89
imp 5566 191
= 3819 389
imp 5568 89
all 5569
imp 5570 89
= 3824 1426
imp 2798 3852
imp 5573 89
imp 5574 89
imp 5572 5575
imp 5576 89
imp 5577 89
all 5578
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
imp 5571 5589
imp 5590 89
imp 5567 5591
imp 5592 89
imp 5593 612
imp 5594 89
imp 5595 89
imp 5562 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
* 1824 127
s 5605
= 625 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 18
= 263 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
imp 5619 89
imp 5604 5620
imp 5621 89
imp 5622 89
imp 5515 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
spec 5629 276 3119
* 681 17
s 5631
= 1414 5632
imp 5633 89
all 5634
imp 5635 89
* 1 5632
+ 5637 716
= 112 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5636 5643
imp 5644 89
= 2421 514
imp 5646 89
all 5647
imp 5648 89
imp 5649 191
= 2500 289
imp 5651 89
all 5652
imp 5653 89
= 2505 350
imp 2468 2545
imp 5656 89
imp 5657 89
imp 5655 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5654 5672
imp 5673 89
imp 5650 5674
imp 5675 89
= 514 485
imp 5677 89
all 5678
imp 5679 89
imp 5680 490
imp 5680 89
imp 5682 493
imp 5683 89
imp 5681 5684
imp 5685 89
imp 5686 89
imp 5676 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
= 275 514
imp 5693 89
all 5694
imp 5695 89
imp 5696 191
= 2500 273
imp 5698 89
all 5699
imp 5700 89
= 2505 289
imp 378 2545
imp 5703 89
imp 5704 89
imp 5702 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5701 5719
imp 5720 89
imp 5697 5721
imp 5722 89
= 716 59
imp 5724 89
imp 5723 5725
imp 5726 89
imp 5727 89
imp 5692 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
* 4463 17
s 5737
= 4525 5738
imp 5739 89
all 5740
imp 5741 89
* 1 5738
+ 5743 4523
= 112 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5742 5749
imp 5750 89
imp 5751 89
imp 5736 5752
imp 5753 89
imp 5754 89
imp 5645 5755
imp 5756 89
spec 5498 263 3119
* 681 127
s 5759
= 1414 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 716
= 263 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
= 2603 681
imp 5774 89
all 5775
imp 5776 89
= 3187 1362
imp 5778 89
all 5779
imp 5780 89
* 1362 263
s 5782
= 7 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 5
= 276 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
= 7 5371
imp 5797 89
all 5798
imp 5799 89
+ 5376 5
= 127 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5800 5806
imp 5807 89
imp 5796 5808
imp 5781 5809
imp 1069 1282
imp 4482 5811
all 5812
spec 5813 716 3119
spec 5810 276 5814
spec 92 717 3119
mp 5777 5815 5816
mp 5773 5817 3119
mp 5645 3119 5818
mp 5736 3119 3119
mp 5751 5820 3119
intro 5821
mp 5754 5819 5822
intro 5823
mp 5757 5758 5824
intro 5825
mp 5500 5630 5826
intro 5827
subst 5365 716 1 5369 5828
mp 3895 3119 5829
intro 5830
mp 4787 5325 5831
intro 5832
dne 5833
intro 5834
gen 5835
mp 4020 4785 5836
intro 5837
mp 4424 4784 5838
intro 5839
mp 4427 4723 5840
intro 5841
mp 4721 4722 5842
intro 5843
intro 5844
mp 4454 3119 3119
intro 5846
intro 5847
mp 4456 3119 5848
intro 5849
dne 5850
mp 4454 5845 5851
intro 5852
intro 4785
intro 5854
mp 4456 3119 5855
intro 5856
dne 5857
mp 4422 5853 5858
intro 5859
mp 4457 5860 3119
mp 4670 3119 5861
intro 5862
gen 5863
mp 4459 3119 5864
intro 5865
dne 5866
mp 4555 3119 5867
intro 5868
gen 5869
mp 4462 4522 5870
intro 5871
dne 5872
intro 5873
mp 2590 3119 3119
intro 5875
intro 5876
mp 2592 3119 5877
intro 5878
dne 5879
mp 2590 5874 5880
intro 5881
mp 1698 3119 3119
intro 5883
intro 5884
mp 2592 3119 5885
intro 5886
dne 5887
mp 1698 5882 5888
intro 5889
mp 2593 3119 3119
intro 5891
intro 5892
mp 2595 3119 5893
intro 5894
dne 5895
mp 2593 5890 5896
intro 5897
mp 251 3119 3119
intro 5899
intro 5900
mp 2595 3119 5901
intro 5902
dne 5903
mp 251 5898 5904
intro 5905
mp 2596 5906 3119
mp 4433 3119 5907
intro 5908
gen 5909
mp 2598 3119 5910
intro 5911
dne 5912
mp 4407 3119 5913
intro 5914
gen 5915
mp 2601 3119 5916
intro 5917
dne 5918
intro 5919
intro 5920
gen 5921
gen 5922
gen 5923
gen 5924
gen 5925
mp 2747 4382 5926
intro 5927
= 349 112
imp 5929 89
all 5930
imp 5931 89
imp 5932 191
= 113 263
imp 5934 89
all 5935
imp 5936 89
= 2004 418
imp 551 2081
imp 5939 89
imp 5940 89
imp 5938 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5937 5955
imp 5956 89
imp 5933 5957
imp 5958 89
imp 5959 2286
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
= 3643 112
imp 5967 89
all 5968
imp 5969 89
imp 5970 191
= 113 276
imp 5972 89
all 5973
imp 5974 89
= 2004 287
imp 3677 2081
imp 5977 89
imp 5978 89
imp 5976 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5975 5993
imp 5994 89
imp 5971 5995
imp 5996 89
imp 5997 2286
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
spec 2295 17 3119
spec 6005 1 6006
imp 3186 89
imp 2144 191
= 1740 276
imp 1775 460
imp 6011 89
imp 6012 89
imp 1389 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 132 6030
imp 6031 89
imp 6009 6032
imp 6033 89
imp 6034 89
all 6035
= 388 17
imp 6037 89
all 6038
imp 6039 89
imp 6040 191
= 25 127
imp 6042 89
all 6043
imp 6044 89
= 1353 716
imp 2029 1968
imp 6047 89
imp 6048 89
imp 6046 6049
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
imp 6060 89
all 6061
imp 6062 89
imp 6045 6063
imp 6064 89
imp 6041 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
spec 2274 5 3119
spec 6070 17 6071
imp 3709 89
all 6073
imp 6074 89
= 907 59
imp 6076 89
imp 2694 6077
imp 6078 89
imp 6079 89
imp 2663 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
spec 6073 59 3119
= 112 1
imp 2360 6090
= 112 0
imp 2362 6092
imp 6093 89
imp 6091 6094
imp 6095 89
imp 6096 89
imp 2356 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
= 69 70
imp 6103 89
imp 2399 6104
imp 6105 89
imp 6106 89
imp 6102 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
spec 6086 5 3119
= 3643 127
imp 6114 89
all 6115
imp 6116 89
imp 6117 191
= 128 276
imp 6119 89
all 6120
imp 6121 89
= 1740 287
imp 3677 6013
imp 6124 89
imp 6125 89
imp 6123 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6122 6140
imp 6141 89
imp 6118 6142
imp 6143 89
= 127 485
imp 6145 89
all 6146
imp 6147 89
imp 6148 490
imp 6148 89
imp 6150 493
imp 6151 89
imp 6149 6152
imp 6153 89
imp 6154 89
imp 6144 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
= 59 59
imp 6161 89
imp 6034 6162
imp 6163 89
imp 6164 89
imp 6160 6165
imp 6166 89
spec 6110 1 3119
mp 6160 3119 3119
mp 6034 3119 3119
refl 59
law 6171
mp 6161 6170 6172
intro 6173
mp 6164 6169 6174
intro 6175
mp 6167 6168 6176
intro 6177
mp 6112 6113 6178
intro 6179
mp 6088 6089 6180
intro 6181
mp 6075 3119 6182
intro 6183
gen 6184
mp 6036 6072 6185
intro 6186
dne 6187
mp 6008 3119 6188
intro 6189
gen 6190
mp 5966 6007 6191
intro 6192
dne 6193
gen 6194
gen 6195
gen 6196
mp 2416 5928 6197
intro 6198
spec 6070 1 6071
imp 1733 191
imp 551 6013
imp 6202 89
imp 6203 89
imp 1741 6204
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
imp 6215 89
all 6216
imp 6217 89
imp 1739 6218
imp 6219 89
imp 6201 6220
imp 6221 89
imp 6148 104
imp 6150 1734
imp 6224 89
imp 6223 6225
imp 6226 89
imp 6227 89
imp 6222 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
= 17 485
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
= 0 1
imp 2279 6242
imp 2281 670
imp 6244 89
imp 6243 6245
imp 6246 89
imp 6247 89
imp 2102 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
spec 6234 0 3119
imp 6240 6242
imp 6241 670
imp 6256 89
imp 6255 6257
imp 6258 89
imp 6259 89
imp 1989 6260
imp 6261 89
spec 6251 1 3119
mp 1989 3119 3119
mp 6240 3119 3119
intro 6265
dne 6266
intro 6267
mp 6255 3119 6268
refl 0
law 6270
intro 6271
mp 6256 6269 6272
intro 6273
mp 6259 6264 6274
intro 6275
mp 6262 6263 6276
intro 6277
mp 6253 6254 6278
intro 6279
mp 6236 3119 6280
intro 6281
spec 6234 1 3119
= 1 1
imp 6240 6284
imp 6241 191
imp 6286 89
imp 6285 6287
imp 6288 89
imp 6289 89
imp 1989 6290
imp 6291 89
spec 2289 1 3119
intro 5368
mp 6285 3119 6294
mp 6286 6295 6268
intro 6296
mp 6289 6264 6297
intro 6298
mp 6292 6293 6299
intro 6300
mp 2291 6283 6301
intro 6302
mp 6236 3119 6303
intro 6304
mp 6241 6282 6305
intro 6306
dne 6307
mp 6236 3119 6308
intro 6309
gen 6310
mp 2272 6200 6311
intro 6312
dne 6313
gen 6314
gen 6315
mp 2296 6199 6316
intro 6317
= 5200 17
imp 6319 89
all 6320
imp 6321 89
imp 6322 191
= 25 256
imp 6324 89
all 6325
imp 6326 89
= 1353 427
= 349 2156
imp 6329 89
all 6330
imp 6331 89
+ 2161 263
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6332 6338
imp 6339 89
imp 6340 89
imp 2153 6341
imp 6342 89
imp 6343 89
imp 304 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 1968
imp 6353 89
imp 6354 89
imp 6328 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6327 6369
imp 6370 89
imp 6323 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
all 6376
imp 2274 6377
all 6378
imp 800 191
= 25 0
imp 6381 89
all 6382
imp 6383 89
= 1353 0
= 349 238
imp 6386 89
all 6387
imp 6388 89
+ 243 263
= 17 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6389 6395
imp 6396 89
imp 6397 89
imp 784 6398
imp 6399 89
imp 6400 89
imp 304 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 1968
imp 6410 89
imp 6411 89
imp 6385 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6384 6426
imp 6427 89
imp 6380 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
all 6433
ind 2274
imp 804 670
imp 216 89
all 6437
imp 6438 89
= 672 0
imp 6409 753
imp 6441 89
imp 6442 89
imp 6440 6443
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
imp 6439 6457
imp 6458 89
imp 6436 6459
imp 6460 89
spec 6431 0 3119
imp 804 6461
spec 776 0 3119
spec 6463 1 6464
imp 6242 89
imp 6466 804
imp 97 6467
spec 210 0 3119
spec 6468 1 6469
spec 97 1 3119
mp 97 6470 6471
subst 191 0 1 3119 6271
mp 191 3119 6473
intro 6474
mp 6466 6472 6475
mp 804 6465 6476
mp 6461 6462 6477
intro 6478
mp 6433 3119 6479
intro 6480
imp 804 1504
imp 6409 2113
imp 6483 89
imp 6484 89
imp 6440 6485
imp 6486 89
imp 6487 89
all 6488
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
imp 6439 6499
imp 6500 89
imp 6482 6501
imp 6502 89
spec 6431 51 3119
subst 5366 1 0 3119 5368
spec 1585 0 3119
subst 6503 0 1 6505 6506
mp 6503 6504 6507
intro 6508
mp 6433 3119 6509
intro 6510
mp 192 6481 6511
intro 6512
dne 6513
gen 6514
mp 6434 6435 6515
spec 198 1 3119
mp 192 6517 3119
= 2206 112
imp 6519 89
all 6520
imp 6521 89
imp 6522 191
= 113 387
imp 6524 89
all 6525
imp 6526 89
= 2004 717
imp 2240 2081
imp 6529 89
imp 6530 89
imp 6528 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6527 6545
imp 6546 89
imp 6523 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 349 17
imp 6553 89
all 6554
imp 6555 89
imp 6556 191
= 25 263
imp 6558 89
all 6559
imp 6560 89
= 1353 418
imp 551 1968
imp 6563 89
imp 6564 89
imp 6562 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6561 6579
imp 6580 89
imp 6557 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
spec 6586 1 3119
= 1877 127
imp 6588 89
all 6589
imp 6590 89
imp 6591 191
= 128 348
imp 6593 89
all 6594
imp 6595 89
= 1740 681
imp 1918 6013
imp 6598 89
imp 6599 89
imp 6597 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6596 6614
imp 6615 89
imp 6592 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
= 349 256
imp 6622 89
all 6623
imp 6624 89
imp 6625 191
= 426 263
imp 6627 89
all 6628
imp 6629 89
= 2145 418
imp 551 2184
imp 6632 89
imp 6633 89
imp 6631 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6630 6648
imp 6649 89
imp 6626 6650
imp 6651 89
imp 6652 89
all 6653
= 3643 17
imp 6655 89
all 6656
imp 6657 89
imp 6658 191
= 25 276
imp 6660 89
all 6661
imp 6662 89
= 1353 287
imp 3677 1968
imp 6665 89
imp 6666 89
imp 6664 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6663 6681
imp 6682 89
imp 6659 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
spec 6688 6 3119
+ 3373 1
= 6690 263
imp 6691 89
all 6692
imp 6693 89
imp 6694 191
= 2302 427
imp 6696 89
all 6697
imp 6698 89
= 2307 1362
= 169 559
imp 6701 89
all 6702
imp 6703 89
imp 6704 344
all 6705
all 6706
s 390
* 6708 5
s 6709
= 349 6710
imp 6711 89
all 6712
imp 6713 89
* 1 6710
+ 6715 263
= 17 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6714 6721
imp 6722 89
imp 6723 89
imp 6707 6724
imp 6725 89
imp 6726 89
imp 304 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 2335
imp 6736 89
imp 6737 89
imp 6700 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6699 6752
imp 6753 89
imp 6695 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6591 216
imp 1775 1925
imp 6761 89
imp 6762 89
imp 1918 6763
imp 6764 89
imp 6765 89
imp 6597 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6596 6780
imp 6781 89
imp 6760 6782
imp 6783 89
spec 6757 8 3119
= 6690 5
imp 6786 89
all 6787
imp 6788 89
= 18 0
imp 6789 6790
= 8 427
imp 6792 89
all 6793
imp 6794 89
= 672 1362
* 59 4408
= 6797 17
imp 6798 89
imp 454 6799
imp 6800 89
imp 6801 89
imp 744 6802
imp 6803 89
imp 6804 89
imp 6735 6805
imp 6806 89
imp 6807 89
imp 6796 6808
imp 6809 89
imp 6810 89
all 6811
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
imp 6795 6822
imp 6823 89
imp 6791 6824
imp 6825 89
= 1 127
refl 112
law 6828
subst 6827 112 168 3119 6829
imp 5932 1734
imp 551 2056
imp 6832 89
imp 6833 89
imp 5938 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 5937 6848
imp 6849 89
imp 6831 6850
imp 6851 89
imp 6117 493
* 59 276
= 6854 17
imp 6855 89
imp 454 6856
imp 6857 89
imp 6858 89
imp 1775 6859
imp 6860 89
imp 6861 89
imp 3677 6862
imp 6863 89
imp 6864 89
imp 6123 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6122 6879
imp 6880 89
imp 6853 6881
imp 6882 89
= 3643 387
imp 6884 89
all 6885
imp 6886 89
imp 6887 191
= 388 276
imp 6889 89
all 6890
imp 6891 89
= 1815 287
imp 3677 1854
imp 6894 89
imp 6895 89
imp 6893 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6892 6910
imp 6911 89
imp 6888 6912
imp 6913 89
= 6690 387
imp 6915 89
all 6916
imp 6917 89
imp 6918 6381
= 388 427
imp 6920 89
all 6921
imp 6922 89
= 1815 1362
+ 276 127
* 59 6925
= 6926 17
imp 6927 89
imp 454 6928
imp 6929 89
imp 6930 89
imp 1851 6931
imp 6932 89
imp 6933 89
imp 6735 6934
imp 6935 89
imp 6936 89
imp 6924 6937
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
imp 6923 6951
imp 6952 89
imp 6919 6953
imp 6954 89
imp 6914 6955
imp 6883 6956
imp 2300 1734
imp 2332 1781
imp 6959 89
imp 6960 89
imp 1461 6961
imp 6962 89
imp 6963 89
imp 2308 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 2306 6978
imp 6979 89
imp 6958 6980
imp 6981 89
= 1414 348
imp 6983 89
all 6984
imp 6985 89
imp 6986 191
= 349 716
imp 6988 89
all 6989
imp 6990 89
+ 681 112
= 6992 273
= 388 1893
imp 6994 89
all 6995
imp 6996 89
+ 1898 127
= 17 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6997 7003
imp 7004 89
imp 7005 89
imp 1890 7006
imp 7007 89
imp 7008 89
imp 304 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 460
imp 7018 89
imp 7019 89
imp 1461 7020
imp 7021 89
imp 7022 89
imp 6993 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 6991 7037
imp 7038 89
imp 6987 7039
imp 7040 89
+ 3999 1
= 7042 348
imp 7043 89
all 7044
imp 7045 89
imp 7046 216
= 349 717
imp 7048 89
all 7049
imp 7050 89
= 6992 274
= 169 3027
imp 7053 89
all 7054
imp 7055 89
imp 7056 344
all 7057
all 7058
s 1434
* 7060 5
s 7061
= 349 7062
imp 7063 89
all 7064
imp 7065 89
* 1 7062
+ 7067 263
= 17 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7066 7073
imp 7074 89
imp 7075 89
imp 7059 7076
imp 7077 89
imp 7078 89
imp 304 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7017 1925
imp 7088 89
imp 7089 89
imp 7087 7090
imp 7091 89
imp 7092 89
imp 7052 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7051 7107
imp 7108 89
imp 7047 7109
imp 7110 89
imp 7041 7111
imp 6982 7112
all 7113
= 2603 112
imp 7115 89
all 7116
imp 7117 89
imp 7118 1734
= 113 418
imp 7120 89
all 7121
imp 7122 89
= 2004 514
imp 2637 2056
imp 7125 89
imp 7126 89
imp 7124 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7123 7141
imp 7142 89
imp 7119 7143
imp 7144 89
= 2603 256
imp 7146 89
all 7147
imp 7148 89
imp 7149 191
= 426 418
imp 7151 89
all 7152
imp 7153 89
= 2145 514
imp 2637 2184
imp 7156 89
imp 7157 89
imp 7155 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7154 7172
imp 7173 89
imp 7150 7174
imp 7175 89
+ 4463 1
= 7177 256
imp 7178 89
all 7179
imp 7180 89
imp 7181 216
= 426 681
imp 7183 89
all 7184
imp 7185 89
= 2145 524
= 169 351
imp 7188 89
all 7189
imp 7190 89
imp 7191 344
all 7192
all 7193
s 559
* 7195 5
s 7196
= 349 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 263
= 17 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
imp 7210 89
imp 7194 7211
imp 7212 89
imp 7213 89
imp 304 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 2243
imp 7223 89
imp 7224 89
imp 7187 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7186 7239
imp 7240 89
imp 7182 7241
imp 7242 89
imp 7176 7243
imp 7145 7244
all 7245
all 7246
spec 2269 127 3119
spec 7247 17 7248
spec 7114 5 7249
spec 6957 1 7250
mp 6852 7251 3119
mp 6652 7252 3119
subst 6826 168 112 6830 7253
mp 6784 6785 7254
intro 7255
mp 6759 3119 7256
intro 7257
gen 7258
mp 6654 6689 7259
intro 7260
dne 7261
mp 6621 3119 7262
intro 7263
gen 7264
mp 6069 6587 7265
intro 7266
dne 7267
mp 6552 3119 7268
intro 7269
gen 7270
mp 196 6518 7271
intro 7272
dne 7273
mp 6376 3119 7274
intro 7275
+ 328 1
= 7277 5
imp 7278 89
all 7279
imp 7280 89
imp 7281 1504
= 8 168
imp 7283 89
all 7284
imp 7285 89
= 672 348
imp 4482 344
all 7288
all 7289
= 349 4465
imp 7291 89
all 7292
imp 7293 89
+ 4470 263
= 17 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
imp 7302 89
imp 7290 7303
imp 7304 89
imp 7305 89
imp 304 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 2113
imp 7315 89
imp 7316 89
imp 7287 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7286 7331
imp 7332 89
imp 7282 7333
imp 7334 89
spec 6374 51 3119
= 5200 5
imp 7337 89
all 7338
imp 7339 89
imp 7340 1504
= 8 256
imp 7342 89
all 7343
imp 7344 89
= 672 427
imp 6352 2113
imp 7347 89
imp 7348 89
imp 7346 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7345 7363
imp 7364 89
imp 7341 7365
imp 7366 89
spec 1585 6 3119
subst 7367 0 1 6505 7368
mp 7335 7336 7369
intro 7370
mp 6376 3119 7371
intro 7372
mp 192 7276 7373
intro 7374
dne 7375
gen 7376
intro 7377
gen 7378
mp 6379 6516 7379
mp 2275 6318 7380
intro 7381
imp 1998 89
= 112 17
imp 7384 89
= 17 112
imp 7386 89
imp 6090 89
imp 7388 5247
imp 1173 7389
spec 210 17 3119
spec 7390 112 7391
= 349 5
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
= 8 263
imp 7398 89
all 7399
imp 7400 89
imp 7397 7401
spec 1589 112 3119
spec 7402 17 7403
mp 7383 7404 3119
mp 2003 7392 7405
= 1 112
refl 17
law 7408
subst 7407 17 112 3119 7409
mp 7384 3119 7410
intro 7411
mp 7387 7406 7412
imp 1881 6790
imp 1851 6802
imp 7415 89
imp 7416 89
imp 1918 7417
imp 7418 89
imp 7419 89
imp 1883 7420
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
imp 7431 89
all 7432
imp 7433 89
imp 1105 7434
imp 7435 89
imp 7414 7436
imp 7437 89
imp 1809 1734
imp 1851 1781
imp 7440 89
imp 7441 89
imp 551 7442
imp 7443 89
imp 7444 89
imp 1816 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 1814 7459
imp 7460 89
imp 7439 7461
imp 7462 89
imp 1733 493
imp 551 6862
imp 7465 89
imp 7466 89
imp 1741 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 1739 7481
imp 7482 89
imp 7464 7483
imp 7484 89
+ 387 5
= 7486 263
= 3643 263
imp 7488 89
all 7489
imp 7490 89
imp 7491 6092
= 2302 276
imp 7493 89
all 7494
imp 7495 89
= 2307 287
* 59 716
= 7498 17
imp 7499 89
imp 454 7500
imp 7501 89
imp 7502 89
imp 2332 7503
imp 7504 89
imp 7505 89
imp 3677 7506
imp 7507 89
imp 7508 89
imp 7497 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7496 7523
imp 7524 89
imp 7492 7525
imp 7526 89
= 3643 348
imp 7528 89
all 7529
imp 7530 89
imp 7531 191
= 6992 287
imp 3677 7020
imp 7534 89
imp 7535 89
imp 7533 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 2667 7550
imp 7551 89
imp 7532 7552
imp 7553 89
= 6690 348
imp 7555 89
all 7556
imp 7557 89
= 113 0
imp 7558 7559
= 349 427
imp 7561 89
all 7562
imp 7563 89
= 6992 1362
+ 716 127
* 59 7566
= 7567 17
imp 7568 89
imp 454 7569
imp 7570 89
imp 7571 89
imp 7017 7572
imp 7573 89
imp 7574 89
imp 6735 7575
imp 7576 89
imp 7577 89
imp 7565 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7564 7592
imp 7593 89
imp 7560 7594
imp 7595 89
imp 7554 7596
imp 7527 7597
imp 7487 7598
+ 348 17
= 7600 276
imp 1418 1734
imp 417 1781
imp 7603 89
imp 7604 89
imp 1461 7605
imp 7606 89
imp 7607 89
imp 1425 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 1424 7622
imp 7623 89
imp 7602 7624
imp 7625 89
= 1414 427
imp 7627 89
all 7628
imp 7629 89
imp 7630 191
+ 1362 112
= 7632 273
= 388 6710
imp 7634 89
all 7635
imp 7636 89
+ 6715 127
= 17 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 89
imp 6707 7646
imp 7647 89
imp 7648 89
imp 304 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 460
imp 7658 89
imp 7659 89
imp 1461 7660
imp 7661 89
imp 7662 89
imp 7633 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 3647 7677
imp 7678 89
imp 7631 7679
imp 7680 89
= 7042 427
imp 7682 89
all 7683
imp 7684 89
imp 7685 216
= 3643 717
imp 7687 89
all 7688
imp 7689 89
= 7632 274
imp 7657 1925
imp 7692 89
imp 7693 89
imp 7087 7694
imp 7695 89
imp 7696 89
imp 7691 7697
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
imp 7690 7711
imp 7712 89
imp 7686 7713
imp 7714 89
imp 7681 7715
imp 7626 7716
imp 7601 7717
all 7718
+ 427 17
= 7720 716
= 2603 716
imp 7722 89
all 7723
imp 7724 89
imp 7725 1734
= 3253 418
imp 7727 89
all 7728
imp 7729 89
= 3258 514
imp 3283 1781
imp 7732 89
imp 7733 89
imp 2637 7734
imp 7735 89
imp 7736 89
imp 7731 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7730 7751
imp 7752 89
imp 7726 7753
imp 7754 89
= 2603 717
imp 7756 89
all 7757
imp 7758 89
imp 7759 191
+ 274 112
= 7761 514
= 388 7062
imp 7763 89
all 7764
imp 7765 89
+ 7067 127
= 17 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7766 7772
imp 7773 89
imp 7774 89
imp 7059 7775
imp 7776 89
imp 7777 89
imp 304 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 460
imp 7787 89
imp 7788 89
imp 2637 7789
imp 7790 89
imp 7791 89
imp 7762 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 3960 7806
imp 7807 89
imp 7760 7808
imp 7809 89
= 7177 717
imp 7811 89
all 7812
imp 7813 89
imp 7814 216
= 1414 681
imp 7816 89
all 7817
imp 7818 89
= 7761 524
imp 7786 1925
imp 7821 89
imp 7822 89
imp 7222 7823
imp 7824 89
imp 7825 89
imp 7820 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7819 7840
imp 7841 89
imp 7815 7842
imp 7843 89
imp 7810 7844
imp 7755 7845
imp 7721 7846
all 7847
all 7848
= 1728 418
= 3187 127
imp 7851 89
all 7852
imp 7853 89
imp 7854 1734
= 128 287
imp 7856 89
all 7857
imp 7858 89
= 1740 389
imp 3221 1784
imp 7861 89
imp 7862 89
imp 7860 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7859 7877
imp 7878 89
imp 7855 7879
imp 7880 89
= 3187 387
imp 7882 89
all 7883
imp 7884 89
imp 7885 191
= 388 287
imp 7887 89
all 7888
imp 7889 89
= 1815 389
imp 3221 1854
imp 7892 89
imp 7893 89
imp 7891 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7890 7908
imp 7909 89
imp 7886 7910
imp 7911 89
+ 2154 1
= 7913 387
imp 7914 89
all 7915
imp 7916 89
imp 7917 216
= 388 1362
imp 7919 89
all 7920
imp 7921 89
= 1815 390
= 169 2515
imp 7924 89
all 7925
imp 7926 89
imp 7927 344
all 7928
all 7929
s 3027
* 7931 5
s 7932
= 349 7933
imp 7934 89
all 7935
imp 7936 89
* 1 7933
+ 7938 263
= 17 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7937 7944
imp 7945 89
imp 7946 89
imp 7930 7947
imp 7948 89
imp 7949 89
imp 304 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 1928
imp 7959 89
imp 7960 89
imp 7923 7961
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
imp 7922 7975
imp 7976 89
imp 7918 7977
imp 7978 89
imp 7912 7979
imp 7881 7980
imp 7850 7981
all 7982
all 7983
all 7984
spec 1956 127 3119
spec 7985 112 7986
spec 7849 1 7987
spec 7719 17 7988
spec 7599 5 7989
mp 2141 7990 3119
mp 7485 7991 3119
mp 7463 7992 3119
mp 7438 3119 7993
intro 7994
gen 7995
mp 2143 7413 7996
intro 7997
dne 7998
mp 2264 3119 7999
intro 8000
imp 1881 191
imp 1918 1854
imp 8003 89
imp 8004 89
imp 1883 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 1105 8019
imp 8020 89
imp 8002 8021
imp 8022 89
= 1 18
= 13 51
= 1 17
= 426 112
imp 8027 89
all 8028
imp 8029 89
imp 8030 1504
= 113 112
imp 8032 89
all 8033
imp 8034 89
= 2004 276
imp 2053 1561
imp 8037 89
imp 8038 89
imp 1389 8039
imp 8040 89
imp 8041 89
imp 8036 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8035 8056
imp 8057 89
imp 8031 8058
imp 8059 89
imp 8030 1734
imp 1389 2056
imp 8062 89
imp 8063 89
imp 8036 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8035 8078
imp 8079 89
imp 8061 8080
imp 8081 89
= 388 127
imp 8083 89
all 8084
imp 8085 89
imp 8086 493
= 128 127
imp 8088 89
all 8089
imp 8090 89
= 1740 716
imp 2029 6862
imp 8093 89
imp 8094 89
imp 8092 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8091 8109
imp 8110 89
imp 8087 8111
imp 8112 89
imp 8086 191
imp 2029 6013
imp 8115 89
imp 8116 89
imp 8092 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8091 8131
imp 8132 89
imp 8114 8133
imp 8134 89
imp 8135 490
imp 8113 8136
= 349 263
imp 8138 89
all 8139
imp 8140 89
imp 8141 1734
= 2302 263
imp 8143 89
all 8144
imp 8145 89
= 2307 418
imp 551 6961
imp 8148 89
imp 8149 89
imp 8147 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8146 8164
imp 8165 89
imp 8142 8166
imp 8167 89
imp 8141 191
imp 551 2335
imp 8170 89
imp 8171 89
imp 8147 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8146 8186
imp 8187 89
imp 8169 8188
imp 8189 89
imp 8190 104
imp 8168 8191
all 8192
imp 5970 1734
imp 3677 2056
imp 8195 89
imp 8196 89
imp 5976 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 5975 8211
imp 8212 89
imp 8194 8213
imp 8214 89
imp 5997 104
imp 8215 8216
all 8217
all 8218
spec 2107 17 3119
spec 8219 17 8220
spec 8193 5 8221
spec 8137 51 8222
= 7 127
imp 8224 89
all 8225
imp 8226 89
imp 8227 493
= 1740 127
imp 1531 6862
imp 8230 89
imp 8231 89
imp 8229 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 1173 8246
imp 8247 89
imp 8228 8248
imp 8249 89
subst 8250 112 17 3119 3119
mp 8082 8223 8251
spec 2134 17 3119
mp 8060 8252 8253
refl 5
law 8255
subst 8026 5 51 8254 8256
= 231 51
imp 1875 191
imp 1809 8259
imp 6685 191
imp 6658 8261
all 8262
spec 1993 112 3119
spec 8263 168 8264
spec 8260 1 8265
= 7 387
imp 8267 89
all 8268
imp 8269 89
subst 6827 112 17 3119 6829
spec 92 168 3119
subst 8270 17 112 8271 8272
mp 2139 8266 8273
mp 2205 8274 3119
subst 5366 1 0 8275 5368
add0 51
law 8277
subst 8258 0 1 8276 8278
subst 8025 51 5 8257 8279
refl 8
law 8281
subst 8024 8 51 8280 8282
imp 8270 1504
= 1815 127
imp 1851 1561
imp 8286 89
imp 8287 89
imp 1531 8288
imp 8289 89
imp 8290 89
imp 8285 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 5247 8305
imp 8306 89
imp 8284 8307
imp 8308 89
= 256 193
refl 168
law 8311
subst 8310 17 112 8271 8312
spec 2134 168 3119
subst 8309 168 256 8313 8314
subst 8023 51 8 8283 8315
mp 2264 3119 8316
intro 8317
mp 7385 8001 8318
intro 8319
dne 8320
mp 2264 3119 8321
intro 8322
= 13 0
imp 6222 191
imp 1733 8325
spec 8263 17 8264
spec 8326 5 8327
mp 1998 8328 3119
mp 2077 8329 3119
subst 8026 5 0 8330 8256
= 2 0
= 113 256
imp 8333 89
all 8334
imp 8335 89
imp 1173 7396
imp 1733 8337
= 3643 5
imp 8339 89
all 8340
imp 8341 89
imp 108 8342
imp 6658 8343
all 8344
spec 125 256 3119
spec 8345 17 8346
spec 8338 168 8347
mp 1998 8348 3119
spec 102 17 3119
mp 8336 8349 8350
mp 2139 8266 8351
mp 2205 8352 3119
subst 5366 1 0 8353 5368
add0 0
law 8355
subst 8332 0 1 8354 8356
subst 8324 0 5 8331 8357
subst 8024 8 0 8358 8282
= 1877 5
imp 8360 89
all 8361
imp 8362 89
imp 8363 670
= 8 348
imp 8365 89
all 8366
imp 8367 89
= 672 681
imp 1918 753
imp 8370 89
imp 8371 89
imp 8369 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8368 8386
imp 8387 89
imp 8364 8388
imp 8389 89
imp 8363 8390
spec 776 256 3119
spec 8391 168 8392
= 1877 6
imp 8394 89
all 8395
imp 8396 89
imp 7396 8397
spec 175 256 3119
spec 8398 17 8399
mp 1998 8400 3119
mp 2210 8393 8401
subst 8023 0 8 8359 8402
mp 2264 3119 8403
intro 8404
mp 7383 8323 8405
intro 8406
dne 8407
intro 8408
intro 8409
gen 8410
gen 8411
gen 8412
gen 8413
mp 2270 7382 8414
intro 8415
spec 1351 1 3119
= 169 17
imp 8418 89
all 8419
imp 8420 89
imp 8421 1504
= 25 17
imp 8423 89
all 8424
imp 8425 89
= 1353 263
imp 1413 1561
imp 8428 89
imp 8429 89
imp 708 8430
imp 8431 89
imp 8432 89
imp 8427 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8426 8447
imp 8448 89
imp 8422 8449
imp 8450 89
* 52 51
= 8452 1
+ 5 0
= 8454 5
+ 17 0
= 8456 17
= 1556 5
imp 8458 8060
imp 1614 8459
imp 1710 8460
imp 1710 8461
imp 8457 8462
+ 112 0
= 8464 112
imp 3577 89
imp 425 8466
imp 8467 89
imp 8468 89
imp 304 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
= 388 429
imp 8478 89
all 8479
imp 8480 89
+ 434 127
= 17 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8481 8487
imp 8488 89
imp 8489 89
imp 425 8490
imp 8491 89
imp 8492 89
imp 304 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8086 1504
imp 1775 1561
imp 8503 89
imp 8504 89
imp 2029 8505
imp 8506 89
imp 8507 89
imp 8092 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8091 8522
imp 8523 89
imp 8502 8524
imp 8525 89
imp 1557 8526
imp 1614 8527
imp 8501 8528
imp 8477 8529
imp 8465 8530
all 8531
+ 127 0
= 8533 127
imp 8141 1504
imp 2332 1561
imp 8536 89
imp 8537 89
imp 551 8538
imp 8539 89
imp 8540 89
imp 8147 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8146 8555
imp 8556 89
imp 8535 8557
imp 8558 89
imp 1557 8559
imp 1614 8560
imp 744 8561
imp 1531 8562
imp 8534 8563
all 8564
all 8565
= 3643 276
imp 8567 89
all 8568
imp 8569 89
imp 8570 1504
= 282 276
imp 8572 89
all 8573
imp 8574 89
= 288 287
imp 417 1561
imp 8577 89
imp 8578 89
imp 3677 8579
imp 8580 89
imp 8581 89
imp 8576 8582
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
imp 8575 8596
imp 8597 89
imp 8571 8598
imp 8599 89
imp 1557 8600
imp 454 8601
imp 1413 8602
imp 708 8603
imp 8427 8604
all 8605
all 8606
all 8607
= 1414 716
imp 8609 89
all 8610
imp 8611 89
imp 8612 1419
= 3253 716
imp 8614 89
all 8615
imp 8616 89
= 3258 273
imp 3283 1467
imp 8619 89
imp 8620 89
imp 1461 8621
imp 8622 89
imp 8623 89
imp 8618 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8617 8638
imp 8639 89
imp 8613 8640
imp 8641 89
imp 456 8642
imp 454 8643
imp 2053 8644
imp 1389 8645
imp 8036 8646
all 8647
all 8648
all 8649
all 8650
imp 2607 1419
imp 2637 1470
imp 8653 89
imp 8654 89
imp 2613 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 2612 8669
imp 8670 89
imp 8652 8671
imp 8672 89
imp 456 8673
imp 454 8674
imp 1413 8675
imp 2029 8676
imp 6046 8677
all 8678
all 8679
all 8680
all 8681
all 8682
spec 1502 5 3119
spec 8683 5 8684
spec 8651 51 8685
spec 8608 0 8686
spec 8566 1 8687
spec 8532 1 8688
spec 8463 51 8689
add0 5
law 8691
mp 8455 8690 8692
mp 1307 8693 3119
mp 1307 8694 3119
mp 796 8695 3119
* 5 51
* 8697 51
= 8698 1
spec 53 1 3119
= 8698 52
refl 8452
law 8702
subst 8701 52 1 8700 8703
subst 8699 52 1 8700 8704
mp 8453 8696 8705
mp 8451 3119 8706
intro 8707
gen 8708
mp 1350 8417 8709
intro 8710
dne 8711
gen 8712
mp 2135 8416 8713
intro 8714
= 426 683
imp 8716 89
all 8717
imp 8718 89
+ 688 112
= 17 8720
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 8719 8725
imp 8726 89
imp 8727 89
imp 680 8728
imp 8729 89
imp 8730 89
imp 304 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
spec 1351 127 3119
= 127 112
imp 454 89
all 8744
spec 1351 17 3119
= 263 127
= 69 193
imp 8748 89
all 8749
= 59 0
imp 8751 89
spec 198 59 3119
= 0 59
imp 804 6466
spec 189 0 3119
spec 8755 59 8756
= 231 148
imp 8758 89
all 8759
imp 8760 89
imp 804 8761
imp 1036 8762
spec 811 5 3119
spec 8763 1 8764
= 426 1750
imp 8766 89
all 8767
imp 8768 89
+ 1755 112
= 17 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8769 8775
imp 8776 89
imp 8777 89
imp 1748 8778
imp 8779 89
imp 8780 89
imp 304 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 804
spec 1959 276 3119
spec 8790 5 8791
mp 2053 8792 3119
mp 800 8765 8793
= 426 719
imp 8795 89
all 8796
imp 8797 89
+ 724 112
= 17 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
imp 8806 89
imp 715 8807
imp 8808 89
imp 8809 89
imp 304 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 804
spec 1959 112 3119
spec 8819 1 8820
mp 454 8821 3119
mp 804 8794 8822
mp 808 8757 8823
= 1 69
subst 8825 59 0 3119 6172
mp 8754 8824 8826
intro 8827
mp 8752 8753 8828
= 276 263
* 276 193
* 263 193
= 8831 8832
* 716 193
= 8834 8831
= 716 276
imp 8835 8836
* 418 193
= 8838 221
= 418 5
imp 8839 8840
all 8841
spec 229 276 3119
spec 8842 263 8843
spec 8837 1 8844
* 716 1
* 276 1
= 8846 8847
* 716 907
= 8849 1
* 69 276
* 263 69
* 907 716
= 8853 1
= 127 1
* 69 263
* 907 276
= 8857 1
* 17 263
* 5 8859
* 276 907
= 1 8861
= 8861 1
* 5 17
* 263 8864
* 17 112
* 276 8866
= 8867 1
* 263 17
* 5 8869
* 276 112
* 17 8871
= 8872 70
* 1 276
= 8847 8874
spec 66 263 3119
spec 8875 17 8876
refl 8870
law 8878
subst 8873 8869 8859 8877 8879
* 5 263
* 8881 17
* 17 276
* 8883 1
* 17 8847
= 8884 8885
* 148 1
* 112 59
= 8887 8888
all 8889
spec 86 5 3119
spec 8890 263 8891
spec 8886 17 8892
* 263 5
* 8894 17
* 276 17
* 8896 112
* 1 112
= 8897 8898
spec 8875 5 8876
refl 8895
law 8901
subst 8899 8894 8881 8900 8902
= 1 8897
* 8896 1
* 276 70
= 8905 8906
* 716 5
* 8908 1
* 716 59
= 8909 8910
all 8911
spec 86 263 3119
spec 8912 5 8913
spec 8907 17 8914
subst 8904 8895 8865 8915 8902
subst 8868 8895 8882 8903 8916
subst 8868 8882 8870 8893 8917
subst 8868 8870 8860 8880 8918
= 8861 8847
= 813 8898
spec 66 17 3119
spec 8921 5 8922
refl 8852
law 8924
subst 8920 69 8864 8923 8925
subst 8863 8865 8860 8919 8926
subst 8862 8852 8860 8927 8925
* 8864 263
* 8866 1
* 17 813
= 8930 8931
spec 8890 17 8891
spec 8932 263 8933
= 8857 8874
refl 8856
law 8936
subst 8935 69 8864 8923 8937
subst 8858 8929 8860 8934 8938
subst 8858 8860 8852 8928 8939
= 1 8857
= 3643 526
imp 8942 89
all 8943
imp 8944 89
+ 531 276
= 17 8946
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8945 8951
imp 8952 89
imp 8953 89
imp 523 8954
imp 8955 89
imp 8956 89
imp 304 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
= 7566 418
= 3187 418
imp 8967 89
all 8968
imp 8969 89
= 263 0
imp 8970 8971
= 509 287
imp 8973 89
all 8974
imp 8975 89
= 515 389
* 59 287
= 8978 17
imp 8979 89
imp 454 8980
imp 8981 89
imp 8982 89
imp 586 8983
imp 8984 89
imp 8985 89
imp 3221 8986
imp 8987 89
imp 8988 89
imp 8977 8989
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
imp 8976 9003
imp 9004 89
imp 8972 9005
imp 9006 89
= 275 287
imp 9008 89
all 9009
imp 9010 89
= 276 0
imp 9011 9012
= 3013 273
imp 9014 89
all 9015
imp 9016 89
= 3018 289
* 59 273
= 9019 17
imp 9020 89
imp 454 9021
imp 9022 89
imp 9023 89
imp 3054 9024
imp 9025 89
imp 9026 89
imp 378 9027
imp 9028 89
imp 9029 89
imp 9018 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9017 9044
imp 9045 89
imp 9013 9046
imp 9047 89
+ 418 263
= 9049 287
= 1414 392
imp 9051 89
all 9052
imp 9053 89
+ 397 716
= 17 9055
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
imp 9054 9060
imp 9061 89
imp 9062 89
imp 386 9063
imp 9064 89
imp 9065 89
imp 304 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
* 813 276
= 9075 127
imp 8739 9076
imp 8965 9077
imp 9074 9078
imp 9050 9079
imp 9048 9080
= 2947 273
imp 9082 89
all 9083
imp 9084 89
= 716 0
imp 9085 9086
= 2830 514
imp 9088 89
all 9089
imp 9090 89
= 2835 379
* 59 514
= 9093 17
imp 9094 89
imp 454 9095
imp 9096 89
imp 9097 89
imp 2860 9098
imp 9099 89
imp 9100 89
imp 2981 9101
imp 9102 89
imp 9103 89
imp 9092 9104
imp 9105 89
imp 9106 89
all 9107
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
imp 9091 9118
imp 9119 89
imp 9087 9120
imp 9121 89
+ 287 276
= 9123 273
= 2603 1436
imp 9125 89
all 9126
imp 9127 89
+ 1441 418
= 17 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 9128 9134
imp 9135 89
imp 9136 89
imp 1433 9137
imp 9138 89
imp 9139 89
imp 304 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
= 426 1364
imp 9149 89
all 9150
imp 9151 89
+ 1369 112
= 17 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9152 9158
imp 9159 89
imp 9160 89
imp 1361 9161
imp 9162 89
imp 9163 89
imp 304 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
= 7498 263
imp 9172 9173
imp 417 9174
imp 9148 9175
imp 9124 9176
imp 9122 9177
all 9178
= 2752 514
imp 9180 89
all 9181
imp 9182 89
= 418 0
imp 9183 9184
= 2500 389
imp 9186 89
all 9187
imp 9188 89
= 2505 1426
* 59 389
= 9191 17
imp 9192 89
imp 454 9193
imp 9194 89
imp 9195 89
imp 2542 9196
imp 9197 89
imp 9198 89
imp 2798 9199
imp 9200 89
imp 9201 89
imp 9190 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9189 9216
imp 9217 89
imp 9185 9218
imp 9219 89
+ 273 716
= 9221 514
imp 8789 1463
imp 3283 9223
imp 2637 9224
imp 9222 9225
imp 9220 9226
all 9227
all 9228
= 2421 389
imp 9230 89
all 9231
imp 9232 89
= 287 0
imp 9233 9234
= 3471 289
imp 9236 89
all 9237
imp 9238 89
= 3476 350
* 59 289
= 9241 17
imp 9242 89
imp 454 9243
imp 9244 89
imp 9245 89
imp 3501 9246
imp 9247 89
imp 9248 89
imp 2468 9249
imp 9250 89
imp 9251 89
imp 9240 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9239 9266
imp 9267 89
imp 9235 9268
imp 9269 89
imp 454 8979
imp 586 9271
imp 3221 9272
imp 8977 9273
imp 9270 9274
all 9275
all 9276
all 9277
= 3393 289
imp 9279 89
all 9280
imp 9281 89
imp 9282 1419
= 3819 379
imp 9284 89
all 9285
imp 9286 89
= 3824 2514
imp 3849 1467
imp 9289 89
imp 9290 89
imp 3439 9291
imp 9292 89
imp 9293 89
imp 9288 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9287 9308
imp 9309 89
imp 9283 9310
imp 9311 89
imp 3054 1716
imp 378 9313
imp 9018 9314
imp 9312 9315
all 9316
all 9317
all 9318
all 9319
imp 3745 1419
imp 3787 1470
imp 9322 89
imp 9323 89
imp 3751 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 3750 9338
imp 9339 89
imp 9321 9340
imp 9341 89
= 1353 379
imp 2981 1717
imp 9343 9344
imp 9342 9345
all 9346
all 9347
all 9348
all 9349
all 9350
spec 1726 418 3119
spec 9351 716 9352
spec 9320 263 9353
spec 9278 127 9354
spec 9229 112 9355
spec 9179 17 9356
spec 9081 5 9357
mp 9007 9358 3119
mp 8966 9359 3119
mp 8965 9360 3119
mp 2029 9361 3119
mp 744 9362 3119
subst 8941 8856 112 9363 8937
subst 8855 8856 8852 8940 9364
imp 8970 9012
imp 586 9024
imp 9367 89
imp 9368 89
imp 3221 9369
imp 9370 89
imp 9371 89
imp 8977 9372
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
imp 9383 89
all 9384
imp 9385 89
imp 8976 9386
imp 9387 89
imp 9366 9388
imp 9389 89
imp 9011 9086
imp 3054 9098
imp 9392 89
imp 9393 89
imp 378 9394
imp 9395 89
imp 9396 89
imp 9018 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9017 9411
imp 9412 89
imp 9391 9413
imp 9414 89
* 813 716
= 9416 127
imp 8739 9417
imp 8965 9418
imp 9074 9419
imp 9050 9420
imp 9415 9421
imp 9085 9184
imp 2860 9196
imp 9424 89
imp 9425 89
imp 2981 9426
imp 9427 89
imp 9428 89
imp 9092 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9091 9443
imp 9444 89
imp 9423 9445
imp 9446 89
= 1462 263
imp 9172 9448
imp 417 9449
imp 9148 9450
imp 9124 9451
imp 9447 9452
all 9453
imp 9183 9234
imp 2542 9246
imp 9456 89
imp 9457 89
imp 2798 9458
imp 9459 89
imp 9460 89
imp 9190 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9189 9475
imp 9476 89
imp 9455 9477
imp 9478 89
imp 8789 8979
imp 3283 9480
imp 2637 9481
imp 9222 9482
imp 9479 9483
all 9484
all 9485
= 273 0
imp 9233 9487
* 59 379
= 9489 17
imp 9490 89
imp 454 9491
imp 9492 89
imp 9493 89
imp 3501 9494
imp 9495 89
imp 9496 89
imp 2468 9497
imp 9498 89
imp 9499 89
imp 9240 9500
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
imp 9239 9514
imp 9515 89
imp 9488 9516
imp 9517 89
imp 454 9020
imp 586 9519
imp 3221 9520
imp 8977 9521
imp 9518 9522
all 9523
all 9524
all 9525
spec 9320 276 9353
spec 9526 127 9527
spec 9486 112 9528
spec 9454 17 9529
spec 9422 5 9530
mp 9390 9531 3119
mp 8966 9532 3119
mp 8965 9533 3119
mp 2029 9534 3119
mp 744 9535 3119
subst 8854 112 8852 9365 9536
* 5 8883
= 1 8853
* 8864 276
spec 8932 276 8933
* 1 716
= 8853 9542
refl 8851
law 9544
subst 9543 69 8864 8923 9545
subst 8854 9540 9538 9541 9546
subst 9539 8851 9538 9547 9545
* 276 8864
* 716 8866
= 9550 1
* 5 8896
* 716 112
* 17 9553
= 9554 70
= 8846 9542
spec 66 276 3119
spec 9556 17 9557
refl 9552
law 9559
subst 9555 8896 8883 9558 9560
* 5 276
* 9562 17
* 17 716
* 9564 1
* 17 8846
= 9565 9566
spec 8890 276 8891
spec 9567 17 9568
* 276 5
* 9570 17
* 716 17
* 9572 112
= 9573 8898
spec 9556 5 9557
refl 9571
law 9576
subst 9574 9570 9562 9575 9577
= 1 9573
* 9572 1
* 716 70
= 9580 9581
* 418 5
* 9583 1
* 418 59
= 9584 9585
all 9586
spec 86 276 3119
spec 9587 5 9588
spec 9582 17 9589
subst 9579 9571 9549 9590 9577
subst 9551 9571 9563 9578 9591
subst 9551 9563 9552 9569 9592
subst 9551 9552 9538 9561 9593
= 8849 8846
* 276 69
refl 9596
law 9597
subst 9595 69 8864 8923 9598
subst 8850 9549 9538 9594 9599
subst 8850 9538 8851 9548 9600
subst 8850 8851 8852 9537 9601
subst 8848 69 193 3119 9602
mp 8833 8845 9603
mp 8830 3119 9604
intro 9605
gen 9606
mp 8750 8829 9607
intro 9608
dne 9609
mp 8747 3119 9610
intro 9611
gen 9612
mp 8745 8746 9613
intro 9614
dne 9615
mp 8743 3119 9616
intro 9617
gen 9618
mp 8741 8742 9619
intro 9620
dne 9621
mp 7384 3119 9622
intro 9623
gen 9624
mp 8741 8742 9625
intro 9626
dne 9627
mp 37 3119 9628
intro 9629
gen 9630
mp 2002 7405 9631
intro 9632
dne 9633
mp 104 3119 9634
intro 9635
spec 8326 1 8327
mp 1998 9637 3119
mp 2102 9638 3119
subst 5366 1 0 9639 5368
subst 490 0 1 9640 8330
mp 104 3119 9641
intro 9642
mp 7383 9636 9643
intro 9644
dne 9645
intro 9646
intro 9647
gen 9648
gen 9649
gen 9650
gen 9651
mp 2108 8715 9652
intro 9653
mp 1965 3119 3119
intro 9655
intro 9656
mp 1988 3119 9657
intro 9658
dne 9659
mp 1964 9660 3119
intro 9661
intro 9662
gen 9663
gen 9664
gen 9665
mp 1994 9654 9666
intro 9667
imp 1641 804
all 9669
imp 1959 9670
all 9671
imp 1614 804
all 9673
ind 1959
spec 1616 1 3119
mp 1614 9676 3119
subst 5366 1 51 9677 5368
spec 235 0 3119
subst 804 51 1 9678 9679
intro 9680
gen 9681
mp 9674 9675 9682
= 169 717
imp 9684 89
all 9685
imp 9686 89
imp 9687 344
all 9688
all 9689
imp 3170 89
imp 9690 9691
imp 9692 89
imp 9693 89
imp 304 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
= 5 862
imp 9703 89
imp 454 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9702 9709
spec 1685 5 3119
spec 9710 1 9711
mp 1641 9712 3119
subst 8026 5 1676 3119 8256
= 231 256
imp 9715 89
all 9716
imp 9717 89
= 231 387
imp 9719 89
all 9720
imp 9721 89
= 231 1106
imp 9723 89
all 9724
imp 9725 89
imp 804 9726
imp 9722 9727
spec 811 168 3119
spec 9728 1 9729
spec 235 17 3119
mp 9718 9730 9731
imp 454 804
spec 9733 1 3119
mp 1675 9734 3119
mp 804 9732 9735
subst 804 1676 5 9714 9736
intro 9737
mp 1677 3119 3119
intro 9739
intro 9740
mp 1679 3119 9741
intro 9742
dne 9743
mp 1677 9738 9744
intro 9745
mp 1675 3119 3119
intro 9747
intro 9748
mp 1679 3119 9749
intro 9750
dne 9751
mp 1675 9746 9752
intro 9753
mp 1680 9754 3119
mp 800 3119 9755
intro 9756
gen 9757
mp 1682 9713 9758
intro 9759
dne 9760
intro 9761
gen 9762
intro 9763
gen 9764
mp 9672 9683 9765
mp 1960 9668 9766
intro 9767
imp 7558 6790
imp 7017 6802
imp 9770 89
imp 9771 89
imp 6735 9772
imp 9773 89
imp 9774 89
imp 7565 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 7564 9789
imp 9790 89
imp 9769 9791
imp 9792 89
= 4496 0
imp 7685 9794
* 59 4523
= 9796 17
imp 9797 89
imp 454 9798
imp 9799 89
imp 9800 89
imp 7657 9801
imp 9802 89
imp 9803 89
imp 7087 9804
imp 9805 89
imp 9806 89
imp 7691 9807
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
imp 7690 9821
imp 9822 89
imp 9795 9823
imp 9824 89
imp 7814 6440
* 59 4556
= 9827 17
imp 9828 89
imp 454 9829
imp 9830 89
imp 9831 89
imp 7786 9832
imp 9833 89
imp 9834 89
imp 7222 9835
imp 9836 89
imp 9837 89
imp 7820 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 7819 9852
imp 9853 89
imp 9826 9854
imp 9855 89
* 348 1
* 428 9857
* 9858 672
* 717 17
= 9859 9860
* 681 112
s 9862
+ 9863 1
= 9864 4465
imp 9865 89
all 9866
imp 9867 89
+ 4470 9862
= 17 9869
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 9868 9874
imp 9875 89
imp 9876 89
imp 7290 9877
imp 9878 89
imp 9879 89
imp 304 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
* 1362 127
s 9889
+ 9890 1
= 9891 2156
imp 9892 89
all 9893
imp 9894 89
+ 2161 9889
= 17 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9895 9901
imp 9902 89
imp 9903 89
imp 2153 9904
imp 9905 89
imp 9906 89
imp 304 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
* 274 263
s 9916
+ 9917 1
= 9918 1826
imp 9919 89
all 9920
imp 9921 89
+ 1831 9916
= 17 9923
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
imp 9930 89
imp 1823 9931
imp 9932 89
imp 9933 89
imp 304 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
+ 427 348
= 9943 717
+ 717 427
= 9945 681
* 524 276
s 9947
+ 9948 1
= 9949 1893
imp 9950 89
all 9951
imp 9952 89
+ 1898 9947
= 17 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9953 9959
imp 9960 89
imp 9961 89
imp 1890 9962
imp 9963 89
imp 9964 89
imp 304 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
= 426 2156
imp 9974 89
all 9975
imp 9976 89
+ 2161 112
= 17 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
imp 9977 9983
imp 9984 89
imp 9985 89
imp 2153 9986
imp 9987 89
imp 9988 89
imp 304 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
* 9860 1
* 9998 1919
= 9999 9862
= 7913 681
imp 10001 89
all 10002
imp 10003 89
= 1919 0
imp 10004 10005
= 2603 1362
imp 10007 89
all 10008
imp 10009 89
+ 524 112
= 10011 390
= 388 7197
imp 10013 89
all 10014
imp 10015 89
+ 7202 127
= 17 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10016 10022
imp 10023 89
imp 10024 89
imp 7194 10025
imp 10026 89
imp 10027 89
imp 304 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
+ 287 418
* 59 10037
= 10038 17
imp 10039 89
imp 454 10040
imp 10041 89
imp 10042 89
imp 10036 10043
imp 10044 89
imp 10045 89
imp 7958 10046
imp 10047 89
imp 10048 89
imp 10012 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10010 10063
imp 10064 89
imp 10006 10065
imp 10066 89
imp 10000 10067
imp 9997 10068
imp 9942 10069
imp 9973 10070
imp 9946 10071
+ 681 717
= 10073 1362
* 390 716
s 10075
+ 10076 1
= 10077 6710
imp 10078 89
all 10079
imp 10080 89
+ 6715 10075
= 17 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10081 10087
imp 10088 89
imp 10089 89
imp 6707 10090
imp 10091 89
imp 10092 89
imp 304 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
= 426 1826
imp 10102 89
all 10103
imp 10104 89
+ 1831 112
= 17 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10105 10111
imp 10112 89
imp 10113 89
imp 1823 10114
imp 10115 89
imp 10116 89
imp 304 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
= 6797 9889
+ 1824 1
= 10127 1362
imp 10128 89
all 10129
imp 10130 89
= 4408 0
imp 10131 10132
= 3187 274
imp 10134 89
all 10135
imp 10136 89
+ 390 112
= 10138 1434
= 169 2771
imp 10140 89
all 10141
imp 10142 89
imp 10143 344
all 10144
all 10145
s 351
* 10147 5
s 10148
= 349 10149
imp 10150 89
all 10151
imp 10152 89
* 1 10149
+ 10154 263
= 17 10155
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 10153 10160
imp 10161 89
imp 10162 89
imp 10146 10163
imp 10164 89
imp 10165 89
imp 304 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
= 388 7933
imp 10175 89
all 10176
imp 10177 89
+ 7938 127
= 17 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10178 10184
imp 10185 89
imp 10186 89
imp 7930 10187
imp 10188 89
imp 10189 89
imp 304 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
+ 273 287
* 59 10199
= 10200 17
imp 10201 89
imp 454 10202
imp 10203 89
imp 10204 89
imp 10198 10205
imp 10206 89
imp 10207 89
imp 10174 10208
imp 10209 89
imp 10210 89
imp 10139 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10137 10225
imp 10226 89
imp 10133 10227
imp 10228 89
imp 10126 10229
imp 10125 10230
imp 7017 10231
imp 10101 10232
imp 10074 10233
all 10234
+ 1362 681
= 10236 274
= 426 1893
imp 10238 89
all 10239
imp 10240 89
+ 1898 112
= 17 10242
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10241 10247
imp 10248 89
imp 10249 89
imp 1890 10250
imp 10251 89
imp 10252 89
imp 304 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
+ 1891 1
= 10262 274
imp 10263 89
all 10264
imp 10265 89
= 4523 0
imp 10266 10267
= 275 524
imp 10269 89
all 10270
imp 10271 89
+ 1434 112
= 10273 559
= 169 2441
imp 10275 89
all 10276
imp 10277 89
imp 10278 344
all 10279
all 10280
s 2515
* 10282 5
s 10283
= 349 10284
imp 10285 89
all 10286
imp 10287 89
* 1 10284
+ 10289 263
= 17 10290
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10288 10295
imp 10296 89
imp 10297 89
imp 10281 10298
imp 10299 89
imp 10300 89
imp 304 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
= 388 10149
imp 10310 89
all 10311
imp 10312 89
+ 10154 127
= 17 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 10313 10319
imp 10320 89
imp 10321 89
imp 10146 10322
imp 10323 89
imp 10324 89
imp 304 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
+ 514 273
* 59 10334
= 10335 17
imp 10336 89
imp 454 10337
imp 10338 89
imp 10339 89
imp 10333 10340
imp 10341 89
imp 10342 89
imp 10309 10343
imp 10344 89
imp 10345 89
imp 10274 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10272 10360
imp 10361 89
imp 10268 10362
imp 10363 89
imp 9797 10364
imp 10261 10365
imp 7657 10366
imp 7087 10367
imp 10237 10368
all 10369
all 10370
+ 6708 1
= 10372 524
imp 10373 89
all 10374
imp 10375 89
= 4556 0
imp 10376 10377
= 2947 390
imp 10379 89
all 10380
imp 10381 89
+ 559 112
= 10383 3027
= 169 3412
imp 10385 89
all 10386
imp 10387 89
imp 10388 344
all 10389
all 10390
s 2771
* 10392 5
s 10393
= 349 10394
imp 10395 89
all 10396
imp 10397 89
* 1 10394
+ 10399 263
= 17 10400
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 10398 10405
imp 10406 89
imp 10407 89
imp 10391 10408
imp 10409 89
imp 10410 89
imp 304 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
= 388 10284
imp 10420 89
all 10421
imp 10422 89
+ 10289 127
= 17 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10423 10429
imp 10430 89
imp 10431 89
imp 10281 10432
imp 10433 89
imp 10434 89
imp 304 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
+ 389 514
* 59 10444
= 10445 17
imp 10446 89
imp 454 10447
imp 10448 89
imp 10449 89
imp 10443 10450
imp 10451 89
imp 10452 89
imp 10419 10453
imp 10454 89
imp 10455 89
imp 10384 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10382 10470
imp 10471 89
imp 10378 10472
imp 10473 89
imp 9828 10474
imp 454 10475
imp 7786 10476
imp 7222 10477
imp 7820 10478
all 10479
all 10480
all 10481
+ 7060 1
= 10483 390
imp 10484 89
all 10485
imp 10486 89
imp 10487 1419
= 2752 1434
imp 10489 89
all 10490
imp 10491 89
+ 3027 112
= 10493 351
= 169 3760
imp 10495 89
all 10496
imp 10497 89
imp 10498 344
all 10499
all 10500
s 2441
* 10502 5
s 10503
= 349 10504
imp 10505 89
all 10506
imp 10507 89
* 1 10504
+ 10509 263
= 17 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10508 10515
imp 10516 89
imp 10517 89
imp 10501 10518
imp 10519 89
imp 10520 89
imp 304 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
= 388 10394
imp 10530 89
all 10531
imp 10532 89
+ 10399 127
= 17 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10533 10539
imp 10540 89
imp 10541 89
imp 10391 10542
imp 10543 89
imp 10544 89
imp 304 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 1467
imp 10554 89
imp 10555 89
imp 10529 10556
imp 10557 89
imp 10558 89
imp 10494 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10492 10573
imp 10574 89
imp 10488 10575
imp 10576 89
imp 456 10577
imp 454 10578
imp 10036 10579
imp 7958 10580
imp 10012 10581
all 10582
all 10583
all 10584
all 10585
= 1353 1434
+ 7195 1
= 10588 276
imp 10589 89
all 10590
imp 10591 89
imp 10592 1419
= 282 559
imp 10594 89
all 10595
imp 10596 89
= 288 2515
= 169 4055
imp 10599 89
all 10600
imp 10601 89
imp 10602 344
all 10603
all 10604
s 3412
* 10606 5
s 10607
= 349 10608
imp 10609 89
all 10610
imp 10611 89
* 1 10608
+ 10613 263
= 17 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10612 10619
imp 10620 89
imp 10621 89
imp 10605 10622
imp 10623 89
imp 10624 89
imp 304 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 1470
imp 10634 89
imp 10635 89
imp 10598 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10597 10650
imp 10651 89
imp 10593 10652
imp 10653 89
imp 456 10654
imp 454 10655
imp 1413 10656
imp 10174 10657
imp 10587 10658
all 10659
all 10660
all 10661
all 10662
all 10663
spec 1502 717 3119
spec 10664 427 10665
spec 10586 672 10666
spec 10482 348 10667
spec 10371 9860 10668
spec 10235 428 10669
spec 10072 9857 10670
= 9945 1
+ 427 263
s 10673
+ 717 276
s 10675
= 10676 193
refl 10674
law 10678
subst 10677 10673 716 3119 10679
+ 263 276
+ 51 10681
+ 51 10682
= 1 10676
= 10676 1
+ 10682 51
+ 276 716
+ 51 10687
+ 10688 51
= 10689 1
+ 10681 51
+ 51 10691
+ 10687 51
+ 51 10693
= 10694 231
= 10693 1
+ 51 276
+ 263 10697
+ 276 231
+ 51 282
= 10699 10700
+ 716 8
+ 5 3253
= 10702 10703
all 10704
spec 34 263 3119
spec 10705 51 10706
spec 10701 276 10707
+ 276 51
+ 263 10709
+ 716 51
+ 276 10711
= 10712 282
+ 1 716
= 3253 10714
spec 15 276 3119
spec 10715 51 10716
refl 10710
law 10718
subst 10713 10709 10697 10717 10719
+ 10687 1
+ 276 3253
= 10721 10722
+ 716 5
+ 10724 1
= 10725 10702
all 10726
spec 23 263 3119
spec 10727 276 10728
spec 10723 51 10729
subst 10696 10710 10698 10720 10730
subst 10696 10698 10682 10708 10731
refl 10692
law 10733
subst 10695 10691 10682 10732 10734
+ 10688 1
+ 51 10721
= 10736 10737
+ 51 5
+ 10739 1
+ 51 8
= 10740 10741
all 10742
spec 23 51 3119
spec 10743 10681 10744
spec 10738 51 10745
subst 10690 10692 10683 10735 10746
s 10682
= 1 10689
+ 10682 0
s 10750
+ 10688 0
s 10752
= 10753 193
add0 10682
law 10755
refl 10751
law 10757
subst 10754 10750 10682 10756 10758
addS 10682 0
law 10760
subst 10690 10751 10748 10759 10761
refl 10686
law 10763
subst 10749 10686 10748 10762 10764
= 10675 1
+ 10697 263
+ 51 716
+ 10768 276
= 10769 1
+ 51 4408
+ 51 4523
= 10772 231
spec 10715 263 10716
refl 10771
law 10775
subst 10773 4408 10681 10774 10776
+ 10768 1
+ 51 3253
= 10778 10779
spec 10743 276 10744
spec 10780 263 10781
subst 10770 10771 10682 10777 10782
+ 1 276
= 10675 10784
= 717 1
= 1 10711
= 10711 1
+ 276 0
s 10789
+ 716 0
s 10791
= 10792 193
add0 276
law 10794
refl 10790
law 10796
subst 10793 10789 276 10795 10797
addS 276 0
law 10799
subst 10788 10790 427 10798 10800
refl 10709
law 10802
subst 10787 10709 427 10801 10803
subst 10786 10709 10697 10717 10804
refl 10673
law 10806
subst 10785 427 10697 10805 10807
subst 10766 10767 10682 10783 10808
subst 10677 10673 10682 10809 10679
subst 10685 10748 10686 10765 10810
subst 10685 10686 10683 10747 10811
subst 10684 10674 10683 10812 10679
+ 51 263
+ 10697 10814
+ 10768 10697
= 10816 1
+ 276 10814
+ 51 10818
+ 716 10697
+ 51 10820
= 10821 231
= 10820 1
+ 716 231
= 10824 10779
+ 418 8
+ 5 509
= 10826 10827
all 10828
spec 34 276 3119
spec 10829 51 10830
spec 10825 263 10831
subst 10823 10771 10682 10777 10832
refl 10819
law 10834
subst 10822 10818 10682 10833 10835
spec 10780 10814 10781
subst 10817 10819 10683 10836 10837
+ 10697 348
+ 10768 427
= 10840 10778
= 427 1
+ 263 51
= 282 10784
spec 15 263 3119
spec 10844 51 10845
= 1 10709
= 10709 1
+ 263 0
s 10849
= 10790 193
add0 263
law 10852
refl 10850
law 10854
subst 10851 10849 263 10853 10855
addS 263 0
law 10857
subst 10848 10850 348 10856 10858
refl 10843
law 10860
subst 10847 10843 348 10859 10861
subst 10842 10843 10814 10846 10862
refl 10839
law 10864
subst 10841 348 10814 10863 10865
+ 1 427
= 9945 10867
refl 9943
law 10869
subst 10868 427 10697 10805 10870
subst 10672 10839 10815 10866 10871
subst 10672 10815 10683 10838 10872
subst 10672 10683 10674 10813 10873
subst 10672 10674 717 10680 10874
mp 9944 10671 10875
= 426 526
imp 10877 89
all 10878
imp 10879 89
+ 531 112
= 17 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 10880 10886
imp 10887 89
imp 10888 89
imp 523 10889
imp 10890 89
imp 10891 89
imp 304 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
* 524 112
s 10901
+ 10902 1
= 10903 1893
imp 10904 89
all 10905
imp 10906 89
+ 1898 10901
= 17 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10907 10913
imp 10914 89
imp 10915 89
imp 1890 10916
imp 10917 89
imp 10918 89
imp 304 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10900 10927
spec 1347 716 3119
spec 10928 17 10929
mp 2029 10930 3119
mp 9942 10876 10931
* 274 112
s 10933
+ 10934 1
= 10935 1826
imp 10936 89
all 10937
imp 10938 89
+ 1831 10933
= 17 10940
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 10939 10945
imp 10946 89
imp 10947 89
imp 1823 10948
imp 10949 89
imp 10950 89
imp 304 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 8789 10959
spec 1347 276 3119
spec 10960 5 10961
mp 2053 10962 3119
mp 9915 10932 10963
+ 5371 1
= 10965 2156
imp 10966 89
all 10967
imp 10968 89
+ 2161 5370
= 17 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10969 10975
imp 10976 89
imp 10977 89
imp 2153 10978
imp 10979 89
imp 10980 89
imp 304 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 9172 10989
spec 1347 263 3119
spec 10990 1 10991
mp 8739 10992 3119
mp 9888 10964 10993
* 9860 428
* 10995 1919
= 10996 1
* 5 9857
* 10998 127
* 427 10999
* 428 1
* 11001 112
* 348 11002
+ 11000 11003
* 17 428
* 11005 263
* 717 11006
* 9860 5
* 11008 127
* 427 11009
+ 11007 11010
= 11011 1
* 427 17
* 348 17
+ 11013 11014
* 717 112
* 427 112
+ 11016 11017
* 193 112
= 11018 11019
= 1 418
= 1 10675
subst 11022 10673 716 3119 10807
refl 716
law 11024
subst 11021 716 10673 11023 11025
= 11018 1
+ 8859 8883
+ 17 11028
+ 17 11029
* 10674 17
* 10676 112
= 1 11032
= 11032 1
* 10683 17
+ 51 10688
* 11036 112
= 11037 1
* 10682 17
+ 4762 11039
* 10688 112
+ 4724 11041
= 11042 1
+ 17 11039
+ 112 11041
= 11045 113
= 11041 1
* 10681 17
+ 4762 11048
* 10687 112
+ 4724 11050
= 11051 1
+ 17 11048
+ 112 11050
= 11054 113
= 11050 1
+ 8869 8896
+ 8871 9553
= 11058 1
+ 8859 8896
* 112 276
+ 11061 9553
+ 11061 1
= 11062 11063
refl 11060
law 11065
subst 11064 8896 8883 9558 11066
+ 1 9553
= 11058 11068
refl 11057
law 11070
subst 11069 8869 8859 8877 11071
subst 11059 11060 11028 11067 11072
* 10687 1
+ 8847 8846
= 11074 11075
* 10724 1
+ 8846 59
= 11077 11078
all 11079
spec 80 263 3119
spec 11080 276 11081
spec 11076 17 11082
subst 11056 11057 11028 11073 11083
refl 11053
law 11085
subst 11055 11048 11028 11084 11086
+ 1 11050
= 11051 11088
spec 56 17 3119
refl 11049
law 11091
subst 11089 4762 17 11090 11092
subst 11052 11053 11029 11087 11093
* 10688 1
+ 55 11074
= 11095 11096
* 10739 1
+ 55 59
= 11098 11099
all 11100
spec 80 51 3119
spec 11101 10681 11102
spec 11097 17 11103
subst 11047 11049 11029 11094 11104
refl 11044
law 11106
subst 11046 11039 11029 11105 11107
+ 1 11041
= 11042 11109
refl 11040
law 11111
subst 11110 4762 17 11090 11112
subst 11043 11044 11030 11108 11113
* 11036 1
+ 55 11095
= 11115 11116
spec 11101 10682 11102
spec 11117 17 11118
subst 11038 11040 11030 11114 11119
= 11032 8898
refl 11031
law 11122
subst 11121 10674 10683 10812 11123
subst 11034 11035 11030 11120 11124
subst 11033 11031 11030 11125 11123
+ 17 8883
+ 17 8859
+ 11127 11128
* 112 716
+ 112 11130
+ 112 11061
+ 11131 11132
= 11133 1
+ 8883 11128
+ 17 11135
+ 11130 11132
+ 112 11137
= 11138 113
= 11137 1
+ 8883 8859
+ 17 11141
+ 11130 11061
+ 112 11143
= 11144 113
+ 11130 1
+ 1 11130
= 11146 11147
spec 15 8883 3119
spec 11148 8859 11149
refl 11142
law 11151
subst 11145 11141 11028 11150 11152
+ 11130 113
+ 112 11146
= 11154 11155
* 127 418
+ 11157 8
+ 11157 1
+ 5 11159
= 11158 11160
all 11161
spec 34 8883 3119
spec 11162 17 11163
spec 11156 8859 11164
subst 11140 11142 11029 11153 11165
refl 11136
law 11167
subst 11139 11135 11029 11166 11168
+ 11131 1
= 11170 11155
+ 127 5
+ 11172 1
+ 127 8
= 11173 11174
all 11175
spec 23 17 3119
spec 11176 8883 11177
spec 11171 11128 11178
subst 11134 11136 11030 11169 11179
+ 11127 11014
+ 11131 11017
= 11182 11170
= 11017 1
* 10814 17
* 10697 112
= 11186 1
+ 4762 8869
+ 4724 8871
= 11189 1
+ 17 8869
+ 112 8871
= 11192 113
refl 11191
law 11194
subst 11193 8869 8859 8877 11195
+ 1 8871
= 11189 11197
refl 11188
law 11199
subst 11198 4762 17 11090 11200
subst 11190 11191 11128 11196 11201
* 10697 1
+ 55 8847
= 11203 11204
spec 11101 263 11102
spec 11205 17 11206
subst 11187 11188 11128 11202 11207
= 11017 8898
refl 11014
law 11210
subst 11209 348 10814 10863 11211
subst 11184 11185 11128 11208 11212
refl 11181
law 11214
subst 11183 11014 11128 11213 11215
+ 1 11017
= 11018 11217
= 11016 1
* 10697 17
* 10768 112
= 11221 1
+ 4762 8896
+ 4724 9553
= 11224 1
+ 17 8896
+ 112 9553
= 11227 113
refl 11226
law 11229
subst 11228 8896 8883 9558 11230
= 11224 11068
refl 11223
law 11233
subst 11232 4762 17 11090 11234
subst 11225 11226 11127 11231 11235
* 10768 1
+ 55 8846
= 11237 11238
spec 11101 276 11102
spec 11239 17 11240
subst 11222 11223 11127 11236 11241
= 11016 8898
refl 11013
law 11244
subst 11243 427 10697 10805 11245
subst 11219 11220 11127 11242 11246
refl 11015
law 11248
subst 11218 11013 11127 11247 11249
subst 11027 11181 11129 11216 11250
subst 11027 11129 11030 11180 11251
subst 11027 11030 11031 11126 11252
subst 11020 10673 716 11026 11253
* 717 1
+ 11255 11010
= 11256 11018
= 1 11006
+ 276 348
= 11259 716
imp 7725 1419
imp 2637 8621
imp 11262 89
imp 11263 89
imp 7731 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 7730 11278
imp 11279 89
imp 11261 11280
imp 11281 89
+ 716 427
= 11283 418
* 70 263
= 11285 112
imp 9997 11286
imp 2029 11287
imp 8965 11288
imp 11284 11289
imp 9007 11290
+ 418 717
= 11292 287
= 6854 127
imp 10125 11294
imp 2332 11295
imp 9074 11296
imp 11293 11297
imp 9048 11298
all 11299
+ 287 681
= 11301 273
imp 10261 7499
imp 417 11303
imp 1461 11304
imp 11302 11305
imp 9122 11306
all 11307
all 11308
imp 454 1463
imp 3283 11310
imp 2637 11311
imp 7731 11312
imp 9220 11313
all 11314
all 11315
all 11316
imp 9233 1419
imp 3501 1467
imp 11319 89
imp 11320 89
imp 2468 11321
imp 11322 89
imp 11323 89
imp 9240 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 9239 11338
imp 11339 89
imp 11318 11340
imp 11341 89
imp 586 1716
imp 3221 11343
imp 8977 11344
imp 11342 11345
all 11346
all 11347
all 11348
all 11349
imp 3397 1419
imp 3439 1470
imp 11352 89
imp 11353 89
imp 3403 11354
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
imp 3402 11368
imp 11369 89
imp 11351 11370
imp 11371 89
= 1353 289
imp 378 1717
imp 11373 11374
imp 11372 11375
all 11376
all 11377
all 11378
all 11379
all 11380
spec 1726 716 3119
spec 11381 276 11382
spec 11350 127 11383
spec 11317 348 11384
spec 11309 17 11385
spec 11300 5 11386
spec 11291 9857 11387
mp 11282 11388 3119
= 11283 1
subst 11022 10673 10682 10809 10807
= 11283 3253
refl 11259
law 11393
subst 11392 348 10814 10863 11394
subst 11390 10818 10682 10833 11395
subst 11390 10682 10673 11391 11396
subst 11390 10673 716 3119 11397
mp 11260 11389 11398
mp 2029 11399 3119
mp 2053 11400 3119
mp 9888 11401 10993
refl 10999
law 11403
subst 11258 10999 17 11402 11404
* 427 1
+ 11016 11406
= 11407 11018
= 1 11009
= 10673 716
imp 7759 6092
imp 7786 7503
imp 11412 89
imp 11413 89
imp 2637 11414
imp 11415 89
imp 11416 89
imp 7762 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 3960 11431
imp 11432 89
imp 11411 11433
imp 11434 89
= 3187 681
imp 11436 89
all 11437
imp 11438 89
imp 11439 1419
= 2603 287
imp 11441 89
all 11442
imp 11443 89
= 10011 389
imp 10036 1467
imp 11446 89
imp 11447 89
imp 3221 11448
imp 11449 89
imp 11450 89
imp 11445 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11444 11465
imp 11466 89
imp 11440 11467
imp 11468 89
= 10675 418
* 9998 127
= 11471 112
imp 9172 11472
imp 9942 11473
imp 8965 11474
imp 11470 11475
imp 11469 11476
= 275 1362
imp 11478 89
all 11479
imp 11480 89
imp 11481 8971
= 3187 273
imp 11483 89
all 11484
imp 11485 89
= 10138 289
imp 10198 8983
imp 11488 89
imp 11489 89
imp 378 11490
imp 11491 89
imp 11492 89
imp 11487 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11486 11507
imp 11508 89
imp 11482 11509
imp 11510 89
+ 681 716
= 11512 287
= 1776 127
imp 8789 11514
imp 7017 11515
imp 9074 11516
imp 11513 11517
imp 11511 11518
all 11519
= 2947 274
imp 11521 89
all 11522
imp 11523 89
imp 11524 9012
= 10273 379
imp 10333 9024
imp 11527 89
imp 11528 89
imp 2981 11529
imp 11530 89
imp 11531 89
imp 11526 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 5696 11546
imp 11547 89
imp 11525 11548
imp 11549 89
+ 1362 418
= 11551 273
imp 10900 6855
imp 7657 11553
imp 1461 11554
imp 11552 11555
imp 11550 11556
all 11557
all 11558
= 2752 524
imp 11560 89
all 11561
imp 11562 89
imp 11563 9086
= 10383 1426
imp 10443 9098
imp 11566 89
imp 11567 89
imp 2798 11568
imp 11569 89
imp 11570 89
imp 11565 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 5435 11585
imp 11586 89
imp 11564 11587
imp 11588 89
imp 454 7499
imp 7786 11590
imp 2637 11591
imp 7762 11592
imp 11589 11593
all 11594
all 11595
all 11596
= 2421 390
imp 11598 89
all 11599
imp 11600 89
imp 11601 1419
= 10493 350
imp 2468 10556
imp 11604 89
imp 11605 89
imp 11603 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 5566 11620
imp 11621 89
imp 11602 11622
imp 11623 89
imp 10036 1716
imp 3221 11625
imp 11445 11626
imp 11624 11627
all 11628
all 11629
all 11630
all 11631
spec 11381 427 11382
spec 11632 112 11633
spec 11597 263 11634
spec 11559 17 11635
spec 11520 428 11636
spec 11477 1 11637
mp 11435 11638 3119
mp 11410 11639 3119
mp 2029 11640 3119
mp 9915 11641 10963
mp 8739 11642 3119
refl 11002
law 11644
subst 11409 11002 17 11643 11645
subst 11408 17 11002 11646 11249
subst 11257 17 10999 11405 11647
subst 11012 11015 9860 11254 11648
* 5 112
* 1 11650
* 112 263
* 5 11652
* 1 11653
* 263 276
* 112 11655
* 5 11656
* 1 11657
* 5 11061
* 1 11659
* 5 127
* 1 11661
* 127 263
* 5 11663
* 1 11664
* 127 11655
* 5 11666
* 1 11667
* 127 276
* 5 11669
* 1 11670
+ 11668 11671
+ 11665 11672
+ 11662 11673
+ 11660 11674
+ 11658 11675
+ 11654 11676
+ 11651 11677
= 1 11011
+ 11658 11660
+ 11654 11680
+ 11651 11681
+ 11674 11682
* 17 11655
* 5 11684
* 276 716
* 263 11686
* 17 11687
* 5 11688
* 263 716
* 17 11690
* 5 11691
+ 11689 11692
+ 11685 11693
+ 8860 11694
* 17 127
* 5 11696
* 17 11669
* 5 11698
* 127 11686
* 17 11700
* 5 11701
* 127 716
* 17 11703
* 5 11704
+ 11702 11705
+ 11699 11706
+ 11697 11707
+ 11695 11708
= 11709 1
+ 11660 11673
+ 11658 11711
+ 11654 11712
+ 11651 11713
+ 11662 11714
+ 11705 11694
+ 11702 11716
+ 11699 11717
+ 11697 11718
+ 8860 11719
= 11720 1
+ 11662 11713
+ 11651 11722
+ 8860 11718
+ 11697 11724
+ 11697 1
= 11725 11726
= 11724 1
+ 11662 11712
+ 11654 11729
+ 8860 11717
+ 11699 11731
+ 11699 1
= 11732 11733
= 11731 1
+ 11662 11711
+ 11658 11736
+ 8860 11716
+ 11702 11738
+ 11702 1
= 11739 11740
+ 11705 1
+ 8860 11742
+ 8860 1
+ 11705 11744
= 11743 11745
* 17 11061
+ 11747 8
+ 11747 1
+ 5 11749
= 11748 11750
all 11751
spec 34 11662 3119
spec 11752 11660 11753
spec 11746 11673 11754
refl 11737
law 11756
subst 11741 11736 11675 11755 11757
+ 8860 11740
+ 11702 11744
= 11759 11760
spec 11752 11658 11753
spec 11761 11711 11762
subst 11735 11737 11676 11758 11763
refl 11730
law 11765
subst 11734 11729 11676 11764 11766
+ 8860 11733
+ 11699 11744
= 11768 11769
spec 11752 11654 11753
spec 11770 11712 11771
subst 11728 11730 11677 11767 11772
refl 11723
law 11774
subst 11727 11722 11677 11773 11775
+ 8860 11726
+ 11697 11744
= 11777 11778
spec 11752 11651 11753
spec 11779 11713 11780
subst 11721 11723 11678 11776 11781
+ 11673 11682
+ 11662 11783
+ 11694 11708
+ 8860 11785
= 11786 11744
= 11785 1
+ 11660 11672
+ 11658 11789
+ 11654 11790
+ 11651 11791
+ 11665 11792
+ 11705 11693
+ 11702 11794
+ 11699 11795
+ 11697 11796
+ 11685 11797
= 11798 1
+ 11665 11791
+ 11651 11800
+ 11685 11796
+ 11697 11802
= 11803 11726
= 11802 1
+ 11665 11790
+ 11654 11806
+ 11685 11795
+ 11699 11808
= 11809 11733
= 11808 1
+ 11665 11789
+ 11658 11812
+ 11685 11794
+ 11702 11814
= 11815 11740
+ 11685 11742
+ 11685 1
+ 11705 11818
= 11817 11819
* 112 11686
* 17 11821
+ 11822 8
+ 11822 1
+ 5 11824
= 11823 11825
all 11826
spec 34 11665 3119
spec 11827 11660 11828
spec 11820 11672 11829
refl 11813
law 11831
subst 11816 11812 11711 11830 11832
+ 11685 11740
+ 11702 11818
= 11834 11835
spec 11827 11658 11828
spec 11836 11789 11837
subst 11811 11813 11712 11833 11838
refl 11807
law 11840
subst 11810 11806 11712 11839 11841
+ 11685 11733
+ 11699 11818
= 11843 11844
spec 11827 11654 11828
spec 11845 11790 11846
subst 11805 11807 11713 11842 11847
refl 11801
law 11849
subst 11804 11800 11713 11848 11850
+ 11685 11726
+ 11697 11818
= 11852 11853
spec 11827 11651 11828
spec 11854 11791 11855
subst 11799 11801 11714 11851 11856
+ 11672 11682
+ 11665 11858
+ 11693 11708
+ 11685 11860
= 11861 11818
= 11860 1
+ 11660 11671
+ 11658 11864
+ 11654 11865
+ 11651 11866
+ 11668 11867
+ 11705 11692
+ 11702 11869
+ 11699 11870
+ 11697 11871
+ 11689 11872
= 11873 1
+ 11668 11866
+ 11651 11875
+ 11689 11871
+ 11697 11877
= 11878 11726
= 11877 1
+ 11668 11865
+ 11654 11881
+ 11689 11870
+ 11699 11883
= 11884 11733
= 11883 1
+ 11668 11864
+ 11658 11887
+ 11689 11869
+ 11702 11889
= 11890 11740
+ 11689 11742
+ 11689 1
+ 11705 11893
= 11892 11894
* 716 418
* 276 11896
* 112 11897
* 17 11898
+ 11899 8
+ 11899 1
+ 5 11901
= 11900 11902
all 11903
spec 34 11668 3119
spec 11904 11660 11905
spec 11895 11671 11906
refl 11888
law 11908
subst 11891 11887 11789 11907 11909
+ 11689 11740
+ 11702 11893
= 11911 11912
spec 11904 11658 11905
spec 11913 11864 11914
subst 11886 11888 11790 11910 11915
refl 11882
law 11917
subst 11885 11881 11790 11916 11918
+ 11689 11733
+ 11699 11893
= 11920 11921
spec 11904 11654 11905
spec 11922 11865 11923
subst 11880 11882 11791 11919 11924
refl 11876
law 11926
subst 11879 11875 11791 11925 11927
+ 11689 11726
+ 11697 11893
= 11929 11930
spec 11904 11651 11905
spec 11931 11866 11932
subst 11874 11876 11792 11928 11933
+ 11671 11682
+ 11668 11935
+ 11692 11708
+ 11689 11937
= 11938 11893
= 11937 1
+ 11671 11681
+ 11651 11941
+ 11692 11707
+ 11697 11943
= 11944 11726
= 11943 1
+ 11671 11680
+ 11654 11947
+ 11692 11706
+ 11699 11949
= 11950 11733
= 11949 1
+ 11671 11660
+ 11658 11953
+ 11692 11705
+ 11702 11955
= 11956 11740
+ 11692 1
+ 1 11692
= 11958 11959
spec 15 11671 3119
spec 11960 11660 11961
refl 11954
law 11963
subst 11957 11953 11864 11962 11964
+ 11692 11740
+ 11702 11958
= 11966 11967
* 276 418
* 112 11969
* 17 11970
+ 11971 8
+ 11971 1
+ 5 11973
= 11972 11974
all 11975
spec 34 11671 3119
spec 11976 11658 11977
spec 11968 11660 11978
subst 11952 11954 11865 11965 11979
refl 11948
law 11981
subst 11951 11947 11865 11980 11982
+ 11692 11733
+ 11699 11958
= 11984 11985
spec 11976 11654 11977
spec 11986 11680 11987
subst 11946 11948 11866 11983 11988
refl 11942
law 11990
subst 11945 11941 11866 11989 11991
+ 11692 11726
+ 11697 11958
= 11993 11994
spec 11976 11651 11977
spec 11995 11681 11996
subst 11940 11942 11867 11992 11997
refl 11936
law 11999
subst 11939 11935 11867 11998 12000
+ 11693 1
+ 11689 11958
= 12002 12003
+ 11899 5
+ 12005 1
= 12006 11900
all 12007
spec 23 11668 3119
spec 12008 11671 12009
spec 12004 11682 12010
subst 11863 11936 11868 12001 12011
subst 11863 11868 11792 11934 12012
refl 11859
law 12014
subst 11862 11858 11792 12013 12015
+ 11694 1
+ 11685 12002
= 12017 12018
+ 11822 5
+ 12020 1
= 12021 11823
all 12022
spec 23 11665 3119
spec 12023 11672 12024
spec 12019 11682 12025
subst 11788 11859 11793 12016 12026
subst 11788 11793 11714 11857 12027
refl 11784
law 12029
subst 11787 11783 11714 12028 12030
+ 11695 1
+ 8860 12017
= 12032 12033
+ 11747 5
+ 12035 1
= 12036 11748
all 12037
spec 23 11662 3119
spec 12038 11673 12039
spec 12034 11682 12040
subst 11710 11784 11715 12031 12041
subst 11710 11715 11678 11782 12042
+ 11674 11003
+ 11695 11010
= 12045 12032
= 11010 1
+ 11651 11660
* 10814 12048
+ 11697 11705
* 10697 12050
= 12051 1
+ 11654 11658
+ 12048 12053
+ 11699 11702
+ 12050 12055
= 12056 1
+ 11660 12053
+ 11651 12058
+ 11705 12055
+ 11697 12060
= 12061 11726
= 12060 1
+ 11660 11658
+ 11654 12064
+ 11705 11702
+ 11699 12066
= 12067 11733
+ 1 11705
= 11742 12069
spec 15 11660 3119
spec 12070 11658 12071
refl 12065
law 12073
subst 12068 12064 11680 12072 12074
+ 11705 11733
+ 11699 11742
= 12076 12077
* 263 418
* 112 12079
* 17 12080
+ 12081 8
+ 12081 1
+ 5 12083
= 12082 12084
all 12085
spec 34 11660 3119
spec 12086 11654 12087
spec 12078 11658 12088
subst 12063 12065 11681 12075 12089
refl 12059
law 12091
subst 12062 12058 11681 12090 12092
+ 12050 1
+ 11697 11742
= 12094 12095
* 17 11652
+ 12097 5
+ 12098 1
+ 12097 8
= 12099 12100
all 12101
spec 23 11651 3119
spec 12102 11660 12103
spec 12096 12053 12104
subst 12057 12059 11682 12093 12105
* 51 12048
* 263 12048
+ 12107 12108
* 51 12050
* 276 12050
+ 12110 12111
= 12112 1
+ 12048 12108
+ 12050 12111
= 12115 12094
= 12111 1
* 263 11651
* 263 11660
+ 12118 12119
* 276 11697
* 276 11705
+ 12121 12122
= 12123 1
+ 11654 12119
+ 11699 12122
= 12126 11733
= 12122 1
* 263 11659
* 1 12129
* 276 11704
* 5 12131
= 12132 59
= 12131 1
* 263 11061
* 5 12135
* 276 11703
* 17 12137
= 12138 70
= 12137 1
* 11652 276
* 11669 1
* 127 8847
= 12142 12143
* 8894 1
* 263 59
= 12145 12146
all 12147
spec 86 112 3119
spec 12148 263 12149
spec 12144 276 12150
* 263 112
* 12152 276
* 276 127
* 12154 716
= 12155 9542
spec 8875 112 8876
refl 12153
law 12158
subst 12156 12152 11652 12157 12159
= 1 12155
* 12154 1
* 127 1
* 276 12163
= 12162 12164
spec 8912 112 8913
spec 12165 276 12166
subst 12161 12153 12135 12167 12159
subst 12140 12153 12141 12160 12168
subst 12140 12141 11656 12151 12169
refl 12136
law 12171
subst 12139 12135 11656 12170 12172
* 8881 11061
spec 8886 11061 8892
* 8894 11061
* 8896 11703
* 1 11703
= 12177 12178
refl 12176
law 12180
subst 12179 8894 8881 8900 12181
= 1 12177
spec 8907 11061 8914
subst 12183 12176 12129 12184 12181
subst 12134 12176 12174 12182 12185
subst 12134 12174 12136 12175 12186
subst 12134 12136 11657 12173 12187
refl 12130
law 12189
subst 12133 12129 11657 12188 12190
* 1 263
* 12192 11659
* 9562 1
* 5 8847
= 12194 12195
spec 86 1 3119
spec 85 263 12197
spec 12196 11659 12198
* 263 1
* 12200 11659
* 9570 11704
* 1 11704
= 12202 12203
spec 8875 1 8876
refl 12201
law 12206
subst 12204 12200 12192 12205 12207
= 1 12202
* 9570 1
* 276 59
= 12210 12211
spec 8912 1 8913
spec 12212 11659 12213
subst 12209 12201 12119 12214 12207
subst 12128 12201 12193 12208 12215
subst 12128 12193 12130 12199 12216
subst 12128 12130 11658 12191 12217
refl 12125
law 12219
subst 12127 12119 11658 12218 12220
+ 1 12122
= 12123 12222
= 12121 1
* 263 11650
* 1 12225
* 276 11696
* 5 12227
= 12228 59
= 12227 1
* 5 12152
* 17 12154
= 12232 70
refl 12231
law 12234
subst 12233 12152 11652 12157 12235
* 8881 112
spec 8886 112 8892
* 8894 112
* 8896 127
* 1 127
= 12240 12241
refl 12239
law 12243
subst 12242 8894 8881 8900 12244
= 1 12240
spec 8907 112 8914
subst 12246 12239 12225 12247 12244
subst 12230 12239 12237 12245 12248
subst 12230 12237 12231 12238 12249
subst 12230 12231 11653 12236 12250
refl 12226
law 12252
subst 12229 12225 11653 12251 12253
* 12192 11650
spec 12196 11650 12198
* 12200 11650
* 9570 11696
* 1 11696
= 12258 12259
refl 12257
law 12261
subst 12260 12200 12192 12205 12262
= 1 12258
spec 12212 11650 12213
subst 12264 12257 12118 12265 12262
subst 12224 12257 12255 12263 12266
subst 12224 12255 12226 12256 12267
subst 12224 12226 11654 12254 12268
refl 12120
law 12270
subst 12223 12118 11654 12269 12271
subst 12124 12125 12053 12221 12272
* 276 11726
+ 12121 8847
= 12274 12275
* 716 8
+ 8908 8846
= 12277 12278
all 12279
spec 74 263 3119
spec 12280 11651 12281
spec 12276 11660 12282
subst 12117 12120 12053 12273 12283
refl 12114
law 12285
subst 12116 12108 12053 12284 12286
+ 1 12111
= 12112 12288
= 12110 1
* 51 11651
* 51 11660
+ 12291 12292
* 51 11697
* 51 11705
+ 12294 12295
= 12296 1
+ 11651 12292
+ 11697 12295
= 12299 11726
spec 56 11660 3119
refl 12298
law 12302
subst 12300 12292 11660 12301 12303
+ 1 12295
= 12296 12305
spec 56 11651 3119
refl 12293
law 12308
subst 12306 12291 11651 12307 12309
subst 12297 12298 12048 12304 12310
* 51 11726
+ 12294 55
= 12312 12313
* 51 8
+ 237 55
= 12315 12316
all 12317
spec 74 51 3119
spec 12318 11651 12319
spec 12314 11660 12320
subst 12290 12293 12048 12311 12321
refl 12109
law 12323
subst 12289 12107 12048 12322 12324
subst 12113 12114 12054 12287 12325
spec 11205 12048 11206
subst 12052 12109 12054 12326 12327
subst 12052 12054 11682 12106 12328
* 10814 11002
* 10697 11009
= 12331 11203
= 11009 1
* 1 9562
+ 64 12334
* 12335 112
* 5 9564
+ 8864 12337
* 12338 127
= 12339 1
* 64 112
* 12334 112
+ 12341 12342
* 8864 127
* 12337 127
+ 12344 12345
= 12346 1
+ 11651 12342
+ 11697 12345
= 12349 11726
= 12345 1
* 9562 112
* 1 12352
* 9564 127
* 5 12354
= 12355 59
= 12354 1
* 5 8871
* 716 127
* 17 12359
= 12360 70
spec 9556 112 9557
refl 12358
law 12363
subst 12361 8871 11061 12362 12364
spec 9567 112 9568
subst 12357 12358 11659 12365 12366
refl 12353
law 12368
subst 12356 12352 11659 12367 12369
* 12337 1
* 5 9565
= 12371 12372
spec 85 9562 12197
spec 12373 112 12374
subst 12351 12353 11660 12370 12375
refl 12348
law 12377
subst 12350 12342 11660 12376 12378
+ 1 12345
= 12346 12380
* 8864 1
* 5 70
= 12382 12383
spec 85 5 12197
spec 12384 112 12385
refl 12343
law 12387
subst 12381 12341 11651 12386 12388
subst 12347 12348 12048 12379 12389
* 12338 1
+ 12382 12371
= 12391 12392
+ 8866 5
* 12394 1
+ 8930 59
= 12395 12396
all 12397
spec 80 64 3119
spec 12398 12334 12399
spec 12393 112 12400
subst 12340 12343 12048 12390 12401
= 11009 12241
= 11008 1
+ 5 9562
* 12405 1
+ 17 9564
* 12407 5
= 12408 1
+ 59 12194
* 9564 5
+ 69 12411
= 12412 1
+ 64 12194
+ 8864 12411
+ 8864 1
= 12415 12416
= 12411 1
* 5 8874
* 5 716
* 17 12420
= 12421 1
* 64 276
spec 12384 276 12385
* 69 716
= 12425 9542
* 1 17
= 70 12427
spec 66 5 3119
spec 12428 1 12429
refl 6854
law 12431
subst 12426 59 64 12430 12432
= 1 12425
spec 8890 1 8891
spec 84 276 12435
subst 12434 6854 12419 12436 12432
subst 12422 6854 12423 12433 12437
subst 12422 12423 12334 12424 12438
* 17 8908
= 12440 70
spec 9556 1 9557
refl 12195
law 12443
subst 12441 8847 8874 12442 12444
spec 9567 1 9568
subst 12418 12195 12419 12445 12446
subst 12418 12419 12334 12439 12447
refl 12414
law 12449
subst 12417 12194 12334 12448 12450
+ 1 12411
= 12412 12452
refl 12410
law 12454
subst 12453 59 64 12430 12455
subst 12413 12414 12335 12451 12456
* 12407 1
+ 70 9565
= 12458 12459
* 135 1
+ 813 59
= 12461 12462
all 12463
spec 80 5 3119
spec 12464 9562 12465
spec 12460 1 12466
subst 12409 12410 12335 12457 12467
= 11008 64
= 9860 1
* 10697 5
* 10768 17
= 12472 1
+ 237 9570
+ 4762 9572
= 12475 1
+ 5 9570
+ 17 9572
= 12478 25
refl 12477
law 12480
subst 12479 9570 9562 9575 12481
+ 1 9572
= 12475 12483
spec 56 5 3119
refl 12474
law 12486
subst 12484 237 5 12485 12487
subst 12476 12477 12405 12482 12488
spec 11239 5 11240
subst 12473 12474 12405 12489 12490
= 9860 12427
refl 428
law 12493
subst 12492 427 10697 10805 12494
subst 12470 12471 12405 12491 12495
refl 11001
law 12497
subst 12469 428 12405 12496 12498
subst 12404 12406 12335 12468 12499
subst 12403 11001 12335 12500 11645
subst 12333 12336 12048 12402 12501
refl 12330
law 12503
subst 12332 11002 12048 12502 12504
* 1 11009
= 11010 12506
refl 11003
law 12508
subst 12507 348 10814 10863 12509
subst 12047 12330 12049 12505 12510
subst 12047 12049 11682 12329 12511
refl 12044
law 12513
subst 12046 11003 11682 12512 12514
+ 1 11010
= 11011 12516
= 11007 1
+ 11662 11665
* 10697 12519
+ 8860 11685
* 10768 12521
= 12522 1
+ 12519 11672
+ 12521 1
+ 8860 11818
= 12525 12526
spec 12038 11665 12039
spec 12527 11672 12528
* 51 12519
* 276 12519
+ 12530 12531
* 51 12521
* 716 12521
+ 12533 12534
= 12535 1
+ 12519 12531
+ 12521 12534
= 12538 12525
= 12534 1
+ 11671 11668
spec 11960 11668 11961
* 276 11662
* 276 11665
+ 12543 12544
* 716 8860
* 716 11685
+ 12546 12547
= 12548 1
+ 11671 12544
+ 11692 12547
= 12551 11958
= 12547 1
* 276 11664
* 1 12554
* 716 11684
* 5 12556
= 12557 59
= 12556 1
* 276 11663
* 5 12560
* 716 11655
* 17 12562
= 12563 70
= 12562 1
* 276 263
* 127 12566
* 716 276
* 263 12568
= 12569 12200
spec 9556 263 9557
refl 12567
law 12572
subst 12570 12566 11655 12571 12573
* 11669 263
* 11690 1
* 263 8846
= 12576 12577
all 12212
spec 86 127 3119
spec 12579 276 12580
spec 12578 263 12581
* 12154 263
* 716 263
* 12584 276
= 12585 8874
spec 9556 127 9557
refl 12583
law 12588
subst 12586 12154 11669 12587 12589
= 1 12585
* 12584 1
* 716 12200
= 12592 12593
spec 9587 127 9588
spec 12594 263 12595
subst 12591 12583 12560 12596 12589
subst 12565 12583 12575 12590 12597
subst 12565 12575 12567 12582 12598
subst 12565 12567 11666 12574 12599
refl 12561
law 12601
subst 12564 12560 11666 12600 12602
* 9562 11663
spec 9567 11663 9568
* 9570 11663
* 9572 11655
* 1 11655
= 12607 12608
refl 12606
law 12610
subst 12609 9570 9562 9575 12611
= 1 12607
spec 9582 11663 9589
subst 12613 12606 12554 12614 12611
subst 12559 12606 12604 12612 12615
subst 12559 12604 12561 12605 12616
subst 12559 12561 11667 12603 12617
refl 12555
law 12619
subst 12558 12554 11667 12618 12620
* 8874 11664
* 12420 1
* 5 8846
= 12623 12624
spec 85 276 12197
spec 12625 11664 12626
* 8847 11664
* 8908 11684
* 1 11684
= 12629 12630
refl 12628
law 12632
subst 12631 8847 8874 12442 12633
= 1 12629
spec 9587 1 9588
spec 8911 11664 12636
subst 12635 12628 12544 12637 12633
subst 12553 12628 12622 12634 12638
subst 12553 12622 12555 12627 12639
subst 12553 12555 11668 12621 12640
refl 12550
law 12642
subst 12552 12544 11668 12641 12643
+ 1 12547
= 12548 12645
= 12546 1
* 276 11661
* 1 12648
* 716 8859
* 5 12650
= 12651 59
= 12650 1
* 5 12154
* 17 12584
= 12655 70
refl 12654
law 12657
subst 12656 12154 11669 12587 12658
* 9562 127
spec 9567 127 9568
* 9570 127
* 9572 263
= 12663 12192
refl 12662
law 12665
subst 12664 9570 9562 9575 12666
= 1 12663
spec 9582 127 9589
subst 12668 12662 12648 12669 12666
subst 12653 12662 12660 12667 12670
subst 12653 12660 12654 12661 12671
subst 12653 12654 11670 12659 12672
refl 12649
law 12674
subst 12652 12648 11670 12673 12675
* 8874 11661
spec 12625 11661 12626
* 8847 11661
* 8908 8859
* 1 8859
= 12680 12681
refl 12679
law 12683
subst 12682 8847 8874 12442 12684
= 1 12680
spec 8911 11661 12636
subst 12686 12679 12543 12687 12684
subst 12647 12679 12677 12685 12688
subst 12647 12677 12649 12678 12689
subst 12647 12649 11671 12676 12690
refl 12545
law 12692
subst 12646 12543 11671 12691 12693
subst 12549 12550 12541 12644 12694
* 716 11744
+ 12546 8846
= 12696 12697
* 418 8
* 418 1
+ 9583 12700
= 12699 12701
all 12702
spec 74 276 3119
spec 12703 11662 12704
spec 12698 11665 12705
subst 12540 12545 12541 12695 12706
subst 12540 12541 11672 12542 12707
refl 12537
law 12709
subst 12539 12531 11672 12708 12710
+ 1 12534
= 12535 12712
= 12533 1
* 51 11662
* 51 11665
+ 12715 12716
* 51 8860
* 51 11685
+ 12718 12719
= 12720 1
+ 11662 12716
+ 8860 12719
= 12723 11744
spec 56 11665 3119
refl 12722
law 12726
subst 12724 12716 11665 12725 12727
+ 1 12719
= 12720 12729
spec 56 11662 3119
refl 12717
law 12732
subst 12730 12715 11662 12731 12733
subst 12721 12722 12519 12728 12734
* 51 11744
+ 12718 55
= 12736 12737
spec 12318 11662 12319
spec 12738 11665 12739
subst 12714 12717 12519 12735 12740
refl 12532
law 12742
subst 12713 12530 12519 12741 12743
subst 12536 12537 12524 12711 12744
spec 11239 12519 11240
subst 12523 12532 12524 12745 12746
subst 12523 12524 11674 12529 12747
* 10697 10999
* 10768 11006
= 12750 11237
= 11006 1
* 1 8881
+ 64 12753
* 12754 127
+ 8864 9538
* 12756 263
= 12757 1
* 64 127
* 12753 127
+ 12759 12760
* 9538 263
+ 8929 12762
= 12763 1
+ 11662 12760
+ 8860 12762
= 12766 11744
= 12762 1
* 8881 127
* 1 12769
* 8883 263
* 5 12771
= 12772 59
= 12771 1
* 263 127
* 5 12775
* 17 12566
= 12777 70
spec 8875 127 8876
refl 12776
law 12780
subst 12778 12775 11663 12779 12781
spec 8886 127 8892
subst 12774 12776 11664 12782 12783
refl 12770
law 12785
subst 12773 12769 11664 12784 12786
* 9538 1
* 5 8884
= 12788 12789
spec 85 8881 12197
spec 12790 127 12791
subst 12768 12770 11665 12787 12792
refl 12765
law 12794
subst 12767 12760 11665 12793 12795
+ 1 12762
= 12763 12797
spec 12384 127 12385
refl 12761
law 12800
subst 12798 12759 11662 12799 12801
subst 12764 12765 12519 12796 12802
* 12756 1
+ 12382 12788
= 12804 12805
spec 12398 12753 12399
spec 12806 127 12807
subst 12758 12761 12519 12803 12808
= 11006 12192
= 11005 1
+ 1 12192
* 5 12812
* 17 12405
= 12814 1
* 5 12192
+ 59 12816
* 17 9562
+ 69 12818
= 12819 1
+ 64 12816
+ 8864 12818
= 12822 12416
= 12818 1
* 64 263
spec 12384 263 12385
= 8851 8874
refl 1776
law 12828
subst 12827 59 64 12430 12829
= 1 8851
spec 84 263 12435
subst 12831 1776 12816 12832 12829
subst 12824 1776 12825 12830 12833
subst 12824 12825 12753 12826 12834
refl 12821
law 12836
subst 12823 12816 12753 12835 12837
+ 1 12818
= 12819 12839
refl 12817
law 12841
subst 12840 59 64 12430 12842
subst 12820 12821 12754 12838 12843
* 112 8
+ 148 813
= 12845 12846
all 12847
spec 74 5 3119
spec 12848 1 12849
spec 72 12192 12850
subst 12815 12817 12754 12844 12851
= 11005 70
= 428 1
* 10814 1
= 12471 1
+ 55 12200
= 12474 1
+ 1 12200
= 12477 8
refl 12859
law 12861
subst 12860 12200 12192 12205 12862
+ 1 9570
= 12474 12864
spec 56 1 3119
refl 12857
law 12867
subst 12865 55 1 12866 12868
subst 12858 12859 12812 12863 12869
spec 11205 1 11206
subst 12856 12857 12812 12870 12871
= 428 64
refl 9857
law 12874
subst 12873 348 10814 10863 12875
subst 12854 12855 12812 12872 12876
refl 10998
law 12878
subst 12853 9857 12812 12877 12879
subst 12811 12813 12754 12852 12880
subst 12810 10998 12754 12881 11404
subst 12752 12755 12519 12809 12882
refl 12749
law 12884
subst 12751 10999 12519 12883 12885
* 1 11006
= 11007 12887
refl 11000
law 12889
subst 12888 427 10697 10805 12890
subst 12518 12749 12520 12886 12891
subst 12518 12520 11674 12748 12892
refl 11004
law 12894
subst 12517 11000 11674 12893 12895
subst 11012 12044 11683 12515 12896
subst 11012 11683 11678 12043 12897
subst 11679 11004 11678 12898 12895
* 5 11655
* 1 12900
+ 12901 12334
+ 12753 12902
+ 64 12903
+ 112 127
* 12904 12905
* 17 11686
* 5 12907
+ 12908 12337
+ 9538 12909
+ 8864 12910
+ 127 263
* 12911 12912
= 12913 1
+ 11651 11662
+ 12915 11713
+ 11697 8860
+ 12917 11718
= 12918 1
+ 12917 1
= 12920 11778
spec 12102 11662 12103
spec 12921 11713 12922
subst 12919 11723 11678 11776 12923
* 64 12905
* 12903 12905
+ 12925 12926
* 8864 12912
* 12910 12912
+ 12928 12929
= 12930 1
+ 12915 12926
+ 12917 12929
= 12933 12920
= 12929 1
+ 11654 11665
+ 12936 11790
+ 11699 11685
+ 12938 11795
= 12939 1
+ 12938 1
= 12941 11844
* 112 11690
* 17 12943
+ 12944 5
+ 12945 1
+ 12944 8
= 12946 12947
all 12948
spec 23 11654 3119
spec 12949 11665 12950
spec 12942 11790 12951
subst 12940 11807 11713 11842 12952
* 12753 12905
* 12902 12905
+ 12954 12955
* 9538 12912
* 12909 12912
+ 12957 12958
= 12959 1
+ 12936 12955
+ 12938 12958
= 12962 12941
= 12958 1
+ 11658 11668
+ 12965 11864
+ 11702 11689
+ 12967 11869
= 12968 1
+ 12967 1
= 12970 11912
* 263 11896
* 112 12972
* 17 12973
+ 12974 5
+ 12975 1
+ 12974 8
= 12976 12977
all 12978
spec 23 11658 3119
spec 12979 11668 12980
spec 12971 11864 12981
subst 12969 11888 11790 11910 12982
* 12901 12905
* 12334 12905
+ 12984 12985
* 12908 12912
* 12337 12912
+ 12987 12988
= 12989 1
+ 12965 12985
+ 12967 12988
= 12992 12970
= 12988 1
* 12334 127
+ 12342 12995
* 12337 263
+ 12345 12997
= 12998 1
+ 11660 12995
+ 11705 12997
= 13001 11742
= 12997 1
* 1 12660
* 9564 263
* 5 13005
= 13006 59
= 13005 1
subst 13008 12654 11670 12659 12661
refl 13004
law 13010
subst 13007 12660 11670 13009 13011
spec 12373 127 12374
subst 13003 13004 11671 13012 13013
refl 13000
law 13015
subst 13002 12995 11671 13014 13016
+ 1 12997
= 12998 13018
refl 12996
law 13020
subst 13019 12342 11660 12376 13021
subst 12999 13000 11864 13017 13022
* 12337 128
+ 12345 12371
= 13024 13025
* 112 418
* 17 13027
* 13028 8
* 13028 5
* 13028 1
+ 13030 13031
= 13029 13032
all 13033
spec 74 12334 3119
spec 13034 112 13035
spec 13026 127 13036
subst 12994 12996 11864 13023 13037
refl 12991
law 13039
subst 12993 12985 11864 13038 13040
+ 1 12988
= 12989 13042
= 12987 1
* 12901 112
* 12901 127
+ 13045 13046
* 12908 127
* 12908 263
+ 13048 13049
= 13050 1
+ 11658 13046
+ 11702 13049
= 13053 11740
= 13049 1
* 12900 127
* 1 13056
* 12907 263
* 5 13058
= 13059 59
= 13058 1
* 11655 127
* 5 13062
* 11686 263
* 17 13064
= 13065 70
= 13064 1
* 263 11669
* 276 11690
= 13069 1
* 11663 276
* 11655 1
* 263 8847
= 13072 13073
spec 12579 263 12580
spec 13074 276 13075
* 12775 276
* 12566 716
= 13078 9542
refl 13077
law 13080
subst 13079 12775 11663 12779 13081
= 1 13078
* 12566 1
* 276 12200
= 13084 13085
spec 8912 127 8913
spec 13086 276 13087
subst 13083 13077 13068 13088 13081
subst 13070 13077 13071 13082 13089
subst 13070 13071 11666 13076 13090
* 263 12154
* 276 12584
= 13093 8847
refl 13092
law 13095
subst 13094 12154 11669 12587 13096
* 11686 1
* 276 8846
= 13098 13099
spec 8912 276 8913
spec 13100 127 13101
subst 13067 13092 13068 13097 13102
subst 13067 13068 11666 13091 13103
refl 13063
law 13105
subst 13066 13062 11666 13104 13106
* 12907 1
* 17 13098
= 13108 13109
spec 8890 11655 8891
spec 13110 127 13111
subst 13061 13063 11667 13107 13112
refl 13057
law 13114
subst 13060 13056 11667 13113 13115
* 12908 1
* 5 13108
= 13117 13118
spec 85 12900 12197
spec 13119 127 13120
subst 13055 13057 11668 13116 13121
refl 13052
law 13123
subst 13054 13046 11668 13122 13124
+ 1 13049
= 13050 13126
= 13048 1
* 12900 112
* 1 13129
* 12907 127
* 5 13131
= 13132 59
= 13131 1
* 11655 112
* 5 13135
* 11686 127
* 17 13137
= 13138 70
= 13137 1
* 263 8871
* 276 12359
= 13142 8847
refl 13141
law 13144
subst 13143 8871 11061 12362 13145
spec 13100 112 13101
subst 13140 13141 12135 13146 13147
subst 13140 12135 11656 12170 13148
refl 13136
law 13150
subst 13139 13135 11656 13149 13151
spec 13110 112 13111
subst 13134 13136 11657 13152 13153
refl 13130
law 13155
subst 13133 13129 11657 13154 13156
spec 13119 112 13120
subst 13128 13130 11658 13157 13158
refl 13047
law 13160
subst 13127 13045 11658 13159 13161
subst 13051 13052 12965 13125 13162
* 12908 128
+ 13048 13117
= 13164 13165
* 112 11896
* 17 13167
* 13168 8
* 13168 5
* 13168 1
+ 13170 13171
= 13169 13172
all 13173
spec 74 12901 3119
spec 13174 112 13175
spec 13166 127 13176
subst 13044 13047 12965 13163 13177
refl 12986
law 13179
subst 13043 12984 12965 13178 13180
subst 12990 12991 12966 13041 13181
* 12909 1
+ 13117 12371
= 13183 13184
+ 13168 5
* 13186 1
+ 13171 59
= 13187 13188
all 13189
spec 80 12901 3119
spec 13190 12334 13191
spec 13185 12905 13192
subst 12964 12986 12966 13182 13193
subst 12964 12966 11790 12983 13194
refl 12961
law 13196
subst 12963 12955 11790 13195 13197
+ 1 12958
= 12959 13199
= 12957 1
* 12753 112
+ 13202 12760
* 9538 127
+ 13204 12762
= 13205 1
+ 11654 12760
+ 11699 12762
= 13208 11733
refl 13207
law 13210
subst 13209 12760 11665 12793 13211
= 13205 12797
= 13204 1
* 1 12237
* 8883 127
* 5 13216
= 13217 59
= 13216 1
subst 13219 12231 11653 12236 12238
refl 13215
law 13221
subst 13218 12237 11653 13220 13222
spec 12790 112 12791
subst 13214 13215 11654 13223 13224
refl 13203
law 13226
subst 13213 13202 11654 13225 13227
subst 13206 13207 12936 13212 13228
* 9538 128
+ 13204 12788
= 13230 13231
* 17 11130
* 13233 8
* 13233 5
* 13233 1
+ 13235 13236
= 13234 13237
all 13238
spec 74 12753 3119
spec 13239 112 13240
spec 13232 127 13241
subst 13201 13203 12936 13229 13242
refl 12956
law 13244
subst 13200 12954 12936 13243 13245
subst 12960 12961 12937 13198 13246
* 12910 1
+ 12788 13183
= 13248 13249
+ 13233 5
* 13251 1
+ 13236 59
= 13252 13253
all 13254
spec 80 12753 3119
spec 13255 12902 13256
spec 13250 12905 13257
subst 12935 12956 12937 13247 13258
subst 12935 12937 11713 12953 13259
refl 12932
law 13261
subst 12934 12926 11713 13260 13262
+ 1 12929
= 12930 13264
= 12928 1
+ 12341 12759
+ 12344 8929
= 13268 1
+ 11651 12759
+ 11697 8929
= 13271 11726
refl 13270
law 13273
subst 13272 12759 11662 12799 13274
+ 1 8929
= 13268 13276
refl 13267
law 13278
subst 13277 12341 11651 12386 13279
subst 13269 13270 12915 13275 13280
* 8864 128
+ 12344 12382
= 13282 13283
* 8866 8
* 8866 5
+ 13286 8930
= 13285 13287
all 13288
spec 74 64 3119
spec 13289 112 13290
spec 13284 127 13291
subst 13266 13267 12915 13281 13292
refl 12927
law 13294
subst 13265 12925 12915 13293 13295
subst 12931 12932 12916 13263 13296
* 12911 1
+ 12382 13248
= 13298 13299
spec 12398 12903 12399
spec 13300 12905 13301
subst 12914 12927 12916 13297 13302
subst 12914 12916 11678 12924 13303
* 12904 672
* 12911 1919
= 13306 13298
+ 1 263
= 2302 13308
spec 15 127 3119
spec 13309 112 13310
refl 13305
law 13312
subst 13307 672 12905 13311 13313
* 1 1919
= 10996 13315
= 10995 1
* 12405 12812
* 12407 12405
= 13319 1
+ 12754 12902
+ 12756 1
+ 9538 1
+ 8864 13323
= 13322 13324
+ 12394 1
+ 8866 8
= 13326 13327
all 13328
spec 23 64 3119
spec 13329 12753 13330
spec 13325 12902 13331
* 9562 12812
+ 12813 13333
* 9564 12405
+ 12814 13335
= 13336 1
+ 12754 13333
+ 12756 13335
= 13339 13322
= 13335 1
+ 12334 12901
+ 12337 1
+ 1 12337
= 13343 13344
spec 15 12334 3119
spec 13345 12901 13346
* 9562 12192
+ 12194 13348
* 9564 9562
+ 12411 13350
= 13351 1
+ 12334 13348
+ 12337 13350
= 13354 13343
= 13350 1
* 5 12608
* 5 11686
* 17 13358
= 13359 1
* 64 11655
spec 12384 11655 12385
* 59 11655
* 69 11686
* 1 11686
= 13364 13365
refl 13363
law 13367
subst 13366 59 64 12430 13368
= 1 13364
spec 84 11655 12435
subst 13370 13363 13357 13371 13368
subst 13360 13363 13361 13369 13372
subst 13360 13361 12901 13362 13373
* 276 12192
* 5 13375
* 716 9562
* 17 13377
= 13378 70
= 13377 1
* 1 12566
* 5 12568
= 13382 59
refl 13381
law 13384
subst 13383 12566 11655 12571 13385
* 8874 263
spec 12625 263 12626
* 8847 263
* 8908 276
= 13390 8874
refl 13389
law 13392
subst 13391 8847 8874 12442 13393
= 1 13390
spec 8911 263 12636
subst 13395 13389 13375 13396 13393
subst 13380 13389 13387 13394 13397
subst 13380 13387 13381 13388 13398
subst 13380 13381 12608 13386 13399
refl 13376
law 13401
subst 13379 13375 12608 13400 13402
spec 9567 12192 9568
subst 13356 13376 13357 13403 13404
subst 13356 13357 12901 13374 13405
refl 13353
law 13407
subst 13355 13348 12901 13406 13408
+ 1 13350
= 13351 13410
refl 13349
law 13412
subst 13411 12194 12334 12448 13413
subst 13352 13353 13342 13409 13414
* 9564 8
+ 12411 9565
= 13416 13417
* 13027 8
* 13027 5
* 13027 1
+ 13420 13421
= 13419 13422
all 13423
spec 74 9562 3119
spec 13424 1 13425
spec 13418 12192 13426
subst 13341 13349 13342 13415 13427
subst 13341 13342 12902 13347 13428
refl 13338
law 13430
subst 13340 13333 12902 13429 13431
+ 1 13335
= 13336 13433
refl 13334
law 13435
subst 13434 12813 12754 12852 13436
subst 13337 13338 13321 13432 13437
spec 12460 12812 12466
subst 13320 13334 13321 13438 13439
subst 13320 13321 12904 13332 13440
* 12405 9857
* 12407 428
= 13443 12458
refl 13442
law 13445
subst 13444 9857 12812 12877 13446
* 1 428
= 10995 13448
refl 9858
law 13450
subst 13449 428 12405 12496 13451
subst 13317 13442 13318 13447 13452
subst 13317 13318 12904 13441 13453
refl 9859
law 13455
subst 13316 9858 12904 13454 13456
subst 10997 13305 12906 13314 13457
subst 10997 12906 11678 13304 13458
subst 10997 11678 11004 12899 13459
subst 10997 11004 9860 11649 13460
mp 9861 10994 13461
mp 9856 3119 13462
intro 13463
gen 13464
mp 8741 8742 13465
intro 13466
dne 13467
mp 9825 3119 13468
intro 13469
gen 13470
mp 8741 8742 13471
intro 13472
dne 13473
mp 9793 3119 13474
intro 13475
gen 13476
mp 8741 8742 13477
intro 13478
dne 13479
intro 13480
intro 13481
intro 13482
gen 13483
gen 13484
gen 13485
gen 13486
gen 13487
mp 1957 9768 13488
intro 13489
mp 1488 3119 3119
intro 13491
intro 13492
mp 1490 3119 13493
intro 13494
dne 13495
spec 1422 112 3119
mp 1354 13497 3119
intro 13498
mp 1424 13496 13499
= 8856 112
= 8857 127
* 127 112
* 13503 716
= 13504 263
* 12775 418
= 13506 276
* 12566 287
= 13508 1
= 3187 1436
imp 13510 89
all 13511
imp 13512 89
+ 1441 287
= 17 13514
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 13513 13519
imp 13520 89
imp 13521 89
imp 1433 13522
imp 13523 89
imp 13524 89
imp 304 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
= 275 561
imp 13534 89
all 13535
imp 13536 89
+ 566 273
= 17 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13537 13543
imp 13544 89
imp 13545 89
imp 558 13546
imp 13547 89
imp 13548 89
imp 304 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
= 426 561
imp 13558 89
all 13559
imp 13560 89
+ 566 112
= 17 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 13561 13567
imp 13568 89
imp 13569 89
imp 558 13570
imp 13571 89
imp 13572 89
imp 304 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
= 716 1
imp 13581 13582
imp 13557 13583
= 426 3029
imp 13585 89
all 13586
imp 13587 89
+ 3034 112
= 17 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 13588 13594
imp 13595 89
imp 13596 89
imp 3026 13597
imp 13598 89
imp 13599 89
imp 304 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 104
imp 3054 13609
all 13610
spec 1714 273 3119
spec 13611 276 13612
spec 13584 17 13613
mp 13533 13614 3119
mp 1461 13615 3119
refl 276
law 13617
subst 4786 276 17 13616 13618
* 12192 287
= 13620 112
= 1 276
= 2603 392
imp 13623 89
all 13624
imp 13625 89
+ 397 418
= 17 13627
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 13626 13632
imp 13633 89
imp 13634 89
imp 386 13635
imp 13636 89
imp 13637 89
imp 304 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
= 426 1436
imp 13647 89
all 13648
imp 13649 89
+ 1441 112
= 17 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13650 13656
imp 13657 89
imp 13658 89
imp 1433 13659
imp 13660 89
imp 13661 89
imp 304 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
= 276 1
imp 13670 13671
imp 13533 13672
imp 13581 104
imp 586 13674
all 13675
spec 1714 287 3119
spec 13676 263 13677
spec 13673 5 13678
mp 13646 13679 3119
mp 417 13680 3119
refl 263
law 13682
subst 13622 263 5 13681 13683
* 70 287
= 13685 112
= 1 263
= 1414 1750
imp 13688 89
all 13689
imp 13690 89
+ 1755 716
= 17 13692
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 13691 13697
imp 13698 89
imp 13699 89
imp 1748 13700
imp 13701 89
imp 13702 89
imp 304 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
= 2603 526
imp 13712 89
all 13713
imp 13714 89
+ 531 418
= 17 13716
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13715 13721
imp 13722 89
imp 13723 89
imp 523 13724
imp 13725 89
imp 13726 89
imp 304 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
= 263 1
imp 10900 13736
imp 13735 13737
= 426 392
imp 13739 89
all 13740
imp 13741 89
+ 397 112
= 17 13743
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 13742 13748
imp 13749 89
imp 13750 89
imp 386 13751
imp 13752 89
imp 13753 89
imp 304 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 13762 104
imp 417 13763
all 13764
spec 1714 716 3119
spec 13765 127 13766
spec 13738 1 13767
mp 13711 13768 3119
imp 1054 344
all 13770
all 13771
* 256 5
s 13773
= 388 13774
imp 13775 89
all 13776
imp 13777 89
* 1 13774
+ 13779 127
= 17 13780
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 13778 13785
imp 13786 89
imp 13787 89
imp 13772 13788
imp 13789 89
imp 13790 89
imp 304 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
+ 287 716
= 288 13800
+ 1 127
+ 1 418
= 13802 13803
= 127 418
imp 13804 13805
= 13308 13
= 263 5
imp 13807 13808
all 13809
spec 46 112 3119
spec 13810 716 13811
spec 13806 287 13812
+ 273 127
= 13814 1
+ 273 418
= 1 13816
refl 13800
law 13818
subst 13817 13800 273 3119 13819
subst 13815 273 13800 13820 3119
mp 13801 13813 13821
subst 13799 112 716 13822 3119
mp 8789 13769 13823
refl 127
law 13825
subst 13687 127 1 13824 13826
subst 13686 1 127 13827 3119
subst 13621 5 263 13684 13828
subst 13509 17 276 13619 13829
intro 13830
mp 1463 3119 3119
intro 13832
intro 13833
mp 1465 3119 13834
intro 13835
dne 13836
mp 1463 13831 13837
intro 13838
mp 454 3119 3119
intro 13840
intro 13841
mp 1465 3119 13842
intro 13843
dne 13844
mp 454 13839 13845
intro 13846
mp 1466 3119 3119
intro 13848
intro 13849
mp 1468 3119 13850
intro 13851
dne 13852
mp 1466 13847 13853
intro 13854
mp 417 3119 3119
intro 13856
intro 13857
mp 1468 3119 13858
intro 13859
dne 13860
mp 417 13855 13861
intro 13862
mp 1469 3119 3119
intro 13864
intro 13865
mp 1471 3119 13866
intro 13867
dne 13868
mp 1469 13863 13869
intro 13870
mp 1461 3119 3119
intro 13872
intro 13873
mp 1471 3119 13874
intro 13875
dne 13876
mp 1461 13871 13877
intro 13878
mp 1472 3119 3119
intro 13880
intro 13881
mp 1474 3119 13882
intro 13883
dne 13884
mp 1472 13879 13885
intro 13886
mp 1425 3119 3119
intro 13888
intro 13889
mp 1474 3119 13890
intro 13891
dne 13892
mp 1425 13887 13893
intro 13894
mp 1475 13895 3119
mp 13507 3119 13896
intro 13897
gen 13898
mp 1477 3119 13899
intro 13900
dne 13901
mp 13505 3119 13902
intro 13903
gen 13904
mp 1480 3119 13905
intro 13906
dne 13907
mp 13502 3119 13908
intro 13909
gen 13910
mp 1483 3119 13911
intro 13912
dne 13913
mp 13501 3119 13914
intro 13915
gen 13916
mp 1486 13500 13917
intro 13918
dne 13919
intro 13920
intro 13921
intro 13922
intro 13923
intro 13924
gen 13925
gen 13926
gen 13927
gen 13928
gen 13929
gen 13930
gen 13931
mp 1727 13490 13932
intro 13933
= 388 2709
imp 13935 89
all 13936
imp 13937 89
+ 2714 127
= 17 13939
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
imp 13938 13944
imp 13945 89
imp 13946 89
imp 9690 13947
imp 13948 89
imp 13949 89
imp 304 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 9702 104
imp 13958 13959
all 13960
all 13961
imp 1714 13962
all 13963
imp 1614 104
imp 1555 13965
all 13966
all 13967
ind 1714
spec 1616 5 3119
mp 1555 13970 3119
subst 490 51 1 9678 13971
intro 13972
intro 13973
gen 13974
gen 13975
mp 13968 13969 13976
= 17 862
imp 13978 89
imp 454 13979
imp 13980 89
imp 13981 89
all 13982
= 169 681
imp 13984 89
all 13985
imp 13986 89
imp 13987 344
all 13988
all 13989
imp 3388 89
imp 13990 13991
imp 13992 89
imp 13993 89
imp 304 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
= 5 1109
imp 14003 89
imp 8818 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14002 14009
spec 1685 17 3119
spec 14010 5 14011
mp 13958 14012 3119
= 17 1109
imp 14014 89
imp 8818 14015
imp 14016 89
imp 14017 89
all 14018
= 388 3375
imp 14020 89
all 14021
imp 14022 89
+ 3380 127
= 17 14024
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 14023 14029
imp 14030 89
imp 14031 89
imp 13990 14032
imp 14033 89
imp 14034 89
imp 304 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 4437 344
all 14044
all 14045
= 426 4001
imp 14047 89
all 14048
imp 14049 89
+ 4006 112
= 17 14051
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
imp 14050 14056
imp 14057 89
imp 14058 89
imp 14046 14059
imp 14060 89
imp 14061 89
imp 304 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
= 5 9857
imp 14071 89
imp 8739 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14070 14077
spec 1685 112 3119
spec 14078 5 14079
mp 14043 14080 3119
= 11014 1
mp 14014 3119 3119
intro 14083
intro 14084
mp 14016 3119 14085
intro 14086
dne 14087
subst 7407 17 1109 14088 7409
= 11014 9857
imp 8739 490
imp 708 14091
imp 9172 104
imp 2053 14093
all 14094
spec 14095 5 3119
spec 14092 1 14096
= 112 1106
imp 14098 89
imp 744 14099
mp 744 3119 3119
intro 14101
intro 14102
mp 14100 3119 14103
intro 14104
dne 14105
mp 744 14097 14106
mp 8818 3119 3119
intro 14108
intro 14109
mp 14016 3119 14110
intro 14111
dne 14112
mp 8818 14107 14113
refl 1106
law 14115
subst 14090 5 1 14114 14116
subst 14082 1109 17 14089 14117
mp 14098 3119 3119
intro 14119
intro 14120
mp 14100 3119 14121
intro 14122
dne 14123
subst 8855 1106 17 14118 14124
mp 7384 3119 14125
intro 14126
gen 14127
mp 14019 14081 14128
intro 14129
dne 14130
mp 37 3119 14131
intro 14132
gen 14133
mp 13983 14013 14134
intro 14135
dne 14136
intro 14137
intro 14138
gen 14139
gen 14140
intro 14141
gen 14142
mp 13964 13977 14143
mp 1715 13934 14144
intro 14145
imp 13983 89
= 112 1109
imp 14148 89
imp 8818 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
s 11014
= 7 14155
imp 14156 89
all 14157
imp 14158 89
* 1 14155
+ 14160 5
= 112 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14159 14166
imp 14167 89
imp 14168 89
all 14169
= 263 317
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
imp 315 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
all 14180
spec 894 5 3119
spec 14181 1 14182
spec 892 112 14183
= 127 9857
imp 14185 89
imp 8739 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
spec 14189 1 3119
= 127 297
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 296 14197
imp 14198 89
= 276 317
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 315 14204
imp 14205 89
= 276 336
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 334 14211
imp 14212 89
imp 14206 14213
imp 422 14214
all 14215
all 14216
= 169 429
imp 14218 89
all 14219
imp 14220 89
+ 434 17
= 127 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 14221 14227
imp 14228 89
imp 14229 89
imp 14217 14230
imp 14231 89
imp 14232 89
imp 14199 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
spec 8816 17 3119
= 292 4763
imp 14240 89
all 14241
imp 14242 89
+ 4768 51
= 112 14244
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 14243 14249
imp 14250 89
* 328 127
s 14252
= 327 14253
imp 14254 89
all 14255
imp 14256 89
* 1 14253
+ 14258 325
= 263 14259
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 14257 14264
imp 14265 89
imp 1282 14266
imp 1645 14267
all 14268
all 14269
imp 14270 14169
imp 14271 89
imp 14272 89
imp 14251 14273
imp 14274 89
spec 14236 5 3119
mp 14251 3119 3119
= 7 942
imp 14278 89
all 14279
imp 14280 89
+ 5330 5
= 276 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 14281 14287
imp 14288 89
+ 13774 1
= 14290 5340
imp 14291 89
all 14292
imp 14293 89
+ 5345 13773
= 276 14295
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14294 14300
imp 14301 89
imp 14289 14302
imp 7186 14303
* 328 276
s 14305
= 327 14306
imp 14307 89
all 14308
imp 14309 89
* 1 14306
+ 14311 325
= 716 14312
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 14310 14317
imp 14318 89
imp 1069 14319
imp 4437 14320
all 14321
spec 14322 5 3119
spec 14304 1 14323
= 3253 717
imp 14325 89
all 14326
imp 14327 89
= 509 5
imp 14329 89
all 14330
imp 14331 89
= 426 5
imp 14333 89
all 14334
imp 14335 89
imp 14332 14336
imp 7154 14337
imp 108 5247
imp 6040 14339
all 14340
spec 125 6 3119
spec 14341 276 14342
spec 14338 427 14343
mp 1645 14344 3119
spec 102 276 3119
mp 14328 14345 14346
mp 9687 14324 14347
mp 1282 14348 3119
intro 14349
intro 14350
gen 14351
gen 14352
mp 14270 3119 14353
mp 14168 14354 3119
intro 14355
mp 14272 14277 14356
intro 14357
mp 14275 14276 14358
intro 14359
mp 14238 14239 14360
intro 14361
mp 8818 3119 14362
+ 1650 1
* 1876 17
s 14365
= 14364 14366
imp 14367 89
all 14368
imp 14369 89
* 1 14366
+ 14371 1649
= 112 14372
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
imp 14370 14377
imp 14378 89
= 388 14366
imp 14380 89
all 14381
imp 14382 89
+ 14371 127
= 112 14384
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 14383 14389
imp 14390 89
* 3373 112
s 14392
= 349 14393
imp 14394 89
all 14395
imp 14396 89
* 1 14393
+ 14398 263
= 127 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14397 14404
imp 14405 89
= 7 14393
imp 14407 89
all 14408
imp 14409 89
+ 14398 5
= 127 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 14410 14416
imp 14417 89
imp 14418 8855
imp 14406 14419
* 3999 127
s 14421
= 169 14422
imp 14423 89
all 14424
imp 14425 89
* 1 14422
+ 14427 17
= 263 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14426 14433
imp 14434 89
= 7 14422
imp 14436 89
all 14437
imp 14438 89
+ 14427 5
= 263 14440
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 14439 14445
imp 14446 89
imp 14447 104
imp 14435 14448
all 14449
imp 14289 104
imp 5338 14451
all 14452
all 14453
= 716 265
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 262 14459
imp 14460 89
= 716 1155
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 1154 14466
imp 14467 89
imp 14468 104
imp 14461 14469
all 14470
all 14471
all 14472
spec 1168 17 3119
spec 14473 5 14474
spec 14454 387 14475
spec 14450 112 14476
spec 14420 1109 14477
mp 14391 14478 3119
= 349 348
imp 14480 89
all 14481
imp 14482 89
= 3643 427
imp 14484 89
all 14485
imp 14486 89
s 11017
= 7 14488
imp 14489 89
all 14490
imp 14491 89
* 1 14488
+ 14493 5
= 127 14494
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 14492 14499
imp 14500 89
+ 429 1
= 14502 14393
imp 14503 89
all 14504
imp 14505 89
+ 14398 428
= 127 14507
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 14506 14512
imp 14513 89
imp 14501 14514
imp 14487 14515
imp 9687 14267
all 14517
spec 14518 127 3119
spec 14516 1 14519
spec 92 387 3119
mp 14483 14520 14521
mp 14168 14522 3119
mp 14379 14479 14523
mp 14148 14363 14524
intro 14525
mp 14151 14192 14526
intro 14527
mp 14191 3119 14528
intro 14529
gen 14530
mp 14170 14184 14531
intro 14532
dne 14533
intro 14534
mp 1629 3119 3119
intro 14536
intro 14537
mp 1631 3119 14538
intro 14539
dne 14540
mp 1629 14535 14541
intro 14542
mp 1314 3119 3119
intro 14544
intro 14545
mp 1631 3119 14546
intro 14547
dne 14548
mp 1314 14543 14549
intro 14550
mp 1632 3119 3119
intro 14552
intro 14553
mp 1634 3119 14554
intro 14555
dne 14556
mp 1632 14551 14557
intro 14558
mp 304 3119 3119
intro 14560
intro 14561
mp 1634 3119 14562
intro 14563
dne 14564
mp 304 14559 14565
intro 14566
mp 1635 14567 3119
mp 14154 3119 14568
intro 14569
gen 14570
mp 1637 3119 14571
intro 14572
dne 14573
mp 14147 3119 14574
intro 14575
gen 14576
mp 1640 3119 14577
intro 14578
dne 14579
intro 14580
gen 14581
gen 14582
mp 1686 14146 14583
intro 14584
= 5 51
= 17 51
= 388 4763
imp 14588 89
all 14589
imp 14590 89
+ 4768 127
= 112 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14591 14597
imp 14598 89
imp 4776 6090
imp 14599 14600
= 169 4725
imp 14602 89
all 14603
imp 14604 89
+ 4730 17
= 127 14606
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 14605 14611
imp 14612 89
= 7 4725
imp 14614 89
all 14615
imp 14616 89
+ 4730 5
= 127 14618
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 14617 14623
imp 14624 89
imp 14625 104
imp 14613 14626
all 14627
= 276 1155
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 1154 14633
imp 14634 89
imp 14635 104
imp 4691 14636
all 14637
all 14638
all 14639
spec 1168 5 3119
spec 14640 1 14641
spec 1166 0 14642
spec 14628 17 14643
spec 14601 51 14644
mp 1602 14645 3119
mp 304 14646 3119
intro 14647
mp 1602 3119 3119
intro 14649
intro 14650
mp 1604 3119 14651
intro 14652
dne 14653
mp 1602 14648 14654
intro 14655
mp 784 3119 3119
intro 14657
intro 14658
mp 1604 3119 14659
intro 14660
dne 14661
mp 784 14656 14662
intro 14663
mp 1605 3119 3119
intro 14665
intro 14666
mp 1607 3119 14667
intro 14668
dne 14669
mp 1605 14664 14670
intro 14671
mp 1607 3119 14562
intro 14673
dne 14674
mp 304 14672 14675
intro 14676
mp 1608 14677 3119
mp 14587 3119 14678
intro 14679
gen 14680
mp 1610 3119 14681
intro 14682
dne 14683
mp 14586 3119 14684
intro 14685
gen 14686
mp 1613 3119 14687
intro 14688
dne 14689
intro 14690
gen 14691
mp 1617 14585 14692
intro 14693
imp 204 89
spec 1100 1 3119
spec 1099 5 14696
mp 14695 14697 3119
mp 186 3119 14698
intro 14699
dne 14700
intro 14701
gen 14702
gen 14703
mp 1590 14694 14704
intro 14705
imp 781 1504
= 2 17
imp 14708 89
all 14709
imp 14710 89
= 1506 263
imp 708 1564
imp 14713 89
imp 14714 89
imp 14712 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14711 14729
imp 14730 89
imp 14707 14731
imp 14732 89
* 55 51
= 14734 1
+ 0 5
= 14736 5
+ 0 17
= 14738 17
= 14734 5
= 426 0
imp 14741 89
all 14742
imp 14743 89
imp 14744 1504
= 2 112
imp 14746 89
all 14747
imp 14748 89
= 1506 276
imp 1389 1564
imp 14751 89
imp 14752 89
imp 14750 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14749 14767
imp 14768 89
imp 14745 14769
imp 14770 89
imp 14740 14771
imp 1675 14772
imp 796 14773
imp 1710 14774
imp 14739 14775
= 1506 112
= 388 0
imp 14778 89
all 14779
imp 14780 89
imp 14781 1504
= 2 127
imp 14783 89
all 14784
imp 14785 89
= 1506 716
imp 2029 1564
imp 14788 89
imp 14789 89
imp 14787 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
imp 14786 14804
imp 14805 89
imp 14782 14806
imp 14807 89
imp 1557 14808
imp 454 14809
imp 1555 14810
imp 8477 14811
imp 14777 14812
all 14813
+ 0 127
= 14815 127
= 349 0
imp 14817 89
all 14818
imp 14819 89
imp 14820 1504
= 2 263
imp 14822 89
all 14823
imp 14824 89
= 1506 418
imp 551 1564
imp 14827 89
imp 14828 89
imp 14826 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14825 14843
imp 14844 89
imp 14821 14845
imp 14846 89
imp 1557 14847
imp 8818 14848
imp 1555 14849
imp 1531 14850
imp 14816 14851
all 14852
all 14853
= 3643 0
imp 14855 89
all 14856
imp 14857 89
imp 14858 1504
= 2 276
imp 14860 89
all 14861
imp 14862 89
= 1506 287
imp 3677 1564
imp 14865 89
imp 14866 89
imp 14864 14867
imp 14868 89
imp 14869 89
all 14870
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
imp 14863 14881
imp 14882 89
imp 14859 14883
imp 14884 89
imp 1557 14885
imp 454 14886
imp 1555 14887
imp 708 14888
imp 14712 14889
all 14890
all 14891
all 14892
= 1414 0
imp 14894 89
all 14895
imp 14896 89
imp 14897 1419
= 2 716
imp 14899 89
all 14900
imp 14901 89
= 1506 273
imp 1555 1467
imp 14904 89
imp 14905 89
imp 1461 14906
imp 14907 89
imp 14908 89
imp 14903 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14902 14923
imp 14924 89
imp 14898 14925
imp 14926 89
imp 456 14927
imp 454 14928
imp 1555 14929
imp 1389 14930
imp 14750 14931
all 14932
all 14933
all 14934
all 14935
spec 8683 0 8684
spec 14936 51 14937
spec 14893 5 14938
spec 14854 1 14939
spec 14814 51 14940
spec 14776 1 14941
spec 3 5 3119
mp 14737 14942 14943
mp 1307 14944 3119
mp 796 14945 3119
mp 1307 14946 3119
* 237 51
= 14948 1
= 14948 52
refl 14734
law 14951
subst 14950 55 1 12866 14952
subst 14949 52 1 8700 14953
mp 14735 14947 14954
mp 14733 3119 14955
intro 14956
gen 14957
mp 1350 8417 14958
intro 14959
dne 14960
gen 14961
mp 1586 14706 14962
intro 14963
spec 181 276 3119
= 3253 5
imp 14966 89
all 14967
imp 14968 89
= 2603 5
imp 14970 89
all 14971
imp 14972 89
imp 14969 14973
imp 7725 14974
= 3187 17
imp 14976 89
all 14977
imp 14978 89
= 3187 5
imp 14980 89
all 14981
imp 14982 89
imp 108 14983
imp 14979 14984
all 14985
spec 125 427 3119
spec 14986 263 14987
spec 14975 276 14988
mp 1418 14989 3119
mp 1424 14990 13499
mp 8612 14965 14991
intro 14992
dne 14993
intro 14994
mp 1420 3119 14995
+ 418 276
= 14997 287
imp 9172 7500
imp 14999 89
imp 15000 89
imp 2332 15001
imp 15002 89
imp 15003 89
imp 3677 15004
imp 15005 89
imp 15006 89
imp 14998 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
all 15016
imp 15017 89
spec 1485 112 3119
+ 716 263
= 15020 418
= 1414 526
imp 15022 89
all 15023
imp 15024 89
+ 531 716
= 17 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15025 15031
imp 15032 89
imp 15033 89
imp 523 15034
imp 15035 89
imp 15036 89
imp 304 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 11294 89
imp 8739 15046
imp 15047 89
imp 15048 89
imp 1775 15049
imp 15050 89
imp 15051 89
imp 15045 15052
imp 15053 89
imp 15054 89
imp 15021 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
spec 15016 17 3119
= 6925 716
= 3643 1750
imp 15066 89
all 15067
imp 15068 89
+ 1755 276
= 17 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 15069 15075
imp 15076 89
imp 15077 89
imp 1748 15078
imp 15079 89
imp 15080 89
imp 304 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 11286 89
imp 8818 15090
imp 15091 89
imp 15092 89
imp 1389 15093
imp 15094 89
imp 15095 89
imp 15089 15096
imp 15097 89
imp 15098 89
imp 15065 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
spec 15061 5 3119
spec 15102 1 3119
mp 1354 3119 3119
mp 1389 3119 3119
mp 1413 3119 3119
mp 456 13840 3119
intro 15110
mp 459 15109 15111
intro 15112
mp 1967 15108 15113
intro 15114
mp 1970 15107 15115
intro 15116
mp 1973 15106 15117
intro 15118
mp 15104 15105 15119
intro 15120
mp 15063 15064 15121
intro 15122
mp 15018 15019 15123
intro 15124
intro 15125
mp 1488 14996 15126
intro 15127
intro 15128
intro 15129
intro 15130
intro 15131
intro 15132
gen 15133
gen 15134
gen 15135
gen 15136
gen 15137
gen 15138
gen 15139
mp 1503 14964 15140
intro 15141
imp 1641 89
all 15143
imp 15144 89
imp 1351 15145
all 15146
imp 1614 89
all 15148
imp 15149 89
ind 1351
spec 15148 51 3119
mp 796 15152 3119
intro 15153
mp 15150 15151 15154
imp 9702 89
all 15156
imp 15157 89
spec 15156 58 3119
* 348 112
s 15160
+ 15161 1
= 15162 2709
imp 15163 89
all 15164
imp 15165 89
+ 2714 15160
= 17 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15166 15172
imp 15173 89
imp 15174 89
imp 9690 15175
imp 15176 89
imp 15177 89
imp 304 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 1675 15186
spec 1347 5 3119
spec 15187 1 15188
mp 1307 15189 3119
mp 1345 15159 15190
intro 15191
mp 15158 3119 15192
intro 15193
gen 15194
mp 1350 3119 15195
intro 15196
dne 15197
intro 15198
gen 15199
mp 15147 15155 15200
mp 1352 15142 15201
intro 15202
* 348 127
s 15204
+ 15205 1
= 15206 2709
imp 15207 89
all 15208
imp 15209 89
+ 2714 15204
= 17 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15210 15216
imp 15217 89
imp 15218 89
imp 9690 15219
imp 15220 89
imp 15221 89
imp 304 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
* 427 263
s 15231
+ 15232 1
= 15233 3375
imp 15234 89
all 15235
imp 15236 89
+ 3380 15231
= 17 15238
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
imp 15237 15243
imp 15244 89
imp 15245 89
imp 13990 15246
imp 15247 89
imp 15248 89
imp 304 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 13987 4451
all 15258
all 15259
imp 15260 89
imp 15245 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
all 15267
imp 4437 4483
all 15269
all 15270
imp 15271 89
imp 14058 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
* 256 17
spec 1249 256 4520
spec 15280 15281 15282
* 717 276
s 15284
+ 15285 1
= 15286 4001
imp 15287 89
all 15288
imp 15289 89
+ 4006 15284
= 17 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15290 15296
imp 15297 89
imp 15298 89
imp 14046 15299
imp 15300 89
imp 15301 89
imp 304 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
* 681 716
s 15311
+ 15312 1
= 15313 4465
imp 15314 89
all 15315
imp 15316 89
+ 4470 15311
= 17 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15317 15323
imp 15324 89
imp 15325 89
imp 7290 15326
imp 15327 89
imp 15328 89
imp 304 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
= 112 297
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 296 15342
imp 15343 89
= 263 336
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
imp 334 15349
imp 15350 89
imp 14177 15351
imp 4437 15352
all 15353
all 15354
= 112 15291
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 15290 15360
imp 15361 89
imp 15362 89
imp 15355 15363
imp 15364 89
imp 15365 89
imp 15344 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
spec 15335 5 3119
spec 15369 1 3119
= 292 4725
imp 15374 89
all 15375
imp 15376 89
+ 4730 51
= 127 15378
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
imp 15377 15383
imp 15384 89
= 231 427
imp 15386 89
all 15387
imp 15388 89
imp 4742 4777
spec 15259 0 3119
spec 15390 51 15391
spec 235 263 3119
mp 15389 15392 15393
mp 15385 15394 3119
mp 304 3119 15395
= 5 716
imp 15397 89
* 328 263
s 15399
= 327 15400
imp 15401 89
all 15402
imp 15403 89
* 1 15400
+ 15405 325
= 276 15406
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 15404 15411
imp 15412 89
= 7277 681
imp 15414 89
all 15415
imp 15416 89
= 5200 1362
imp 15418 89
all 15419
imp 15420 89
= 7 4804
imp 15422 89
all 15423
imp 15424 89
+ 4809 5
= 716 15426
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 15425 15431
imp 15432 89
= 7 628
imp 15434 89
all 15435
imp 15436 89
+ 633 5
= 263 15438
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
imp 15437 15443
imp 15444 89
imp 15433 15445
imp 15421 15446
imp 1235 4450
imp 4482 15448
all 15449
spec 15450 6 3119
spec 15447 58 15451
= 5200 6
imp 15453 89
all 15454
imp 15455 89
imp 14336 15456
spec 175 6 3119
spec 15457 716 15458
mp 422 15459 3119
mp 15417 15452 15460
= 426 287
imp 15462 89
all 15463
imp 15464 89
= 7 4789
imp 15466 89
all 15467
imp 15468 89
+ 4794 5
= 716 15470
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
imp 15469 15475
imp 15476 89
= 14290 4804
imp 15478 89
all 15479
imp 15480 89
+ 4809 13773
= 716 15482
imp 15483 89
all 15484
imp 15485 89
imp 15486 89
imp 15481 15487
imp 15488 89
imp 15477 15489
imp 15465 15490
* 328 716
s 15492
= 327 15493
imp 15494 89
all 15495
imp 15496 89
* 1 15493
+ 15498 325
= 418 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15497 15504
imp 15505 89
imp 1235 15506
imp 677 15507
all 15508
spec 15509 5 3119
spec 15491 1 15510
mp 422 15511 3119
all 15450
imp 2150 1268
all 15514
all 15515
= 426 1362
imp 15517 89
all 15518
imp 15519 89
imp 1162 15477
imp 15520 15521
imp 15516 15522
* 168 287
s 15524
= 7 15525
imp 15526 89
all 15527
imp 15528 89
* 1 15525
+ 15530 5
= 273 15531
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 15529 15536
imp 15537 89
imp 15538 1235
imp 1820 15539
all 15540
all 15541
imp 4450 1235
imp 4482 15543
imp 15542 15544
all 15545
* 168 273
s 15547
= 7 15548
imp 15549 89
all 15550
imp 15551 89
* 1 15548
+ 15553 5
= 514 15554
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 15552 15559
imp 15560 89
imp 15561 1267
imp 1054 15562
all 15563
all 15564
imp 1069 1267
imp 1275 15566
imp 15565 15567
all 15568
all 15569
* 168 514
s 15571
= 7 15572
imp 15573 89
all 15574
imp 15575 89
* 1 15572
+ 15577 5
= 389 15578
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
imp 15576 15583
imp 15584 89
= 273 1062
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 1060 15590
imp 15591 89
imp 15585 15592
imp 1054 15593
all 15594
all 15595
= 418 1181
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 1179 15601
imp 15602 89
imp 15603 15538
imp 1275 15604
imp 15596 15605
all 15606
all 15607
all 15608
* 168 389
s 15610
= 7 15611
imp 15612 89
all 15613
imp 15614 89
* 1 15611
+ 15616 5
= 289 15617
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
imp 15615 15622
imp 15623 89
imp 15624 1069
imp 1054 15625
all 15626
all 15627
imp 1282 15561
imp 1275 15629
imp 15628 15630
all 15631
all 15632
all 15633
all 15634
= 379 1260
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
imp 1258 15640
imp 15641 89
imp 15642 1069
imp 1054 15643
all 15644
all 15645
= 389 1062
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 1060 15651
imp 15652 89
imp 1282 15653
imp 1275 15654
imp 15646 15655
all 15656
all 15657
all 15658
all 15659
all 15660
spec 1291 263 3119
spec 15661 127 15662
spec 15635 112 15663
spec 15609 17 15664
spec 15570 717 15665
spec 15546 5 15666
spec 15523 1 15667
mp 15513 15668 3119
mp 13987 15669 3119
mp 324 15670 3119
mp 4450 15512 15671
mp 15413 15461 15672
intro 15673
= 25 418
imp 15675 89
all 15676
imp 15677 89
imp 490 89
imp 15679 14336
imp 121 15680
spec 210 5 3119
spec 15681 716 15682
= 426 6
imp 15684 89
all 15685
imp 15686 89
imp 15687 121
spec 827 5 3119
spec 15688 716 15689
mp 13987 15690 3119
mp 15678 15683 15691
mp 15398 15692 3119
mp 422 15674 15693
mp 343 3119 15694
intro 15695
* 6 17
s 15697
+ 15698 1
s 6
* 15700 127
s 15701
= 15699 15702
imp 15703 89
all 15704
imp 15705 89
* 1 15702
+ 15707 15697
= 263 15708
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
imp 15706 15713
imp 15714 89
subst 8026 5 716 3119 8256
+ 1364 1
* 2154 127
s 15718
= 15717 15719
imp 15720 89
all 15721
imp 15722 89
* 1 15719
+ 15724 1363
= 263 15725
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15723 15730
imp 15731 89
= 7 9863
imp 15733 89
all 15734
imp 15735 89
* 1 9863
+ 15737 5
= 127 15738
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 15736 15743
imp 15744 89
= 1414 9863
imp 15746 89
all 15747
imp 15748 89
+ 15737 716
= 127 15750
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
imp 15749 15755
imp 15756 89
= 2603 9890
imp 15758 89
all 15759
imp 15760 89
* 1 9890
+ 15762 418
= 263 15763
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 15761 15768
imp 15769 89
= 7 9890
imp 15771 89
all 15772
imp 15773 89
+ 15762 5
= 263 15775
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 15774 15780
imp 15781 89
imp 15782 13582
imp 15770 15783
= 169 9917
imp 15785 89
all 15786
imp 15787 89
* 1 9917
+ 15789 17
= 276 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15788 15795
imp 15796 89
= 7 9917
imp 15798 89
all 15799
imp 15800 89
+ 15789 5
= 276 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 15801 15807
imp 15808 89
imp 15809 104
imp 15797 15810
all 15811
imp 15477 104
imp 4802 15813
all 15814
all 15815
= 418 265
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 262 15821
imp 15822 89
= 418 1155
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 1154 15828
imp 15829 89
imp 15830 104
imp 15823 15831
all 15832
all 15833
all 15834
spec 1168 112 3119
spec 15835 17 15836
spec 15816 716 15837
spec 15812 276 15838
spec 15784 1 15839
* 681 263
s 15841
= 1414 15842
imp 15843 89
all 15844
imp 15845 89
* 1 15842
+ 15847 716
= 276 15848
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 15846 15853
imp 15854 89
* 1362 276
s 15856
= 7 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 5
= 716 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
imp 15870 15782
imp 5781 15871
spec 15450 716 3119
spec 15872 276 15873
mp 5777 15874 5816
mp 15855 15875 3119
mp 15757 15840 15876
= 169 983
imp 15878 89
all 15879
imp 15880 89
* 1 983
+ 15882 17
= 263 15883
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
imp 15881 15888
imp 15889 89
subst 15890 5 716 3119 3119
mp 15745 15877 15891
subst 15732 276 1 15892 3119
subst 15715 716 5 15716 15893
mp 343 3119 15894
intro 15895
mp 15398 15696 15896
intro 15897
dne 15898
intro 15899
intro 15900
gen 15901
gen 15902
mp 13990 3119 15903
mp 15245 15904 3119
intro 15905
mp 15248 15396 15906
intro 15907
mp 15251 15373 15908
intro 15909
mp 15371 15372 15910
intro 15911
intro 15912
mp 15260 3119 3119
intro 15914
intro 15915
mp 15262 3119 15916
intro 15917
dne 15918
mp 15260 15913 15919
intro 15920
mp 15245 3119 3119
intro 15922
intro 15923
mp 15262 3119 15924
intro 15925
dne 15926
mp 15245 15921 15927
intro 15928
mp 15263 15929 3119
mp 15337 3119 15930
intro 15931
gen 15932
mp 15265 3119 15933
intro 15934
dne 15935
mp 15310 3119 15936
intro 15937
gen 15938
mp 15268 15283 15939
intro 15940
dne 15941
intro 15942
mp 1216 3119 3119
intro 15944
intro 15945
mp 1297 3119 15946
intro 15947
dne 15948
mp 1216 15943 15949
intro 15950
mp 1295 3119 3119
intro 15952
intro 15953
mp 1297 3119 15954
intro 15955
dne 15956
mp 1295 15951 15957
intro 15958
mp 1298 3119 3119
intro 15960
intro 15961
mp 1300 3119 15962
intro 15963
dne 15964
mp 1298 15959 15965
intro 15966
mp 1300 3119 14562
intro 15968
dne 15969
mp 304 15967 15970
intro 15971
mp 1301 15972 3119
mp 15257 3119 15973
intro 15974
gen 15975
mp 1303 3119 15976
intro 15977
dne 15978
mp 15230 3119 15979
intro 15980
gen 15981
mp 1306 3119 15982
intro 15983
dne 15984
intro 15985
gen 15986
gen 15987
mp 1348 15203 15988
intro 15989
= 7 4834
imp 15991 89
all 15992
imp 15993 89
+ 4839 5
= 418 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15994 16000
imp 16001 89
imp 16002 89
all 16003
imp 1267 89
all 16005
imp 16006 89
= 273 317
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
imp 315 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
all 16017
spec 894 276 3119
spec 16018 263 16019
spec 16007 5 16020
* 387 418
s 16022
= 7 16023
imp 16024 89
all 16025
imp 16026 89
* 1 16023
+ 16028 5
= 287 16029
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
imp 16027 16034
imp 16035 89
* 387 276
s 16037
= 169 16038
imp 16039 89
all 16040
imp 16041 89
* 1 16038
+ 16043 17
= 716 16044
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
imp 16042 16049
imp 16050 89
= 7 16038
imp 16052 89
all 16053
imp 16054 89
+ 16043 5
= 716 16056
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
imp 16055 16061
imp 16062 89
imp 16063 104
imp 16051 16064
* 348 716
s 16066
= 169 16067
imp 16068 89
all 16069
imp 16070 89
* 1 16067
+ 16072 17
= 418 16073
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
imp 16071 16078
imp 16079 89
= 7 16067
imp 16081 89
all 16082
imp 16083 89
+ 16072 5
= 418 16085
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 16084 16090
imp 16091 89
imp 16092 104
imp 16080 16093
all 16094
* 256 418
s 16096
= 169 16097
imp 16098 89
all 16099
imp 16100 89
* 1 16097
+ 16102 17
= 287 16103
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
imp 16101 16108
imp 16109 89
= 7 16097
imp 16111 89
all 16112
imp 16113 89
+ 16102 5
= 287 16115
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 16114 16120
imp 16121 89
imp 16122 104
imp 16110 16123
all 16124
all 16125
= 273 265
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
imp 262 16131
imp 16132 89
= 273 1155
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
imp 1154 16138
imp 16139 89
imp 16140 104
imp 16133 16141
all 16142
all 16143
all 16144
spec 1168 263 3119
spec 16145 127 16146
spec 16126 17 16147
spec 16095 1 16148
spec 16065 5 16149
imp 16036 16063
imp 1814 16151
imp 1220 15539
all 16153
spec 16154 17 3119
spec 16152 1 16155
mp 2144 16156 3119
mp 16002 16157 3119
mp 14289 16150 16158
mp 5338 16159 3119
subst 16036 1 5 16160 3119
mp 4847 3119 16161
intro 16162
gen 16163
mp 16004 16021 16164
intro 16165
dne 16166
intro 16167
intro 16168
intro 16169
gen 16170
gen 16171
gen 16172
gen 16173
gen 16174
gen 16175
gen 16176
mp 1292 15990 16177
intro 16178
imp 922 843
imp 804 16180
all 16181
+ 263 17
+ 16183 1
= 16184 5
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16182 16189
imp 16190 89
imp 16191 89
imp 804 16192
imp 16193 89
imp 16194 89
all 16195
+ 2004 1
= 16197 5
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 846 16202
imp 16203 89
imp 16204 89
imp 804 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
spec 856 113 3119
spec 16210 5 16211
imp 1267 324
imp 1645 16213
all 16214
all 16215
imp 16216 89
imp 1698 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 1235 1188
imp 1220 16226
all 16227
all 16228
imp 16229 89
all 16230
= 2302 5
imp 16232 89
all 16233
imp 16234 89
imp 7401 843
imp 804 16236
all 16237
= 282 5
imp 16239 89
all 16240
imp 16241 89
imp 1267 1188
imp 1645 16243
all 16244
all 16245
imp 16246 89
all 16247
imp 16248 89
imp 16242 16249
imp 16238 16250
imp 804 16251
imp 15538 1188
imp 1054 16253
all 16254
all 16255
imp 16256 89
all 16257
imp 16258 89
imp 14969 16259
imp 846 16260
imp 804 16261
all 16262
= 514 1062
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
imp 1060 16268
imp 16269 89
imp 16270 1188
imp 1054 16271
all 16272
all 16273
imp 16274 89
all 16275
imp 16276 89
imp 14332 16277
imp 846 16278
imp 804 16279
all 16280
all 16281
spec 1201 127 3119
spec 16282 112 16283
spec 16263 17 16284
spec 16252 1 16285
mp 804 16286 3119
mp 16182 16287 3119
= 2302 16183
imp 16289 89
all 16290
imp 16291 89
= 282 2004
imp 16293 89
all 16294
imp 16295 89
imp 16201 16242
imp 16296 16297
= 3253 17
imp 16299 89
all 16300
imp 16301 89
imp 108 14969
imp 16302 16303
all 16304
spec 125 127 3119
spec 16305 11172 16306
spec 16298 1 16307
= 11172 11172
spec 16290 5 3119
refl 11172
law 16311
mp 16309 16310 16312
intro 16313
mp 16292 16308 16314
mp 16188 16315 3119
mp 16235 16288 16316
imp 15538 324
imp 422 16318
all 16319
all 16320
imp 16321 89
imp 3577 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
= 388 15161
imp 16331 89
all 16332
imp 16333 89
* 1 15161
+ 16335 127
= 5 16336
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 16334 16341
imp 16342 89
= 127 4443
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 4441 16348
imp 16349 89
= 112 4443
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
imp 4441 16355
imp 16356 89
imp 16350 16357
imp 1645 16358
all 16359
all 16360
imp 16361 89
imp 16343 16362
imp 16363 89
imp 16364 89
all 16365
imp 7401 974
imp 804 16367
all 16368
= 8 276
imp 16370 89
all 16371
imp 16372 89
imp 16373 1040
imp 804 16374
all 16375
* 427 127
s 16377
= 169 16378
imp 16379 89
all 16380
imp 16381 89
* 1 16378
+ 16383 17
= 5 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16382 16389
imp 16390 89
= 263 1062
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 1060 16396
imp 16397 89
imp 16398 1076
imp 422 16399
all 16400
all 16401
imp 16402 89
imp 16391 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 839 16408
imp 16376 16409
imp 1036 16410
imp 839 926
imp 804 16412
all 16413
= 5 5331
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 5329 16419
imp 16420 89
= 276 1228
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
imp 1226 16426
imp 16427 89
= 112 1228
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 1226 16433
imp 16434 89
imp 16428 16435
imp 1054 16436
all 16437
all 16438
imp 16439 89
imp 16421 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 922 16445
imp 16414 16446
imp 918 16447
all 16448
spec 1092 1 3119
spec 1091 5 16450
spec 16449 112 16451
spec 16411 17 16452
mp 800 16453 3119
mp 16369 16454 3119
= 16197 17
imp 16456 89
all 16457
imp 16458 89
= 113 2004
imp 16460 89
all 16461
imp 16462 89
= 128 7566
imp 16464 89
all 16465
imp 16466 89
+ 7566 1
= 16468 5
imp 16469 89
all 16470
imp 16471 89
imp 16472 1173
imp 16467 16473
= 2302 17
imp 16475 89
all 16476
imp 16477 89
imp 108 16235
imp 16478 16479
all 16480
spec 125 17 3119
spec 16481 16183 16482
spec 16474 5 16483
+ 17 263
= 16485 16183
spec 16461 263 3119
+ 1 112
= 113 16488
spec 15 17 3119
spec 16489 263 16490
mp 16486 16487 16491
intro 16492
mp 16463 16484 16493
mp 16459 16494 3119
mp 117 16455 16495
= 3643 719
imp 16497 89
all 16498
imp 16499 89
+ 724 276
= 17 16501
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
imp 16500 16506
imp 16507 89
imp 15561 324
imp 712 16509
all 16510
all 16511
imp 16512 89
imp 16508 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
spec 16519 1 3119
imp 1267 16357
imp 1645 16523
all 16524
all 16525
imp 16526 89
imp 16343 16527
imp 16528 89
spec 16325 17 3119
mp 16343 3119 3119
= 263 15470
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 15469 16536
imp 16537 89
= 127 15470
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 15469 16543
imp 16544 89
imp 16538 16545
imp 7154 16546
= 263 1228
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
imp 1226 16552
imp 16553 89
imp 16428 16554
imp 712 16555
all 16556
spec 16557 5 3119
spec 16547 1 16558
mp 1645 16559 3119
* 256 287
s 16561
= 7 16562
imp 16563 89
all 16564
imp 16565 89
* 1 16562
+ 16567 5
= 273 16568
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 16566 16573
imp 16574 89
imp 16575 16538
imp 7154 16576
imp 15561 16428
imp 712 16578
all 16579
spec 16580 5 3119
spec 16577 1 16581
mp 1645 16582 3119
mp 1267 16583 3119
mp 16350 16560 16584
intro 16585
intro 16586
gen 16587
gen 16588
mp 16526 16531 16589
intro 16590
mp 16529 16530 16591
intro 16592
mp 16327 16522 16593
intro 16594
intro 16595
mp 16361 3119 3119
intro 16597
intro 16598
mp 16363 3119 16599
intro 16600
dne 16601
mp 16361 16596 16602
intro 16603
intro 16531
intro 16605
mp 16363 3119 16606
intro 16607
dne 16608
mp 16343 16604 16609
intro 16610
mp 16364 16611 3119
mp 16521 3119 16612
intro 16613
gen 16614
mp 16366 16496 16615
intro 16616
dne 16617
mp 16330 3119 16618
intro 16619
gen 16620
mp 16231 16317 16621
intro 16622
dne 16623
intro 16624
mp 16188 3119 3119
intro 16626
intro 16627
mp 16190 3119 16628
intro 16629
dne 16630
mp 16188 16625 16631
intro 16632
mp 16182 3119 3119
intro 16634
intro 16635
mp 16190 3119 16636
intro 16637
dne 16638
mp 16182 16633 16639
intro 16640
mp 16191 3119 3119
intro 16642
intro 16643
mp 16193 3119 16644
intro 16645
dne 16646
mp 16191 16641 16647
intro 16648
mp 804 3119 3119
intro 16650
intro 16651
mp 16193 3119 16652
intro 16653
dne 16654
mp 804 16649 16655
intro 16656
mp 16194 16657 3119
mp 16225 3119 16658
intro 16659
gen 16660
mp 16196 16212 16661
intro 16662
dne 16663
gen 16664
gen 16665
gen 16666
gen 16667
mp 1252 16179 16668
intro 16669
= 169 127
imp 16671 89
all 16672
imp 16673 89
imp 1235 16357
imp 16674 16675
all 16676
all 16677
imp 16678 89
all 16679
imp 16680 89
imp 839 16681
all 16682
spec 16682 5 3119
spec 92 5 3119
mp 8426 16684 16685
intro 16686
= 169 387
imp 16688 89
all 16689
imp 16690 89
imp 16691 16675
all 16692
all 16693
imp 16694 89
all 16695
imp 16696 89
imp 981 16697
imp 16682 16698
all 16699
imp 781 1189
all 16701
all 16702
imp 16703 89
all 16704
imp 16705 89
imp 14711 16706
ind 16682
= 0 317
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
imp 315 16713
imp 16714 89
imp 4450 16715
imp 781 16716
all 16717
all 16718
spec 16704 0 3119
spec 181 5 3119
imp 97 14336
imp 14744 16722
spec 14341 0 14342
spec 16723 5 16724
mp 781 16725 3119
spec 97 5 3119
mp 14711 16726 16727
mp 8421 16721 16728
intro 16729
dne 16730
intro 16731
intro 16732
gen 16733
gen 16734
mp 16719 16720 16735
intro 16736
intro 16737
mp 16707 16708 16738
mp 839 3119 3119
= 169 348
imp 16741 89
all 16742
imp 16743 89
imp 1267 1076
imp 16744 16745
all 16746
all 16747
imp 16748 89
all 16749
imp 16750 89
imp 15477 89
all 16752
imp 1235 89
all 16754
imp 16755 89
= 287 317
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 315 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
all 16766
spec 894 263 3119
spec 16767 127 16768
spec 16756 5 16769
imp 15538 16435
imp 1311 16771
all 16772
all 16773
imp 16774 89
all 16775
imp 16776 89
= 5 4885
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 4883 16782
imp 16783 89
imp 16554 16435
imp 1220 16785
all 16786
all 16787
imp 16788 89
imp 16784 16789
imp 16790 89
imp 16791 89
all 16792
= 231 263
imp 16794 89
all 16795
imp 16796 89
= 59 276
imp 16798 89
all 16799
imp 16800 89
imp 7401 16801
imp 804 16802
all 16803
= 5 5005
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
imp 5003 16809
imp 16810 89
= 276 1260
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
imp 1258 16816
imp 16817 89
= 112 1260
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
imp 1258 16823
imp 16824 89
imp 16818 16825
imp 1645 16826
all 16827
all 16828
imp 16829 89
imp 16811 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 7401 16835
imp 16804 16836
imp 16797 16837
= 231 276
imp 16839 89
all 16840
imp 16841 89
= 59 716
imp 16843 89
all 16844
imp 16845 89
imp 839 16846
imp 804 16847
all 16848
= 5 4840
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
imp 4838 16854
imp 16855 89
= 716 15531
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
imp 15529 16861
imp 16862 89
= 112 15531
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 15529 16868
imp 16869 89
imp 16863 16870
imp 1054 16871
all 16872
all 16873
imp 16874 89
imp 16856 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16373 16880
imp 16849 16881
imp 16842 16882
all 16883
= 418 1062
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
imp 1060 16889
imp 16890 89
imp 16891 1076
imp 1054 16892
all 16893
all 16894
imp 16895 89
imp 1050 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 839 16901
imp 1043 16902
imp 1036 16903
all 16904
all 16905
spec 1092 5 3119
spec 16906 112 16907
spec 16884 17 16908
spec 16838 1 16909
mp 918 16910 3119
= 8 716
imp 16912 89
all 16913
imp 16914 89
imp 16915 16801
imp 804 16916
spec 16917 1 3119
mp 804 16918 3119
imp 16235 108
imp 6561 16920
spec 125 1 3119
spec 124 112 16922
spec 16921 263 16923
mp 922 16924 3119
mp 6122 16925 3119
mp 16373 16919 16926
intro 16927
intro 16928
gen 16929
mp 929 16911 16930
imp 14332 108
imp 15678 16932
spec 124 276 16922
spec 16933 112 16934
imp 5177 5315
= 8 287
imp 16937 89
all 16938
imp 16939 89
imp 1267 16940
all 16941
= 8 273
imp 16943 89
all 16944
imp 16945 89
imp 16014 16946
all 16947
all 16948
spec 1097 276 3119
spec 16949 263 16950
spec 16942 17 16951
spec 16936 1 16952
mp 15477 16953 3119
mp 16915 16935 16954
mp 3257 16955 3119
mp 922 16931 16956
imp 15561 16825
imp 9687 16958
all 16959
all 16960
imp 16961 89
all 16962
imp 16963 89
spec 16962 1 3119
= 5 263
imp 16966 89
= 426 716
imp 16968 89
all 16969
imp 16970 89
= 276 16115
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
imp 16114 16976
imp 16977 89
= 127 16115
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
imp 16114 16983
imp 16984 89
imp 16978 16985
imp 16971 16986
= 263 15531
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 15529 16992
imp 16993 89
imp 16863 16994
imp 422 16995
all 16996
spec 16997 5 3119
spec 16987 1 16998
mp 1220 16999 3119
* 256 273
s 17001
= 7 17002
imp 17003 89
all 17004
imp 17005 89
* 1 17002
+ 17007 5
= 514 17008
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 17006 17013
imp 17014 89
imp 17015 16978
imp 16971 17016
imp 15585 16863
imp 422 17018
all 17019
spec 17020 5 3119
spec 17017 1 17021
mp 1220 17022 3119
mp 15538 17023 3119
mp 16554 17000 17024
intro 17025
spec 15681 263 15682
spec 15688 263 15689
mp 1311 17028 3119
mp 6663 17027 17029
mp 16967 17030 3119
mp 1220 17026 17031
mp 16435 3119 17032
intro 17033
* 6 418
s 17035
= 169 17036
imp 17037 89
all 17038
imp 17039 89
* 1 17036
+ 17041 17
= 127 17042
imp 17043 89
all 17044
imp 17045 89
imp 17046 89
imp 17040 17047
imp 17048 89
subst 8026 5 263 3119 8256
* 427 287
s 17051
= 7 17052
imp 17053 89
all 17054
imp 17055 89
* 1 17052
+ 17057 5
= 273 17058
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
imp 17056 17063
imp 17064 89
* 717 418
s 17066
= 7 17067
imp 17068 89
all 17069
imp 17070 89
* 1 17067
+ 17072 5
= 127 17073
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
imp 17071 17078
imp 17079 89
= 388 17052
imp 17081 89
all 17082
imp 17083 89
+ 17057 127
= 273 17085
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
imp 17084 17090
imp 17091 89
* 717 273
s 17093
= 349 17094
imp 17095 89
all 17096
imp 17097 89
* 1 17094
+ 17099 263
= 514 17100
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17098 17105
imp 17106 89
= 7 17094
imp 17108 89
all 17109
imp 17110 89
+ 17099 5
= 514 17112
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17111 17117
imp 17118 89
imp 17119 8855
imp 17107 17120
* 681 514
s 17122
= 169 17123
imp 17124 89
all 17125
imp 17126 89
* 1 17123
+ 17128 17
= 389 17129
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
imp 17127 17134
imp 17135 89
= 7 17123
imp 17137 89
all 17138
imp 17139 89
+ 17128 5
= 389 17141
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
imp 17140 17146
imp 17147 89
imp 17148 104
imp 17136 17149
all 17150
* 256 389
s 17152
= 169 17153
imp 17154 89
all 17155
imp 17156 89
* 1 17153
+ 17158 17
= 289 17159
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
imp 17157 17164
imp 17165 89
= 7 17153
imp 17167 89
all 17168
imp 17169 89
+ 17158 5
= 289 17171
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
imp 17170 17176
imp 17177 89
imp 17178 104
imp 17166 17179
all 17180
all 17181
= 379 265
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
imp 262 17187
imp 17188 89
= 379 1155
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
imp 1154 17194
imp 17195 89
imp 17196 104
imp 17189 17197
all 17198
all 17199
all 17200
spec 1168 287 3119
spec 17201 418 17202
spec 17182 263 17203
spec 17151 112 17204
spec 17121 1 17205
mp 17092 17206 3119
mp 17065 17207 3119
subst 17080 112 1 17208 3119
intro 17209
* 6 273
s 17211
= 169 17212
imp 17213 89
all 17214
imp 17215 89
* 1 17212
+ 17217 17
= 514 17218
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
imp 17216 17223
imp 17224 89
subst 13622 263 5 17050 13683
subst 17225 5 263 17226 3119
mp 17065 17210 17227
subst 17049 263 5 17050 17228
mp 16435 3119 17229
intro 17230
mp 16967 17034 17231
intro 17232
dne 17233
intro 17234
intro 17235
gen 17236
gen 17237
mp 16774 16965 17238
intro 17239
intro 17240
mp 16788 3119 3119
intro 17242
intro 17243
mp 16790 3119 17244
intro 17245
dne 17246
mp 16788 17241 17247
intro 17248
mp 16784 3119 3119
intro 17250
intro 17251
mp 16790 3119 17252
intro 17253
dne 17254
mp 16784 17249 17255
intro 17256
mp 16791 17257 3119
mp 16964 3119 17258
intro 17259
gen 17260
mp 16793 16957 17261
intro 17262
dne 17263
mp 16777 3119 17264
intro 17265
gen 17266
mp 16753 16770 17267
intro 17268
dne 17269
mp 16751 3119 17270
intro 17271
gen 17272
mp 16680 16740 17273
intro 17274
dne 17275
intro 17276
= 25 168
imp 17278 89
all 17279
imp 17280 89
imp 186 108
imp 17281 17282
spec 124 193 16922
spec 17283 17 17284
spec 102 1 3119
mp 102 17285 17286
mp 981 17287 3119
mp 839 17277 17288
intro 17289
intro 17290
gen 17291
mp 16700 16739 17292
mp 16683 16687 17293
intro 17294
intro 17295
intro 17296
gen 17297
gen 17298
gen 17299
gen 17300
mp 1202 16670 17301
intro 17302
+ 1013 5
= 17304 263
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
imp 1154 17309
imp 17310 89
+ 1013 17
= 17312 263
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
imp 262 17317
imp 17318 89
* 4879 1
+ 17320 112
= 17321 276
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 5121 17326
imp 17327 89
+ 17320 5
= 17329 276
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
imp 5181 17334
imp 17335 89
imp 17336 490
imp 17328 17337
* 4999 1
+ 17339 17
= 17340 716
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
imp 5003 17345
imp 17346 89
= 7 4999
imp 17348 89
all 17349
imp 17350 89
+ 17339 5
= 17352 716
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 17351 17357
imp 17358 89
imp 17359 104
imp 17347 17360
all 17361
= 1125 418
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
imp 1124 17367
imp 17368 89
= 863 418
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 861 17374
imp 17375 89
imp 17376 104
imp 17369 17377
all 17378
all 17379
spec 1144 127 3119
spec 17380 310 17381
spec 17362 5 17382
spec 17338 1 17383
imp 5189 17336
* 1056 1
+ 17386 5
= 17387 716
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
imp 1060 17392
imp 17393 89
imp 1069 17394
all 17395
= 418 317
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 315 17401
imp 17402 89
= 877 418
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 315 17408
imp 17409 89
imp 17403 17410
all 17411
all 17412
spec 1149 127 3119
spec 17413 112 17414
spec 17396 17 17415
spec 17385 5 17416
mp 272 17417 3119
mp 17319 17384 17418
spec 17385 1 17416
mp 1162 17420 3119
mp 17311 17419 17421
intro 17422
intro 17423
gen 17424
gen 17425
gen 17426
gen 17427
gen 17428
mp 1169 17303 17429
intro 17430
mp 315 3119 3119
intro 17432
intro 17433
mp 323 3119 17434
intro 17435
dne 17436
mp 315 3119 17437
mp 321 3119 3119
intro 17439
intro 17440
mp 323 3119 17441
intro 17442
dne 17443
spec 17314 1 3119
* 258 5
+ 17446 17
= 17447 1
subst 13687 127 317 3119 13826
= 17447 42
= 1013 264
spec 66 311 3119
spec 17451 1 17452
refl 877
law 17454
subst 17450 876 316 17453 17455
subst 17448 317 127 17449 17456
mp 878 17445 17457
intro 17458
mp 17316 3119 17459
intro 17460
gen 17461
mp 320 17444 17462
intro 17463
dne 17464
mp 881 17438 17465
intro 17466
intro 17467
gen 17468
gen 17469
gen 17470
gen 17471
mp 1150 17431 17472
intro 17473
imp 1111 89
all 17475
+ 1106 17
= 1107 17477
= 13802 16488
imp 17479 8743
spec 13810 17 13811
spec 17480 1106 17481
+ 11014 127
= 17483 1
+ 9857 112
+ 11014 112
= 17485 17486
imp 839 490
imp 121 17488
spec 214 5 3119
spec 17489 1 17490
= 426 348
imp 17492 89
all 17493
imp 17494 89
+ 1649 112
= 17496 276
+ 9857 127
= 17498 276
imp 17499 204
imp 17497 17500
imp 6923 17501
+ 428 127
= 17503 716
+ 11406 263
= 17505 716
imp 17506 204
imp 17504 17507
imp 7051 17508
all 17509
= 3643 681
imp 17511 89
all 17512
imp 17513 89
+ 718 263
= 17515 418
+ 11255 17
= 17517 418
imp 17518 204
imp 17516 17519
imp 17514 17520
all 17521
all 17522
+ 682 112
= 17524 287
* 681 1
+ 17526 17
= 17527 287
imp 17528 204
imp 17525 17529
imp 7922 17530
all 17531
all 17532
all 17533
= 1107 273
= 1110 273
imp 17536 204
imp 17535 17537
imp 1105 17538
all 17539
all 17540
all 17541
all 17542
spec 1119 263 3119
spec 17543 127 17544
spec 17534 17 17545
spec 17523 112 17546
spec 17510 1 17547
spec 17502 5 17548
mp 17495 17549 3119
mp 1111 17550 3119
mp 1108 17551 3119
mp 108 17491 17552
= 17483 276
= 17485 276
imp 17555 839
imp 17554 17556
imp 7564 17557
+ 428 263
= 17559 716
+ 11406 127
= 17561 716
imp 17562 204
imp 17560 17563
imp 7690 17564
all 17565
+ 718 276
= 17567 418
imp 17568 17519
imp 7819 17569
all 17570
all 17571
spec 17534 112 17545
spec 17572 17 17573
spec 17566 5 17574
spec 17558 1 17575
mp 1105 17576 3119
mp 1108 17577 3119
mp 1111 17578 3119
mp 204 17553 17579
subst 8026 5 1 17580 8256
subst 5366 1 5 17581 5368
refl 17477
law 17583
subst 17487 5 1 17582 17584
= 1 17496
refl 1110
law 17587
subst 17586 1110 263 3119 17588
subst 13671 1110 17477 17585 17589
subst 17484 263 17477 17590 3119
mp 17478 17482 17591
mp 7384 3119 17592
intro 17593
gen 17594
mp 17476 3119 17595
intro 17596
dne 17597
mp 37 3119 17598
intro 17599
gen 17600
mp 1128 3119 17601
intro 17602
dne 17603
intro 17604
mp 1136 3119 3119
intro 17606
intro 17607
mp 1138 3119 17608
intro 17609
dne 17610
mp 1136 17605 17611
intro 17612
mp 861 3119 3119
intro 17614
intro 17615
mp 1138 3119 17616
intro 17617
dne 17618
mp 861 17613 17619
intro 17620
mp 1139 17621 3119
intro 17622
mp 1129 3119 3119
intro 17624
intro 17625
mp 1131 3119 17626
intro 17627
dne 17628
mp 1129 17623 17629
intro 17630
mp 1124 3119 3119
intro 17632
intro 17633
mp 1131 3119 17634
intro 17635
dne 17636
mp 1124 17631 17637
intro 17638
mp 1132 17639 3119
intro 17640
intro 17641
gen 17642
gen 17643
gen 17644
gen 17645
mp 1145 17474 17646
intro 17647
s 17483
+ 17649 1
= 17650 17483
imp 17651 89
all 17652
imp 17653 89
spec 181 1107 3119
+ 17496 1
= 17656 17483
imp 17657 89
all 17658
imp 17659 89
= 17650 17496
imp 17661 89
all 17662
imp 17663 89
+ 11017 263
s 17665
+ 17666 1
+ 11013 127
= 17667 17668
imp 17669 89
all 17670
imp 17671 89
+ 17668 1
= 17673 5
imp 17674 89
all 17675
imp 17676 89
= 17667 5
imp 17678 89
all 17679
imp 17680 89
imp 17677 17681
imp 17672 17682
* 717 127
+ 17684 276
s 17685
+ 17686 1
= 17687 17
imp 17688 89
all 17689
imp 17690 89
= 17687 5
imp 17692 89
all 17693
imp 17694 89
imp 108 17695
imp 17691 17696
all 17697
s 1107
spec 125 17699 3119
spec 17698 1110 17700
spec 17683 1107 17701
+ 11014 348
+ 17703 1
= 17704 17496
imp 17705 89
all 17706
imp 17707 89
= 17650 17703
imp 17709 89
all 17710
imp 17711 89
+ 11017 427
= 17667 17713
imp 17714 89
all 17715
imp 17716 89
+ 17713 1
= 17718 5
imp 17719 89
all 17720
imp 17721 89
imp 17722 17681
imp 17717 17723
+ 1106 387
spec 17698 17725 17700
spec 17724 1110 17726
+ 11014 387
+ 17728 1
= 17729 17703
imp 17730 89
all 17731
imp 17732 89
= 17650 17728
imp 17734 89
all 17735
imp 17736 89
+ 11017 348
= 17667 17738
imp 17739 89
all 17740
imp 17741 89
+ 17738 1
= 17743 5
imp 17744 89
all 17745
imp 17746 89
imp 17747 17681
imp 17742 17748
+ 1106 256
spec 17698 17750 17700
spec 17749 17725 17751
= 17699 17750
= 17649 1
imp 17754 17681
spec 110 17699 3119
spec 17755 17750 17756
= 1 17728
addS 1106 112
law 17759
refl 17750
law 17761
subst 17758 17750 17699 17760 17762
mp 17753 17757 17763
mp 17737 17752 17764
+ 11014 1
= 17766 11014
imp 17767 89
all 17768
imp 17769 89
+ 11017 1
= 17771 11017
imp 17772 89
all 17773
imp 17774 89
+ 11017 5
= 17743 17776
imp 17777 89
all 17778
imp 17779 89
imp 7396 17780
imp 17775 17781
+ 17684 1
= 17783 17684
imp 17784 89
all 17785
imp 17786 89
+ 17684 17
+ 17788 1
+ 17684 5
= 17789 17790
imp 17791 89
all 17792
imp 17793 89
imp 108 17794
imp 17787 17795
all 17796
+ 15841 1
= 17798 112
imp 17799 89
all 17800
imp 17801 89
+ 15841 17
+ 17803 1
= 17804 135
imp 17805 89
all 17806
imp 17807 89
imp 108 17808
imp 17802 17809
all 17810
all 17811
spec 144 1106 3119
spec 17812 1106 17813
spec 17797 256 17814
spec 17782 387 17815
spec 92 1106 3119
mp 17770 17816 17817
mp 1105 17818 3119
mp 17733 17765 17819
mp 17712 17727 17820
+ 1649 1
= 17822 17496
imp 17823 89
all 17824
imp 17825 89
= 17704 1649
imp 17827 89
all 17828
imp 17829 89
= 17718 11013
imp 17831 89
all 17832
imp 17833 89
+ 11013 1
= 17835 5
imp 17836 89
all 17837
imp 17838 89
imp 17839 17722
imp 17834 17840
+ 17684 717
+ 17842 1
= 17843 17
imp 17844 89
all 17845
imp 17846 89
= 17843 5
imp 17848 89
all 17849
imp 17850 89
imp 108 17851
imp 17847 17852
all 17853
spec 125 17725 3119
spec 17854 1109 17855
spec 17841 1110 17856
* 348 168
+ 17858 1
= 17859 1649
imp 17860 89
all 17861
imp 17862 89
= 17704 17858
imp 17864 89
all 17865
imp 17866 89
* 427 256
= 17718 17868
imp 17869 89
all 17870
imp 17871 89
+ 17868 1
= 17873 5
imp 17874 89
all 17875
imp 17876 89
imp 17877 17722
imp 17872 17878
* 387 6
spec 17854 17880 17855
spec 17879 1109 17881
= 17725 17880
= 17703 1
imp 17884 17722
spec 110 17725 3119
spec 17885 17880 17886
= 1 17858
mulS 387 5
law 17889
refl 17880
law 17891
subst 17888 17880 17725 17890 17892
mp 17883 17887 17893
mp 17867 17882 17894
= 17873 428
imp 17896 89
all 17897
imp 17898 89
imp 14336 17899
imp 14487 17900
= 1414 717
imp 17902 89
all 17903
imp 17904 89
+ 9860 1
= 17906 718
imp 17907 89
all 17908
imp 17909 89
imp 108 17910
imp 17905 17911
all 17912
+ 5631 1
= 17914 148
imp 17915 89
all 17916
imp 17917 89
imp 108 17918
imp 7118 17919
all 17920
all 17921
spec 157 387 3119
spec 17922 387 17923
spec 17913 6 17924
spec 17901 1 17925
mp 14483 17926 14521
mp 186 17927 3119
mp 17863 17895 17928
mp 17830 17857 17929
= 1110 1110
spec 17824 17 3119
mp 17931 17932 17588
intro 17933
mp 17826 17930 17934
mp 17708 17821 17935
mp 17664 17702 17936
= 1110 1107
= 17496 1
imp 17939 17677
spec 110 1110 3119
spec 17940 1107 17941
= 1 17483
refl 1107
law 17944
subst 17943 1107 263 3119 17945
subst 17939 263 1107 17946 3119
mp 17938 17942 17947
mp 17660 17937 17948
mp 17654 17655 17949
intro 17950
mp 186 17951 14698
intro 17952
dne 17953
intro 17954
intro 17955
intro 17956
gen 17957
gen 17958
gen 17959
gen 17960
gen 17961
gen 17962
mp 1120 17648 17963
intro 17964
imp 5366 89
spec 209 5 5316
imp 847 839
spec 206 5 3119
spec 17968 1 17969
mp 200 17970 3119
mp 204 17967 17971
imp 490 121
spec 110 5 3119
spec 17973 1 17974
subst 5366 1 5 3119 5368
mp 104 17975 17976
mp 108 3119 17977
intro 17978
mp 17966 17972 17979
intro 17980
gen 17981
gen 17982
mp 1101 17965 17983
intro 17984
+ 5 316
= 17986 127
spec 6559 316 3119
* 5 258
+ 17 17989
= 17990 1
= 25 42
spec 15 5 3119
spec 17992 316 17993
subst 17991 317 127 17449 17994
mp 17987 17988 17995
intro 17996
mp 6561 3119 17997
intro 17998
gen 17999
mp 320 17444 18000
intro 18001
dne 18002
intro 18003
gen 18004
gen 18005
gen 18006
gen 18007
mp 1098 17985 18008
intro 18009
* 6 263
s 18011
* 18012 1
* 4879 17
s 18014
= 18013 18015
imp 18016 89
all 18017
imp 18018 89
imp 8227 18019
all 18020
imp 18021 89
all 18022
imp 204 926
imp 804 18024
all 18025
* 6 276
s 18027
* 18028 1
* 4789 17
s 18030
= 18029 18031
imp 18032 89
all 18033
imp 18034 89
imp 981 18035
all 18036
imp 18037 89
all 18038
imp 18039 89
imp 18026 18040
imp 918 18041
spec 998 17 3119
spec 18042 5 18043
mp 1036 18044 3119
mp 1043 18045 3119
= 5 5122
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
imp 5121 18051
imp 18052 89
imp 1235 16435
imp 1220 18054
all 18055
all 18056
imp 18057 89
imp 18053 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
s 17446
* 257 263
+ 18065 17
* 18064 18066
+ 263 18067
= 18068 265
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 262 18073
imp 18074 89
* 4999 112
s 18076
* 4998 716
+ 18078 127
* 18077 18079
+ 716 18080
= 18081 1062
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
imp 1060 18086
imp 18087 89
imp 1069 18088
imp 1054 18089
all 18090
all 18091
imp 18092 89
imp 18075 18093
imp 18094 89
s 876
* 310 127
+ 18097 5
* 18096 18098
+ 127 18099
spec 18061 18100 3119
= 25 257
imp 18102 89
all 18103
imp 18104 89
imp 121 15687
spec 175 5 3119
spec 18106 310 18107
= 128 257
imp 18109 89
all 18110
imp 18111 89
imp 16235 121
imp 5937 18113
= 128 17
imp 18115 89
all 18116
imp 18117 89
imp 108 1173
imp 18118 18119
all 18120
spec 125 5 3119
spec 18121 112 18122
spec 18114 310 18123
mp 6045 18124 3119
+ 4747 1
= 18126 257
imp 18127 89
all 18128
imp 18129 89
= 128 4747
imp 18131 89
all 18132
imp 18133 89
* 51 263
= 2302 18135
imp 18136 89
all 18137
imp 18138 89
+ 18135 1
= 18140 5
imp 18141 89
all 18142
imp 18143 89
imp 18144 16235
imp 18139 18145
= 282 17
imp 18147 89
all 18148
imp 18149 89
imp 108 16242
imp 18150 18151
all 18152
spec 125 112 3119
spec 18153 4724 18154
spec 18146 310 18155
= 112 4724
imp 8855 16235
spec 110 112 3119
spec 18158 4724 18159
= 1 4747
spec 56 112 3119
refl 4724
law 18163
subst 18161 4724 112 18162 18164
mp 18157 18160 18165
mp 18134 18156 18166
= 18140 1106
imp 18168 89
all 18169
imp 18170 89
imp 16235 18171
imp 9722 18172
= 231 348
imp 18174 89
all 18175
imp 18176 89
+ 4762 1
= 18178 1649
imp 18179 89
all 18180
imp 18181 89
imp 108 18182
imp 18177 18183
all 18184
= 18178 148
imp 18186 89
all 18187
imp 18188 89
imp 108 18189
imp 1036 18190
all 18191
all 18192
spec 157 51 3119
spec 18193 168 18194
spec 18185 112 18195
spec 18173 112 18196
mp 9718 18197 9731
spec 92 112 3119
mp 8091 18198 18199
mp 18130 18167 18200
mp 18112 18125 18201
mp 18105 18108 18202
mp 262 3119 18203
* 1 18098
+ 18205 127
* 18206 311
+ 18207 5
= 18100 18208
spec 18070 18206 3119
s 1013
* 18211 18066
+ 263 18212
* 1 18066
+ 18214 263
* 18215 258
+ 18216 17
= 18213 18217
s 17320
* 4878 276
+ 18220 5
* 18219 18221
+ 276 18222
* 1 18221
+ 18224 276
* 18225 4879
+ 18226 5
= 18223 18227
all 18228
s 17339
* 4998 17
+ 18231 5
* 18230 18232
+ 17 18233
* 1 18232
+ 18235 17
* 18236 4999
+ 18237 5
= 18234 18238
all 18239
all 18240
spec 1011 310 3119
spec 18241 127 18242
spec 18229 5 18243
spec 18218 1 18244
mp 18209 18210 18245
intro 18246
mp 18072 18204 18247
intro 18248
mp 18075 3119 18249
= 17386 18080
imp 18251 89
all 18252
imp 18253 89
* 4834 1
= 18255 5
imp 18256 89
all 18257
imp 18258 89
= 5474 4840
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
imp 4838 18264
imp 18265 89
imp 18259 18266
imp 4847 18267
+ 18220 112
* 18015 18269
= 169 16023
imp 18271 89
all 18272
imp 18273 89
+ 16028 17
= 287 18275
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
imp 18274 18280
imp 18281 89
* 16023 1
= 18283 5
imp 18284 89
all 18285
imp 18286 89
+ 287 5
= 18288 18275
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 18274 18293
imp 18294 89
imp 18287 18295
imp 18282 18296
all 18297
= 169 16562
imp 18299 89
all 18300
imp 18301 89
+ 16567 17
= 273 18303
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
imp 18302 18308
imp 18309 89
* 16562 1
= 18311 5
imp 18312 89
all 18313
imp 18314 89
+ 273 5
= 18316 18303
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
imp 18302 18321
imp 18322 89
imp 18315 18323
imp 18310 18324
all 18325
all 18326
= 514 265
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
imp 262 18332
imp 18333 89
+ 514 5
= 18335 265
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
imp 262 18340
imp 18341 89
imp 1017 18342
imp 18334 18343
all 18344
all 18345
all 18346
spec 1031 276 3119
spec 18347 263 18348
spec 18327 5 18349
spec 18298 1 18350
spec 18268 18270 18351
mp 1069 18352 3119
= 17386 18077
imp 18354 89
all 18355
imp 18356 89
* 427 716
s 18358
* 18359 127
s 18360
= 18255 18361
imp 18362 89
all 18363
imp 18364 89
* 18361 5
= 18255 18366
imp 18367 89
all 18368
imp 18369 89
imp 18365 18370
= 18283 17
imp 18372 89
all 18373
imp 18374 89
= 18283 69
imp 18376 89
all 18377
imp 18378 89
imp 18375 18379
all 18380
spec 824 18012 3119
spec 18381 18015 18382
spec 18371 18269 18383
* 6 716
s 18385
* 18386 1
= 18387 18361
imp 18388 89
all 18389
imp 18390 89
imp 2420 18391
spec 18392 5 3119
mp 1054 18393 3119
mp 18357 18384 18394
mp 18254 18353 18395
intro 18396
intro 18397
gen 18398
gen 18399
mp 18092 18250 18400
intro 18401
mp 18095 18101 18402
intro 18403
mp 18063 3119 18404
intro 18405
gen 18406
mp 18023 18046 18407
intro 18408
dne 18409
intro 18410
intro 18411
intro 18412
gen 18413
gen 18414
gen 18415
gen 18416
mp 1093 18010 18417
intro 18418
mp 262 3119 3119
intro 18420
intro 18421
mp 271 3119 18422
intro 18423
dne 18424
mp 262 3119 18425
mp 269 3119 3119
intro 18427
intro 18428
mp 271 3119 18429
intro 18430
dne 18431
+ 276 17
= 18433 5122
imp 18434 89
all 18435
imp 18436 89
= 17320 17
imp 18438 89
all 18439
+ 5004 127
= 1740 18441
imp 18442 89
all 18443
imp 18444 89
* 8 4879
+ 18446 112
= 18433 18447
spec 18443 8 3119
* 18 4999
+ 18450 127
= 16488 18451
* 5 4879
+ 18453 112
subst 4786 276 18454 3119 13618
* 17 4999
+ 18456 127
+ 18457 1
= 18458 18451
* 4999 5
= 1 18460
refl 17320
law 18462
subst 18461 17320 17 3119 18463
subst 7407 17 17320 18464 7409
+ 18457 18460
= 18466 1
* 1 11663
+ 8881 112
+ 11664 18469
+ 5 18470
+ 12192 18471
+ 18468 18472
+ 1 18473
= 1 18451
= 18451 1
+ 11664 8881
+ 5 18477
+ 12192 18478
+ 18468 18479
+ 1 18480
+ 18481 112
+ 11684 8883
+ 17 18483
+ 9562 18484
+ 12900 18485
+ 5 18486
+ 18487 127
= 18488 1
+ 18480 112
+ 1 18490
+ 18486 127
+ 5 18492
= 18493 8
= 18492 1
+ 18479 112
+ 18468 18496
+ 18485 127
+ 12900 18498
+ 12900 1
= 18499 18500
= 18498 1
+ 18478 112
+ 12192 18503
+ 18484 127
+ 9562 18505
+ 9562 1
= 18506 18507
= 18505 1
+ 18477 112
+ 5 18510
+ 18483 127
+ 17 18512
= 18513 25
+ 18483 1
+ 8883 1
+ 11684 18516
= 18515 18517
+ 11821 5
+ 18519 1
+ 11821 8
= 18520 18521
all 18522
spec 23 11664 3119
spec 18523 8881 18524
spec 18518 112 18525
refl 18511
law 18527
subst 18514 18510 18470 18526 18528
+ 18484 1
+ 17 18515
= 18530 18531
+ 112 8
= 159 18533
all 18534
spec 23 5 3119
spec 18535 18477 18536
spec 18532 112 18537
subst 18509 18511 18471 18529 18538
refl 18504
law 18540
subst 18508 18503 18471 18539 18541
+ 18485 1
+ 9562 18530
= 18543 18544
+ 9564 5
+ 18546 1
+ 9564 8
= 18547 18548
all 18549
spec 23 12192 3119
spec 18550 18478 18551
spec 18545 112 18552
subst 18502 18504 18472 18542 18553
refl 18497
law 18555
subst 18501 18496 18472 18554 18556
+ 18486 1
+ 12900 18543
= 18558 18559
+ 12907 5
+ 18561 1
+ 12907 8
= 18562 18563
all 18564
spec 23 18468 3119
spec 18565 18479 18566
spec 18560 112 18567
subst 18495 18497 18473 18557 18568
refl 18491
law 18570
subst 18494 18490 18473 18569 18571
+ 18487 1
+ 5 18558
= 18573 18574
spec 23 1 3119
spec 22 18480 18576
spec 18575 112 18577
subst 18489 18491 18474 18572 18578
= 18451 13802
= 18450 1
+ 11663 263
+ 51 18582
* 13 18583
+ 5 17
+ 11655 276
+ 51 18586
* 18585 18587
= 18588 1
+ 18468 12192
+ 1 18590
+ 18591 18478
+ 12900 9562
+ 5 18593
+ 18594 18484
= 18595 1
+ 18590 18478
+ 1 18597
+ 18593 18484
+ 5 18599
= 18600 8
+ 18593 1
+ 12900 18507
= 18602 18603
spec 18565 12192 18566
spec 18604 18478 18605
refl 18598
law 18607
subst 18601 18597 18480 18606 18608
+ 18594 1
+ 5 18602
= 18610 18611
spec 22 18590 18576
spec 18612 18478 18613
subst 18596 18598 18481 18609 18614
* 1 18583
* 5 18583
+ 18616 18617
* 5 18587
* 17 18587
+ 18619 18620
= 18621 1
+ 18591 18617
+ 18594 18620
= 18624 18610
= 18620 1
* 5 18582
+ 8697 18627
* 17 51
* 17 18586
+ 18629 18630
= 18631 1
+ 5 18627
+ 17 18630
= 18634 25
+ 11655 1
* 17 18636
+ 11684 70
= 18637 18638
spec 12848 11663 12849
spec 18639 263 18640
refl 18633
law 18642
subst 18635 18627 18477 18641 18643
+ 1 18630
= 18631 18645
spec 53 5 3119
refl 18628
law 18648
subst 18646 8697 5 18647 18649
subst 18632 18633 18478 18644 18650
* 17 231
+ 18629 70
= 18652 18653
spec 12848 51 12849
spec 18654 18582 18655
subst 18626 18628 18478 18651 18656
refl 18623
law 18658
subst 18625 18617 18478 18657 18659
+ 1 18620
= 18621 18661
= 18619 1
* 1 18582
+ 52 18664
* 5 18586
+ 8697 18666
= 18667 1
+ 1 18664
+ 5 18666
= 18670 8
* 5 18636
+ 12900 59
= 18672 18673
spec 74 1 3119
spec 73 11663 18675
spec 18674 263 18676
refl 18669
law 18678
subst 18671 18664 18590 18677 18679
+ 1 18666
= 18667 18681
refl 18665
law 18683
subst 18682 52 1 8700 18684
subst 18668 18669 18591 18680 18685
* 5 231
+ 8697 59
= 18687 18688
spec 73 51 18675
spec 18689 18582 18690
subst 18663 18665 18591 18686 18691
refl 18618
law 18693
subst 18662 18616 18591 18692 18694
subst 18622 18623 18592 18660 18695
* 18585 1
+ 59 70
= 18697 18698
spec 80 1 3119
spec 79 5 18700
spec 18699 18583 18701
subst 18589 18618 18592 18696 18702
subst 18589 18592 18481 18615 18703
* 13 4879
* 18585 4999
= 18706 18697
= 4999 1
+ 18582 51
+ 18586 51
= 18710 1
+ 11663 10814
+ 11655 231
+ 51 18636
= 18713 18714
+ 11686 8
+ 11686 1
+ 5 18717
= 18716 18718
all 18719
spec 34 11663 3119
spec 18720 51 18721
spec 18715 263 18722
+ 11663 10843
+ 11655 10709
= 18725 18636
refl 18724
law 18727
subst 18726 10843 10814 10846 18728
+ 18586 1
+ 11655 282
= 18730 18731
+ 11686 5
+ 18733 1
= 18734 18716
all 18735
spec 23 11663 3119
spec 18736 263 18737
spec 18732 51 18738
subst 18711 18724 18712 18729 18739
subst 18711 18712 18583 18723 18740
s 18582
= 1 18710
+ 18582 0
s 18744
+ 18586 0
s 18746
= 18747 193
add0 18582
law 18749
refl 18745
law 18751
subst 18748 18744 18582 18750 18752
addS 18582 0
law 18754
subst 18711 18745 18742 18753 18755
refl 18709
law 18757
subst 18743 18709 18742 18756 18758
= 4999 193
= 4998 1
+ 51 127
* 18762 263
* 10814 276
= 18764 1
+ 263 11663
spec 10844 11663 10845
+ 18135 11663
* 51 276
+ 18769 11655
+ 1 11655
= 18770 18771
spec 56 263 3119
refl 18768
law 18774
subst 18772 18135 263 18773 18775
= 12855 12857
spec 11101 127 11102
spec 18777 263 18778
subst 18765 18768 18766 18776 18779
subst 18765 18766 18582 18767 18780
= 4998 8874
= 348 1
+ 127 51
spec 13309 51 13310
= 1 10843
= 10843 1
s 8533
= 10850 193
add0 127
law 18790
refl 18788
law 18792
subst 18789 8533 127 18791 18793
addS 127 0
law 18795
subst 18787 18788 387 18794 18796
refl 18784
law 18798
subst 18786 18784 387 18797 18799
subst 18783 18784 18762 18785 18800
refl 4878
law 18802
subst 18782 387 18762 18801 18803
subst 18761 18763 18582 18781 18804
refl 4879
law 18806
subst 18760 4878 18582 18805 18807
subst 18708 18742 18709 18759 18808
subst 18708 18709 18583 18741 18809
refl 18705
law 18811
subst 18707 4879 18583 18810 18812
= 18450 5004
spec 17992 1 17993
refl 18446
law 18816
subst 18814 8 13 18815 18817
subst 18581 18705 18584 18813 18818
subst 18581 18584 18481 18704 18819
refl 18447
law 18821
subst 18580 18446 18481 18820 18822
subst 18476 18482 18474 18579 18823
subst 18475 18447 18474 18824 18822
+ 18471 18591
+ 8883 127
+ 11684 18827
+ 17 18828
+ 18829 18594
= 18830 1
+ 12192 18470
+ 18468 18832
+ 1 18833
+ 5 18834
+ 9562 18828
+ 12900 18836
+ 5 18837
+ 17 18838
= 18839 1
+ 5 18833
+ 1 18841
+ 17 18837
+ 5 18843
= 18844 8
= 18843 1
+ 5 18832
+ 18468 18847
+ 17 18836
+ 12900 18849
= 18850 18500
+ 17 18507
+ 9562 25
= 18852 18853
+ 5 113
= 18533 18855
all 18856
spec 34 5 3119
spec 18857 12192 18858
spec 18854 18470 18859
refl 18848
law 18861
subst 18851 18847 18472 18860 18862
+ 17 18500
+ 12900 25
= 18864 18865
spec 18857 18468 18858
spec 18866 18832 18867
subst 18846 18848 18473 18863 18868
refl 18842
law 18870
subst 18845 18841 18473 18869 18871
spec 18857 1 18858
spec 32 18833 18873
subst 18840 18842 18474 18872 18874
+ 18470 18591
+ 5 18876
+ 18828 18594
+ 17 18878
= 18879 25
= 18878 1
+ 12192 18469
+ 18468 18882
+ 1 18883
+ 11664 18884
+ 9562 18827
+ 12900 18886
+ 5 18887
+ 11684 18888
= 18889 1
+ 11664 18883
+ 1 18891
+ 11684 18887
+ 5 18893
= 18894 8
= 18893 1
+ 11664 18882
+ 18468 18897
+ 11684 18886
+ 12900 18899
= 18900 18500
+ 11684 18507
+ 11684 1
+ 9562 18903
= 18902 18904
+ 11821 1
+ 5 18906
= 18521 18907
all 18908
spec 34 11664 3119
spec 18909 12192 18910
spec 18905 18469 18911
refl 18898
law 18913
subst 18901 18897 18832 18912 18914
+ 11684 18500
+ 12900 18903
= 18916 18917
spec 18909 18468 18910
spec 18918 18882 18919
subst 18896 18898 18833 18915 18920
refl 18892
law 18922
subst 18895 18891 18833 18921 18923
+ 11684 8
+ 5 18903
= 18925 18926
spec 18909 1 18910
spec 18927 18883 18928
subst 18890 18892 18834 18924 18929
+ 18469 18591
+ 11664 18931
+ 18827 18594
+ 11684 18933
= 18934 18903
= 18933 1
+ 12192 112
+ 18468 18937
+ 1 18938
+ 8881 18939
+ 9562 127
+ 12900 18941
+ 5 18942
+ 8883 18943
= 18944 1
+ 8881 18938
+ 1 18946
+ 8883 18942
+ 5 18948
= 18949 8
= 18948 1
+ 8881 18937
+ 18468 18952
+ 8883 18941
+ 12900 18954
= 18955 18500
+ 8883 18507
+ 9562 18516
= 18957 18958
+ 11130 8
+ 5 11146
= 18960 18961
all 18962
spec 34 8881 3119
spec 18963 12192 18964
spec 18959 112 18965
refl 18953
law 18967
subst 18956 18952 18882 18966 18968
+ 8883 18500
+ 12900 18516
= 18970 18971
spec 18963 18468 18964
spec 18972 18937 18973
subst 18951 18953 18883 18969 18974
refl 18947
law 18976
subst 18950 18946 18883 18975 18977
+ 8883 8
+ 5 18516
= 18979 18980
spec 18963 1 18964
spec 18981 18938 18982
subst 18945 18947 18884 18978 18983
+ 112 18591
+ 8881 18985
+ 127 18594
+ 8883 18987
= 18988 18516
= 18987 1
+ 112 18590
+ 1 18991
+ 127 18593
+ 5 18993
= 18994 8
= 18993 1
+ 112 12192
+ 18468 18997
+ 127 9562
+ 12900 18999
= 19000 18500
= 128 13802
spec 15 112 3119
spec 19002 12192 19003
refl 18998
law 19005
subst 19001 18997 18937 19004 19006
+ 127 18500
+ 12900 128
= 19008 19009
+ 263 8
+ 5 2302
= 19011 19012
all 19013
spec 34 112 3119
spec 19014 18468 19015
spec 19010 12192 19016
subst 18996 18998 18938 19007 19017
refl 18992
law 19019
subst 18995 18991 18938 19018 19020
+ 5 128
= 11174 19022
spec 19014 1 19015
spec 19023 18590 19024
subst 18990 18992 18939 19021 19025
refl 18986
law 19027
subst 18989 18985 18939 19026 19028
+ 18827 1
+ 8883 128
= 19030 19031
+ 11130 5
+ 19033 1
= 19034 18960
all 19035
spec 23 8881 3119
spec 19036 112 19037
spec 19032 18591 19038
subst 18936 18986 18940 19029 19039
subst 18936 18940 18884 18984 19040
refl 18932
law 19042
subst 18935 18931 18884 19041 19043
+ 18828 1
+ 11684 19030
= 19045 19046
spec 18523 18469 18524
spec 19047 18591 19048
subst 18881 18932 18885 19044 19049
subst 18881 18885 18834 18930 19050
refl 18877
law 19052
subst 18880 18876 18834 19051 19053
+ 18829 1
+ 17 19045
= 19055 19056
spec 18535 18470 18536
spec 19057 18591 19058
subst 18831 18877 18835 19054 19059
subst 18831 18835 18474 18875 19060
+ 18471 17320
+ 18829 18460
= 19063 19055
= 18460 1
* 18583 1
* 18587 5
= 19067 1
* 18582 1
+ 55 19069
* 18586 5
+ 237 19071
= 19072 1
+ 1 19069
+ 5 19071
= 19075 8
= 19071 1
* 11663 1
+ 19078 12200
* 11655 5
+ 19080 9570
= 19081 1
+ 18468 12200
+ 12900 9570
= 19084 18500
refl 19083
law 19086
subst 19085 12200 12192 12205 19087
= 19081 12864
= 19080 1
* 127 12192
* 263 9562
= 19092 1
* 12241 263
* 8881 1
* 5 12200
= 19095 19096
spec 85 127 12197
spec 19097 263 19098
* 12163 263
* 8894 276
= 19101 8874
= 12200 12192
spec 66 127 3119
spec 19103 1 19104
refl 19100
law 19106
subst 19102 12163 12241 19105 19107
= 1 19101
spec 12579 1 12580
spec 12147 263 19110
subst 19109 19100 19091 19111 19107
subst 19093 19100 19094 19108 19112
subst 19093 19094 18468 19099 19113
* 127 12200
* 263 9570
= 19116 12200
refl 19115
law 19118
subst 19117 12200 12192 12205 19119
spec 13074 1 13075
subst 19090 19115 19091 19120 19121
subst 19090 19091 18468 19114 19122
refl 19079
law 19124
subst 19089 19078 18468 19123 19125
subst 19082 19083 18590 19088 19126
* 18586 1
+ 13072 8847
= 19128 19129
* 18733 1
+ 13098 59
= 19131 19132
all 19133
spec 80 11663 3119
spec 19134 263 19135
spec 19130 1 19136
subst 19077 19079 18590 19127 19137
refl 19074
law 19139
subst 19076 19069 18590 19138 19140
+ 1 19071
= 19072 19142
refl 19070
law 19144
subst 19143 55 1 12866 19145
subst 19073 19074 18591 19141 19146
* 18587 1
+ 55 19128
= 19148 19149
spec 11101 18582 11102
spec 19150 1 19151
subst 19068 19070 18591 19147 19152
= 18460 64
subst 19154 4879 18583 18810 18463
subst 19065 19066 18591 19153 19155
refl 19062
law 19157
subst 19064 17320 18591 19156 19158
+ 1 18460
= 18466 19160
= 18457 1
= 18457 13802
= 18456 1
= 18456 70
refl 18453
law 19166
subst 19165 4879 18583 18810 19167
subst 19164 18617 18478 18657 19168
refl 18454
law 19170
subst 19163 18453 18478 19169 19171
subst 19162 18503 18471 18539 19172
+ 18454 17320
refl 19174
law 19175
subst 19161 18454 18471 19173 19176
subst 18467 19062 18826 19159 19177
subst 18467 18826 18474 19061 19178
subst 18467 18474 18447 18825 19179
subst 18459 17320 17 18465 19180
subst 18452 18454 276 18455 19181
mp 18448 18449 19182
intro 19183
mp 18445 3119 19184
intro 19185
gen 19186
mp 18440 3119 19187
intro 19188
dne 19189
mp 18437 3119 19190
intro 19191
gen 19192
mp 268 18432 19193
intro 19194
dne 19195
mp 1022 18426 19196
intro 19197
intro 19198
intro 19199
gen 19200
gen 19201
gen 19202
gen 19203
gen 19204
mp 1032 18419 19205
intro 19206
+ 13503 17
* 1203 19208
+ 112 19209
= 19210 1
* 1 8866
* 112 112
* 17 19213
* 1 19214
+ 17 8866
+ 5 19216
+ 19215 19217
+ 19212 19218
+ 11651 19219
+ 64 19220
* 5 19208
+ 19222 112
* 19223 387
+ 19224 17
= 1 19225
= 19225 1
+ 19215 19216
+ 19212 19228
+ 11651 19229
+ 64 19230
+ 19231 5
* 112 127
* 5 19233
* 127 127
* 112 19235
* 5 19236
+ 112 19233
+ 19237 19238
+ 19234 19239
+ 11697 19240
+ 8864 19241
+ 19242 17
= 19243 1
+ 19230 5
+ 64 19245
+ 19241 17
+ 8864 19247
= 19248 12416
= 19247 1
+ 19229 5
+ 11651 19251
+ 19240 17
+ 11697 19253
= 19254 11726
= 19253 1
+ 19228 5
+ 19212 19257
+ 19239 17
+ 19234 19259
+ 19234 1
= 19260 19261
= 19259 1
+ 19216 5
+ 19215 19264
+ 19238 17
+ 19237 19266
+ 19237 1
= 19267 19268
= 19266 1
+ 5 8866
+ 17 19271
+ 112 25
+ 17 113
= 19273 19274
all 19023
spec 34 17 3119
spec 19276 5 19277
spec 19275 8866 19278
+ 17 12394
+ 19233 17
+ 112 19281
= 19282 113
+ 19233 1
+ 1 19233
= 19284 19285
spec 15 8866 3119
spec 19286 5 19287
refl 19280
law 19289
subst 19283 12394 19271 19288 19290
+ 19238 1
+ 112 19284
= 19292 19293
spec 11176 8866 11177
spec 19294 5 19295
subst 19270 19280 19272 19291 19296
subst 19270 19272 19217 19279 19297
refl 19265
law 19299
subst 19269 19264 19217 19298 19300
+ 19239 1
+ 19237 19292
= 19302 19303
* 263 263
* 127 19305
* 17 19306
+ 19307 5
+ 19308 1
+ 19307 8
= 19309 19310
all 19311
spec 23 19215 3119
spec 19312 19216 19313
spec 19304 5 19314
subst 19263 19265 19218 19301 19315
refl 19258
law 19317
subst 19262 19257 19218 19316 19318
+ 19240 1
+ 19234 19302
= 19320 19321
* 17 11663
+ 19323 5
+ 19324 1
+ 19323 8
= 19325 19326
all 19327
spec 23 19212 3119
spec 19328 19228 19329
spec 19322 5 19330
subst 19256 19258 19219 19319 19331
refl 19252
law 19333
subst 19255 19251 19219 19332 19334
+ 19241 1
+ 11697 19320
= 19336 19337
spec 12102 19229 12103
spec 19338 5 19339
subst 19250 19252 19220 19335 19340
refl 19246
law 19342
subst 19249 19245 19220 19341 19343
+ 19242 1
+ 8864 19336
= 19345 19346
spec 13329 19230 13330
spec 19347 5 19348
subst 19244 19246 19221 19344 19349
= 19225 42
= 19224 1
+ 19212 17
+ 64 19353
+ 51 112
* 19354 19355
+ 19234 112
+ 8864 19357
* 19358 18762
= 19359 1
+ 64 11651
+ 19361 19229
+ 8864 11697
+ 19363 1
+ 8864 11726
= 19364 19365
spec 13329 11651 13330
spec 19366 19229 19367
* 64 19355
* 19353 19355
+ 19369 19370
* 8864 18762
* 19357 18762
+ 19372 19373
= 19374 1
+ 19361 19370
+ 19363 19373
= 19377 19364
= 19373 1
+ 19212 19215
+ 19380 19216
+ 19234 19237
+ 19382 1
+ 19234 19268
= 19383 19384
spec 19328 19215 19329
spec 19385 19216 19386
* 19212 19355
* 17 19355
+ 19388 19389
* 19234 18762
* 112 18762
+ 19391 19392
= 19393 1
+ 19380 19389
+ 19382 19392
= 19396 19383
= 19392 1
+ 18629 8866
* 112 51
+ 19400 19233
= 19401 19285
spec 53 17 3119
refl 19399
law 19404
subst 19402 18629 17 19403 19405
* 112 231
+ 19400 813
= 19407 19408
* 127 8
* 127 5
+ 19411 12163
= 19410 19412
all 19413
spec 74 17 3119
spec 19414 51 19415
spec 19409 112 19416
subst 19398 19399 19216 19406 19417
refl 19395
law 19419
subst 19397 19389 19216 19418 19420
+ 1 19392
= 19393 19422
= 19391 1
* 19212 51
* 19212 112
+ 19425 19426
* 19234 51
* 19234 127
+ 19428 19429
= 19430 1
+ 19212 19426
+ 19234 19429
= 19433 19261
= 19429 1
* 8866 112
* 1 19436
* 19233 127
* 5 19438
= 19439 59
* 19233 1
* 112 12163
= 19441 19442
* 19411 1
* 127 59
= 19444 19445
all 19446
spec 86 17 3119
spec 19447 112 19448
spec 19443 112 19449
refl 19437
law 19451
subst 19440 19436 19214 19450 19452
* 19234 1
* 5 19441
= 19454 19455
spec 85 8866 12197
spec 19456 112 19457
subst 19435 19437 19215 19453 19458
refl 19432
law 19460
subst 19434 19426 19215 19459 19461
+ 1 19429
= 19430 19463
spec 53 19212 3119
refl 19427
law 19466
subst 19464 19425 19212 19465 19467
subst 19431 19432 19380 19462 19468
* 19234 231
+ 19428 19454
= 19470 19471
* 19323 8
* 19323 5
* 19323 1
+ 19474 19475
= 19473 19476
all 19477
spec 74 19212 3119
spec 19478 51 19479
spec 19472 112 19480
subst 19424 19427 19380 19469 19481
refl 19390
law 19483
subst 19423 19388 19380 19482 19484
subst 19394 19395 19381 19421 19485
* 19357 1
+ 19454 813
= 19487 19488
* 19324 1
+ 19475 59
= 19490 19491
all 19492
spec 80 19212 3119
spec 19493 17 19494
spec 19489 19355 19495
subst 19379 19390 19381 19486 19496
subst 19379 19381 19229 19387 19497
refl 19376
law 19499
subst 19378 19370 19229 19498 19500
+ 1 19373
= 19374 19502
= 19372 1
* 64 51
+ 19505 12341
* 8864 51
+ 19507 12344
= 19508 1
+ 64 12341
+ 8864 12344
= 19511 12416
refl 19510
law 19513
subst 19512 12341 11651 12386 19514
+ 1 12344
= 19508 19516
spec 53 64 3119
refl 19506
law 19519
subst 19517 19505 64 19518 19520
subst 19509 19510 19361 19515 19521
* 8864 231
+ 19507 12382
= 19523 19524
spec 13289 51 13290
spec 19525 112 19526
subst 19504 19506 19361 19522 19527
refl 19371
law 19529
subst 19503 19369 19361 19528 19530
subst 19375 19376 19362 19501 19531
* 19358 1
+ 12382 19487
= 19533 19534
spec 12398 19353 12399
spec 19535 19355 19536
subst 19360 19371 19362 19532 19537
subst 19360 19362 19231 19368 19538
* 19354 256
* 19358 387
= 19541 19533
= 387 1
+ 112 51
spec 19002 51 19003
= 1 18784
= 18784 1
s 8464
= 18788 193
add0 112
law 19550
refl 19548
law 19552
subst 19549 8464 112 19551 19553
addS 112 0
law 19555
subst 19547 19548 256 19554 19556
refl 19544
law 19558
subst 19546 19544 256 19557 19559
subst 19543 19544 19355 19545 19560
refl 19540
law 19562
subst 19542 256 19355 19561 19563
* 1 387
= 19224 19565
= 19223 1
+ 64 19212
+ 19568 17
+ 8864 19234
+ 19570 1
+ 8864 19261
= 19571 19572
spec 13329 19212 13330
spec 19573 17 19574
= 19223 16488
= 19222 1
* 1 19271
* 5 25
+ 8864 59
= 19579 19580
spec 73 5 18675
spec 19581 8866 19582
= 19222 59
= 19208 1
= 19208 42
= 12163 12241
spec 66 112 3119
spec 19587 17 19588
refl 1001
law 19590
subst 19586 907 8866 19589 19591
subst 19585 12394 19271 19288 19592
refl 1004
law 19594
subst 19584 1001 19271 19593 19595
subst 19577 19578 19568 19583 19596
refl 1005
law 19598
subst 19576 1004 19568 19597 19599
subst 19567 19569 19354 19575 19600
refl 1006
law 19602
subst 19566 1005 19354 19601 19603
subst 19352 19540 19356 19564 19604
subst 19352 19356 19231 19539 19605
refl 1007
law 19607
subst 19351 1006 19231 19606 19608
subst 19227 19232 19221 19350 19609
subst 19226 1007 19221 19610 19608
+ 19215 19271
+ 19212 19612
+ 11651 19613
+ 64 19614
+ 17 19615
+ 17 19233
+ 19237 19617
+ 19234 19618
+ 11697 19619
+ 8864 19620
+ 112 19621
= 19622 1
+ 17 19614
+ 64 19624
+ 112 19620
+ 8864 19626
= 19627 12416
= 19626 1
+ 17 19613
+ 11651 19630
+ 112 19619
+ 11697 19632
= 19633 11726
= 19632 1
+ 17 19612
+ 19212 19636
+ 112 19618
+ 19234 19638
= 19639 19261
= 19638 1
+ 19215 19272
+ 112 19617
+ 19237 19643
= 19644 19268
refl 19642
law 19646
subst 19645 19272 19217 19279 19647
+ 112 19268
+ 19237 113
= 19649 19650
spec 19276 19215 19277
spec 19651 19271 19652
subst 19641 19642 19218 19648 19653
refl 19637
law 19655
subst 19640 19636 19218 19654 19656
+ 112 19261
+ 19234 113
= 19658 19659
spec 19276 19212 19277
spec 19660 19612 19661
subst 19635 19637 19219 19657 19662
refl 19631
law 19664
subst 19634 19630 19219 19663 19665
+ 112 11726
+ 11697 113
= 19667 19668
spec 19276 11651 19277
spec 19669 19613 19670
subst 19629 19631 19220 19666 19671
refl 19625
law 19673
subst 19628 19624 19220 19672 19674
+ 112 12416
+ 8864 113
= 19676 19677
spec 19276 64 19277
spec 19678 19614 19679
subst 19623 19625 19221 19675 19680
= 19210 113
= 19209 1
+ 1 8898
+ 51 19684
* 19685 19271
+ 5 11661
+ 51 19687
* 19688 19617
= 19689 1
+ 11651 19380
+ 64 19691
+ 19271 19692
+ 11697 19382
+ 8864 19694
+ 19617 19695
= 19696 1
+ 19215 8866
+ 19212 19698
+ 11651 19699
+ 64 19700
+ 5 19701
+ 19237 19233
+ 19234 19703
+ 11697 19704
+ 8864 19705
+ 17 19706
= 19707 1
+ 5 19700
+ 64 19709
+ 17 19705
+ 8864 19711
= 19712 12416
= 19711 1
+ 5 19699
+ 11651 19715
+ 17 19704
+ 11697 19717
= 19718 11726
= 19717 1
+ 5 19698
+ 19212 19721
+ 17 19703
+ 19234 19723
= 19724 19261
+ 17 19268
+ 19237 25
= 19726 19727
spec 18857 19215 18858
spec 19728 8866 19729
refl 19722
law 19731
subst 19725 19721 19612 19730 19732
+ 17 19261
+ 19234 25
= 19734 19735
spec 18857 19212 18858
spec 19736 19698 19737
subst 19720 19722 19613 19733 19738
refl 19716
law 19740
subst 19719 19715 19613 19739 19741
+ 17 11726
+ 11697 25
= 19743 19744
spec 18857 11651 18858
spec 19745 19699 19746
subst 19714 19716 19614 19742 19747
refl 19710
law 19749
subst 19713 19709 19614 19748 19750
+ 17 12416
+ 8864 25
= 19752 19753
spec 18857 64 18858
spec 19754 19700 19755
subst 19708 19710 19615 19751 19756
+ 8866 19692
+ 5 19758
+ 19233 19695
+ 17 19760
= 19761 25
= 19760 1
+ 8866 19691
+ 64 19764
+ 19233 19694
+ 8864 19766
= 19767 12416
= 19766 1
+ 8866 19380
+ 11651 19770
+ 19233 19382
+ 11697 19772
= 19773 11726
= 19772 1
+ 8866 19215
+ 19212 19776
+ 19233 19237
+ 19234 19778
= 19779 19261
spec 19286 19215 19287
refl 19777
law 19782
subst 19780 19776 19698 19781 19783
+ 19233 19261
+ 19234 19284
= 19785 19786
+ 11663 8
+ 11663 1
+ 5 19789
= 19788 19790
all 19791
spec 34 8866 3119
spec 19792 19212 19793
spec 19787 19215 19794
subst 19775 19777 19699 19784 19795
refl 19771
law 19797
subst 19774 19770 19699 19796 19798
+ 19233 11726
+ 11697 19284
= 19800 19801
spec 19792 11651 19793
spec 19802 19380 19803
subst 19769 19771 19700 19799 19804
refl 19765
law 19806
subst 19768 19764 19700 19805 19807
+ 19233 12416
+ 8864 19284
= 19809 19810
spec 19792 64 19793
spec 19811 19691 19812
subst 19763 19765 19701 19808 19813
refl 19759
law 19815
subst 19762 19758 19701 19814 19816
+ 19617 1
+ 17 19284
= 19818 19819
spec 18535 8866 18536
spec 19820 19692 19821
subst 19697 19759 19702 19817 19822
subst 19697 19702 19615 19757 19823
* 51 19271
* 19684 19271
+ 19825 19826
* 51 19617
* 19687 19617
+ 19828 19829
= 19830 1
+ 19271 19826
+ 19617 19829
= 19833 19818
= 19829 1
+ 11651 19215
+ 19568 19836
+ 11697 19237
+ 19570 19838
= 19839 1
+ 19212 19836
+ 64 19841
+ 19234 19838
+ 8864 19843
= 19844 12416
+ 19234 11726
+ 11697 19261
= 19846 19847
+ 19323 1
+ 5 19849
= 19326 19850
all 19851
spec 34 19212 3119
spec 19852 11651 19853
spec 19848 19215 19854
refl 19842
law 19856
subst 19845 19841 19691 19855 19857
spec 19573 19836 19574
subst 19840 19842 19692 19858 19859
* 8898 19271
+ 19578 19861
* 5 19617
* 11661 19617
+ 19863 19864
= 19865 1
+ 19568 19861
+ 19570 19864
= 19868 19571
= 19864 1
* 8898 5
* 8898 8866
+ 19871 19872
* 11661 17
* 11661 19233
+ 19874 19875
= 19876 1
+ 11651 19872
+ 11697 19875
= 19879 11726
= 19875 1
* 112 8866
* 1 19882
* 127 19233
* 5 19884
= 19885 59
= 19884 1
* 907 112
* 13503 127
= 19889 12241
refl 19888
law 19891
subst 19890 907 8866 19589 19892
= 1 19889
* 13503 1
* 127 813
= 19895 19896
spec 12148 17 12149
spec 19897 112 19898
subst 19894 19888 19882 19899 19892
subst 19887 19888 19436 19893 19900
subst 19887 19436 19214 19450 19901
refl 19883
law 19903
subst 19886 19882 19214 19902 19904
* 11661 1
* 5 12163
= 19906 19907
spec 85 112 12197
spec 19908 8866 19909
subst 19881 19883 19215 19905 19910
refl 19878
law 19912
subst 19880 19872 19215 19911 19913
+ 1 19875
= 19876 19915
= 19874 1
* 1 148
* 5 146
= 19919 59
spec 19587 5 19588
refl 19918
law 19922
subst 19920 148 11650 19921 19923
spec 19908 5 19909
subst 19917 19918 11651 19924 19925
refl 19873
law 19927
subst 19916 19871 11651 19926 19928
subst 19877 19878 19836 19914 19929
* 11661 25
+ 19874 19906
= 19931 19932
* 8859 8
* 8859 5
* 8859 1
+ 19935 19936
= 19934 19937
all 19938
spec 74 8898 3119
spec 19939 5 19940
spec 19933 8866 19941
subst 19870 19873 19836 19930 19942
refl 19867
law 19944
subst 19869 19861 19836 19943 19945
+ 1 19864
= 19865 19947
refl 19862
law 19949
subst 19948 19578 19568 19583 19950
subst 19866 19867 19837 19946 19951
* 19687 1
+ 59 19906
= 19953 19954
spec 79 8898 18700
spec 19955 19271 19956
subst 19835 19862 19837 19952 19957
subst 19835 19837 19692 19860 19958
refl 19832
law 19960
subst 19834 19826 19692 19959 19961
+ 1 19829
= 19830 19963
= 19828 1
* 51 8866
+ 237 19966
* 51 19233
+ 4762 19968
= 19969 1
+ 5 19966
+ 17 19968
= 19972 25
spec 56 8866 3119
refl 19971
law 19975
subst 19973 19966 8866 19974 19976
+ 1 19968
= 19969 19978
refl 19967
law 19980
subst 19979 237 5 12485 19981
subst 19970 19971 19271 19977 19982
* 51 25
+ 4762 55
= 19984 19985
spec 12318 5 12319
spec 19986 8866 19987
subst 19965 19967 19271 19983 19988
refl 19827
law 19990
subst 19964 19825 19271 19989 19991
subst 19831 19832 19693 19962 19992
* 19688 1
+ 55 19953
= 19994 19995
spec 11101 19684 11102
spec 19996 19271 19997
subst 19690 19827 19693 19993 19998
subst 19690 19693 19615 19824 19999
* 19685 1001
* 19688 19208
= 20002 19994
refl 20001
law 20004
subst 20003 1001 19271 19593 20005
* 1 19208
= 19209 20007
= 1203 1
+ 19684 51
+ 19687 51
= 20011 1
+ 51 8898
+ 1 20013
+ 5 231
= 20015 10741
spec 34 1 3119
spec 33 51 20017
spec 20016 8898 20018
+ 8898 51
+ 1 20020
+ 11661 51
+ 5 20022
= 20023 8
+ 11661 1
+ 1 11661
= 20025 20026
spec 15 8898 3119
spec 20027 51 20028
refl 20021
law 20030
subst 20024 20020 20013 20029 20031
+ 19687 1
+ 5 20025
= 20033 20034
spec 22 8898 18576
spec 20035 51 20036
subst 20012 20021 20014 20032 20037
subst 20012 20014 19685 20019 20038
s 19684
= 1 20011
+ 19684 0
s 20042
+ 19687 0
s 20044
= 20045 193
add0 19684
law 20047
refl 20043
law 20049
subst 20046 20042 19684 20048 20050
addS 19684 0
law 20052
subst 20012 20043 20040 20051 20053
refl 20010
law 20055
subst 20041 20010 20040 20054 20056
= 1203 193
= 1106 1
* 19355 1
* 18762 5
= 20061 1
+ 55 813
+ 237 19411
= 20064 1
+ 1 813
+ 5 19411
= 20067 8
spec 19587 1 19588
refl 20066
law 20070
subst 20068 813 8898 20069 20071
+ 1 19411
= 20064 20073
refl 20063
law 20075
subst 20074 55 1 12866 20076
subst 20065 20066 19684 20072 20077
* 18762 1
+ 55 12163
= 20079 20080
spec 11101 112 11102
spec 20081 1 20082
subst 20062 20063 19684 20078 20083
= 1106 64
refl 862
law 20086
subst 20085 256 19355 19561 20087
subst 20059 20060 19684 20084 20088
refl 1000
law 20090
subst 20058 862 19684 20089 20091
subst 20009 20040 20010 20057 20092
subst 20009 20010 19685 20039 20093
refl 1002
law 20095
subst 20008 1000 19685 20094 20096
subst 19683 20001 19686 20006 20097
subst 19683 19686 19615 20000 20098
refl 1003
law 20100
subst 19682 1002 19615 20099 20101
subst 19211 19616 19221 19681 20102
subst 19211 19221 1007 19611 20103
gen 20104
gen 20105
gen 20106
gen 20107
mp 1012 19207 20108
intro 20109
imp 981 18019
all 20111
imp 20112 89
all 20113
imp 20114 89
imp 204 20115
all 20116
spec 20116 1 3119
spec 92 1 3119
mp 92 20118 20119
intro 20120
imp 861 18019
all 20122
imp 20123 89
all 20124
imp 20125 89
imp 937 20126
imp 20116 20127
all 20128
imp 255 990
all 20130
imp 20131 89
all 20132
imp 20133 89
imp 97 20134
ind 20116
* 6 112
s 20137
* 20138 1
* 311 0
s 20140
= 20139 20141
imp 20142 89
all 20143
imp 20144 89
imp 255 20145
all 20146
spec 20132 0 3119
spec 181 1 3119
imp 97 186
imp 781 20150
imp 108 14336
imp 1964 20152
all 20153
spec 125 193 3119
spec 20154 0 20155
spec 20151 1 20156
mp 255 20157 3119
mp 97 20158 6471
mp 180 20149 20159
intro 20160
dne 20161
intro 20162
gen 20163
mp 20147 20148 20164
intro 20165
intro 20166
mp 20135 20136 20167
spec 17283 5 17284
mp 102 20169 17286
mp 937 20170 3119
mp 204 3119 20171
* 4999 17
s 20173
= 18029 20174
imp 20175 89
all 20176
imp 20177 89
imp 8270 20178
all 20179
imp 20180 89
all 20181
imp 20182 89
* 942 5
= 20184 18219
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
all 20189
* 1056 5
= 20191 18230
imp 20192 89
all 20193
imp 20194 89
imp 20195 89
all 20196
imp 20197 89
imp 8227 20198
imp 8091 20199
imp 16804 20200
imp 16797 20201
imp 16373 16846
imp 804 20203
all 20204
* 1222 5
s 18255
= 20206 20207
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 937 20214
imp 6561 20215
imp 20205 20216
imp 16842 20217
all 20218
= 231 716
imp 20220 89
all 20221
imp 20222 89
= 59 418
imp 20224 89
all 20225
imp 20226 89
imp 922 20227
imp 804 20228
all 20229
* 1254 5
* 16097 1
s 20232
= 20231 20233
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
all 20238
imp 20239 89
imp 937 20240
imp 933 20241
imp 20230 20242
imp 20223 20243
all 20244
all 20245
spec 958 112 3119
spec 20246 17 20247
spec 20219 17 20248
spec 20202 5 20249
mp 918 20250 3119
mp 929 20251 3119
spec 92 17 3119
mp 8035 20252 20253
mp 1275 20254 3119
* 18359 17
s 20256
= 18387 20257
imp 20258 89
all 20259
imp 20260 89
imp 2927 20261
all 20262
imp 20263 89
all 20264
imp 20265 89
* 17036 1
* 17067 17
s 20268
= 20267 20269
imp 20270 89
all 20271
imp 20272 89
imp 2726 20273
all 20274
imp 20275 89
all 20276
imp 20277 89
* 127 20257
+ 20279 17
* 18359 20280
s 20281
= 18387 20282
imp 20283 89
all 20284
imp 20285 89
imp 2927 20286
all 20287
* 17 18219
+ 20289 1
spec 20276 20290 3119
* 1254 1
= 20292 5
imp 20293 89
all 20294
imp 20295 89
s 18460
* 18077 20297
* 112 20297
+ 20299 5
* 4999 20300
s 20301
= 1 20282
* 18359 1
s 20304
* 127 20305
+ 20306 1
* 18359 20307
s 20308
* 18361 20305
= 20309 20310
* 17067 1
s 20312
* 5 20313
+ 20314 1
* 17067 20315
s 20316
* 17067 5
s 20318
* 20319 20313
= 20317 20320
all 20321
spec 969 4999 3119
spec 20322 112 20323
spec 20311 5 20324
refl 20302
law 20326
subst 20303 20302 20298 20325 20327
imp 6827 89
* 18361 20257
= 18387 20330
imp 20331 89
all 20332
imp 20333 89
* 17067 263
s 20335
= 20292 20336
imp 20337 89
all 20338
imp 20339 89
* 20336 5
= 20292 20341
imp 20342 89
all 20343
imp 20344 89
imp 20340 20345
= 18311 17
imp 20347 89
all 20348
imp 20349 89
= 18311 69
imp 20351 89
all 20352
imp 20353 89
imp 20350 20354
all 20355
* 193 276
s 20357
spec 824 20358 3119
spec 20356 18077 20359
spec 20346 20297 20360
= 20267 20336
imp 20362 89
all 20363
imp 20364 89
imp 2420 20365
spec 20366 1 3119
spec 209 127 5316
spec 826 127 5318
mp 2927 20369 3119
mp 7401 20368 20370
mp 20329 20371 3119
mp 2751 20367 20372
mp 18391 20361 20373
mp 20334 3119 20374
intro 20375
* 17067 112
s 20377
* 20336 20378
= 20267 20379
imp 20380 89
all 20381
imp 20382 89
subst 5366 1 127 3119 5368
* 427 418
s 20385
* 20386 1
= 20387 5
imp 20388 89
all 20389
imp 20390 89
* 20297 18077
= 1 20330
* 18361 1
* 1 18361
= 20394 20395
spec 66 18077 3119
spec 20396 20297 20397
refl 20298
law 20399
subst 20393 20298 20392 20398 20400
* 16067 1
= 20402 20257
imp 20403 89
all 20404
imp 20405 89
= 20387 20378
imp 20407 89
all 20408
imp 20409 89
* 20378 5
= 20387 20411
imp 20412 89
all 20413
imp 20414 89
imp 20410 20415
* 717 287
s 20417
* 20418 1
= 20419 17
imp 20420 89
all 20421
imp 20422 89
= 20419 69
imp 20424 89
all 20425
imp 20426 89
imp 20423 20427
all 20428
spec 824 16038 3119
spec 20429 20297 20430
spec 20416 18077 20431
* 16038 17
= 20433 20297
spec 20404 17 3119
mp 20434 20435 3119
intro 20436
mp 20406 20432 20437
subst 20391 20392 20298 20401 20438
subst 20383 127 1 20384 20439
mp 20334 3119 20440
intro 20441
mp 20329 20376 20442
intro 20443
dne 20444
subst 20296 20298 20302 20328 20445
intro 20446
gen 20447
mp 20288 20291 20448
intro 20449
mp 20278 3119 20450
intro 20451
gen 20452
mp 20187 3119 20453
intro 20454
dne 20455
mp 20266 3119 20456
intro 20457
gen 20458
mp 20190 20255 20459
intro 20460
dne 20461
mp 20183 3119 20462
intro 20463
gen 20464
mp 20114 20172 20465
intro 20466
dne 20467
intro 20468
intro 20469
gen 20470
mp 20129 20168 20471
mp 20117 20121 20472
intro 20473
intro 20474
gen 20475
gen 20476
mp 999 20110 20477
intro 20478
s 148
* 17 20480
+ 20481 5
* 112 20482
s 20483
= 20484 1
* 17 17
* 5 20486
* 1 20487
+ 12427 8864
+ 20488 20489
+ 51 20490
s 907
* 20492 20480
= 1 20493
= 20493 1
+ 51 8864
+ 51 12427
* 20496 20497
+ 51 8866
+ 51 11650
* 20499 20500
= 20501 1
+ 20488 8864
+ 20497 20503
* 5 19214
+ 20505 8866
+ 20500 20506
= 20507 1
+ 12427 20503
+ 51 20509
+ 11650 20506
+ 51 20511
= 20512 231
+ 20505 1
+ 11650 20514
+ 11650 1
+ 20505 20516
= 20515 20517
+ 11696 8
+ 11696 1
+ 5 20520
= 20519 20521
all 20522
spec 34 12427 3119
spec 20523 20488 20524
spec 20518 8864 20525
refl 20510
law 20527
subst 20513 20509 20490 20526 20528
+ 20500 1
+ 51 20516
= 20530 20531
spec 10743 12427 10744
spec 20532 20503 20533
subst 20508 20510 20491 20529 20534
* 51 20497
* 8864 20497
+ 20536 20537
* 51 20500
* 8866 20500
+ 20539 20540
= 20541 1
+ 20497 20537
+ 20500 20540
= 20544 20530
= 20540 1
+ 8864 20488
+ 8866 1
+ 1 8866
= 20548 20549
spec 15 8864 3119
spec 20550 20488 20551
* 8864 12427
+ 19507 20553
* 8866 51
* 8866 11650
+ 20555 20556
= 20557 1
+ 8864 20553
+ 8866 20556
= 20560 20548
= 20556 1
* 1 20486
* 5 20563
* 5 19213
* 17 20565
= 20566 1
* 64 20486
spec 12384 20486 12385
* 59 20486
* 69 19213
* 1 19213
= 20571 20572
refl 20570
law 20574
subst 20573 59 64 12430 20575
= 1 20571
spec 84 20486 12435
subst 20577 20570 20564 20578 20575
subst 20567 20570 20568 20576 20579
subst 20567 20568 20488 20569 20580
* 17 12427
* 5 20582
* 112 11650
* 17 20584
= 20585 70
= 20584 1
* 12427 17
* 11650 1
* 5 813
= 20589 20590
spec 85 17 12197
spec 20591 17 20592
* 70 17
* 148 112
= 20595 8898
spec 8921 1 8922
refl 20594
law 20598
subst 20596 70 12427 20597 20599
= 1 20595
spec 19447 1 19448
spec 8889 17 20602
subst 20601 20594 20582 20603 20599
subst 20587 20594 20588 20600 20604
subst 20587 20588 20563 20593 20605
refl 20583
law 20607
subst 20586 20582 20563 20606 20608
spec 8932 12427 8933
subst 20562 20583 20564 20609 20610
subst 20562 20564 20488 20581 20611
refl 20559
law 20613
subst 20561 20553 20488 20612 20614
+ 1 20556
= 20557 20616
spec 53 8864 3119
refl 20554
law 20619
subst 20617 19507 8864 20618 20620
subst 20558 20559 20547 20615 20621
* 8866 231
+ 20555 8930
= 20623 20624
* 19233 8
* 19233 5
+ 20627 19441
= 20626 20628
all 20629
spec 74 8864 3119
spec 20630 51 20631
spec 20625 12427 20632
subst 20546 20554 20547 20622 20633
subst 20546 20547 20503 20552 20634
refl 20543
law 20636
subst 20545 20537 20503 20635 20637
+ 1 20540
= 20541 20639
= 20539 1
* 51 51
* 51 12427
+ 20642 20643
* 51 11650
+ 20642 20645
= 20646 1
+ 51 20643
+ 51 20645
= 20649 231
spec 56 12427 3119
refl 20648
law 20652
subst 20650 20643 12427 20651 20653
+ 1 20645
= 20646 20655
spec 56 51 3119
refl 20644
law 20658
subst 20656 20642 51 20657 20659
subst 20647 20648 20497 20654 20660
* 51 231
+ 20642 55
= 20662 20663
spec 12318 51 12319
spec 20664 12427 20665
subst 20641 20644 20497 20661 20666
refl 20538
law 20668
subst 20640 20536 20497 20667 20669
subst 20542 20543 20504 20638 20670
* 20499 1
+ 55 8930
= 20672 20673
spec 11101 8864 11102
spec 20674 20497 20675
subst 20502 20538 20504 20671 20676
subst 20502 20504 20491 20535 20677
* 20496 960
* 20499 20480
= 20680 20672
= 20480 1
+ 12427 51
+ 1 11650
= 20516 20684
spec 15 12427 3119
spec 20685 51 20686
s 12427
+ 11650 51
= 1 20689
= 20689 1
+ 12427 0
s 20692
+ 11650 0
s 20694
= 20695 193
add0 12427
law 20697
refl 20693
law 20699
subst 20696 20692 12427 20698 20700
addS 12427 0
law 20702
subst 20691 20693 20688 20701 20703
refl 20683
law 20705
subst 20690 20683 20688 20704 20706
= 20480 193
refl 960
law 20709
subst 20708 70 12427 20597 20710
subst 20682 20688 20683 20707 20711
subst 20682 20683 20497 20687 20712
refl 20679
law 20714
subst 20681 960 20497 20713 20715
* 1 20480
= 20493 20717
= 20492 1
+ 8864 51
spec 20550 51 20551
s 8864
+ 8866 51
= 1 20723
= 20723 1
+ 8864 0
s 20726
+ 8866 0
s 20728
= 20729 193
add0 8864
law 20731
refl 20727
law 20733
subst 20730 20726 8864 20732 20734
addS 8864 0
law 20736
subst 20725 20727 20722 20735 20737
refl 20720
law 20739
subst 20724 20720 20722 20738 20740
= 20492 193
refl 965
law 20743
subst 20742 69 8864 8923 20744
subst 20719 20722 20720 20741 20745
subst 20719 20720 20496 20721 20746
refl 966
law 20748
subst 20718 965 20496 20747 20749
subst 20495 20679 20498 20716 20750
subst 20495 20498 20491 20678 20751
subst 20494 966 20491 20752 20749
+ 20490 51
+ 11650 8866
+ 20505 20755
+ 20756 51
= 20757 1
+ 51 20489
+ 20488 20759
+ 20505 231
+ 51 20514
= 20761 20762
* 17 19236
+ 20764 8
+ 20764 1
+ 5 20766
= 20765 20767
all 20768
spec 34 20488 3119
spec 20769 51 20770
spec 20763 20489 20771
+ 20489 51
+ 20488 20773
+ 20755 51
+ 20505 20775
= 20776 20514
= 20775 1
+ 12427 20496
+ 11650 231
= 20780 20531
spec 20523 51 20524
spec 20781 8864 20782
+ 12427 20720
+ 11650 20723
= 20785 20516
refl 20784
law 20787
subst 20786 20720 20496 20721 20788
+ 20755 1
+ 11650 20548
= 20790 20791
+ 11696 5
+ 20793 1
= 20794 20519
all 20795
spec 23 12427 3119
spec 20796 8864 20797
spec 20792 51 20798
subst 20778 20784 20779 20789 20799
subst 20778 20779 20759 20783 20800
refl 20774
law 20802
subst 20777 20773 20759 20801 20803
+ 20756 1
+ 20505 20790
= 20805 20806
+ 20764 5
+ 20808 1
= 20809 20765
all 20810
spec 23 20488 3119
spec 20811 20489 20812
spec 20807 51 20813
subst 20758 20774 20760 20804 20814
subst 20758 20760 20491 20772 20815
s 20490
= 1 20757
+ 20490 0
s 20819
+ 20756 0
s 20821
= 20822 193
add0 20490
law 20824
refl 20820
law 20826
subst 20823 20819 20490 20825 20827
addS 20490 0
law 20829
subst 20758 20820 20817 20828 20830
refl 20754
law 20832
subst 20818 20754 20817 20831 20833
= 20484 193
= 20483 1
* 1 8864
+ 20837 5
+ 1 20838
* 17 20839
* 5 8866
+ 20841 17
+ 5 20842
* 112 20843
= 20844 1
* 17 20838
+ 70 20846
* 112 20842
+ 148 20848
= 20849 1
+ 12427 20846
+ 11650 20848
= 20852 20516
= 20848 1
* 17 20837
+ 20855 69
* 112 20841
+ 20857 907
= 20858 1
+ 20488 69
+ 20505 907
= 20861 20514
refl 20860
law 20863
subst 20862 69 8864 8923 20864
+ 1 907
= 20858 20866
= 20857 1
* 17 8864
* 1 20869
* 5 19882
= 20871 59
= 19882 1
* 8864 17
spec 8932 17 8933
* 69 17
= 19888 8898
refl 20876
law 20878
subst 20877 69 8864 8923 20879
= 1 19888
* 907 1
* 112 70
= 20882 20883
spec 19447 5 19448
spec 20884 17 20885
subst 20881 20876 20869 20886 20879
subst 20873 20876 20874 20880 20887
subst 20873 20874 20487 20875 20888
refl 20870
law 20890
subst 20872 20869 20487 20889 20891
* 12427 8864
spec 20591 8864 20592
* 70 8864
* 148 8866
= 20896 19212
refl 20895
law 20898
subst 20897 70 12427 20597 20899
= 1 20896
spec 8889 8864 20602
subst 20901 20895 20855 20902 20899
subst 20868 20895 20893 20900 20903
subst 20868 20893 20870 20894 20904
subst 20868 20870 20488 20892 20905
refl 20856
law 20907
subst 20867 20855 20488 20906 20908
subst 20859 20860 20503 20865 20909
+ 20841 1
* 112 20911
+ 20857 813
= 20912 20913
spec 19414 20837 19415
spec 20914 5 20915
subst 20854 20856 20503 20910 20916
refl 20851
law 20918
subst 20853 20846 20503 20917 20919
+ 1 20848
= 20849 20921
refl 20847
law 20923
subst 20922 70 12427 20597 20924
subst 20850 20851 20509 20920 20925
spec 19414 1 19415
spec 12847 20838 20927
subst 20845 20847 20509 20926 20928
subst 20845 20509 20490 20526 20929
= 20483 813
= 20482 1
+ 20838 1
+ 20842 5
= 20934 1
+ 20837 13
+ 20841 8
+ 5 20911
= 20937 20938
* 17 19233
+ 20940 8
+ 20940 1
+ 5 20942
= 20941 20943
all 20944
spec 34 20837 3119
spec 20945 1 20946
spec 20939 5 20947
+ 20837 8
+ 20841 18
= 20950 20911
refl 20949
law 20952
subst 20951 8 13 18815 20953
+ 20842 1
+ 20841 25
= 20955 20956
+ 20940 5
+ 20958 1
= 20959 20941
all 20960
spec 23 20837 3119
spec 20961 5 20962
spec 20957 1 20963
subst 20935 20949 20936 20954 20964
subst 20935 20936 20839 20948 20965
= 20482 13
= 20481 1
* 5 20497
* 17 20500
= 20970 1
+ 5 20837
spec 17992 20837 17993
* 5 12427
+ 8697 20974
* 17 11650
+ 18629 20976
= 20977 1
+ 5 20974
+ 17 20976
= 20980 25
= 20976 1
* 64 17
spec 12384 17 12385
* 59 17
* 69 112
= 20986 8898
refl 20985
law 20988
subst 20987 59 64 12430 20989
= 1 20986
spec 84 17 12435
subst 20991 20985 20974 20992 20989
subst 20982 20985 20983 20990 20993
subst 20982 20983 20837 20984 20994
refl 20979
law 20996
subst 20981 20974 20837 20995 20997
+ 1 20976
= 20977 20999
refl 20975
law 21001
subst 21000 8697 5 18647 21002
subst 20978 20979 20972 20998 21003
spec 18654 12427 18655
subst 20971 20975 20972 21004 21005
subst 20971 20972 20838 20973 21006
= 20481 70
refl 961
law 21009
subst 21008 960 20497 20713 21010
subst 20968 20969 20838 21007 21011
refl 962
law 21013
subst 20967 961 20838 21012 21014
subst 20932 20933 20839 20966 21015
refl 963
law 21017
subst 20931 962 20839 21016 21018
subst 20836 20840 20490 20930 21019
refl 964
law 21021
subst 20835 963 20490 21020 21022
subst 20485 20817 20754 20834 21023
subst 20485 20754 20491 20816 21024
subst 20485 20491 966 20753 21025
gen 21026
gen 21027
gen 21028
mp 970 20479 21029
intro 21030
* 4789 5
* 16038 1
s 21033
= 21032 21034
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
all 21039
imp 21040 89
= 58 263
imp 21042 89
all 21043
spec 16803 193 3119
spec 235 1 3119
mp 235 21045 21046
imp 1173 186
imp 16674 21048
spec 20154 17 20155
spec 21049 112 21050
+ 193 5
= 21052 17
spec 979 5 3119
+ 6 17
= 21055 1
+ 51 13
+ 168 5
= 1 21058
= 21058 1
+ 51 17
+ 21061 5
= 21062 1
+ 51 18
= 21064 231
refl 10741
law 21066
subst 21065 8 13 18815 21067
+ 21061 1
+ 51 25
= 21069 21070
spec 10743 5 10744
spec 21071 1 21072
subst 21063 10741 21057 21068 21073
= 21058 13
= 168 1
+ 5 51
spec 17992 51 17993
+ 17 51
= 1 21079
= 21079 1
s 8454
s 8456
= 21083 193
refl 21082
law 21085
subst 21084 8454 5 8692 21086
addS 5 0
law 21088
subst 21081 21082 6 21087 21089
refl 21077
law 21091
subst 21080 21077 6 21090 21092
subst 21076 21077 10739 21078 21093
refl 7
law 21095
subst 21075 6 10739 21094 21096
subst 21060 10740 21057 21074 21097
subst 21059 7 21057 21098 21096
+ 231 5
spec 10743 1 10744
spec 10742 5 21101
= 21055 42
= 6 1
+ 1 51
spec 15 1 3119
spec 14 51 21106
= 1 21077
= 21077 1
+ 1 0
s 21110
= 21082 193
add0 1
law 21113
refl 21111
law 21115
subst 21112 21110 1 21114 21116
addS 1 0
law 21118
subst 21109 21111 193 21117 21119
refl 21105
law 21121
subst 21108 21105 193 21120 21122
subst 21104 21105 231 21107 21123
refl 21052
law 21125
subst 21103 193 231 21124 21126
subst 21056 21100 21057 21102 21127
subst 21056 21057 7 21099 21128
subst 21056 7 17 3119 21129
mp 21053 21054 21130
intro 21131
mp 981 21051 21132
mp 2003 21133 3119
mp 8227 21047 21134
* 5164 5
s 20402
= 21136 21137
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
* 4789 1
* 4788 4788
* 4788 21146
s 21147
= 21145 21148
imp 21149 89
all 21150
= 231 4788
imp 21152 89
all 21153
imp 21154 89
spec 905 938 3119
spec 9728 263 9729
mp 9718 21157 9731
mp 16842 21158 3119
mp 21155 21156 21159
* 348 418
s 21161
* 21162 5
s 20387
= 21163 21164
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
* 387 17
* 387 5163
* 21172 21173
+ 21174 5
* 5164 21175
= 21176 21137
imp 21177 89
all 21178
imp 21179 89
* 256 4788
* 13773 21181
+ 21182 1
spec 21169 21183 3119
* 4789 21183
* 16038 21182
s 21186
= 21185 21187
spec 21178 21182 3119
= 21176 1
* 4789 21182
+ 21191 21145
* 5164 21174
+ 21193 21136
= 21194 1
+ 21191 21148
* 5163 5163
* 5163 21197
s 21198
+ 21193 21199
= 21200 1
* 1055 21182
s 21202
+ 21191 21203
* 4833 21174
s 21205
+ 21193 21206
= 21207 1
+ 4789 1055
* 21209 21182
s 21210
+ 5164 4833
* 21212 21174
s 21213
* 1 21174
s 21215
= 21214 21216
= 1 16067
= 16067 1
+ 256 168
* 21220 276
s 21221
+ 387 256
* 21223 716
s 21224
= 21225 1
+ 4788 1055
s 21227
= 1 21212
+ 5164 1
+ 5163 1
s 21231
= 21230 21232
spec 11 4788 3119
spec 21233 1055 21234
refl 21209
law 21236
subst 21229 21209 21228 21235 21237
= 21225 193
* 21223 1
+ 1109 862
= 21240 21241
+ 348 5
* 21243 1
+ 9857 59
= 21244 21245
all 21246
spec 80 256 3119
spec 21247 168 21248
spec 21242 276 21249
refl 21222
law 21251
subst 21239 21221 21227 21250 21252
subst 21226 21228 21209 21238 21253
s 9542
= 16067 21255
s 1728
= 1 21223
addS 256 17
law 21259
refl 21220
law 21261
subst 21258 21220 21257 21260 21262
= 348 193
+ 387 112
= 1 21265
refl 1728
law 21267
subst 21266 1728 127 3119 21268
refl 387
law 21270
subst 21264 127 1728 21269 21271
subst 18783 21257 21220 21263 21272
refl 16038
law 21274
subst 21256 387 21220 21273 21275
subst 21219 21222 21209 21254 21276
subst 21218 16038 21209 21277 21275
refl 21211
law 21279
subst 21217 21209 16038 21278 21280
+ 21191 21202
s 21282
+ 21193 21205
s 21284
= 21285 193
= 1 21213
* 21212 1
* 5164 1
* 4833 1
+ 21289 21290
= 21288 21291
+ 21162 5
* 21293 1
* 21162 1
+ 21295 59
= 21294 21296
all 21297
spec 80 4789 3119
spec 21298 1055 21299
spec 21292 21182 21300
refl 21210
law 21302
subst 21287 21210 21282 21301 21303
refl 21283
law 21305
subst 21286 21282 21210 21304 21306
addS 21191 21202
law 21308
subst 21208 21283 21211 21307 21309
subst 21208 21211 21187 21281 21310
+ 21193 193
= 21200 21312
= 1 21205
= 21205 1
* 168 13773
* 276 21181
* 21316 21317
* 716 21173
* 1 21319
= 21320 21198
* 256 21172
= 1 21322
= 21322 1
* 256 325
* 387 15281
= 21326 1109
refl 21325
law 21328
subst 21327 325 276 3119 21329
+ 20841 11650
+ 8864 21331
+ 5 21332
= 1 21326
= 21326 1
+ 5 8864
* 19355 21336
* 18762 19216
= 21338 1
+ 21336 21331
+ 19216 1
+ 17 20548
= 21341 21342
spec 18535 8864 18536
spec 21343 21331 21344
* 51 21336
* 112 21336
+ 21346 21347
* 51 19216
* 127 19216
+ 21349 21350
= 21351 1
+ 21336 21347
+ 19216 21350
= 21354 21341
= 21350 1
+ 11650 20841
+ 1 11696
= 20520 21358
spec 15 11650 3119
spec 21359 20841 21360
* 112 8864
+ 148 21362
* 127 8866
+ 146 21364
= 21365 1
+ 11650 21362
+ 11696 21364
= 21368 20520
= 21364 1
* 5 907
* 17 13503
= 21372 70
refl 21371
law 21374
subst 21373 907 8866 19589 21375
* 11650 17
* 11696 1
* 17 12163
= 21378 21379
spec 8890 112 8891
spec 21380 17 21381
* 148 17
* 146 112
= 21384 8898
refl 21383
law 21386
subst 21385 148 11650 19921 21387
= 1 21384
* 146 1
* 127 70
= 21390 21391
spec 12148 5 12149
spec 21392 17 21393
subst 21389 21383 21362 21394 21387
subst 21370 21383 21377 21388 21395
subst 21370 21377 21371 21382 21396
subst 21370 21371 20841 21376 21397
refl 21367
law 21399
subst 21369 21362 20841 21398 21400
+ 1 21364
= 21365 21402
refl 21363
law 21404
subst 21403 148 11650 19921 21405
subst 21366 21367 21357 21401 21406
* 127 25
+ 146 12163
= 21408 21409
* 263 8
+ 8894 12200
= 21411 21412
all 21413
spec 74 112 3119
spec 21414 5 21415
spec 21410 8864 21416
subst 21356 21363 21357 21407 21417
subst 21356 21357 21331 21361 21418
refl 21353
law 21420
subst 21355 21347 21331 21419 21421
+ 1 21350
= 21351 21423
= 21349 1
* 51 8864
+ 237 21426
+ 4762 19966
= 21428 1
+ 5 21426
+ 17 19966
= 21431 25
spec 56 8864 3119
refl 21430
law 21434
subst 21432 21426 8864 21433 21435
+ 1 19966
= 21428 21437
refl 21427
law 21439
subst 21438 237 5 12485 21440
subst 21429 21430 21336 21436 21441
spec 19986 8864 19987
subst 21425 21427 21336 21442 21443
refl 21348
law 21445
subst 21424 21346 21336 21444 21446
subst 21352 21353 21340 21422 21447
spec 20081 21336 20082
subst 21339 21348 21340 21448 21449
subst 21339 21340 21333 21345 21450
* 19355 325
* 18762 15281
= 21453 20079
= 15281 1
* 21061 5
* 19355 17
= 21457 1
+ 237 69
+ 4762 907
= 21460 1
+ 5 69
+ 17 907
= 21463 25
refl 21462
law 21465
subst 21464 69 8864 8923 21466
= 21460 20866
refl 21459
law 21469
subst 21468 237 5 12485 21470
subst 21461 21462 21336 21467 21471
= 20060 20063
spec 11101 17 11102
spec 21473 5 21474
subst 21458 21459 21336 21472 21475
= 15281 12427
= 256 1
spec 16489 51 16490
= 1 19544
= 19544 1
= 19548 193
add0 17
law 21483
refl 21083
law 21485
subst 21482 8456 17 21484 21486
addS 17 0
law 21488
subst 21481 21083 168 21487 21489
refl 21079
law 21491
subst 21480 21079 168 21490 21492
subst 21478 21079 21061 21479 21493
refl 325
law 21495
subst 21477 168 21061 21494 21496
subst 21455 21456 21336 21476 21497
refl 21452
law 21499
subst 21454 325 21336 21498 21500
* 1 15281
= 21326 21502
subst 21503 256 19355 19561 21329
subst 21335 21452 21337 21501 21504
subst 21335 21337 21333 21451 21505
subst 21334 21325 21333 21506 21329
+ 5 11650
* 21061 21508
+ 17 11696
* 19355 21510
= 21511 1
+ 8864 20841
+ 21508 21513
+ 8866 20940
+ 21510 21515
= 21516 1
+ 11650 21513
+ 5 21518
+ 11696 21515
+ 17 21520
= 21521 25
= 21520 1
+ 8864 21357
+ 11696 20940
+ 8866 21525
= 21526 20548
refl 21524
law 21528
subst 21527 21357 21331 21361 21529
+ 11696 20548
+ 8866 20520
= 21531 21532
+ 11652 8
+ 11652 1
+ 5 21535
= 21534 21536
all 21537
spec 34 11650 3119
spec 21538 8864 21539
spec 21533 20841 21540
subst 21523 21524 21332 21530 21541
refl 21519
law 21543
subst 21522 21518 21332 21542 21544
+ 21510 1
+ 17 20520
= 21546 21547
spec 18535 11650 18536
spec 21548 21513 21549
subst 21517 21519 21333 21545 21550
* 51 21508
* 17 21508
+ 21552 21553
* 51 21510
* 112 21510
+ 21555 21556
= 21557 1
+ 21508 21553
+ 21510 21556
= 21560 21546
= 21556 1
+ 69 20976
* 112 11696
+ 907 21564
= 21565 1
+ 8864 20976
+ 8866 21564
= 21568 20548
= 21564 1
* 8864 112
spec 8932 112 8933
* 907 127
= 21573 12241
refl 20986
law 21575
subst 21574 69 8864 8923 21576
= 1 21573
spec 20884 112 20885
subst 21578 20986 20976 21579 21576
subst 21570 20986 21571 21577 21580
subst 21570 21571 20841 21572 21581
refl 21567
law 21583
subst 21569 20976 20841 21582 21584
+ 1 21564
= 21565 21586
refl 21563
law 21588
subst 21587 69 8864 8923 21589
subst 21566 21567 21513 21585 21590
* 112 25
+ 907 813
= 21592 21593
spec 19414 5 19415
spec 21594 11650 21595
subst 21562 21563 21513 21591 21596
refl 21559
law 21598
subst 21561 21553 21513 21597 21599
+ 1 21556
= 21557 21601
= 21555 1
+ 237 20645
* 51 11696
+ 4762 21605
= 21606 1
+ 5 20645
+ 17 21605
= 21609 25
spec 56 11650 3119
refl 21608
law 21612
subst 21610 20645 11650 21611 21613
+ 1 21605
= 21606 21615
refl 21604
law 21617
subst 21616 237 5 12485 21618
subst 21607 21608 21508 21614 21619
spec 19986 11650 19987
subst 21603 21604 21508 21620 21621
refl 21554
law 21623
subst 21602 21552 21508 21622 21624
subst 21558 21559 21514 21600 21625
spec 21473 21508 21474
subst 21512 21554 21514 21626 21627
subst 21512 21514 21333 21551 21628
* 21061 13773
* 19355 21172
= 21631 20060
= 21172 1
* 19355 5
* 18762 17
= 21635 1
+ 237 148
+ 4762 146
= 21638 1
+ 5 148
+ 17 146
= 21641 25
refl 21640
law 21643
subst 21642 148 11650 19921 21644
+ 1 146
= 21638 21646
refl 21637
law 21648
subst 21647 237 5 12485 21649
subst 21639 21640 21508 21645 21650
spec 20081 5 20082
subst 21636 21637 21508 21651 21652
= 21172 12427
refl 13773
law 21655
subst 21654 256 19355 19561 21656
subst 21633 21634 21508 21653 21657
refl 21630
law 21659
subst 21632 13773 21508 21658 21660
* 1 21172
= 21322 21662
refl 21316
law 21664
subst 21663 168 21061 21494 21665
subst 21324 21630 21509 21661 21666
subst 21324 21509 21333 21629 21667
subst 21324 21333 21325 21507 21668
subst 21324 21325 4788 21330 21669
subst 21323 21316 4788 21670 21665
* 5163 1
= 21672 21198
= 1 21319
= 21319 1
* 276 256
* 21676 4788
* 716 387
* 21678 5163
* 1 5163
= 21679 21680
spec 9556 256 9557
refl 21677
law 21683
subst 21681 21676 4788 21682 21684
= 1 21679
* 21678 1
* 716 1109
= 21687 21688
spec 9587 256 9588
spec 21689 4788 21690
subst 21686 21677 21317 21691 21684
subst 21675 21677 21146 21685 21692
refl 21317
law 21694
subst 21674 21317 21146 21693 21695
refl 21147
law 21697
subst 21673 21146 21317 21696 21698
subst 21321 4788 21316 21671 21699
* 21172 1
* 4833 21701
* 21322 8846
= 21702 21703
* 16022 59
* 1106 12700
= 21705 21706
all 21707
* 11014 59
* 1649 70
= 21709 21710
all 21711
all 21712
spec 913 168 3119
spec 21713 276 21714
spec 21708 13773 21715
spec 21704 21181 21716
subst 21315 21318 21147 21700 21717
refl 21202
law 21719
subst 21314 21202 21147 21718 21720
refl 21196
law 21722
subst 21313 21147 21202 21721 21723
subst 21201 21204 21187 21311 21724
+ 21193 1
= 21194 21726
refl 21192
law 21728
subst 21727 21145 21148 3119 21729
subst 21195 21196 21187 21725 21730
+ 21174 1
* 5164 21732
+ 21193 21289
= 21733 21734
* 21162 8
+ 21163 21295
= 21736 21737
all 21738
spec 74 4789 3119
spec 21739 21182 21740
spec 21735 1 21741
subst 21190 21192 21187 21731 21742
mp 21188 21189 21743
intro 21744
mp 21180 21184 21745
intro 21746
mp 21171 3119 21747
intro 21748
gen 21749
mp 21151 21160 21750
intro 21751
dne 21752
mp 21144 3119 21753
intro 21754
gen 21755
mp 21044 21135 21756
intro 21757
dne 21758
mp 21041 3119 21759
intro 21760
gen 21761
mp 936 3119 21762
intro 21763
dne 21764
intro 21765
intro 21766
intro 21767
intro 21768
gen 21769
gen 21770
gen 21771
gen 21772
mp 959 21031 21773
intro 21774
* 13503 69
= 21776 1
* 112 83
* 112 69
* 127 21779
= 21780 1
* 112 12383
* 146 148
= 1 21783
spec 21392 70 21393
refl 909
law 21786
subst 21784 909 21782 21785 21787
= 21780 12163
= 21779 1
* 17 148
= 1 21791
= 21791 1
= 21791 70
refl 12383
law 21795
subst 21794 70 12427 20597 21796
subst 21793 20974 20837 20995 21797
subst 21792 12383 20837 21798 21796
* 17 64
= 21362 1
* 1 69
= 21371 59
refl 21802
law 21804
subst 21803 69 8864 8923 21805
* 12427 5
spec 20591 5 20592
* 70 5
= 21383 12427
refl 21809
law 21811
subst 21810 70 12427 20597 21812
= 1 21383
spec 8889 5 20602
subst 21814 21809 21800 21815 21812
subst 21801 21809 21807 21813 21816
subst 21801 21807 21802 21808 21817
subst 21801 21802 20837 21806 21818
= 21779 813
refl 83
law 21821
subst 21820 59 64 12430 21822
subst 21790 21800 20837 21819 21823
subst 21790 20837 12383 21799 21824
refl 21778
law 21826
subst 21789 83 12383 21825 21827
subst 21781 21782 909 21788 21828
spec 19897 59 19898
subst 21777 21778 909 21829 21830
gen 21831
gen 21832
gen 21833
gen 21834
mp 914 21775 21835
intro 21836
spec 896 1 3119
mp 804 21838 3119
* 17 20486
s 21840
= 1676 21841
imp 21842 89
all 21843
imp 21844 89
s 59
* 6 21846
= 21847 900
spec 21843 21846 3119
s 64
* 193 21850
* 1 1
* 1 21852
s 21853
= 21851 21854
subst 8026 5 193 3119 8256
* 6 5
s 21857
* 15700 21858
= 21859 1
+ 21852 21853
+ 21852 21861
+ 21852 21862
+ 1 21863
+ 1 21864
+ 1 21865
+ 51 21866
+ 51 21867
* 193 193
* 193 21869
s 21870
* 6 6
* 6 21872
s 21873
= 1 21874
= 21874 1
+ 21867 51
+ 898 899
+ 898 21878
+ 898 21879
+ 5 21880
+ 5 21881
+ 5 21882
+ 51 21883
+ 21884 51
= 21885 1
+ 21866 51
+ 51 21887
+ 21883 51
+ 51 21889
= 21890 231
= 21889 1
+ 51 21865
+ 1 21893
spec 20016 21865 20018
+ 21865 51
+ 1 21896
+ 21882 51
+ 5 21898
= 21899 8
= 21898 1
+ 51 21864
+ 1 21902
spec 20016 21864 20018
+ 21864 51
+ 1 21905
+ 21881 51
+ 5 21907
= 21908 8
= 21907 1
+ 51 21863
+ 1 21911
spec 20016 21863 20018
+ 21863 51
+ 1 21914
+ 21880 51
+ 5 21916
= 21917 8
= 21916 1
+ 51 21862
+ 21852 21920
+ 898 231
+ 898 1
+ 51 21923
= 21922 21924
+ 20486 8
+ 20486 1
+ 5 21927
= 21926 21928
all 21929
spec 34 21852 3119
spec 21930 51 21931
spec 21925 21862 21932
+ 21862 51
+ 21852 21934
+ 21879 51
+ 898 21936
= 21937 21923
= 21936 1
+ 51 21861
+ 21852 21940
spec 21925 21861 21932
+ 21861 51
+ 21852 21943
+ 21878 51
+ 898 21945
= 21946 21923
= 21945 1
+ 51 21853
+ 21852 21949
spec 21925 21853 21932
+ 21853 51
+ 21852 21952
+ 899 51
+ 898 21954
= 21955 21923
+ 899 1
+ 1 899
= 21957 21958
spec 15 21853 3119
spec 21959 51 21960
refl 21953
law 21962
subst 21956 21952 21949 21961 21963
+ 21878 1
+ 898 21957
= 21965 21966
+ 20486 5
+ 21968 1
= 21969 21926
all 21970
spec 23 21852 3119
spec 21971 21853 21972
spec 21967 51 21973
subst 21948 21953 21950 21964 21974
subst 21948 21950 21940 21951 21975
refl 21944
law 21977
subst 21947 21943 21940 21976 21978
+ 21879 1
+ 898 21965
= 21980 21981
spec 21971 21861 21972
spec 21982 51 21983
subst 21939 21944 21941 21979 21984
subst 21939 21941 21920 21942 21985
refl 21935
law 21987
subst 21938 21934 21920 21986 21988
+ 21880 1
+ 898 21980
= 21990 21991
spec 21971 21862 21972
spec 21992 51 21993
subst 21919 21935 21921 21989 21994
subst 21919 21921 21911 21933 21995
refl 21915
law 21997
subst 21918 21914 21911 21996 21998
+ 21881 1
+ 5 21990
= 22000 22001
spec 22 21863 18576
spec 22002 51 22003
subst 21910 21915 21912 21999 22004
subst 21910 21912 21902 21913 22005
refl 21906
law 22007
subst 21909 21905 21902 22006 22008
+ 21882 1
+ 5 22000
= 22010 22011
spec 22 21864 18576
spec 22012 51 22013
subst 21901 21906 21903 22009 22014
subst 21901 21903 21893 21904 22015
refl 21897
law 22017
subst 21900 21896 21893 22016 22018
+ 21883 1
+ 5 22010
= 22020 22021
spec 22 21865 18576
spec 22022 51 22023
subst 21892 21897 21894 22019 22024
subst 21892 21894 21867 21895 22025
refl 21888
law 22027
subst 21891 21887 21867 22026 22028
+ 21884 1
+ 51 22020
= 22030 22031
spec 10743 21866 10744
spec 22032 51 22033
subst 21886 21888 21868 22029 22034
s 21867
= 1 21885
+ 21867 0
s 22038
+ 21884 0
s 22040
= 22041 193
add0 21867
law 22043
refl 22039
law 22045
subst 22042 22038 21867 22044 22046
addS 21867 0
law 22048
subst 21886 22039 22036 22047 22049
refl 21877
law 22051
subst 22037 21877 22036 22050 22052
= 21874 193
= 21873 1
+ 1 21852
+ 1 22056
+ 51 22057
* 231 22058
+ 5 898
+ 5 22060
+ 51 22061
* 10739 22062
= 22063 1
+ 1 21862
+ 22058 22065
+ 5 21879
+ 22062 22067
= 22068 1
+ 22057 22065
+ 51 22070
+ 22061 22067
+ 51 22072
= 22073 231
= 22072 1
+ 22056 22065
+ 1 22076
+ 22060 22067
+ 5 22078
= 22079 8
= 22078 1
+ 21852 22065
+ 1 22082
+ 898 22067
+ 5 22084
= 22085 8
+ 898 8
+ 5 21923
= 22087 22088
spec 21930 1 21931
spec 22089 21862 22090
refl 22083
law 22092
subst 22086 22082 21864 22091 22093
+ 22060 1
= 22095 22088
spec 22 21852 18576
spec 22096 22065 22097
subst 22081 22083 21865 22094 22098
refl 22077
law 22100
subst 22080 22076 21865 22099 22101
+ 22061 1
+ 5 22095
= 22103 22104
spec 22 22056 18576
spec 22105 22065 22106
subst 22075 22077 21866 22102 22107
refl 22071
law 22109
subst 22074 22070 21866 22108 22110
+ 22062 1
+ 51 22103
= 22112 22113
spec 10743 22057 10744
spec 22114 22065 22115
subst 22069 22071 21867 22111 22116
* 51 22058
* 1 22058
+ 22118 22119
* 51 22062
* 5 22062
+ 22121 22122
= 22123 1
+ 22058 22119
+ 22062 22122
= 22126 22112
= 22122 1
* 1 22057
+ 52 22129
* 5 22061
+ 8697 22131
= 22132 1
+ 1 22129
+ 5 22131
= 22135 8
= 22131 1
* 1 22056
+ 21852 22138
* 5 22060
+ 898 22140
= 22141 21923
* 5 8
+ 898 59
= 22143 22144
spec 73 1 18675
spec 22145 21852 22146
refl 22139
law 22148
subst 22142 22138 21861 22147 22149
spec 22145 22056 22146
subst 22137 22139 21862 22150 22151
refl 22134
law 22153
subst 22136 22129 21862 22152 22154
+ 1 22131
= 22132 22156
refl 22130
law 22158
subst 22157 52 1 8700 22159
subst 22133 22134 22065 22155 22160
spec 18689 22057 18690
subst 22128 22130 22065 22161 22162
refl 22125
law 22164
subst 22127 22119 22065 22163 22165
+ 1 22122
= 22123 22167
= 22121 1
* 51 22057
+ 20642 22170
* 51 22061
+ 20642 22172
= 22173 1
+ 51 22170
+ 51 22172
= 22176 231
= 22172 1
* 51 22056
+ 55 22179
* 51 22060
+ 237 22181
= 22182 1
+ 1 22179
+ 5 22181
= 22185 8
= 22181 1
* 51 21852
+ 55 22188
* 51 898
+ 237 22190
= 22191 1
+ 1 22188
+ 5 22190
= 22194 8
spec 56 21852 3119
refl 22193
law 22197
subst 22195 22188 21852 22196 22198
+ 1 22190
= 22191 22200
refl 22189
law 22202
subst 22201 55 1 12866 22203
subst 22192 22193 22056 22199 22204
spec 12318 1 12319
spec 12317 21852 22206
subst 22187 22189 22056 22205 22207
refl 22184
law 22209
subst 22186 22179 22056 22208 22210
+ 1 22181
= 22182 22212
refl 22180
law 22214
subst 22213 55 1 12866 22215
subst 22183 22184 22057 22211 22216
spec 12317 22056 22206
subst 22178 22180 22057 22217 22218
refl 22175
law 22220
subst 22177 22170 22057 22219 22221
+ 1 22172
= 22173 22223
refl 22171
law 22225
subst 22224 20642 51 20657 22226
subst 22174 22175 22058 22222 22227
spec 20664 22057 20665
subst 22169 22171 22058 22228 22229
refl 22120
law 22231
subst 22168 22118 22058 22230 22232
subst 22124 22125 22066 22166 22233
spec 11101 1 11102
spec 11100 22058 22235
subst 22064 22120 22066 22234 22236
subst 22064 22066 21867 22117 22237
* 231 21869
* 10739 21872
= 22240 11098
= 21872 1
* 231 231
* 10739 10739
= 22244 1
+ 231 22056
spec 10742 22056 21101
* 1 231
+ 20662 22248
* 51 10739
* 5 10739
+ 22250 22251
= 22252 1
+ 231 22248
+ 10739 22251
= 22255 10740
= 22251 1
+ 52 21852
+ 8697 898
+ 1 898
= 22259 22260
refl 22258
law 22262
subst 22261 52 1 8700 22263
spec 18689 1 18690
subst 22257 22258 22056 22264 22265
refl 22254
law 22267
subst 22256 22248 22056 22266 22268
+ 1 22251
= 22252 22270
= 22250 1
+ 20642 237
= 22273 1
+ 51 55
+ 51 237
= 22276 231
refl 22275
law 22278
subst 22277 55 1 12866 22279
+ 1 237
= 22273 22281
refl 20663
law 22283
subst 22282 20642 51 20657 22284
subst 22274 22275 231 22280 22285
spec 20664 1 20665
subst 22272 20663 231 22286 22287
refl 22249
law 22289
subst 22271 20662 231 22288 22290
subst 22253 22254 22246 22269 22291
spec 11100 231 22235
subst 22245 22249 22246 22292 22293
subst 22245 22246 22058 22247 22294
* 231 193
* 10739 6
= 22297 11098
refl 22296
law 22299
subst 22298 193 231 21124 22300
* 1 6
= 21872 22302
refl 21869
law 22304
subst 22303 193 231 21124 22305
subst 22242 22296 22243 22301 22306
subst 22242 22243 22058 22295 22307
refl 22239
law 22309
subst 22241 21869 22058 22308 22310
* 1 21872
= 21873 22312
refl 21870
law 22314
subst 22313 193 231 21124 22315
subst 22055 22239 22059 22311 22316
subst 22055 22059 21867 22238 22317
refl 21871
law 22319
subst 22054 21870 21867 22318 22320
subst 21876 22036 21877 22053 22321
subst 21876 21877 21868 22035 22322
subst 21875 21871 21868 22323 22320
+ 51 231
+ 51 22056
* 22325 22326
+ 51 10739
+ 51 22060
* 22328 22329
= 22330 1
+ 1 22065
+ 51 22332
+ 22326 22333
+ 5 22067
+ 51 22335
+ 22329 22336
= 22337 1
+ 22056 22333
+ 51 22339
+ 22060 22336
+ 51 22341
= 22342 231
= 22341 1
+ 21852 22333
+ 1 22345
+ 898 22336
+ 5 22347
= 22348 8
= 22347 1
+ 21852 22332
+ 51 22351
+ 898 22335
+ 51 22353
= 22354 231
= 22353 1
spec 22089 22065 22090
subst 22356 22083 21865 22094 22357
refl 22352
law 22359
subst 22355 22351 21865 22358 22360
spec 21925 22332 21932
subst 22350 22352 21893 22361 22362
refl 22346
law 22364
subst 22349 22345 21893 22363 22365
spec 22096 22333 22097
subst 22344 22346 21894 22366 22367
subst 22344 21894 21867 21895 22368
refl 22340
law 22370
subst 22343 22339 21867 22369 22371
+ 22329 1
+ 51 22095
= 22373 22374
spec 10743 22056 10744
spec 22375 22333 22376
subst 22338 22340 21868 22372 22377
* 51 22326
* 231 22326
+ 22379 22380
* 51 22329
* 10739 22329
+ 22382 22383
= 22384 1
+ 22326 22380
+ 22329 22383
= 22387 22373
= 22383 1
+ 1 21861
+ 22326 22390
+ 5 21878
+ 22329 22392
= 22393 1
+ 22056 22390
+ 51 22395
+ 22060 22392
+ 51 22397
= 22398 231
= 22397 1
+ 21852 22390
+ 1 22401
+ 898 22392
+ 5 22403
= 22404 8
spec 22089 21861 22090
refl 22402
law 22407
subst 22405 22401 22065 22406 22408
spec 22096 22390 22097
subst 22400 22402 22332 22409 22410
refl 22396
law 22412
subst 22399 22395 22332 22411 22413
spec 22375 22390 22376
subst 22394 22396 22333 22414 22415
* 1 22326
+ 22379 22417
* 5 22329
+ 22382 22419
= 22420 1
+ 22326 22417
+ 22329 22419
= 22423 22373
= 22419 1
+ 52 22138
+ 8697 22140
= 22427 1
+ 1 22138
+ 5 22140
= 22430 8
refl 22429
law 22432
subst 22431 22138 21861 22147 22433
+ 1 22140
= 22427 22435
refl 22426
law 22437
subst 22436 52 1 8700 22438
subst 22428 22429 22390 22434 22439
spec 18689 22056 18690
subst 22425 22426 22390 22440 22441
refl 22422
law 22443
subst 22424 22417 22390 22442 22444
+ 1 22419
= 22420 22446
= 22382 1
+ 20642 22179
+ 20642 22181
= 22450 1
+ 51 22179
+ 51 22181
= 22453 231
refl 22452
law 22455
subst 22454 22179 22056 22208 22456
= 22450 22212
refl 22449
law 22459
subst 22458 20642 51 20657 22460
subst 22451 22452 22326 22457 22461
spec 20664 22056 20665
subst 22448 22449 22326 22462 22463
refl 22418
law 22465
subst 22447 22379 22326 22464 22466
subst 22421 22422 22391 22445 22467
spec 11100 22326 22235
subst 22389 22418 22391 22468 22469
subst 22389 22391 22333 22416 22470
refl 22386
law 22472
subst 22388 22380 22333 22471 22473
+ 1 22383
= 22384 22475
refl 22381
law 22477
subst 22476 22379 22326 22464 22478
subst 22385 22386 22334 22474 22479
* 22328 1
+ 55 11098
= 22481 22482
spec 11101 231 11102
spec 22483 22326 22484
subst 22331 22381 22334 22480 22485
subst 22331 22334 21868 22378 22486
* 193 1
s 22488
* 22325 22489
* 22328 21858
= 22491 22481
= 21858 1
+ 22056 51
+ 22060 51
= 22495 1
+ 51 21852
+ 1 22497
spec 20016 21852 20018
+ 21852 51
+ 1 22500
+ 898 51
+ 5 22502
= 22503 8
= 21923 22260
spec 15 21852 3119
spec 22505 51 22506
refl 22501
law 22508
subst 22504 22500 22497 22507 22509
spec 22096 51 22097
subst 22496 22501 22498 22510 22511
subst 22496 22498 22326 22499 22512
s 22056
= 1 22495
+ 22056 0
s 22516
+ 22060 0
s 22518
= 22519 193
add0 22056
law 22521
refl 22517
law 22523
subst 22520 22516 22056 22522 22524
addS 22056 0
law 22526
subst 22496 22517 22514 22525 22527
refl 22494
law 22529
subst 22515 22494 22514 22528 22530
= 21858 193
= 21857 1
* 231 1
* 10739 5
= 22535 1
+ 55 21852
+ 237 898
= 22538 22260
refl 22537
law 22540
subst 22539 55 1 12866 22541
spec 11100 1 22235
subst 22536 22537 22056 22542 22543
= 21857 64
refl 22488
law 22546
subst 22545 193 231 21124 22547
subst 22533 22534 22056 22544 22548
refl 22489
law 22550
subst 22532 22488 22056 22549 22551
subst 22493 22514 22494 22531 22552
subst 22493 22494 22326 22513 22553
refl 22490
law 22555
subst 22492 22489 22326 22554 22556
* 1 21858
= 21859 22558
s 193
= 15700 1
+ 231 51
+ 10739 51
= 22563 1
+ 51 21105
+ 51 21077
= 22566 231
refl 22565
law 22568
subst 22567 21105 231 21107 22569
spec 10742 51 21101
subst 22564 22565 22325 22570 22571
s 231
= 1 22563
+ 231 0
s 22575
+ 10739 0
s 22577
= 22578 193
add0 231
law 22580
refl 22576
law 22582
subst 22579 22575 231 22581 22583
addS 231 0
law 22585
subst 22564 22576 22573 22584 22586
refl 22562
law 22588
subst 22574 22562 22573 22587 22589
= 15700 193
refl 22560
law 22592
subst 22591 193 231 21124 22593
subst 22561 22573 22562 22590 22594
subst 22561 22562 22325 22572 22595
* 22560 22489
refl 22597
law 22598
subst 22559 22560 22325 22596 22599
subst 21860 22490 22327 22557 22600
subst 21860 22327 21868 22487 22601
subst 21860 21868 21871 22324 22602
subst 21855 193 5 21856 22603
mp 21848 21849 22604
intro 22605
mp 21845 3119 22606
intro 22607
gen 22608
mp 196 21839 22609
intro 22610
dne 22611
intro 22612
gen 22613
mp 906 21837 22614
intro 22615
spec 8755 1 8756
mp 804 22617 3119
mp 6242 22618 6505
intro 22619
mp 192 6517 22620
intro 22621
gen 22622
mp 897 22616 22623
intro 22624
imp 884 89
all 22626
= 17304 17
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
imp 1154 22632
imp 22633 89
imp 22634 89
all 22635
imp 22636 89
* 193 5
spec 874 22638 3119
spec 22637 17 22639
imp 1162 89
all 22641
imp 22642 89
spec 22641 1 3119
imp 17311 1162
* 939 1
+ 22646 5
= 22647 276
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
imp 4441 22652
imp 22653 89
imp 22654 4450
all 22655
= 877 716
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
imp 315 22661
imp 22662 89
= 716 317
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
imp 315 22668
imp 22669 89
imp 22663 22670
all 22671
all 22672
spec 888 112 3119
spec 22673 17 22674
spec 22656 5 22675
spec 22645 1 22676
mp 884 22677 3119
mp 324 22644 22678
intro 22679
mp 22643 3119 22680
intro 22681
gen 22682
mp 22627 22640 22683
intro 22684
dne 22685
gen 22686
gen 22687
gen 22688
mp 895 22625 22689
intro 22690
mp 883 3119 17434
intro 22692
dne 22693
mp 315 3119 22694
mp 881 3119 3119
intro 22696
intro 22697
mp 883 3119 22698
intro 22699
dne 22700
spec 267 1 3119
= 1 17447
subst 22703 877 127 3119 17455
subst 13736 877 317 17456 22704
mp 318 22702 22705
intro 22706
mp 269 3119 22707
intro 22708
gen 22709
mp 880 22701 22710
intro 22711
dne 22712
mp 321 22695 22713
intro 22714
intro 22715
gen 22716
gen 22717
gen 22718
gen 22719
mp 889 22691 22720
intro 22721
= 863 168
imp 22723 89
all 22724
imp 22725 89
imp 22726 89
imp 861 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
imp 873 22732
all 22733
= 7 168
imp 22735 89
all 22736
imp 22737 89
+ 1676 5
= 22739 0
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
imp 22738 22744
imp 22745 89
imp 22746 89
all 22747
imp 22748 89
ind 873
+ 58 0
= 22751 0
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
imp 235 22756
imp 22757 89
spec 22747 0 3119
mp 235 3119 21046
* 193 0
+ 22761 0
= 22762 0
spec 22753 0 3119
* 6 0
+ 22765 0
= 22766 1
mul0 193
law 22768
add0 22761
law 22770
subst 22767 22761 0 22769 22771
mp 22763 22764 22772
intro 22773
mp 22755 22760 22774
intro 22775
mp 22758 22759 22776
intro 22777
mp 22749 22750 22778
+ 1109 5
= 22780 256
imp 22781 89
all 22782
imp 22783 89
imp 22784 89
imp 8270 22785
imp 22786 89
imp 22787 89
all 22788
imp 22789 89
mp 867 3119 3119
intro 22791
intro 22792
mp 869 3119 22793
intro 22794
dne 22795
+ 9857 5
= 22797 387
imp 22798 89
all 22799
imp 22800 89
imp 22801 89
imp 2927 22802
imp 22803 89
imp 22804 89
all 22805
imp 22806 89
= 6 256
imp 22808 89
= 7277 387
imp 22810 89
all 22811
imp 22812 89
+ 1109 168
= 22814 256
imp 22815 89
all 22816
imp 22817 89
imp 22818 89
imp 22813 22819
imp 22820 89
spec 22805 6 3119
imp 21076 89
imp 22823 7340
imp 14336 22824
spec 210 6 3119
spec 22825 256 22826
mp 16691 22827 3119
mp 22809 22828 3119
mp 22813 3119 22829
+ 862 6
= 22831 168
spec 22816 1 3119
+ 1106 168
= 22834 1
s 863
s 17477
= 22837 193
refl 22836
law 22839
subst 22838 863 17 3119 22840
addS 862 5
law 22842
subst 22835 22836 168 22841 22843
mp 22832 22833 22844
intro 22845
mp 22818 22830 22846
intro 22847
mp 22821 22822 22848
intro 22849
mp 22807 3119 22850
intro 22851
+ 1109 0
= 22853 256
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 9722 22858
imp 22859 89
spec 22805 0 3119
spec 235 112 3119
mp 9722 3119 22862
* 256 193
+ 22864 0
= 22865 168
spec 22855 193 3119
+ 17880 0
= 22868 1
+ 862 256
= 17725 1
+ 64 1
+ 64 168
= 22872 22873
= 1 387
= 1 168
refl 6
law 22877
subst 22876 6 256 3119 22878
refl 256
law 22880
subst 22875 256 6 22879 22881
+ 58 6
refl 22883
law 22884
subst 22874 6 256 22882 22885
subst 22871 22831 168 22844 22886
mulS 256 1
law 22888
add0 22864
law 22890
subst 22869 22864 22870 22889 22891
subst 22869 22870 168 22887 22892
mp 22866 22867 22893
intro 22894
mp 22857 22863 22895
intro 22896
mp 22860 22861 22897
intro 22898
mp 22807 3119 22899
intro 22900
mp 22809 22852 22901
intro 22902
dne 22903
mp 22807 3119 22904
intro 22905
gen 22906
mp 866 22796 22907
intro 22908
dne 22909
intro 22910
mp 869 3119 17616
intro 22912
dne 22913
mp 861 22911 22914
mp 22790 3119 22915
intro 22916
gen 22917
mp 872 3119 22918
intro 22919
dne 22920
intro 22921
gen 22922
mp 22734 22779 22923
gen 22924
mp 875 22722 22925
intro 22926
imp 7345 843
imp 804 22928
all 22929
imp 22930 847
imp 22931 89
imp 22932 89
imp 804 22933
imp 22934 89
imp 22935 89
all 22936
imp 22937 89
imp 855 22938
all 22939
imp 6439 843
imp 804 22941
all 22942
imp 22943 200
imp 22944 89
imp 22945 89
imp 804 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
ind 855
= 59 168
imp 22953 89
all 22954
imp 22955 89
imp 6439 22956
imp 804 22957
all 22958
imp 102 89
imp 22959 22960
imp 22961 89
imp 22962 89
imp 235 22963
imp 22964 89
spec 22949 193 3119
= 231 0
imp 22967 89
all 22968
imp 22969 89
spec 181 0 3119
imp 108 804
imp 800 22972
all 22973
spec 125 51 3119
spec 22974 1 22975
spec 22973 0 22976
mp 804 22977 3119
mp 6439 22978 3119
mp 22970 22971 22979
intro 22980
dne 22981
intro 22982
intro 22983
gen 22984
mp 22959 3119 22985
mp 102 22986 17286
intro 22987
mp 22962 22760 22988
intro 22989
mp 22965 22966 22990
intro 22991
mp 22951 22952 22992
= 8 387
imp 22994 89
all 22995
imp 22996 89
imp 22997 843
imp 804 22998
all 22999
imp 1173 89
imp 23000 23001
imp 23002 89
imp 23003 89
imp 804 23004
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
* 5 168
= 231 23010
imp 23011 89
all 23012
imp 23013 89
* 17 256
= 59 23015
imp 23016 89
all 23017
imp 23018 89
imp 7345 23019
imp 804 23020
all 23021
= 113 23010
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
imp 23022 23027
imp 23028 89
imp 23029 89
imp 23014 23030
imp 23031 89
spec 23007 22302 3119
= 231 168
imp 23034 89
all 23035
imp 23036 89
spec 811 1 3119
spec 810 6 23038
mp 804 23039 3119
spec 235 5 3119
mp 23037 23040 23041
mp 23014 3119 23042
imp 22876 89
= 70 112
imp 23045 89
all 23046
imp 23047 89
= 70 148
imp 23049 89
all 23050
imp 23051 89
imp 23048 23052
spec 824 1 3119
spec 823 5 23054
spec 23053 168 23055
imp 922 974
imp 804 23057
spec 23058 1 3119
mp 804 23059 3119
spec 826 17 5318
spec 209 168 5316
mp 7345 23062 3119
mp 23044 23063 3119
mp 861 23061 23064
mp 839 23060 23065
mp 843 23056 23066
mp 23019 3119 23067
intro 23068
= 64 23010
spec 23017 5 3119
= 12427 23015
subst 5366 1 168 3119 5368
* 1 256
= 862 23074
spec 66 168 3119
spec 23075 5 23076
subst 23072 168 1 23073 23077
mp 23070 23071 23078
intro 23079
mp 23019 3119 23080
intro 23081
mp 23044 23069 23082
intro 23083
dne 23084
intro 23085
intro 23086
gen 23087
mp 23022 3119 23088
= 8 23010
imp 23090 89
all 23091
imp 23092 89
spec 16481 1 16482
spec 18120 22302 23094
mp 121 23095 3119
spec 834 1 3119
spec 833 6 23097
mp 23037 23098 23041
mp 23093 23096 23099
mp 23026 23089 23100
intro 23101
mp 23029 23043 23102
intro 23103
mp 23032 23033 23104
intro 23105
intro 23106
mp 121 3119 3119
intro 23108
intro 23109
mp 848 3119 23110
intro 23111
dne 23112
mp 121 23107 23113
intro 23114
mp 846 3119 3119
intro 23116
intro 23117
mp 848 3119 23118
intro 23119
dne 23120
mp 846 23115 23121
intro 23122
mp 849 3119 3119
intro 23124
intro 23125
mp 851 3119 23126
intro 23127
dne 23128
mp 849 23123 23129
intro 23130
mp 851 3119 16652
intro 23132
dne 23133
mp 804 23131 23134
intro 23135
mp 852 23136 3119
mp 23009 3119 23137
intro 23138
gen 23139
mp 854 3119 23140
intro 23141
dne 23142
intro 23143
gen 23144
mp 22940 22993 23145
gen 23146
mp 857 22927 23147
intro 23148
+ 18629 1
= 23150 69
imp 23151 89
all 23152
imp 23153 89
= 25 18629
imp 23155 89
all 23156
imp 23157 89
= 113 19400
imp 23159 89
all 23160
imp 23161 89
+ 19400 1
= 23163 5
imp 23164 89
all 23165
imp 23166 89
imp 23167 121
imp 23162 23168
spec 18121 8697 18122
spec 23169 59 23170
= 5 8697
spec 17973 8697 17974
= 1 18629
refl 8697
law 23175
subst 23174 8697 5 18647 23176
mp 23172 23173 23177
mp 23158 23171 23178
= 23163 148
imp 23180 89
all 23181
imp 23182 89
imp 804 23183
imp 8035 23184
= 147 19411
imp 23186 89
all 23187
imp 23188 89
imp 108 23189
imp 8091 23190
all 23191
= 2302 112
imp 23193 89
all 23194
imp 23195 89
+ 8869 1
= 23197 148
imp 23198 89
all 23199
imp 23200 89
imp 108 23201
imp 23196 23202
all 23203
all 23204
spec 157 5 3119
spec 23205 5 23206
spec 23192 51 23207
spec 23185 1 23208
mp 8426 23209 16685
mp 804 23210 3119
mp 23154 23179 23211
intro 23212
gen 23213
gen 23214
mp 835 23149 23215
intro 23216
+ 21079 1
= 23218 21077
imp 23219 89
all 23220
imp 23221 89
= 11173 18
imp 23223 89
all 23224
imp 23225 89
imp 23226 18118
all 23227
spec 166 5 3119
spec 23228 1 23229
spec 164 51 23230
= 169 21077
imp 23232 89
all 23233
imp 23234 89
= 23218 168
imp 23236 89
all 23237
imp 23238 89
+ 19544 1
= 23240 256
imp 23241 89
all 23242
imp 23243 89
= 23240 5
imp 23245 89
all 23246
imp 23247 89
imp 14336 23248
imp 23244 23249
+ 18784 1
= 23251 17
imp 23252 89
all 23253
imp 23254 89
= 23251 5
imp 23256 89
all 23257
imp 23258 89
imp 108 23259
imp 23255 23260
all 23261
spec 125 21077 3119
spec 23262 6 23263
spec 23250 21105 23264
= 21077 6
imp 21081 23248
spec 110 21077 3119
spec 23267 6 23268
subst 22876 6 10739 21094 22878
subst 21081 10739 6 23270 21078
mp 23266 23269 23271
mp 23239 23265 23272
= 7 21077
imp 23274 89
all 23275
imp 23276 89
= 426 168
imp 23278 89
all 23279
imp 23280 89
imp 186 14336
imp 23281 23282
spec 14341 193 14342
spec 23283 21105 23284
mp 173 23285 3119
= 193 21105
imp 21104 186
spec 110 193 3119
spec 23288 21105 23289
subst 21108 21105 231 21107 21122
subst 21104 231 21105 23291 21124
mp 23287 23290 23292
mp 23277 23286 23293
mp 23235 23273 23294
mp 23222 23231 23295
intro 23296
gen 23297
gen 23298
mp 828 23217 23299
intro 23300
= 12163 907
imp 23302 89
all 23303
imp 23304 89
* 112 64
= 23306 69
spec 23303 64 3119
* 127 8864
= 23309 1
* 813 5
* 19411 17
= 23312 12427
refl 23311
law 23314
subst 23313 813 17 3119 23315
= 1 23312
spec 12148 1 12149
spec 19446 5 23318
subst 23317 23311 23306 23319 23315
subst 23310 23311 69 23316 23320
mp 23307 23308 23321
intro 23322
mp 23305 3119 23323
intro 23324
gen 23325
mp 816 3119 23326
intro 23327
dne 23328
intro 23329
gen 23330
gen 23331
gen 23332
mp 825 23301 23333
intro 23334
+ 20642 1
= 23336 69
imp 23337 89
all 23338
imp 23339 89
= 231 20642
imp 23341 89
all 23342
imp 23343 89
= 23336 5
imp 23345 89
all 23346
imp 23347 89
imp 23348 804
imp 23344 23349
spec 22974 20642 22975
spec 23350 59 23351
= 51 20642
= 51 1
imp 23354 804
spec 110 51 3119
spec 23355 20642 23356
= 1 20642
refl 20642
law 23359
subst 23358 20642 51 20657 23360
mp 23353 23357 23361
mp 23344 23352 23362
= 23336 148
imp 23364 89
all 23365
imp 23366 89
imp 804 23367
imp 1036 23368
= 18178 19411
imp 23370 89
all 23371
imp 23372 89
imp 108 23373
imp 918 23374
all 23375
spec 18193 5 18194
spec 23376 51 23377
spec 23369 1 23378
mp 800 23379 3119
mp 804 23380 3119
mp 23340 23363 23381
intro 23382
intro 23383
gen 23384
gen 23385
mp 812 23335 23386
intro 23387
= 51 297
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
imp 296 23393
imp 23394 89
= 51 317
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
imp 315 23400
imp 23401 89
= 51 336
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
imp 334 23407
imp 23408 89
imp 23402 23409
imp 781 23410
all 23411
all 23412
imp 23395 89
imp 23413 23414
imp 23415 89
imp 23416 89
imp 23395 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
spec 794 51 3119
s 20642
= 292 23424
imp 23425 89
all 23426
imp 23427 89
* 1 23424
+ 23429 51
= 51 23430
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
imp 23428 23435
imp 23436 89
* 168 51
s 23438
= 7 23439
imp 23440 89
all 23441
imp 23442 89
* 1 23439
+ 23444 5
= 51 23445
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
imp 23443 23450
imp 23451 89
* 328 51
s 23453
= 327 23454
imp 23455 89
all 23456
imp 23457 89
* 1 23454
+ 23459 325
= 51 23460
imp 23461 89
all 23462
imp 23463 89
imp 23464 89
imp 23458 23465
imp 23466 89
imp 23452 23467
imp 781 23468
all 23469
all 23470
imp 23437 89
imp 23471 23472
imp 23473 89
imp 23474 89
imp 23437 23475
imp 23476 89
spec 23420 51 3119
+ 291 0
= 23479 23424
spec 23426 0 3119
= 23479 1
+ 51 51
= 1 23424
= 23424 1
= 1 23483
= 23483 1
+ 51 0
s 23488
= 23489 193
refl 23489
law 23491
subst 23490 23488 51 8278 23492
addS 51 0
law 23494
subst 23487 23489 291 23493 23495
refl 23483
law 23497
subst 23486 23483 291 23496 23498
= 23424 193
refl 23424
law 23501
subst 23500 20642 51 20657 23502
subst 23485 291 23483 23499 23503
subst 23484 23424 23483 23504 23502
+ 23483 0
add0 23483
law 23507
= 23479 21110
refl 23479
law 23510
subst 23509 291 23483 23499 23511
subst 23482 23506 23483 23508 23512
subst 23482 23483 23424 23505 23513
mp 23480 23481 23514
intro 23515
mp 23428 3119 23516
* 0 23424
+ 23518 51
= 51 23519
spec 23432 0 3119
= 1 23519
= 23519 1
+ 0 51
spec 3 51 3119
= 23519 21105
= 23518 1
* 0 23483
spec 49 23483 3119
= 23518 48
refl 23518
law 23531
subst 23530 23424 23483 23504 23532
subst 23527 23528 0 23529 23533
refl 23519
law 23535
subst 23526 23518 0 23534 23536
subst 23523 23524 51 23525 23537
subst 23522 23519 51 23538 23536
mp 23520 23521 23539
intro 23540
mp 23434 23517 23541
intro 23542
mp 23437 3119 23543
mp 23471 3119 16735
mp 23437 23545 23543
intro 23546
mp 23474 23544 23547
intro 23548
mp 23477 23478 23549
intro 23550
mp 23422 23423 23551
intro 23552
mp 796 23388 23553
intro 23554
mp 671 3119 6272
spec 14341 1 14342
spec 20153 5 23557
mp 186 23558 3119
mp 204 23559 3119
mp 8421 16721 23560
intro 23561
dne 23562
intro 23563
mp 771 23556 23564
intro 23565
intro 23566
gen 23567
gen 23568
mp 777 23555 23569
intro 23570
= 0 244
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
imp 242 23576
imp 23577 89
= 0 265
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
imp 262 23583
imp 23584 89
= 3187 276
imp 23586 89
all 23587
imp 23588 89
imp 23589 191
= 282 287
imp 23591 89
all 23592
imp 23593 89
= 288 389
imp 3221 463
imp 23596 89
imp 23597 89
imp 23595 23598
imp 23599 89
imp 23600 89
all 23601
imp 23602 89
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
all 23610
imp 23611 89
imp 23594 23612
imp 23613 89
imp 23590 23614
imp 23615 89
imp 23616 498
imp 23617 89
imp 23618 89
all 23619
imp 23620 89
imp 6991 191
= 3253 263
imp 23623 89
all 23624
imp 23625 89
= 3258 418
imp 551 3286
imp 23628 89
imp 23629 89
imp 23627 23630
imp 23631 89
imp 23632 89
all 23633
imp 23634 89
imp 23635 89
all 23636
imp 23637 89
imp 23638 89
all 23639
imp 23640 89
imp 23641 89
all 23642
imp 23643 89
imp 23626 23644
imp 23645 89
imp 23622 23646
imp 23647 89
imp 23648 612
imp 23649 89
imp 23650 89
imp 23621 23651
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
imp 23656 89
all 23657
imp 23658 89
= 0 634
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
imp 632 23664
imp 23665 89
imp 23666 89
imp 23659 23667
imp 23668 89
imp 23669 89
imp 23585 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 255 23678
all 23679
imp 23680 89
imp 23578 23681
imp 23682 89
imp 23683 89
imp 23578 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
spec 665 0 3119
* 51 0
s 23691
= 231 23692
imp 23693 89
all 23694
imp 23695 89
* 1 23692
+ 23697 0
= 0 23698
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
imp 23696 23703
imp 23704 89
* 256 0
s 23706
= 169 23707
imp 23708 89
all 23709
imp 23710 89
* 1 23707
+ 23712 17
= 0 23713
imp 23714 89
all 23715
imp 23716 89
imp 23717 89
imp 23711 23718
imp 23719 89
* 626 0
s 23721
= 625 23722
imp 23723 89
all 23724
imp 23725 89
* 1 23722
+ 23727 18
= 0 23728
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
imp 23726 23733
imp 23734 89
imp 23735 89
imp 2705 23736
imp 23737 89
imp 23738 89
imp 23720 23739
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
imp 255 23747
all 23748
imp 23749 89
imp 23705 23750
imp 23751 89
imp 23752 89
imp 23705 23753
imp 23754 89
spec 23687 0 3119
spec 235 23691 3119
mp 23696 3119 23757
* 0 23692
+ 23759 0
= 0 23760
spec 23700 0 3119
= 1 23760
= 23760 1
+ 0 0
= 23760 21110
= 23759 1
* 0 51
spec 49 51 3119
= 23759 48
= 23692 193
mul0 51
law 23772
refl 23692
law 23774
subst 23771 23691 0 23773 23775
refl 23759
law 23777
subst 23770 23692 51 23776 23778
subst 23767 23768 0 23769 23779
refl 23760
law 23781
subst 23766 23759 0 23780 23782
subst 23764 23765 0 8356 23783
subst 23763 23760 0 23784 23782
mp 23761 23762 23785
intro 23786
mp 23702 23758 23787
intro 23788
mp 23705 3119 23789
mp 23749 23790 20164
intro 23791
mp 23752 23790 23792
intro 23793
mp 23755 23756 23794
intro 23795
mp 23689 23690 23796
intro 23797
gen 23798
gen 23799
mp 669 23571 23800
intro 23801
imp 97 235
spec 175 0 3119
spec 23803 1 23804
mp 97 23805 6471
gen 23806
mp 236 23802 23807
intro 23808
imp 117 89
= 221 220
* 112 193
= 220 23812
imp 23813 7386
imp 2003 23814
= 23812 221
= 112 5
imp 23816 23817
imp 18118 23818
all 23819
spec 226 5 3119
spec 23820 17 23821
spec 23815 1 23822
imp 23001 922
spec 206 17 3119
spec 23824 5 23825
mp 23810 23826 3119
mp 933 23823 23827
* 112 6
= 1 23829
refl 220
law 23831
subst 23830 220 221 3119 23832
mp 23811 23828 23833
subst 8026 5 17 23834 8256
mp 37 3119 23835
intro 23836
= 23812 220
imp 23838 7384
imp 132 23839
* 127 193
= 23841 221
= 127 5
imp 23842 23843
imp 16478 23844
all 23845
spec 226 17 3119
spec 23846 5 23847
spec 23840 1 23848
mp 117 23849 3119
mp 222 23850 3119
mp 37 3119 23851
intro 23852
mp 23810 23837 23853
intro 23854
dne 23855
intro 23856
gen 23857
gen 23858
gen 23859
mp 230 23809 23860
intro 23861
= 22302 0
= 127 128
= 1 8533
refl 8464
law 23866
subst 23865 8464 112 19551 23867
subst 23864 0 1 6505 23868
subst 8855 113 17 3119 23869
intro 23870
= 22872 0
= 12416 0
imp 23873 191
spec 218 64 3119
spec 23874 1 23875
+ 8864 5
= 23877 1
= 1 23010
mulS 1 5
law 23880
refl 22302
law 23882
subst 23879 22302 22872 23881 23883
subst 23878 22302 0 3119 23884
mp 23872 23876 23885
mp 191 23871 23886
intro 23887
+ 23829 22302
+ 23829 0
= 23889 23890
+ 1 23010
= 23892 21110
= 23010 0
imp 23893 23894
+ 1 23015
= 23896 13
= 23015 5
imp 23897 23898
all 23899
spec 46 22302 3119
spec 23900 0 23901
spec 23895 23829 23902
* 127 168
+ 23904 23010
= 23905 1
* 113 6
* 11172 168
= 23908 1
* 17 6
* 112 168
= 23911 1
+ 23904 0
= 1 23913
add0 23829
law 23915
refl 23890
law 23917
subst 23914 23890 23829 23916 23918
= 1 23904
refl 23829
law 23921
subst 23920 23829 23910 3119 23922
subst 23912 23829 23890 23919 23923
* 1 168
= 23908 23925
refl 23907
law 23927
subst 23926 113 17 3119 23928
subst 23909 23910 23890 23924 23929
+ 11650 112
+ 64 23931
+ 1 23932
= 1 23908
* 16488 10739
+ 5 127
* 23936 21061
= 23937 1
+ 1 64
+ 23939 23931
+ 21336 1
+ 5 12416
= 23941 23942
spec 22 64 18576
spec 23943 23931 23944
* 1 10739
* 112 10739
+ 23946 23947
* 5 21061
* 127 21061
+ 23949 23950
= 23951 1
+ 23939 23947
+ 21336 23950
= 23954 23941
= 23950 1
+ 112 11650
spec 19002 11650 19003
+ 19400 148
* 127 51
+ 23960 146
= 23961 1
+ 112 148
+ 127 146
= 23964 128
refl 23963
law 23966
subst 23965 148 11650 19921 23967
= 23961 21646
spec 53 112 3119
refl 23959
law 23971
subst 23969 19400 112 23970 23972
subst 23962 23963 23957 23968 23973
* 127 231
+ 23960 12163
= 23975 23976
spec 21414 51 21415
spec 23977 5 23978
subst 23956 23959 23957 23974 23979
subst 23956 23957 23931 23958 23980
refl 23953
law 23982
subst 23955 23947 23931 23981 23983
+ 1 23950
= 23951 23985
= 23949 1
+ 52 64
+ 8697 8864
+ 1 8864
= 23989 23990
refl 23988
law 23992
subst 23991 52 1 8700 23993
spec 18689 5 18690
subst 23987 23988 23939 23994 23995
refl 23948
law 23997
subst 23986 23946 23939 23996 23998
subst 23952 23953 23940 23984 23999
* 23936 1
+ 59 12163
= 24001 24002
spec 79 112 18700
spec 24003 10739 24004
subst 23938 23948 23940 24000 24005
subst 23938 23940 23933 23945 24006
* 16488 6
* 23936 168
= 24009 24001
refl 24008
law 24011
subst 24010 6 10739 21094 24012
spec 19002 1 19003
subst 23926 113 16488 24014 23928
subst 23909 24008 23935 24013 24015
subst 23909 23935 23933 24007 24016
subst 23934 23907 23933 24017 23928
+ 23931 23939
+ 11696 127
+ 24020 21336
= 24021 1
+ 64 112
+ 1 24023
+ 11650 24024
+ 8864 127
+ 5 24026
+ 11696 24027
= 24028 1
+ 11650 24023
+ 1 24030
+ 11696 24026
+ 5 24032
= 24033 8
+ 11696 12416
+ 8864 20520
= 24035 24036
spec 21538 64 21539
spec 24037 112 24038
refl 24031
law 24040
subst 24034 24030 23932 24039 24041
spec 21538 1 21539
spec 20522 24023 24043
subst 24029 24031 23933 24042 24044
+ 112 23939
+ 11650 24046
+ 127 21336
+ 11696 24048
= 24049 20520
= 24048 1
+ 112 64
+ 1 24052
+ 127 8864
+ 5 24054
= 24055 8
spec 19002 64 19003
refl 24053
law 24058
subst 24056 24052 24023 24057 24059
spec 19023 64 19024
subst 24051 24053 24024 24060 24061
refl 24047
law 24063
subst 24050 24046 24024 24062 24064
+ 24020 1
+ 11696 128
= 24066 24067
+ 11652 5
+ 24069 1
= 24070 21534
all 24071
spec 23 11650 3119
spec 24072 112 24073
spec 24068 23939 24074
subst 24022 24047 24025 24065 24075
subst 24022 24025 23933 24045 24076
+ 23931 22302
+ 24020 23010
= 24079 24066
= 23010 1
= 23010 59
subst 24082 6 10739 21094 23883
subst 24081 23946 23939 23996 24083
refl 24078
law 24085
subst 24080 22302 23939 24084 24086
= 23905 23892
= 23904 1
= 23904 12163
subst 24090 6 10739 21094 23922
subst 24089 23947 23931 23981 24091
refl 23889
law 24093
subst 24088 23829 23931 24092 24094
subst 23906 24078 24019 24087 24095
subst 23906 24019 23933 24077 24096
subst 23906 23933 23907 24018 24097
subst 23906 23907 23890 23930 24098
mp 23891 23903 24099
mp 23863 23888 24100
mp 7384 3119 24101
intro 24102
gen 24103
mp 116 3119 24104
intro 24105
dne 24106
intro 24107
intro 24108
gen 24109
gen 24110
gen 24111
mp 227 23862 24112
intro 24113
+ 5 193
= 24115 0
= 193 0
imp 24116 24117
imp 217 24118
all 24119
= 21110 0
imp 24121 670
ind 217
mp 24122 24123 6272
= 9 0
nz 8
law 24126
= 624 1
+ 17 6
= 1 24129
addS 5 1
law 24131
refl 24115
law 24133
subst 24130 24115 9 24132 24134
subst 24128 24115 0 3119 24135
mp 24125 24127 24136
intro 24137
dne 24138
intro 24139
intro 24140
gen 24141
mp 24120 24124 24142
gen 24143
mp 219 24114 24144
intro 24145
spec 15681 1 15682
mp 108 24147 3119
mp 187 24148 3119
mp 186 23558 24149
mp 204 24150 3119
mp 8421 16721 24151
intro 24152
dne 24153
intro 24154
intro 24155
gen 24156
gen 24157
mp 215 24146 24158
intro 24159
spec 1996 1 3119
= 7486 1
= 1 133
refl 135
law 24164
subst 24163 135 17 3119 24165
subst 7407 17 135 24166 7409
= 7486 128
+ 51 16488
+ 112 193
+ 127 6
= 1 24171
= 24171 1
+ 112 231
+ 127 10739
= 24175 1
+ 51 113
+ 51 11172
= 24178 231
refl 24177
law 24180
subst 24179 113 16488 24014 24181
+ 127 231
+ 51 128
= 24183 24184
spec 19014 51 19015
spec 24185 1 24186
subst 24176 24177 24169 24182 24187
= 24171 128
refl 24170
law 24190
subst 24189 193 231 21124 24191
subst 24173 24174 24169 24188 24192
subst 24172 24170 24169 24193 24191
+ 19355 1
+ 18762 5
= 24196 1
+ 18762 1
= 24198 24184
spec 10743 112 10744
spec 24199 1 24200
subst 24197 24177 24169 24182 24201
= 7486 13
refl 426
law 24204
subst 24203 256 19355 19561 24205
subst 24162 24195 24169 24202 24206
subst 24162 24169 24170 24194 24207
subst 24168 193 5 21856 24208
subst 24162 135 17 24167 24209
mp 1961 24161 24210
intro 24211
mp 1998 3119 24212
intro 24213
gen 24214
mp 196 6518 24215
intro 24216
dne 24217
mp 1964 3119 24218
intro 24219
= 112 113
= 1 8464
refl 8456
law 24223
subst 24222 8456 17 21484 24224
subst 24221 0 1 6505 24225
subst 6090 25 5 3119 24226
mp 37 3119 24227
intro 24228
dne 24229
mp 1964 3119 24230
intro 24231
mp 192 24220 24232
intro 24233
dne 24234
mp 1964 3119 24235
intro 24236
gen 24237
mp 107 3119 24238
intro 24239
dne 24240
intro 24241
intro 24242
gen 24243
gen 24244
mp 211 24160 24245
intro 24246
imp 1587 7286
all 24248
imp 206 24249
all 24250
imp 97 89
imp 24252 6439
all 24253
ind 206
mp 97 3119 6471
intro 24256
dne 24257
intro 24258
gen 24259
mp 24254 24255 24260
spec 175 1 3119
spec 174 17 24262
spec 23824 1 3119
= 388 6
imp 24265 89
all 24266
imp 24267 89
imp 1173 24268
spec 175 17 3119
spec 24269 1 24270
mp 121 24271 3119
subst 5247 193 5 21856 24272
mp 1964 3119 24273
intro 24274
mp 847 24264 24275
mp 839 24263 24276
subst 22997 193 5 21856 24277
mp 6327 3119 24278
intro 24279
gen 24280
mp 196 6518 24281
intro 24282
dne 24283
mp 7286 3119 24284
intro 24285
spec 97 6 3119
subst 7345 0 1 6505 24287
mp 7286 3119 24288
intro 24289
mp 192 24286 24290
intro 24291
dne 24292
intro 24293
gen 24294
intro 24295
gen 24296
mp 24251 24261 24297
mp 207 24247 24298
intro 24299
imp 24117 89
= 6 193
imp 24302 89
all 24303
imp 24304 89
imp 24301 24305
imp 198 24306
all 24307
imp 670 89
= 0 193
imp 24310 89
all 24311
imp 24312 89
imp 24309 24313
ind 198
mp 670 3119 6271
intro 24316
dne 24317
intro 24318
mp 24314 24315 24319
= 193 193
spec 24303 1 3119
refl 193
law 24323
mp 24321 24322 24324
intro 24325
intro 24326
intro 24327
gen 24328
mp 24308 24320 24329
mp 199 24300 24330
intro 24331
spec 110 1 3119
spec 109 5 24333
subst 8026 5 1 3119 8256
mp 5366 24334 24335
mp 204 23559 24336
mp 8421 16721 24337
intro 24338
intro 24339
gen 24340
gen 24341
mp 190 24332 24342
intro 24343
nz 1
law 24345
= 24115 8454
+ 1 6
= 24348 21110
= 6 0
imp 24349 24350
+ 1 168
= 24352 13
= 168 5
imp 24353 24354
all 24355
spec 46 193 3119
spec 24356 0 24357
spec 24351 5 24358
= 24129 1
= 1 8456
refl 8454
law 24362
subst 24361 8454 5 8692 24363
subst 21060 5 8454 24364 3119
+ 17 10739
= 24366 1
+ 17 231
= 24368 21070
spec 18857 51 18858
spec 24369 1 24370
subst 24367 10741 21057 21068 24371
= 24129 25
subst 24373 193 231 21124 24134
subst 24360 20015 21057 24372 24374
subst 24360 21057 7 21099 24375
subst 24360 7 8454 24365 24376
mp 24347 24359 24377
mp 24117 24346 24378
mp 89 3119 24379
intro 24380
gen 24381
mp 179 3119 24382
intro 24383
dne 24384
intro 24385
gen 24386
mp 182 24344 24387
intro 24388
spec 23279 1 3119
+ 256 5
= 24391 193
= 1 135
refl 25
law 24394
subst 24393 25 5 3119 24395
subst 8026 5 25 24396 8256
= 24391 1
+ 51 42
s 25
= 1 5130
= 5130 1
+ 42 51
+ 5 112
+ 24404 51
= 24405 1
+ 1 21061
spec 20016 17 20018
+ 1 21079
+ 5 19544
= 24410 8
refl 24409
law 24412
subst 24411 21079 21061 21479 24413
+ 24404 1
= 24415 18855
spec 22 17 18576
spec 24416 51 24417
subst 24406 24409 24407 24414 24418
subst 24406 24407 24399 24408 24419
s 42
= 1 24405
+ 42 0
s 24423
+ 24404 0
s 24425
= 24426 193
add0 42
law 24428
refl 24424
law 24430
subst 24427 24423 42 24429 24431
addS 42 0
law 24433
subst 24406 24424 24421 24432 24434
refl 24403
law 24436
subst 24422 24403 24421 24435 24437
= 5130 193
spec 16489 1 16490
refl 24400
law 24441
subst 24439 25 42 24440 24442
subst 24402 24421 24403 24438 24443
subst 24402 24403 24399 24420 24444
subst 24401 24400 24399 24445 24442
+ 19355 5
= 24447 1
+ 51 135
= 24449 231
refl 21070
law 24451
subst 24450 25 42 24440 24452
= 24195 24177
spec 10743 17 10744
spec 24454 1 24455
subst 24448 21070 24399 24453 24456
= 24391 13
refl 169
law 24459
subst 24458 168 21061 21494 24460
subst 24398 21069 24399 24457 24461
subst 24398 24399 24400 24446 24462
subst 24392 25 5 24397 24463
mp 170 24390 24464
intro 24465
mp 23281 3119 24466
intro 24467
gen 24468
mp 107 3119 24469
intro 24470
dne 24471
intro 24472
gen 24473
gen 24474
mp 176 24389 24475
intro 24476
spec 130 1 3119
+ 113 5
= 24479 18
= 11173 113
= 11172 112
imp 24481 24482
= 16184 8
= 16183 5
imp 24484 24485
all 24486
spec 40 113 3119
spec 24487 17 24488
spec 24483 5 24489
+ 11172 17
= 24491 1
+ 1 24404
+ 133 5
= 1 24494
= 24494 1
+ 17 127
+ 24497 5
= 24498 1
+ 5 16488
spec 32 112 18873
+ 17 11172
= 24502 25
refl 18855
law 24504
subst 24503 113 16488 24014 24505
+ 24497 1
+ 17 128
= 24507 24508
spec 18535 112 18536
spec 24509 1 24510
subst 24499 18855 24500 24506 24511
subst 24499 24500 24493 24501 24512
= 24494 13
spec 19002 5 19003
refl 159
law 24516
subst 24514 135 24404 24515 24517
subst 24496 24415 24493 24513 24518
subst 24495 159 24493 24519 24517
+ 16488 5
+ 23936 17
= 24522 1
+ 1 135
+ 5 133
= 24525 8
refl 24524
law 24527
subst 24526 135 24404 24515 24528
+ 23936 1
= 24530 19022
spec 22 112 18576
spec 24531 5 24532
subst 24523 24524 24493 24529 24533
= 24491 42
refl 24479
law 24536
subst 24535 113 16488 24014 24537
subst 24492 24521 24493 24534 24538
subst 24492 24493 159 24520 24539
subst 24492 159 18 3119 24540
mp 24480 24490 24541
mp 114 24478 24542
intro 24543
mp 132 3119 24544
intro 24545
gen 24546
mp 162 3119 24547
intro 24548
dne 24549
intro 24550
gen 24551
gen 24552
gen 24553
mp 167 24477 24554
intro 24555
+ 12152 1
= 24557 146
imp 24558 89
all 24559
imp 24560 89
+ 12154 1
= 24562 12152
imp 24563 89
all 24564
imp 24565 89
+ 11650 12163
+ 12152 24567
= 24568 146
spec 24564 24567 3119
+ 11696 64
+ 12154 24571
= 24572 8898
= 1 18433
refl 1018
law 24575
subst 24574 1018 127 3119 24576
subst 13687 127 1018 24577 13826
* 18433 5
+ 11696 24579
+ 12154 24580
* 18433 1
= 24581 24582
= 1 11172
refl 113
law 24585
subst 24584 113 17 3119 24586
subst 7407 17 113 24587 7409
= 24581 1
+ 11650 11652
+ 12192 24590
+ 64 24591
* 1018 113
* 18433 11172
= 1 24594
= 24594 1
+ 5 263
* 24597 16488
+ 17 276
* 24599 23936
= 24600 1
+ 64 11650
+ 12192 11652
+ 24602 24603
+ 8864 11696
+ 9562 11669
+ 24605 24606
= 24607 1
+ 11650 24603
+ 64 24609
+ 11696 24606
+ 8864 24611
= 24612 12416
+ 11696 18507
+ 9562 20520
= 24614 24615
spec 21538 12192 21539
spec 24616 11652 24617
refl 24610
law 24619
subst 24613 24609 24591 24618 24620
+ 24605 1
= 24622 24036
spec 13329 11650 13330
spec 24623 24603 24624
subst 24608 24610 24592 24621 24625
* 5 16488
* 263 16488
+ 24627 24628
* 17 23936
* 276 23936
+ 24630 24631
= 24632 1
+ 24602 24628
+ 24605 24631
= 24635 24622
= 24631 1
+ 12200 12152
+ 9570 12154
= 24639 1
+ 12192 12152
+ 9562 12154
= 24642 18507
refl 24641
law 24644
subst 24643 12152 11652 12157 24645
+ 1 12154
= 24639 24647
refl 24638
law 24649
subst 24648 12200 12192 12205 24650
subst 24640 24641 24603 24646 24651
* 276 8
+ 9570 8847
= 24653 24654
spec 12280 1 12281
spec 24655 112 24656
subst 24637 24638 24603 24652 24657
refl 24634
law 24659
subst 24636 24628 24603 24658 24660
+ 1 24631
= 24632 24662
= 24630 1
+ 59 11650
+ 69 11696
= 24666 21358
refl 24665
law 24668
subst 24667 59 64 12430 24669
spec 72 112 12850
subst 24664 24665 24602 24670 24671
refl 24629
law 24673
subst 24663 24627 24602 24672 24674
subst 24633 24634 24604 24661 24675
* 24599 1
+ 70 8847
= 24677 24678
spec 12464 263 12465
spec 24679 16488 24680
subst 24601 24629 24604 24676 24681
subst 24601 24604 24592 24626 24682
* 24597 113
* 24599 11172
= 24685 24677
refl 24684
law 24687
subst 24686 113 16488 24014 24688
* 1 11172
= 24594 24690
spec 10844 5 10845
refl 24593
law 24693
subst 24691 1018 24597 24692 24694
subst 24596 24684 24598 24689 24695
subst 24596 24598 24592 24683 24696
subst 24595 24593 24592 24697 24694
+ 12192 11650
+ 64 24699
+ 11652 24700
+ 9562 11696
+ 8864 24702
+ 11669 24703
= 24704 1
+ 11652 24699
+ 64 24706
+ 11669 24702
+ 8864 24708
= 24709 12416
= 24708 1
+ 11652 11650
+ 12192 24712
+ 11669 11696
+ 9562 24714
= 24715 18507
+ 11669 1
+ 1 11669
= 24717 24718
spec 15 11652 3119
spec 24719 11650 24720
refl 24713
law 24722
subst 24716 24712 24590 24721 24723
+ 11669 18507
+ 9562 24717
= 24725 24726
+ 11690 8
+ 11690 1
+ 5 24729
= 24728 24730
all 24731
spec 34 11652 3119
spec 24732 12192 24733
spec 24727 11650 24734
subst 24711 24713 24591 24724 24735
refl 24707
law 24737
subst 24710 24706 24591 24736 24738
+ 11669 12416
+ 8864 24717
= 24740 24741
spec 24732 64 24733
spec 24742 24699 24743
subst 24705 24707 24592 24739 24744
* 1018 1
+ 11650 24746
+ 11652 24747
+ 11669 24580
= 24749 24717
= 24580 1
+ 64 12192
+ 11650 24752
+ 8864 9562
+ 11696 24754
= 24755 1
+ 11650 12192
+ 64 24757
+ 11696 9562
+ 8864 24759
= 24760 12416
spec 21359 12192 21360
refl 24758
law 24763
subst 24761 24757 24699 24762 24764
spec 24037 12192 24038
subst 24756 24758 24700 24765 24766
= 24580 20520
= 24579 1
* 24597 1
* 24599 5
= 24771 1
+ 59 12200
+ 69 9570
= 24774 1
+ 64 12200
+ 8864 9570
= 24777 12416
refl 24776
law 24779
subst 24778 12200 12192 12205 24780
= 24774 12864
refl 24773
law 24783
subst 24782 59 64 12430 24784
subst 24775 24776 24752 24781 24785
spec 24679 1 24680
subst 24772 24773 24752 24786 24787
= 24579 64
refl 24746
law 24790
subst 24789 1018 24597 24692 24791
subst 24769 24770 24752 24788 24792
refl 24747
law 24794
subst 24768 24746 24752 24793 24795
subst 24751 24753 24700 24767 24796
refl 24748
law 24798
subst 24750 24747 24700 24797 24799
+ 1 24580
= 24581 24801
+ 12152 24747
refl 24803
law 24804
subst 24802 12152 11652 12157 24805
subst 24589 24748 24701 24800 24806
subst 24589 24701 24592 24745 24807
subst 24589 24592 24593 24698 24808
subst 24583 113 17 24588 24809
subst 24573 1018 127 24578 24810
mp 24569 24570 24811
intro 24812
mp 24566 3119 24813
intro 24814
gen 24815
mp 116 3119 24816
intro 24817
dne 24818
mp 24561 3119 24819
intro 24820
gen 24821
mp 131 3119 24822
intro 24823
dne 24824
intro 24825
intro 24826
gen 24827
gen 24828
gen 24829
gen 24830
mp 158 24556 24831
intro 24832
+ 1353 1
= 24834 133
imp 24835 89
all 24836
imp 24837 89
+ 6925 1
= 24839 1353
imp 24840 89
all 24841
imp 24842 89
+ 1353 8
= 24844 133
spec 24841 8 3119
+ 6925 18
= 24847 16488
+ 18433 1
= 24847 24849
= 24847 1
+ 112 263
+ 5 24852
+ 1 24853
+ 1018 113
+ 18433 11172
= 1 24856
= 24856 1
+ 24597 16488
+ 24599 23936
= 24860 1
+ 1 24852
+ 5 24862
spec 32 24852 18873
+ 263 16488
+ 5 24865
+ 276 23936
+ 17 24867
= 24868 25
= 24867 1
+ 1 1353
+ 5 6925
= 24872 8
spec 10844 112 10845
refl 24871
law 24875
subst 24873 1353 24852 24874 24876
+ 276 8
+ 5 282
= 24878 24879
spec 10705 1 10706
spec 24880 112 24881
subst 24870 24871 24862 24877 24882
refl 24866
law 24884
subst 24869 24865 24862 24883 24885
+ 24599 1
+ 17 282
= 24887 24888
spec 18535 263 18536
spec 24889 16488 24890
subst 24861 24866 24863 24886 24891
subst 24861 24863 24854 24864 24892
+ 24597 113
+ 24599 11172
= 24895 24887
refl 24894
law 24897
subst 24896 113 16488 24014 24898
+ 1 11172
= 24856 24900
refl 24855
law 24902
subst 24901 1018 24597 24692 24903
subst 24858 24894 24859 24899 24904
subst 24858 24859 24854 24893 24905
subst 24857 24855 24854 24906 24903
+ 24852 13
+ 127 276
+ 24909 18585
= 24910 1
+ 1 24597
+ 112 24912
+ 5 24599
+ 127 24914
= 24915 1
+ 112 24597
+ 1 24917
+ 127 24599
+ 5 24919
= 24920 8
+ 127 25
= 24922 24508
spec 19014 5 19015
spec 24923 263 24924
refl 24918
law 24926
subst 24921 24917 24853 24925 24927
spec 19023 24597 19024
subst 24916 24918 24854 24928 24929
+ 263 13
+ 112 24931
+ 276 18585
+ 127 24933
= 24934 128
= 24933 1
+ 1 1018
+ 5 18433
= 24938 8
refl 24937
law 24940
subst 24939 1018 24597 24692 24941
spec 24880 5 24881
subst 24936 24937 24912 24942 24943
refl 24932
law 24945
subst 24935 24931 24912 24944 24946
+ 24909 1
+ 127 282
= 24948 24949
+ 1018 1
= 24951 19011
all 24952
spec 23 112 3119
spec 24953 263 24954
spec 24950 13 24955
subst 24911 24932 24913 24947 24956
subst 24911 24913 24854 24930 24957
+ 24852 8
+ 24909 18
= 24960 24948
refl 24959
law 24962
subst 24961 8 13 18815 24963
+ 1 18
= 24847 24965
refl 24844
law 24967
subst 24966 1353 24852 24874 24968
subst 24851 24959 24908 24964 24969
subst 24851 24908 24854 24958 24970
subst 24851 24854 24855 24907 24971
subst 24850 113 17 24588 24972
subst 24848 1018 127 24578 24973
mp 24845 24846 24974
intro 24975
mp 24843 3119 24976
intro 24977
gen 24978
mp 116 3119 24979
intro 24980
dne 24981
mp 24838 3119 24982
intro 24983
gen 24984
mp 131 3119 24985
intro 24986
dne 24987
intro 24988
intro 24989
gen 24990
gen 24991
gen 24992
gen 24993
mp 145 24833 24994
intro 24995
= 11174 17
spec 23194 8 3119
+ 263 18
= 24999 1
= 24999 13
= 1 16183
subst 25002 11172 112 3119 16312
subst 6827 112 11172 25003 6829
+ 1 23936
+ 16183 5
= 1 25006
= 25006 1
+ 16485 5
= 25009 1
+ 5 13802
spec 32 127 18873
+ 17 1018
= 25013 25
spec 13309 1 13310
refl 19022
law 25016
subst 25014 128 13802 25015 25017
+ 16485 1
+ 17 2302
= 25019 25020
spec 18535 127 18536
spec 25021 1 25022
subst 25010 19022 25011 25018 25023
subst 25010 25011 25005 25012 25024
= 25006 13
spec 13309 5 13310
refl 11173
law 25028
subst 25026 11172 23936 25027 25029
subst 25008 24530 25005 25025 25030
subst 25007 11173 25005 25031 25029
+ 127 13
+ 263 18585
= 25034 1
+ 5 16183
= 25036 8
refl 24900
law 25038
subst 25037 11172 23936 25027 25039
all 24880
spec 34 127 3119
spec 25041 1 25042
spec 19013 5 25043
subst 25035 24900 25005 25040 25044
= 24999 2302
refl 11174
law 25047
subst 25046 8 13 18815 25048
subst 25000 25033 25005 25045 25049
subst 25000 25005 11173 25032 25050
subst 25001 11172 112 25004 25051
subst 25000 113 17 24588 25052
mp 24997 24998 25053
intro 25054
mp 23196 3119 25055
intro 25056
gen 25057
mp 116 3119 25058
intro 25059
dne 25060
mp 18118 3119 25061
intro 25062
gen 25063
mp 116 3119 25064
intro 25065
dne 25066
intro 25067
intro 25068
gen 25069
gen 25070
gen 25071
mp 126 24996 25072
intro 25073
= 8454 1
spec 106 0 3119
= 8456 1
subst 25077 5 1 3119 8692
mp 25075 25076 25078
intro 25079
intro 25080
gen 25081
gen 25082
mp 111 25074 25083
intro 25084
= 21105 193
spec 100 51 3119
= 1 6
subst 25088 193 231 21124 24324
subst 21109 231 193 25089 21107
mp 25086 25087 25090
intro 25091
gen 25092
mp 103 25085 25093
intro 25094
spec 95 1 3119
spec 3 1 3119
mp 3 25096 25097
intro 25098
gen 25099
mp 98 25095 25100
intro 25101
= 21110 1
spec 90 0 3119
mp 25103 25104 21114
intro 25105
gen 25106
mp 93 25102 25107
intro 25108
* 69 193
* 17 221
= 25110 25111
imp 84 25112
all 25113
* 1 0
* 5 25115
= 745 25116
ind 84
* 69 0
= 25119 1
* 5 0
* 17 0
= 25122 70
= 1 25121
mul0 1
law 25125
refl 25115
law 25127
subst 25124 25115 0 25126 25128
refl 25121
law 25130
subst 25123 0 25115 25129 25131
= 1 25122
mul0 5
law 25134
subst 25133 25121 0 25135 25131
subst 6242 25121 25116 25132 25136
mul0 59
law 25138
subst 25120 0 25116 25137 25139
mp 25117 25118 25140
* 907 6
= 25142 1
+ 82 69
* 907 5
+ 25145 907
= 25146 1
+ 83 69
+ 21779 907
= 25149 1
+ 59 5
* 17 25151
+ 69 17
* 112 25153
= 25154 813
= 1 23910
mulS 5 1
law 25157
refl 221
law 25159
subst 25156 221 25151 25158 25160
refl 25152
law 25162
subst 25155 25151 221 25161 25163
= 1 25154
+ 69 1
* 112 25166
+ 21779 813
= 25167 25168
spec 19414 59 19415
spec 25169 5 25170
subst 25165 25152 25148 25171 25163
subst 25150 25152 25111 25164 25172
= 25146 20866
refl 25144
law 25175
subst 25174 82 83 3119 25176
subst 25147 25148 25111 25173 25177
mulS 69 1
law 25179
subst 25143 25144 25111 25178 25180
intro 25181
gen 25182
mp 25114 25141 25183
gen 25184
gen 25185
mp 87 25109 25186
intro 25187
* 4496 5
= 25189 1
* 1 18
* 5 4496
= 25192 1
+ 12427 64
+ 11650 8864
= 25195 1
+ 70 64
+ 148 8864
+ 148 1
= 25198 25199
spec 66 1 3119
spec 65 5 25201
refl 25197
law 25203
subst 25200 64 59 25202 25204
= 25195 23990
spec 65 17 25201
refl 25194
law 25208
subst 25206 12427 70 25207 25209
subst 25196 25197 77 25205 25210
* 5 113
+ 11650 59
= 25212 25213
spec 73 17 18675
spec 25214 5 25215
subst 25193 25194 77 25211 25216
* 4496 1
* 1 4496
= 25218 25219
spec 66 18 3119
spec 25220 1 25221
subst 25190 25191 77 25217 25222
gen 25223
gen 25224
gen 25225
mp 81 25188 25226
intro 25227
* 17 24115
+ 69 220
= 25229 25230
imp 72 25231
all 25232
* 5 21110
+ 59 25121
= 25234 25235
ind 72
* 17 8454
= 25238 1
= 69 1
+ 59 0
+ 69 0
= 25242 25166
refl 25241
law 25244
subst 25243 0 25121 25136 25245
= 1 25242
add0 59
law 25248
subst 25247 25241 59 25249 25245
subst 25240 25241 25235 25246 25250
= 25238 70
refl 25234
law 25253
subst 25252 21110 1 21114 25254
subst 25239 59 25235 25251 25255
mp 25236 25237 25256
* 112 24129
= 25258 1
* 17 9
* 112 624
= 25261 1
+ 68 17
* 112 18
+ 25264 112
= 25265 1
+ 71 17
+ 907 148
+ 25268 112
= 25269 1
+ 70 17
+ 69 25271
+ 148 112
+ 907 25273
+ 907 1
= 25274 25275
mulS 17 1
law 25277
subst 23830 220 25271 25278 23832
refl 25272
law 25280
subst 25276 25271 220 25279 25281
+ 25268 1
+ 907 25199
= 25283 25284
+ 13503 5
+ 25286 1
+ 13503 8
= 25287 25288
all 25289
spec 23 69 3119
spec 25290 70 25291
spec 25285 17 25292
subst 25270 25272 25230 25282 25293
= 25265 16488
refl 25263
law 25296
subst 25295 68 71 3119 25297
subst 25266 25267 25230 25294 25298
mulS 17 8
law 25300
subst 25262 25263 25230 25299 25301
= 25258 813
refl 25229
law 25304
subst 25303 24115 9 24132 25305
subst 25259 25260 25230 25302 25306
intro 25307
gen 25308
mp 25233 25257 25309
gen 25310
gen 25311
mp 75 25228 25312
intro 25313
= 221 22638
imp 65 25315
all 25316
= 25115 48
ind 65
= 25121 1
* 0 5
= 1 25321
spec 49 1 3119
refl 48
law 25324
subst 25322 48 0 25323 25325
subst 25320 0 48 25326 25126
mp 25318 25319 25327
= 23910 1
= 25153 1
+ 64 5
= 1 15697
spec 62 1 3119
spec 61 5 25333
refl 22638
law 25335
subst 25332 22638 25331 25334 25336
= 25153 42
refl 25151
law 25339
subst 25338 59 64 3119 25340
subst 25330 25331 22638 25337 25341
subst 25329 25151 22638 25342 25158
intro 25343
gen 25344
mp 25317 25328 25345
gen 25346
mp 67 25314 25347
intro 25348
* 6 193
+ 221 193
= 25350 25351
imp 61 25352
all 25353
+ 25115 0
= 22761 25355
ind 61
= 22765 1
+ 25121 0
= 1 25359
add0 25115
law 25361
refl 25355
law 25363
subst 25360 25355 25115 25362 25364
subst 6242 25115 25355 25365 25129
subst 25358 0 25355 25366 22769
mp 25356 25357 25367
* 168 6
= 25369 1
+ 325 168
= 25371 1
+ 60 6
+ 69 5
+ 25374 168
= 25375 1
+ 60 5
s 25377
+ 25374 17
s 25379
= 25380 1
+ 25151 1
s 25382
+ 25153 5
s 25384
= 25385 1
+ 25151 193
+ 25153 6
= 25388 24348
refl 25387
law 25390
subst 25389 25151 221 25161 25391
= 1 25388
addS 25151 1
law 25394
subst 25393 25387 25383 25395 25391
subst 25386 25387 25351 25392 25396
= 25380 193
+ 25374 1
+ 25166 5
= 25399 25400
+ 1001 1
+ 25275 5
= 25402 25403
all 25404
spec 29 59 3119
spec 25405 1 25406
spec 25401 5 25407
refl 25378
law 25409
subst 25398 25377 25382 25408 25410
subst 25381 25383 25351 25397 25411
addS 60 5
law 25413
subst 25376 25378 25351 25412 25414
= 25371 24352
subst 25416 58 60 3119 22885
subst 25372 25373 25351 25415 25417
mulS 6 1
law 25419
subst 25370 22883 25351 25418 25420
intro 25421
gen 25422
mp 25354 25368 25423
gen 25424
mp 63 25349 25425
intro 25426
* 51 193
= 25428 193
imp 56 25429
all 25430
= 23691 0
ind 56
mp 25432 25433 23773
* 51 6
= 25435 1
+ 55 51
+ 237 51
= 25438 1
+ 55 0
s 25440
+ 237 0
s 25442
= 25443 1
s 55
= 238 193
refl 25445
law 25447
subst 25446 55 1 3119 25448
= 25443 193
add0 55
law 25451
refl 25441
law 25453
subst 25450 25440 55 25452 25454
subst 25444 25445 193 25449 25455
addS 55 0
law 25457
subst 25439 25441 193 25456 25458
mulS 51 1
law 25460
subst 25436 25437 193 25459 25461
intro 25462
gen 25463
mp 25431 25434 25464
mp 57 25427 25465
intro 25466
= 8697 1
+ 25115 1
+ 25121 5
= 25470 1
= 25470 13
refl 25469
law 25473
subst 25472 25115 0 25126 25474
subst 25471 2 1 25097 25475
mulS 1 0
law 25477
subst 25468 25469 1 25476 25478
gen 25479
mp 54 25467 25480
intro 25481
* 0 193
= 25483 0
imp 49 25484
all 25485
* 0 0
= 25487 0
ind 49
mul0 0
law 25490
mp 25488 25489 25491
* 0 6
= 25493 1
+ 48 0
+ 25321 0
= 25496 1
add0 48
law 25498
subst 25497 48 0 3119 25499
mulS 0 1
law 25501
subst 25494 25495 0 25500 25502
intro 25503
gen 25504
mp 25486 25492 25505
mp 50 25482 25506
intro 25507
= 113 25
imp 25509 7384
= 128 8
imp 25511 23843
all 25512
spec 40 17 3119
spec 25513 5 25514
spec 25510 1 25515
= 135 1
= 24404 1
spec 14 5 21106
subst 25518 13 8 25519 3119
subst 25517 42 8 25520 24440
mp 36 25516 25521
intro 25522
gen 25523
gen 25524
gen 25525
mp 47 25508 25526
intro 25527
+ 17 193
= 25529 24115
imp 25530 37
imp 38 25531
all 25532
= 8454 21110
imp 25534 104
ind 38
subst 25077 21110 1 21114 3119
subst 490 8454 1 25537 24364
intro 25538
mp 25535 25536 25539
= 24400 9
inj 25 8
law 25542
+ 112 6
= 25544 1
subst 25545 24115 9 24132 3119
= 1 25544
addS 17 1
law 25548
refl 25529
law 25550
subst 25547 25529 24400 25549 25551
subst 24402 25529 9 25546 25552
mp 25541 25543 25553
mp 36 3119 25554
intro 25555
intro 25556
gen 25557
mp 25533 25540 25558
gen 25559
gen 25560
mp 41 25528 25561
intro 25562
+ 112 18
= 25564 1
+ 4496 5
= 25566 1
+ 18585 1
+ 17 112
+ 25569 1
= 25570 19274
spec 18535 17 18536
spec 25571 1 25572
= 25566 13
spec 16489 5 16490
refl 19
law 25576
subst 25574 18 18585 25575 25577
subst 25567 25568 31 25573 25578
= 1 25566
+ 4496 1
= 25581 19273
spec 11176 5 11177
spec 25582 1 25583
subst 25580 19 20 25584 25577
subst 25565 19 31 25579 25585
gen 25586
gen 25587
gen 25588
mp 35 25563 25589
intro 25590
+ 17 13
+ 135 17
= 1 25593
spec 11176 1 11177
spec 18534 5 25595
refl 26
law 25597
subst 25594 26 25592 25596 25598
= 25564 113
refl 20
law 25601
subst 25600 8 13 18815 25602
subst 25565 25592 26 25599 25603
subst 25567 20 26 25604 25584
gen 25605
gen 25606
gen 25607
mp 30 25591 25608
intro 25609
+ 18 193
+ 17 24115
= 25611 25612
imp 21 25613
all 25614
+ 8 0
+ 5 21110
= 25616 25617
ind 21
+ 18 0
= 25620 1
= 18 25
= 1 8454
refl 21110
law 25624
subst 25623 21110 1 21114 25625
subst 25622 1 21110 25626 8282
add0 8
law 25628
subst 25621 8 25617 25627 25629
mp 25618 25619 25630
+ 4496 6
= 25632 1
s 19
s 25566
= 25635 1
s 20
s 25564
= 25638 1
+ 17 9
+ 112 624
= 25641 113
refl 25640
law 25643
subst 25642 9 24115 24135 25644
= 1 25641
addS 17 8
law 25647
subst 25646 25640 25637 25648 25644
subst 25639 25640 25612 25645 25649
= 25635 193
refl 25634
law 25652
subst 25651 19 20 3119 25653
subst 25636 25637 25612 25650 25654
addS 18 1
law 25656
subst 25633 25634 25612 25655 25657
intro 25658
gen 25659
mp 25615 25631 25660
gen 25661
gen 25662
mp 24 25610 25663
intro 25664
= 24115 21052
imp 14 25666
all 25667
= 21110 2
ind 14
= 1 14736
refl 2
law 25672
subst 25671 2 1 25097 25673
subst 25075 1 2 25674 21114
mp 25669 25670 25675
s 13
= 1 21055
spec 11 1 3119
spec 10 5 25679
subst 25678 21052 25677 25680 21126
= 624 193
refl 9
law 25683
subst 25682 8 13 3119 25684
subst 24128 25677 21052 25681 25685
subst 24360 9 21052 25686 24132
intro 25687
gen 25688
mp 25668 25676 25689
gen 25690
mp 16 25665 25691
intro 25692
+ 6 193
s 24115
= 25694 25695
imp 10 25696
all 25697
+ 193 0
= 25699 21111
ind 10
+ 6 0
= 25702 1
subst 24302 1 21110 25626 24324
add0 193
law 25705
subst 25703 193 21111 25704 25706
mp 25700 25701 25707
+ 168 6
= 25709 1
s 7
s 21058
= 25712 1
s 9
s 624
= 25715 193
refl 25714
law 25717
subst 25716 9 24115 24135 25718
= 25712 193
refl 25711
law 25721
subst 25720 7 9 3119 25722
subst 25713 25714 25695 25719 25723
addS 6 1
law 25725
subst 25710 25711 25695 25724 25726
intro 25727
gen 25728
mp 25698 25708 25729
gen 25730
mp 12 25693 25731
intro 25732
+ 0 193
= 25734 193
imp 3 25735
all 25736
= 23765 0
ind 3
mp 25738 25739 8356
+ 0 6
= 25741 1
s 2
s 14736
= 25744 193
refl 25743
law 25746
subst 25745 2 1 3119 25747
addS 0 1
law 25749
subst 25742 25743 193 25748 25750
intro 25751
gen 25752
mp 25737 25740 25753
mp 4 25733 25754"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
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
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, ((((((((∀ n12 : Nat, ((((Nat.succ n0) + n12) = n6) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n6 + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n6 + n12) = n0) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n0) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n12 : Nat, ((n6 = (n12 + n12)) → False)) → False) → (n9 = n11)) → (((((∀ n12 : Nat, ((n6 = (n12 + n12)) → False)) → False) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n1) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n1 + n11) = n6) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n1 + n11) = n6) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ n0) + n12) = n6)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n6 + n12) = n0)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n6 + n12) = n0) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n0)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (((∃ n12 : Nat, (n6 = (n12 + n12))) → (n9 = n11)) ∧ (((∃ n12 : Nat, (n6 = (n12 + n12))) → False) → (n9 = 0))))) ∧ ((((∃ n11 : Nat, (((Nat.succ n6) + n11) = n1)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n1 + n11) = n6)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n1 + n11) = n6) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))))))) :=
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
