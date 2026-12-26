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
v n9
s 66
+ 67 2
= 68 25
imp 69 8
all 70
imp 71 8
= 2 0
imp 72 73
+ 25 2
= 75 66
imp 76 8
all 77
imp 78 8
v n7
+ 80 22
v n12
= 81 82
s 1
+ 84 2
= 85 6
imp 86 8
all 87
imp 88 8
+ 13 1
= 12 90
imp 91 8
all 92
imp 93 8
imp 94 8
imp 89 95
imp 96 8
v n17
= 50 98
imp 99 8
all 100
imp 101 8
* 49 22
s 103
= 43 104
imp 105 8
all 106
imp 107 8
* 2 104
+ 109 4
= 25 110
imp 111 8
all 112
imp 113 8
imp 114 8
imp 108 115
imp 116 8
* 49 4
s 118
+ 119 2
s 49
* 121 22
s 122
= 120 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 118
= 25 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
imp 117 136
imp 102 137
all 138
all 139
s 44
+ 141 2
v n15
s 143
* 144 4
s 145
= 142 146
imp 147 8
all 148
imp 149 8
* 2 146
+ 151 44
= 12 152
imp 153 8
all 154
imp 155 8
imp 156 8
imp 150 157
imp 158 8
imp 159 8
imp 140 160
imp 161 8
imp 162 8
imp 97 163
imp 164 8
imp 165 8
all 166
imp 167 8
imp 168 8
all 169
imp 170 8
= 50 82
imp 172 8
all 173
imp 174 8
imp 175 137
all 176
all 177
+ 26 2
v n10
s 180
* 181 4
s 182
= 179 183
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
imp 178 197
imp 198 8
imp 199 8
imp 97 200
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
imp 213 137
all 214
all 215
v n6
s 217
* 218 4
s 219
= 24 220
imp 221 8
all 222
imp 223 8
* 2 220
+ 225 22
= 12 226
imp 227 8
all 228
imp 229 8
imp 230 8
imp 224 231
imp 232 8
imp 233 8
imp 216 234
imp 235 8
imp 236 8
imp 97 237
imp 238 8
imp 239 8
all 240
imp 241 8
imp 242 8
all 243
imp 244 8
* 4 2
* 246 25
= 247 12
imp 248 8
imp 245 249
imp 250 8
imp 251 8
imp 208 252
imp 253 8
imp 254 8
imp 171 255
imp 256 8
imp 257 8
imp 83 258
imp 259 8
imp 260 8
all 261
imp 262 8
imp 263 8
all 264
imp 265 8
imp 266 8
all 267
imp 268 8
imp 269 8
all 270
imp 271 8
imp 79 272
imp 273 8
imp 74 274
imp 275 8
+ 2 2
= 25 277
imp 278 8
all 279
imp 280 8
= 4 2
imp 281 282
imp 281 8
= 4 0
imp 284 285
imp 286 8
imp 283 287
imp 288 8
imp 289 8
imp 276 290
imp 291 8
imp 292 8
all 293
imp 294 8
+ 12 4
s 296
+ 297 2
s 23
* 299 25
s 300
= 298 301
imp 302 8
all 303
imp 304 8
* 2 301
+ 306 296
= 44 307
imp 308 8
all 309
imp 310 8
imp 311 8
imp 305 312
imp 313 8
imp 314 8
imp 295 315
imp 316 8
imp 317 8
imp 65 318
imp 319 8
imp 320 8
all 321
imp 322 8
imp 323 8
all 324
imp 325 8
imp 48 326
all 327
imp 328 8
imp 41 329
imp 330 8
imp 331 8
imp 21 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
all 338
imp 339 8
imp 340 8
all 341
imp 342 8
all 343
all 344
imp 284 282
imp 281 285
imp 347 8
imp 346 348
imp 349 8
imp 350 8
imp 276 351
imp 352 8
imp 353 8
all 354
imp 355 8
imp 356 315
imp 357 8
imp 358 8
imp 65 359
imp 360 8
imp 361 8
all 362
imp 363 8
imp 364 8
all 365
imp 366 8
imp 48 367
all 368
imp 369 8
imp 41 370
imp 371 8
imp 372 8
imp 21 373
imp 374 8
imp 375 8
all 376
imp 377 8
imp 378 8
all 379
imp 380 8
imp 381 8
all 382
imp 383 8
all 384
all 385
= 22 277
imp 387 8
all 388
imp 389 8
imp 390 8
+ 22 2
= 392 25
imp 393 8
all 394
imp 395 8
= 296 22
imp 396 397
= 75 22
imp 399 8
all 400
imp 401 8
imp 402 285
imp 403 8
imp 398 404
imp 405 8
= 179 22
imp 407 8
all 408
imp 409 8
imp 410 73
+ 217 22
= 412 80
= 142 183
imp 414 8
all 415
imp 416 8
+ 188 44
= 12 418
imp 419 8
all 420
imp 421 8
imp 422 8
imp 417 423
imp 424 8
imp 425 8
imp 178 426
imp 427 8
imp 428 8
imp 97 429
imp 430 8
imp 431 8
all 432
imp 433 8
imp 434 8
all 435
imp 436 8
v n11
= 50 438
imp 439 8
all 440
imp 441 8
imp 442 137
all 443
all 444
* 67 4
s 446
= 179 447
imp 448 8
all 449
imp 450 8
* 2 447
+ 452 25
= 12 453
imp 454 8
all 455
imp 456 8
imp 457 8
imp 451 458
imp 459 8
imp 460 8
imp 445 461
imp 462 8
imp 463 8
imp 97 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 252
imp 473 8
imp 474 8
imp 437 475
imp 476 8
imp 477 8
imp 413 478
imp 479 8
imp 480 8
all 481
imp 482 8
imp 483 8
all 484
imp 485 8
imp 486 8
all 487
imp 488 8
imp 489 8
all 490
imp 491 8
imp 396 492
imp 493 8
imp 411 494
imp 495 8
+ 209 44
s 497
* 498 4
s 499
= 179 500
imp 501 8
all 502
imp 503 8
* 2 500
+ 505 25
= 12 506
imp 507 8
all 508
imp 509 8
imp 510 8
imp 504 511
imp 512 8
+ 66 217
= 43 514
imp 515 8
all 516
imp 517 8
+ 144 2
= 519 217
imp 520 8
all 521
imp 522 8
imp 523 73
+ 217 2
= 525 143
imp 526 8
all 527
imp 528 8
+ 66 22
v n18
= 530 531
v n23
= 50 533
imp 534 8
all 535
imp 536 8
imp 537 137
all 538
all 539
v n21
s 541
* 542 4
s 543
= 142 544
imp 545 8
all 546
imp 547 8
* 2 544
+ 549 44
= 12 550
imp 551 8
all 552
imp 553 8
imp 554 8
imp 548 555
imp 556 8
imp 557 8
imp 540 558
imp 559 8
imp 560 8
imp 97 561
imp 562 8
imp 563 8
all 564
imp 565 8
imp 566 8
all 567
imp 568 8
v n14
= 50 570
imp 571 8
all 572
imp 573 8
imp 574 137
all 575
all 576
s 82
* 578 4
s 579
= 179 580
imp 581 8
all 582
imp 583 8
* 2 580
+ 585 25
= 12 586
imp 587 8
all 588
imp 589 8
imp 590 8
imp 584 591
imp 592 8
imp 593 8
imp 577 594
imp 595 8
imp 596 8
imp 97 597
imp 598 8
imp 599 8
all 600
imp 601 8
imp 602 8
all 603
imp 604 8
imp 605 252
imp 606 8
imp 607 8
imp 569 608
imp 609 8
imp 610 8
imp 532 611
imp 612 8
imp 613 8
all 614
imp 615 8
imp 616 8
all 617
imp 618 8
imp 619 8
all 620
imp 621 8
imp 622 8
all 623
imp 624 8
imp 529 625
imp 626 8
imp 524 627
imp 628 8
= 217 277
imp 630 8
all 631
imp 632 8
= 12 2
imp 633 634
imp 633 8
= 12 0
imp 636 637
imp 638 8
imp 635 639
imp 640 8
imp 641 8
imp 629 642
imp 643 8
imp 644 8
all 645
imp 646 8
v n13
= 142 648
imp 649 8
all 650
imp 651 8
imp 652 73
+ 648 2
= 654 44
imp 655 8
all 656
imp 657 8
v n16
+ 659 22
= 660 209
= 50 648
imp 662 8
all 663
imp 664 8
imp 665 137
all 666
all 667
s 438
* 669 4
s 670
= 142 671
imp 672 8
all 673
imp 674 8
* 2 671
+ 676 44
= 12 677
imp 678 8
all 679
imp 680 8
imp 681 8
imp 675 682
imp 683 8
imp 684 8
imp 668 685
imp 686 8
imp 687 8
imp 97 688
imp 689 8
imp 690 8
all 691
imp 692 8
imp 693 8
all 694
imp 695 8
= 50 541
imp 697 8
all 698
imp 699 8
imp 700 137
all 701
all 702
v n19
s 704
* 705 4
s 706
= 179 707
imp 708 8
all 709
imp 710 8
* 2 707
+ 712 25
= 12 713
imp 714 8
all 715
imp 716 8
imp 717 8
imp 711 718
imp 719 8
imp 720 8
imp 703 721
imp 722 8
imp 723 8
imp 97 724
imp 725 8
imp 726 8
all 727
imp 728 8
imp 729 8
all 730
imp 731 8
imp 732 252
imp 733 8
imp 734 8
imp 696 735
imp 736 8
imp 737 8
imp 661 738
imp 739 8
imp 740 8
all 741
imp 742 8
imp 743 8
all 744
imp 745 8
imp 746 8
all 747
imp 748 8
imp 749 8
all 750
imp 751 8
imp 658 752
imp 753 8
imp 653 754
imp 755 8
= 12 246
imp 757 8
imp 756 758
imp 759 8
imp 760 8
imp 647 761
imp 762 8
imp 763 8
all 764
imp 765 8
imp 766 8
all 767
imp 768 8
imp 769 315
imp 770 8
imp 771 8
imp 65 772
imp 773 8
imp 774 8
all 775
imp 776 8
imp 777 8
all 778
imp 779 8
imp 518 780
all 781
imp 782 8
imp 513 783
imp 784 8
imp 785 8
imp 21 786
imp 787 8
imp 788 8
all 789
imp 790 8
imp 791 8
all 792
imp 793 8
* 141 4
s 795
= 24 796
imp 797 8
all 798
imp 799 8
* 2 796
+ 801 22
= 12 802
imp 803 8
all 804
imp 805 8
imp 806 8
imp 800 807
imp 808 8
= 43 217
imp 810 8
all 811
imp 812 8
+ 669 2
= 814 25
imp 815 8
all 816
imp 817 8
imp 818 73
= 75 438
imp 820 8
all 821
imp 822 8
= 81 570
= 50 704
imp 825 8
all 826
imp 827 8
imp 828 137
all 829
all 830
s 98
* 832 4
s 833
= 142 834
imp 835 8
all 836
imp 837 8
* 2 834
+ 839 44
= 12 840
imp 841 8
all 842
imp 843 8
imp 844 8
imp 838 845
imp 846 8
imp 847 8
imp 831 848
imp 849 8
imp 850 8
imp 97 851
imp 852 8
imp 853 8
all 854
imp 855 8
imp 856 8
all 857
imp 858 8
imp 859 255
imp 860 8
imp 861 8
imp 824 862
imp 863 8
imp 864 8
all 865
imp 866 8
imp 867 8
all 868
imp 869 8
imp 870 8
all 871
imp 872 8
imp 873 8
all 874
imp 875 8
imp 823 876
imp 877 8
imp 819 878
imp 879 8
imp 880 351
imp 881 8
imp 882 8
all 883
imp 884 8
imp 885 315
imp 886 8
imp 887 8
imp 65 888
imp 889 8
imp 890 8
all 891
imp 892 8
imp 893 8
all 894
imp 895 8
imp 813 896
all 897
imp 898 8
imp 809 899
imp 900 8
imp 901 8
imp 21 902
imp 903 8
imp 904 8
all 905
imp 906 8
imp 907 8
all 908
imp 909 8
* 22 2
= 4 911
imp 910 912
imp 794 913
all 914
all 915
all 916
imp 496 917
imp 406 918
imp 391 919
all 920
all 921
all 922
all 923
s 141
s 925
* 926 4
s 927
= 179 928
imp 929 8
all 930
imp 931 8
* 2 928
+ 933 25
= 12 934
imp 935 8
all 936
imp 937 8
imp 938 8
imp 932 939
imp 940 8
s 218
= 43 942
imp 943 8
all 944
imp 945 8
s 67
+ 947 2
= 948 25
imp 949 8
all 950
imp 951 8
imp 952 73
= 75 67
imp 954 8
all 955
imp 956 8
= 81 578
= 50 832
imp 959 8
all 960
imp 961 8
imp 962 137
all 963
all 964
s 144
* 966 4
s 967
= 142 968
imp 969 8
all 970
imp 971 8
* 2 968
+ 973 44
= 12 974
imp 975 8
all 976
imp 977 8
imp 978 8
imp 972 979
imp 980 8
imp 981 8
imp 965 982
imp 983 8
imp 984 8
imp 97 985
imp 986 8
imp 987 8
all 988
imp 989 8
imp 990 8
all 991
imp 992 8
imp 993 255
imp 994 8
imp 995 8
imp 958 996
imp 997 8
imp 998 8
all 999
imp 1000 8
imp 1001 8
all 1002
imp 1003 8
imp 1004 8
all 1005
imp 1006 8
imp 1007 8
all 1008
imp 1009 8
imp 957 1010
imp 1011 8
imp 953 1012
imp 1013 8
imp 1014 290
imp 1015 8
imp 1016 8
all 1017
imp 1018 8
imp 1019 315
imp 1020 8
imp 1021 8
imp 65 1022
imp 1023 8
imp 1024 8
all 1025
imp 1026 8
imp 1027 8
all 1028
imp 1029 8
imp 946 1030
all 1031
imp 1032 8
imp 941 1033
imp 1034 8
imp 1035 8
imp 21 1036
imp 1037 8
imp 1038 8
all 1039
imp 1040 8
imp 1041 8
all 1042
imp 1043 8
= 24 928
imp 1045 8
all 1046
imp 1047 8
+ 933 22
= 12 1049
imp 1050 8
all 1051
imp 1052 8
imp 1053 8
imp 1048 1054
imp 1055 8
imp 1014 351
imp 1057 8
imp 1058 8
all 1059
imp 1060 8
imp 1061 315
imp 1062 8
imp 1063 8
imp 65 1064
imp 1065 8
imp 1066 8
all 1067
imp 1068 8
imp 1069 8
all 1070
imp 1071 8
imp 946 1072
all 1073
imp 1074 8
imp 1056 1075
imp 1076 8
imp 1077 8
imp 21 1078
imp 1079 8
imp 1080 8
all 1081
imp 1082 8
imp 1083 8
all 1084
imp 1085 8
imp 1086 282
imp 1044 1087
all 1088
all 1089
all 1090
imp 636 634
imp 633 637
imp 1093 8
imp 1092 1094
imp 1095 8
imp 1096 8
imp 629 1097
imp 1098 8
imp 1099 8
all 1100
imp 1101 8
imp 1102 761
imp 1103 8
imp 1104 8
all 1105
imp 1106 8
imp 1107 8
all 1108
imp 1109 8
imp 1110 315
imp 1111 8
imp 1112 8
imp 65 1113
imp 1114 8
imp 1115 8
all 1116
imp 1117 8
imp 1118 8
all 1119
imp 1120 8
imp 518 1121
all 1122
imp 1123 8
imp 513 1124
imp 1125 8
imp 1126 8
imp 21 1127
imp 1128 8
imp 1129 8
all 1130
imp 1131 8
imp 1132 8
all 1133
imp 1134 8
imp 880 290
imp 1136 8
imp 1137 8
all 1138
imp 1139 8
imp 1140 315
imp 1141 8
imp 1142 8
imp 65 1143
imp 1144 8
imp 1145 8
all 1146
imp 1147 8
imp 1148 8
all 1149
imp 1150 8
imp 813 1151
all 1152
imp 1153 8
imp 809 1154
imp 1155 8
imp 1156 8
imp 21 1157
imp 1158 8
imp 1159 8
all 1160
imp 1161 8
imp 1162 8
all 1163
imp 1164 8
imp 1165 912
imp 1135 1166
all 1167
all 1168
all 1169
imp 496 1170
imp 406 1171
imp 391 1172
all 1173
all 1174
all 1175
all 1176
imp 794 1166
all 1178
all 1179
all 1180
imp 496 1181
imp 406 1182
imp 390 1183
all 1184
all 1185
all 1186
all 1187
imp 1135 913
all 1189
all 1190
all 1191
imp 496 1192
imp 406 1193
imp 390 1194
all 1195
all 1196
all 1197
all 1198
= 24 25
imp 1200 8
all 1201
imp 1202 8
* 942 4
s 1204
= 179 1205
imp 1206 8
all 1207
imp 1208 8
* 2 1205
+ 1210 25
= 12 1211
imp 1212 8
all 1213
imp 1214 8
imp 1215 8
imp 1209 1216
imp 1217 8
s 80
= 43 1219
imp 1220 8
all 1221
imp 1222 8
+ 578 2
= 1224 217
imp 1225 8
all 1226
imp 1227 8
imp 1228 73
= 525 82
imp 1230 8
all 1231
imp 1232 8
= 530 143
v n20
= 50 1235
imp 1236 8
all 1237
imp 1238 8
imp 1239 137
all 1240
all 1241
s 531
* 1243 4
s 1244
= 142 1245
imp 1246 8
all 1247
imp 1248 8
* 2 1245
+ 1250 44
= 12 1251
imp 1252 8
all 1253
imp 1254 8
imp 1255 8
imp 1249 1256
imp 1257 8
imp 1258 8
imp 1242 1259
imp 1260 8
imp 1261 8
imp 97 1262
imp 1263 8
imp 1264 8
all 1265
imp 1266 8
imp 1267 8
all 1268
imp 1269 8
imp 1270 608
imp 1271 8
imp 1272 8
imp 1234 1273
imp 1274 8
imp 1275 8
all 1276
imp 1277 8
imp 1278 8
all 1279
imp 1280 8
imp 1281 8
all 1282
imp 1283 8
imp 1284 8
all 1285
imp 1286 8
imp 1233 1287
imp 1288 8
imp 1229 1289
imp 1290 8
imp 1291 642
imp 1292 8
imp 1293 8
all 1294
imp 1295 8
= 142 180
imp 1297 8
all 1298
imp 1299 8
imp 1300 73
+ 180 2
= 1302 44
imp 1303 8
all 1304
imp 1305 8
+ 648 22
= 1307 209
= 50 531
imp 1309 8
all 1310
imp 1311 8
imp 1312 137
all 1313
all 1314
s 659
* 1316 4
s 1317
= 179 1318
imp 1319 8
all 1320
imp 1321 8
* 2 1318
+ 1323 25
= 12 1324
imp 1325 8
all 1326
imp 1327 8
imp 1328 8
imp 1322 1329
imp 1330 8
imp 1331 8
imp 1315 1332
imp 1333 8
imp 1334 8
imp 97 1335
imp 1336 8
imp 1337 8
all 1338
imp 1339 8
imp 1340 8
all 1341
imp 1342 8
imp 1343 252
imp 1344 8
imp 1345 8
imp 696 1346
imp 1347 8
imp 1348 8
imp 1308 1349
imp 1350 8
imp 1351 8
all 1352
imp 1353 8
imp 1354 8
all 1355
imp 1356 8
imp 1357 8
all 1358
imp 1359 8
imp 1360 8
all 1361
imp 1362 8
imp 1306 1363
imp 1364 8
imp 1301 1365
imp 1366 8
imp 1367 758
imp 1368 8
imp 1369 8
imp 1296 1370
imp 1371 8
imp 1372 8
all 1373
imp 1374 8
imp 1375 8
all 1376
imp 1377 8
imp 1378 315
imp 1379 8
imp 1380 8
imp 65 1381
imp 1382 8
imp 1383 8
all 1384
imp 1385 8
imp 1386 8
all 1387
imp 1388 8
imp 1223 1389
all 1390
imp 1391 8
imp 1218 1392
imp 1393 8
imp 1394 8
imp 21 1395
imp 1396 8
imp 1397 8
all 1398
imp 1399 8
imp 1400 8
all 1401
imp 1402 8
= 24 1205
imp 1404 8
all 1405
imp 1406 8
+ 1210 22
= 12 1408
imp 1409 8
all 1410
imp 1411 8
imp 1412 8
imp 1407 1413
imp 1414 8
imp 1291 1097
imp 1416 8
imp 1417 8
all 1418
imp 1419 8
imp 1420 1370
imp 1421 8
imp 1422 8
all 1423
imp 1424 8
imp 1425 8
all 1426
imp 1427 8
imp 1428 315
imp 1429 8
imp 1430 8
imp 65 1431
imp 1432 8
imp 1433 8
all 1434
imp 1435 8
imp 1436 8
all 1437
imp 1438 8
imp 1223 1439
all 1440
imp 1441 8
imp 1415 1442
imp 1443 8
imp 1444 8
imp 21 1445
imp 1446 8
imp 1447 8
all 1448
imp 1449 8
imp 1450 8
all 1451
imp 1452 8
imp 1453 282
imp 1403 1454
imp 1203 1455
all 1456
all 1457
all 1458
all 1459
imp 1199 1460
imp 1188 1461
imp 1177 1462
imp 1091 1463
imp 924 1464
imp 386 1465
imp 345 1466"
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
= 25 112
imp 231 89
all 232
imp 233 89
imp 234 201
imp 117 191
imp 236 89
imp 235 237
imp 238 89
imp 239 89
all 240
imp 241 89
all 242
all 243
= 0 0
imp 186 245
+ 127 112
v n5
= 247 248
s 51
+ 250 1
* 51 5
s 252
= 251 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 51
= 17 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n10
= 169 267
imp 268 89
all 269
imp 270 89
* 168 112
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
* 168 5
s 287
+ 288 1
s 168
* 290 112
s 291
= 289 292
imp 293 89
all 294
imp 295 89
* 1 292
+ 297 287
= 127 298
imp 299 89
all 300
imp 301 89
imp 302 89
imp 296 303
imp 304 89
imp 286 305
imp 271 306
all 307
all 308
s 248
+ 310 1
v n8
s 312
* 313 5
s 314
= 311 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 248
= 17 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
imp 328 89
imp 309 329
imp 330 89
imp 331 89
imp 266 332
imp 333 89
imp 334 89
all 335
imp 336 89
imp 337 89
all 338
imp 339 89
v n9
= 169 341
imp 342 89
all 343
imp 344 89
imp 345 306
all 346
all 347
s 127
+ 349 1
v n7
s 351
* 352 5
s 353
= 350 354
imp 355 89
all 356
imp 357 89
* 1 354
+ 359 127
= 17 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
imp 348 368
imp 369 89
imp 370 89
imp 266 371
imp 372 89
imp 373 89
all 374
imp 375 89
imp 376 89
all 377
imp 378 89
= 169 312
imp 380 89
all 381
imp 382 89
imp 383 306
all 384
all 385
s 112
+ 387 1
v n6
s 389
* 390 5
s 391
= 388 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 112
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
imp 266 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
* 59 0
= 418 17
imp 419 89
imp 417 420
imp 421 89
imp 422 89
imp 379 423
imp 424 89
imp 425 89
imp 340 426
imp 427 89
imp 428 89
imp 249 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 204 443
imp 444 89
imp 246 445
imp 446 89
imp 186 447
all 448
all 449
= 169 0
imp 451 89
all 452
imp 453 89
imp 454 306
all 455
all 456
imp 266 89
imp 457 458
imp 459 89
imp 460 89
imp 266 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
+ 51 1
= 470 6
imp 471 89
all 472
imp 473 89
all 474
= 470 17
imp 476 89
all 477
imp 478 89
= 470 5
imp 480 89
all 481
imp 482 89
= 470 69
imp 484 89
all 485
imp 486 89
imp 483 487
imp 479 488
all 489
all 490
* 112 1
= 492 17
imp 493 89
all 494
imp 495 89
= 492 69
imp 497 89
all 498
imp 499 89
imp 496 500
all 501
all 502
all 503
imp 173 108
all 505
all 506
= 25 69
imp 508 89
all 509
imp 510 89
imp 483 511
all 512
all 513
= 8 112
imp 515 89
all 516
imp 517 89
= 59 17
imp 519 89
all 520
imp 521 89
imp 518 522
imp 483 523
all 524
imp 121 89
imp 525 526
imp 527 89
imp 528 89
imp 483 529
imp 530 89
imp 531 89
all 532
imp 533 89
all 534
all 535
= 7 387
imp 537 89
all 538
imp 539 89
* 387 1
+ 541 5
= 542 17
imp 543 89
all 544
imp 545 89
imp 546 89
imp 540 547
imp 548 89
imp 549 89
all 550
imp 551 89
all 552
all 553
* 273 1
+ 555 5
= 556 127
imp 557 89
all 558
imp 559 89
imp 560 89
imp 277 561
imp 562 89
imp 563 286
all 564
all 565
all 566
all 567
imp 286 89
all 569
imp 570 89
all 571
all 572
all 573
imp 483 197
all 575
* 5 5
* 5 577
s 578
= 58 579
imp 580 89
all 581
imp 582 89
imp 483 583
all 584
* 112 17
* 586 59
* 148 70
= 587 588
all 589
all 590
all 591
all 592
= 470 127
imp 594 89
all 595
imp 596 89
= 8 127
imp 598 89
all 599
imp 600 89
= 59 248
imp 602 89
all 603
imp 604 89
imp 601 605
imp 483 606
all 607
= 7 17
imp 609 89
all 610
imp 611 89
* 168 248
s 613
* 614 5
* 387 248
s 616
* 617 1
s 618
= 615 619
imp 620 89
all 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 612 626
imp 234 627
imp 608 628
imp 597 629
all 630
all 631
all 632
all 633
s 70
* 5 635
+ 636 1
* 17 637
s 638
s 69
* 640 635
= 639 641
all 642
all 643
all 644
= 59 112
imp 646 89
all 647
imp 648 89
imp 204 649
imp 483 650
all 651
= 7 112
imp 653 89
all 654
imp 655 89
* 6 127
s 657
* 658 1
* 387 127
s 660
* 661 17
s 662
= 659 663
imp 664 89
all 665
imp 666 89
imp 656 667
all 668
imp 669 89
all 670
imp 671 89
imp 652 672
imp 479 673
all 674
all 675
s 541
+ 586 5
* 677 678
+ 17 679
* 1 678
+ 681 17
* 682 387
+ 683 5
= 680 684
all 685
all 686
all 687
all 688
= 169 661
imp 690 89
all 691
imp 692 89
* 1 661
+ 694 17
= 248 695
imp 696 89
all 697
imp 698 89
imp 699 89
imp 693 700
imp 701 89
* 661 1
= 703 5
imp 704 89
all 705
imp 706 89
+ 248 5
= 708 695
imp 709 89
all 710
imp 711 89
imp 712 89
imp 693 713
imp 714 89
imp 707 715
imp 702 716
all 717
all 718
all 719
all 720
all 721
= 470 112
imp 723 89
all 724
imp 725 89
= 59 127
imp 727 89
all 728
imp 729 89
imp 518 730
imp 483 731
all 732
= 5 695
imp 734 89
all 735
imp 736 89
imp 737 89
imp 693 738
imp 739 89
= 169 248
imp 741 89
all 742
imp 743 89
* 168 389
s 745
= 7 746
imp 747 89
all 748
imp 749 89
* 1 746
+ 751 5
= 351 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 750 757
imp 758 89
= 112 752
imp 760 89
all 761
imp 762 89
imp 763 89
imp 750 764
imp 765 89
imp 759 766
imp 744 767
all 768
all 769
imp 770 89
imp 740 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 518 776
imp 733 777
imp 726 778
all 779
all 780
all 781
all 782
imp 286 601
all 784
all 785
all 786
all 787
imp 200 612
all 789
all 790
= 350 310
imp 792 89
all 793
imp 794 89
* 349 5
+ 796 112
= 797 248
* 349 1
+ 799 17
= 800 248
imp 801 204
imp 798 802
imp 795 803
all 804
all 805
all 806
all 807
all 808
all 809
= 169 387
imp 811 89
all 812
imp 813 89
+ 541 17
= 815 127
imp 816 89
all 817
imp 818 89
imp 819 89
imp 814 820
imp 821 89
= 542 127
imp 823 89
all 824
imp 825 89
imp 826 89
imp 540 827
imp 828 89
imp 829 104
imp 822 830
all 831
all 832
all 833
all 834
imp 286 563
all 836
all 837
all 838
all 839
= 7 661
imp 841 89
all 842
imp 843 89
+ 694 5
= 248 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 844 850
imp 851 89
imp 852 104
imp 702 853
all 854
all 855
all 856
all 857
all 858
= 128 5
imp 860 89
all 861
imp 862 89
* 168 127
s 864
= 7 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 5
= 112 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
imp 759 878
imp 744 879
all 880
all 881
imp 882 89
all 883
imp 884 89
imp 863 885
imp 525 886
imp 483 887
all 888
all 889
all 890
all 891
s 796
= 388 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 112
= 17 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
= 169 389
imp 907 89
all 908
imp 909 89
* 168 351
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 312 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 286
imp 910 926
all 927
all 928
imp 929 89
imp 906 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
all 938
all 939
all 940
all 941
* 168 312
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 341 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 759
imp 744 958
all 959
all 960
= 169 112
imp 962 89
all 963
imp 964 89
= 248 871
imp 966 89
all 967
imp 968 89
imp 969 89
imp 869 970
imp 971 89
imp 972 759
imp 965 973
imp 961 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
imp 910 306
all 983
all 984
imp 906 89
imp 985 986
imp 987 89
imp 988 89
imp 266 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 169 390
imp 998 89
all 999
imp 1000 89
imp 1001 306
all 1002
all 1003
* 349 112
s 1005
+ 1006 1
s 349
* 1008 5
s 1009
= 1007 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 1005
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
imp 1023 89
imp 1004 1024
imp 1025 89
imp 1026 89
imp 266 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 997 1035
all 1036
all 1037
imp 997 89
all 1039
imp 1040 89
all 1041
+ 248 112
= 1043 389
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 306
all 1050
all 1051
s 341
* 1053 5
s 1054
= 311 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 248
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1052 1069
imp 1070 89
imp 1071 89
imp 266 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 350 315
imp 1081 89
all 1082
imp 1083 89
+ 320 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 309 1093
imp 1094 89
imp 1095 89
imp 266 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 352 1
= 1107 389
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 389 1
= 1114 351
imp 1115 89
all 1116
imp 1117 89
+ 341 112
= 1119 267
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 306
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 311 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 248
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 266 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
v n14
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 306
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 350 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1165 1183
imp 1184 89
imp 1185 89
imp 266 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 312
= 1195 17
imp 1196 89
imp 417 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1157 1203
imp 1204 89
imp 1205 89
imp 1120 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1118 1220
imp 1221 89
imp 1113 1222
imp 1223 89
imp 1106 1224
imp 417 1225
imp 1104 1226
imp 1080 1227
imp 1044 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 7 0
imp 1237 89
all 1238
imp 1239 89
= 51 0
imp 1240 1241
+ 0 112
= 1243 127
= 311 354
imp 1245 89
all 1246
imp 1247 89
+ 359 248
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 348 1257
imp 1258 89
imp 1259 89
imp 266 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 350 253
imp 1269 89
all 1270
imp 1271 89
+ 258 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 457 1281
imp 1282 89
imp 1283 89
imp 266 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 51
= 1293 17
imp 1294 89
imp 417 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1268 1301
imp 1302 89
imp 1303 89
imp 1244 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 97 1318
imp 1319 89
imp 1242 1320
imp 1321 89
all 1322
imp 186 89
imp 1324 204
all 1325
all 1326
= 388 253
imp 1328 89
all 1329
imp 1330 89
+ 258 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 457 1340
imp 1341 89
imp 1342 89
imp 266 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1 51
imp 1351 1352
all 1353
= 388 1010
imp 1355 89
all 1356
imp 1357 89
+ 1015 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1004 1367
imp 1368 89
imp 1369 89
imp 266 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 351
imp 1379 89
all 1380
imp 1381 89
imp 1382 306
all 1383
all 1384
* 310 5
s 1386
= 388 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 266 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
* 168 1
= 5 1413
imp 1414 89
imp 1412 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1378 1420
all 1421
all 1422
= 350 1387
imp 1424 89
all 1425
imp 1426 89
+ 1392 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1385 1436
imp 1437 89
imp 1438 89
imp 266 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1412 104
imp 1447 1448
all 1449
all 1450
all 1451
imp 417 1106
imp 1104 1453
imp 1080 1454
imp 1044 1455
imp 1224 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
+ 387 17
= 1465 127
= 311 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 248
imp 1473 89
all 1474
imp 1475 89
+ 351 112
= 1477 312
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 306
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 311 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 248
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 266 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 169 1166
imp 1514 89
all 1515
imp 1516 89
imp 1517 306
all 1518
all 1519
s 267
* 1521 5
s 1522
= 350 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1520 1537
imp 1538 89
imp 1539 89
imp 266 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 248
= 1549 17
imp 1550 89
imp 417 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1513 1557
imp 1558 89
imp 1559 89
imp 1478 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1476 1574
imp 1575 89
imp 1472 1576
imp 1577 89
= 311 349
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 350 248
imp 1584 89
all 1585
imp 1586 89
+ 352 112
= 1588 312
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 306
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 350 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1596 1613
imp 1614 89
imp 1615 89
imp 266 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 417 1625
imp 1626 89
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
imp 1513 1631
imp 1632 89
imp 1633 89
imp 1589 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1587 1648
imp 1649 89
imp 1583 1650
imp 1651 89
s 310
+ 1653 1
= 1654 349
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 313
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 306
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 311 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 248
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 266 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 248 127
* 59 1696
= 1697 17
imp 1698 89
imp 417 1699
imp 1700 89
imp 1701 89
imp 1624 1702
imp 1703 89
imp 1704 89
imp 1695 1705
imp 1706 89
imp 1707 89
imp 1660 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 795 1722
imp 1723 89
imp 1659 1724
imp 1725 89
imp 1652 1726
imp 1578 1727
imp 1466 1728
all 1729
all 1730
all 1731
all 1732
all 1733
imp 997 483
all 1735
all 1736
= 388 17
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
imp 1104 1628
imp 1743 89
imp 1744 89
imp 1080 1745
imp 1746 89
imp 1747 89
imp 1044 1748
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
imp 1759 89
all 1760
imp 1761 89
imp 234 1762
imp 1763 89
imp 1742 1764
imp 1765 89
imp 1766 191
imp 1741 1767
all 1768
all 1769
all 1770
= 350 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 389 112
= 1781 351
= 311 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 248
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1520 1795
imp 1796 89
imp 1797 89
imp 266 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 350 1055
imp 1807 89
all 1808
imp 1809 89
+ 1060 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1052 1819
imp 1820 89
imp 1821 89
imp 266 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1554
imp 1831 89
imp 1832 89
imp 1806 1833
imp 1834 89
imp 1835 89
imp 1782 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1780 1850
imp 1851 89
imp 1776 1852
imp 1853 89
imp 1775 191
imp 1830 1628
imp 1856 89
imp 1857 89
imp 1806 1858
imp 1859 89
imp 1860 89
imp 1782 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1780 1875
imp 1876 89
imp 1855 1877
imp 1878 89
imp 1879 104
imp 1854 1880
all 1881
all 1882
all 1883
all 1884
imp 180 1241
= 247 127
imp 379 1298
imp 1888 89
imp 1889 89
imp 1268 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 92 1907
imp 1908 89
imp 1886 1909
imp 1910 89
all 1911
= 350 387
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 388 127
imp 1918 89
all 1919
imp 1920 89
+ 390 112
= 1922 351
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 306
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 350 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 266 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1628
imp 1959 89
imp 1960 89
imp 1806 1961
imp 1962 89
imp 1963 89
imp 1923 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1921 1978
imp 1979 89
imp 1917 1980
imp 1981 89
+ 1008 1
= 1983 387
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 388 349
imp 1989 89
all 1990
imp 1991 89
= 1922 352
= 311 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 248
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1596 2006
imp 2007 89
imp 2008 89
imp 266 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1958 1702
imp 2018 89
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
imp 1993 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1992 2037
imp 2038 89
imp 1988 2039
imp 2040 89
imp 1982 2041
imp 1854 2042
all 2043
all 2044
all 2045
all 2046
imp 1766 89
all 2048
imp 2049 89
all 2050
all 2051
= 470 253
imp 2053 89
all 2054
imp 2055 89
+ 258 0
= 17 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
= 7 248
imp 2065 89
all 2066
imp 2067 89
+ 1053 1
= 2069 127
imp 2070 89
all 2071
imp 2072 89
imp 2073 191
= 128 341
imp 2075 89
all 2076
imp 2077 89
= 1477 1166
v n17
= 169 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 306
all 2085
all 2086
s 1121
* 2088 5
s 2089
= 311 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 248
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
imp 2103 89
imp 2087 2104
imp 2105 89
imp 2106 89
imp 266 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 1548 1628
imp 2116 89
imp 2117 89
imp 2115 2118
imp 2119 89
imp 2120 89
imp 2079 2121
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
imp 2078 2135
imp 2136 89
imp 2074 2137
imp 2138 89
+ 1 1
= 127 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 104
imp 2144 89
imp 2146 1471
imp 2147 89
imp 2145 2148
imp 2149 89
imp 2150 89
imp 2139 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
s 18
+ 2157 1
s 387
* 2159 127
s 2160
= 2158 2161
imp 2162 89
all 2163
imp 2164 89
* 1 2161
+ 2166 18
= 248 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2165 2172
imp 2173 89
imp 2174 89
imp 2156 2175
imp 2176 89
imp 2177 89
imp 702 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2068 2186
all 2187
imp 2188 89
imp 906 2189
imp 2190 89
imp 2191 89
imp 2064 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
all 2203
all 2204
imp 2205 2205
imp 2146 104
imp 2144 1471
imp 2208 89
imp 2207 2209
imp 2210 89
imp 2211 89
imp 2139 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 2175
imp 2218 89
imp 2219 89
imp 702 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2068 2228
all 2229
imp 2230 89
imp 906 2231
imp 2232 89
imp 2233 89
imp 2064 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
all 2245
all 2246
imp 2247 2247
= 112 2140
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
= 18 112
imp 1780 2254
imp 132 1471
imp 2256 89
imp 2255 2257
imp 2258 89
+ 312 248
s 2260
* 2261 5
s 2262
= 350 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 127
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
+ 341 389
= 7 2277
imp 2278 89
all 2279
imp 2280 89
+ 2088 1
= 2282 389
imp 2283 89
all 2284
imp 2285 89
imp 2286 191
= 1114 1121
imp 2288 89
all 2289
imp 2290 89
v n18
= 1119 2292
v n23
= 169 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 306
all 2299
all 2300
v n21
s 2302
* 2303 5
s 2304
= 311 2305
imp 2306 89
all 2307
imp 2308 89
* 1 2305
+ 2310 248
= 17 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2309 2316
imp 2317 89
imp 2318 89
imp 2301 2319
imp 2320 89
imp 2321 89
imp 266 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 1194 1628
imp 2331 89
imp 2332 89
imp 2330 2333
imp 2334 89
imp 2335 89
imp 2293 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2291 2350
imp 2351 89
imp 2287 2352
imp 2353 89
= 389 2140
imp 2355 89
all 2356
imp 2357 89
= 17 1
imp 2358 2359
imp 2358 89
= 17 0
imp 2361 2362
imp 2363 89
imp 2360 2364
imp 2365 89
imp 2366 89
imp 2354 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
= 311 1129
imp 2373 89
all 2374
imp 2375 89
imp 2376 191
+ 1129 1
= 2378 248
imp 2379 89
all 2380
imp 2381 89
v n16
+ 2383 112
= 2384 312
= 169 2302
imp 2386 89
all 2387
imp 2388 89
imp 2389 306
all 2390
all 2391
v n19
s 2393
* 2394 5
s 2395
= 350 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 127
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
imp 2409 89
imp 2392 2410
imp 2411 89
imp 2412 89
imp 266 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 1628
imp 2422 89
imp 2423 89
imp 1513 2424
imp 2425 89
imp 2426 89
imp 2385 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2382 2441
imp 2442 89
imp 2377 2443
imp 2444 89
= 17 59
imp 2446 89
imp 2445 2447
imp 2448 89
imp 2449 89
imp 2372 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 2175
imp 2459 89
imp 2460 89
imp 702 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2281 2469
all 2470
imp 2471 89
imp 2276 2472
imp 2473 89
imp 2474 89
imp 2064 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
= 7 389
imp 2484 89
all 2485
imp 2486 89
+ 1486 1
= 2488 127
imp 2489 89
all 2490
imp 2491 89
imp 2492 191
= 128 1045
imp 2494 89
all 2495
imp 2496 89
= 1477 1158
= 169 2393
imp 2499 89
all 2500
imp 2501 89
imp 2502 306
all 2503
all 2504
s 2080
* 2506 5
s 2507
= 311 2508
imp 2509 89
all 2510
imp 2511 89
* 1 2508
+ 2513 248
= 17 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2512 2519
imp 2520 89
imp 2521 89
imp 2505 2522
imp 2523 89
imp 2524 89
imp 266 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 2118
imp 2534 89
imp 2535 89
imp 2498 2536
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
imp 2497 2550
imp 2551 89
imp 2493 2552
imp 2553 89
imp 2554 2212
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 2175
imp 2560 89
imp 2561 89
imp 702 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2487 2570
all 2571
imp 2572 89
imp 1400 2573
imp 2574 89
imp 2575 89
imp 2064 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
= 5 492
imp 2584 2585
imp 2483 2586
all 2587
all 2588
all 2589
imp 1879 2590
imp 2259 2591
imp 2253 2592
all 2593
all 2594
all 2595
all 2596
imp 2597 2597
s 1653
* 2599 5
s 2600
= 350 2601
imp 2602 89
all 2603
imp 2604 89
* 1 2601
+ 2606 127
= 17 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
s 390
= 7 2615
imp 2616 89
all 2617
imp 2618 89
+ 1931 1
= 2620 127
imp 2621 89
all 2622
imp 2623 89
imp 2624 191
= 128 1053
imp 2626 89
all 2627
imp 2628 89
= 1477 1167
= 169 2506
imp 2631 89
all 2632
imp 2633 89
imp 2634 306
all 2635
all 2636
s 2088
* 2638 5
s 2639
= 311 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 248
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
imp 2653 89
imp 2637 2654
imp 2655 89
imp 2656 89
imp 266 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 2118
imp 2666 89
imp 2667 89
imp 2630 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2629 2682
imp 2683 89
imp 2625 2684
imp 2685 89
imp 2686 2151
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 2175
imp 2692 89
imp 2693 89
imp 702 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2619 2702
all 2703
imp 2704 89
imp 2614 2705
imp 2706 89
imp 2707 89
imp 2064 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
= 388 2601
imp 2717 89
all 2718
imp 2719 89
+ 2606 112
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 2686 2212
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 2175
imp 2734 89
imp 2735 89
imp 702 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2619 2744
all 2745
imp 2746 89
imp 2728 2747
imp 2748 89
imp 2749 89
imp 2064 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 104
imp 2716 2759
all 2760
all 2761
all 2762
imp 2763 2763
imp 2361 2359
imp 2358 2362
imp 2766 89
imp 2765 2767
imp 2768 89
imp 2769 89
imp 2354 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 2450
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 2175
imp 2784 89
imp 2785 89
imp 702 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2281 2794
all 2795
imp 2796 89
imp 2276 2797
imp 2798 89
imp 2799 89
imp 2064 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2554 2151
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 2175
imp 2814 89
imp 2815 89
imp 702 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2487 2824
all 2825
imp 2826 89
imp 1400 2827
imp 2828 89
imp 2829 89
imp 2064 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 2585
imp 2808 2839
all 2840
all 2841
all 2842
imp 1879 2843
imp 2259 2844
imp 2253 2845
all 2846
all 2847
all 2848
all 2849
imp 2850 2850
imp 2483 2839
all 2852
all 2853
all 2854
imp 1879 2855
imp 2259 2856
imp 2252 2857
all 2858
all 2859
all 2860
all 2861
imp 2862 2862
imp 2808 2586
all 2864
all 2865
all 2866
imp 1879 2867
imp 2259 2868
imp 2252 2869
all 2870
all 2871
all 2872
all 2873
imp 2874 2874
imp 1476 1777
+ 248 1
= 2877 127
imp 2878 89
all 2879
imp 2880 89
imp 2881 191
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 89
all 2886
= 25 389
imp 2888 89
all 2889
imp 2890 89
= 8 248
imp 2891 2892
= 1114 17
imp 2894 89
all 2895
imp 2896 89
imp 2897 191
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
hyp
spec 243 112 2905
spec 2904 17 2906
= 112 17
imp 1111 191
imp 1157 2333
imp 2910 89
imp 2911 89
imp 1120 2912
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
imp 2923 89
all 2924
imp 2925 89
imp 1118 2926
imp 2927 89
imp 2909 2928
imp 2929 89
imp 2930 89
all 2931
+ 313 1
= 2933 17
imp 2934 89
all 2935
imp 2936 89
imp 2937 191
= 25 312
imp 2939 89
all 2940
imp 2941 89
= 1043 1045
= 169 2383
imp 2944 89
all 2945
imp 2946 89
imp 2947 306
all 2948
all 2949
s 1158
* 2951 5
s 2952
= 311 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 248
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
imp 2966 89
imp 2950 2967
imp 2968 89
imp 2969 89
imp 266 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 1745
imp 2979 89
imp 2980 89
imp 2943 2981
imp 2982 89
imp 2983 89
all 2984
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
imp 2942 2995
imp 2996 89
imp 2938 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
spec 2051 248 2905
spec 3002 127 3003
= 127 112
* 2615 5
s 3006
= 388 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 112
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
= 7 352
imp 3021 89
all 3022
imp 3023 89
+ 1521 1
= 3025 127
imp 3026 89
all 3027
imp 3028 89
imp 3029 191
= 128 267
imp 3031 89
all 3032
imp 3033 89
= 1477 1129
= 169 2292
imp 3036 89
all 3037
imp 3038 89
imp 3039 306
all 3040
all 3041
s 2383
* 3043 5
s 3044
= 311 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 248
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
imp 266 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 2118
imp 3071 89
imp 3072 89
imp 3035 3073
imp 3074 89
imp 3075 89
all 3076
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
imp 3034 3087
imp 3088 89
imp 3030 3089
imp 3090 89
imp 3091 2151
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 2175
imp 3097 89
imp 3098 89
imp 702 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3024 3107
all 3108
imp 3109 89
imp 3020 3110
imp 3111 89
imp 3112 89
imp 2064 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 2068 2824
all 3124
imp 3125 89
imp 906 3126
imp 3127 89
imp 3128 89
imp 2064 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
mp 2205 2905 2905
spec 2204 17 3141
spec 3140 168 3142
= 248 127
s 352
* 3145 5
s 3146
= 388 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 112
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
= 7 313
imp 3161 89
all 3162
imp 3163 89
imp 3164 2570
all 3165
imp 3166 89
imp 3160 3167
imp 3168 89
imp 3169 89
imp 2064 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
+ 1167 1
= 3181 127
imp 3182 89
all 3183
imp 3184 89
imp 3185 191
= 128 1166
imp 3187 89
all 3188
imp 3189 89
= 1477 1121
v n20
= 169 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 306
all 3197
all 3198
s 2292
* 3200 5
s 3201
= 311 3202
imp 3203 89
all 3204
imp 3205 89
* 1 3202
+ 3207 248
= 17 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3206 3213
imp 3214 89
imp 3215 89
imp 3199 3216
imp 3217 89
imp 3218 89
imp 266 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 2118
imp 3228 89
imp 3229 89
imp 3191 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3190 3244
imp 3245 89
imp 3186 3246
imp 3247 89
imp 3248 2212
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 2175
imp 3254 89
imp 3255 89
imp 702 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 2068 3264
all 3265
imp 3266 89
imp 906 3267
imp 3268 89
imp 3269 89
imp 2064 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
mp 2247 2905 2905
spec 2246 112 3282
spec 3281 387 3283
= 389 248
= 312 2140
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
= 351 1
= 148 1
= 1 389
= 350 3147
imp 3294 89
all 3295
imp 3296 89
+ 3152 127
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
imp 3164 2824
all 3306
imp 3307 89
imp 3305 3308
imp 3309 89
imp 3310 89
imp 2064 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
+ 267 352
s 3320
* 3321 5
s 3322
= 2933 3323
imp 3324 89
all 3325
imp 3326 89
* 1 3323
+ 3328 312
= 17 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3327 3334
imp 3335 89
+ 1045 313
= 7 3337
imp 3338 89
all 3339
imp 3340 89
+ 2506 1
= 3342 389
imp 3343 89
all 3344
imp 3345 89
imp 3346 191
= 1114 2080
imp 3348 89
all 3349
imp 3350 89
= 1119 3192
v n25
= 169 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 306
all 3358
all 3359
s 2294
* 3361 5
s 3362
= 311 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 248
= 17 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
imp 3376 89
imp 3360 3377
imp 3378 89
imp 3379 89
imp 266 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 2333
imp 3389 89
imp 3390 89
imp 3352 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3351 3405
imp 3406 89
imp 3347 3407
imp 3408 89
imp 3409 2770
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
= 311 1121
imp 3415 89
all 3416
imp 3417 89
imp 3418 191
+ 1121 1
= 3420 248
imp 3421 89
all 3422
imp 3423 89
+ 2292 112
= 3425 312
= 350 2305
imp 3427 89
all 3428
imp 3429 89
+ 2310 127
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
imp 3438 89
imp 2301 3439
imp 3440 89
imp 3441 89
imp 266 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 1628
imp 3451 89
imp 3452 89
imp 1513 3453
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
imp 3474 2447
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
imp 3485 2175
imp 3486 89
imp 3487 89
imp 702 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3341 3496
all 3497
imp 3498 89
imp 3336 3499
imp 3500 89
imp 3501 89
imp 2064 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
s 3337
* 3511 5
s 3512
= 2069 3513
imp 3514 89
all 3515
imp 3516 89
* 1 3513
+ 3518 341
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3517 3524
imp 3525 89
+ 1166 1053
= 7 3527
imp 3528 89
all 3529
imp 3530 89
+ 3200 1
= 3532 389
imp 3533 89
all 3534
imp 3535 89
imp 3536 191
= 1114 2292
imp 3538 89
all 3539
imp 3540 89
= 1119 2302
v n26
= 169 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 306
all 3548
all 3549
v n24
s 3551
* 3552 5
s 3553
= 311 3554
imp 3555 89
all 3556
imp 3557 89
* 1 3554
+ 3559 248
= 17 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3558 3565
imp 3566 89
imp 3567 89
imp 3550 3568
imp 3569 89
imp 3570 89
imp 266 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 2333
imp 3580 89
imp 3581 89
imp 3542 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3541 3596
imp 3597 89
imp 3537 3598
imp 3599 89
imp 3600 2770
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
= 311 2383
imp 3606 89
all 3607
imp 3608 89
imp 3609 191
+ 2383 1
= 3611 248
imp 3612 89
all 3613
imp 3614 89
+ 2393 112
= 3616 312
= 169 3551
imp 3618 89
all 3619
imp 3620 89
imp 3621 306
all 3622
all 3623
v n22
s 3625
* 3626 5
s 3627
= 350 3628
imp 3629 89
all 3630
imp 3631 89
* 1 3628
+ 3633 127
= 17 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 3632 3639
imp 3640 89
imp 3641 89
imp 3624 3642
imp 3643 89
imp 3644 89
imp 266 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 1628
imp 3654 89
imp 3655 89
imp 1513 3656
imp 3657 89
imp 3658 89
imp 3617 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3615 3673
imp 3674 89
imp 3610 3675
imp 3676 89
imp 3677 2447
imp 3678 89
imp 3679 89
imp 3605 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 2175
imp 3689 89
imp 3690 89
imp 702 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3531 3699
all 3700
imp 3701 89
imp 3526 3702
imp 3703 89
imp 3704 89
imp 2064 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
s 313
* 3714 5
s 3715
= 388 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 112
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
= 7 1053
imp 3730 89
all 3731
imp 3732 89
imp 3248 2151
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 2175
imp 3739 89
imp 3740 89
imp 702 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3733 3749
all 3750
imp 3751 89
imp 3729 3752
imp 3753 89
imp 3754 89
imp 2064 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
= 389 492
imp 3763 3764
imp 3713 3765
s 3527
* 3767 5
s 3768
= 350 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 127
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
+ 1129 1521
= 7 3783
imp 3784 89
all 3785
imp 3786 89
+ 2394 1
= 3788 389
imp 3789 89
all 3790
imp 3791 89
imp 3792 191
= 1114 2393
imp 3794 89
all 3795
imp 3796 89
= 1119 3625
v n27
= 169 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 306
all 3804
all 3805
s 3353
* 3807 5
s 3808
= 311 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 248
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 89
imp 3806 3823
imp 3824 89
imp 3825 89
imp 266 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 2333
imp 3835 89
imp 3836 89
imp 3798 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3797 3851
imp 3852 89
imp 3793 3853
imp 3854 89
imp 3855 2770
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 311 2080
imp 3861 89
all 3862
imp 3863 89
imp 3864 191
+ 2080 1
= 3866 248
imp 3867 89
all 3868
imp 3869 89
+ 3192 112
= 3871 312
= 350 3363
imp 3873 89
all 3874
imp 3875 89
+ 3368 127
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 89
imp 3360 3885
imp 3886 89
imp 3887 89
imp 266 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 1628
imp 3897 89
imp 3898 89
imp 1513 3899
imp 3900 89
imp 3901 89
imp 3872 3902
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
imp 3870 3916
imp 3917 89
imp 3865 3918
imp 3919 89
imp 3920 2447
imp 3921 89
imp 3922 89
imp 3860 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 2175
imp 3932 89
imp 3933 89
imp 702 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3787 3942
all 3943
imp 3944 89
imp 3782 3945
imp 3946 89
imp 3947 89
imp 2064 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
= 388 1933
imp 3957 89
all 3958
imp 3959 89
+ 1938 112
= 17 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3960 3966
imp 3967 89
= 7 1521
imp 3969 89
all 3970
imp 3971 89
+ 1130 1
= 3973 127
imp 3974 89
all 3975
imp 3976 89
imp 3977 191
= 128 1129
imp 3979 89
all 3980
imp 3981 89
= 1477 2383
= 311 2396
imp 3984 89
all 3985
imp 3986 89
+ 2401 248
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
imp 3995 89
imp 2392 3996
imp 3997 89
imp 3998 89
imp 266 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 2118
imp 4008 89
imp 4009 89
imp 3983 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 3982 4024
imp 4025 89
imp 3978 4026
imp 4027 89
imp 4028 2151
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 2175
imp 4034 89
imp 4035 89
imp 702 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 3972 4044
all 4045
imp 4046 89
imp 3968 4047
imp 4048 89
imp 4049 89
imp 2064 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
* 127 1
= 5 4059
imp 4058 4060
imp 3956 4061
all 4062
+ 1129 248
s 4064
* 4065 5
s 4066
= 350 4067
imp 4068 89
all 4069
imp 4070 89
* 1 4067
+ 4072 127
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4071 4078
imp 4079 89
+ 1158 389
= 7 4081
imp 4082 89
all 4083
imp 4084 89
s 3192
+ 4086 1
= 4087 389
imp 4088 89
all 4089
imp 4090 89
imp 4091 191
= 1114 3192
imp 4093 89
all 4094
imp 4095 89
= 1119 2294
v n28
= 169 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 306
all 4103
all 4104
s 3543
* 4106 5
s 4107
= 311 4108
imp 4109 89
all 4110
imp 4111 89
* 1 4108
+ 4113 248
= 17 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4112 4119
imp 4120 89
imp 4121 89
imp 4105 4122
imp 4123 89
imp 4124 89
imp 266 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 2333
imp 4134 89
imp 4135 89
imp 4097 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4096 4150
imp 4151 89
imp 4092 4152
imp 4153 89
imp 4154 2770
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
= 311 2292
imp 4160 89
all 4161
imp 4162 89
imp 4163 191
+ 2292 1
= 4165 248
imp 4166 89
all 4167
imp 4168 89
+ 2302 112
= 4170 312
= 350 3554
imp 4172 89
all 4173
imp 4174 89
+ 3559 127
= 17 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
imp 4183 89
imp 3550 4184
imp 4185 89
imp 4186 89
imp 266 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 1628
imp 4196 89
imp 4197 89
imp 1513 4198
imp 4199 89
imp 4200 89
imp 4171 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4169 4215
imp 4216 89
imp 4164 4217
imp 4218 89
imp 4219 2447
imp 4220 89
imp 4221 89
imp 4159 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 2175
imp 4231 89
imp 4232 89
imp 702 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4085 4241
all 4242
imp 4243 89
imp 4080 4244
imp 4245 89
imp 4246 89
imp 2064 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
+ 2951 1
= 4256 127
imp 4257 89
all 4258
imp 4259 89
imp 4260 191
= 128 1158
imp 4262 89
all 4263
imp 4264 89
= 1477 2080
= 169 3625
imp 4267 89
all 4268
imp 4269 89
imp 4270 306
all 4271
all 4272
* 4086 5
s 4274
= 311 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 248
= 17 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
imp 4288 89
imp 4273 4289
imp 4290 89
imp 4291 89
imp 266 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 2118
imp 4301 89
imp 4302 89
imp 4266 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4265 4317
imp 4318 89
imp 4261 4319
imp 4320 89
imp 4321 2151
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 2175
imp 4327 89
imp 4328 89
imp 702 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 2487 4337
all 4338
imp 4339 89
imp 1400 4340
imp 4341 89
imp 4342 89
imp 2064 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
* 248 1
= 5 4352
imp 4351 4353
imp 4255 4354
all 4355
all 4356
= 2069 312
imp 4358 89
all 4359
imp 4360 89
imp 4361 2362
+ 312 1
= 4363 341
imp 4364 89
all 4365
imp 4366 89
+ 1045 112
= 4368 1166
= 350 2953
imp 4370 89
all 4371
imp 4372 89
+ 2958 127
= 17 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4373 4379
imp 4380 89
imp 4381 89
imp 2950 4382
imp 4383 89
imp 4384 89
imp 266 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
* 59 389
= 4394 17
imp 4395 89
imp 417 4396
imp 4397 89
imp 4398 89
imp 4393 4399
imp 4400 89
imp 4401 89
imp 2115 4402
imp 4403 89
imp 4404 89
imp 4369 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4367 4419
imp 4420 89
imp 4362 4421
imp 4422 89
+ 351 127
= 4424 312
imp 4367 4425
+ 341 1
= 4427 312
imp 4428 89
all 4429
imp 4430 89
imp 4431 1112
imp 4432 89
imp 4426 4433
imp 4434 89
= 341 2140
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
= 4427 267
imp 4441 89
all 4442
imp 4443 89
= 2260 341
imp 4444 4445
+ 267 1
= 4447 341
imp 4448 89
all 4449
imp 4450 89
= 248 0
imp 4451 4452
imp 4453 89
imp 4446 4454
imp 4455 89
= 3025 341
imp 4457 89
all 4458
imp 4459 89
imp 4460 191
+ 1166 112
= 4462 1129
= 350 2090
imp 4464 89
all 4465
imp 4466 89
+ 2095 127
= 17 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4467 4473
imp 4474 89
imp 4475 89
imp 2087 4476
imp 4477 89
imp 4478 89
imp 266 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 1628
imp 4488 89
imp 4489 89
imp 3070 4490
imp 4491 89
imp 4492 89
imp 4463 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4444 4507
imp 4508 89
imp 4461 4509
imp 4510 89
+ 1158 248
s 4512
* 4513 5
s 4514
= 350 4515
imp 4516 89
all 4517
imp 4518 89
* 1 4515
+ 4520 127
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4519 4526
imp 4527 89
+ 1121 389
= 7 4529
imp 4530 89
all 4531
imp 4532 89
+ 2303 1
= 4534 389
imp 4535 89
all 4536
imp 4537 89
imp 4538 191
= 1114 2302
imp 4540 89
all 4541
imp 4542 89
= 1119 3551
v n29
= 169 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 306
all 4550
all 4551
s 3799
* 4553 5
s 4554
= 311 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 248
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 4552 4569
imp 4570 89
imp 4571 89
imp 266 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 2333
imp 4581 89
imp 4582 89
imp 4544 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4543 4597
imp 4598 89
imp 4539 4599
imp 4600 89
imp 4601 2770
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
= 311 2393
imp 4607 89
all 4608
imp 4609 89
imp 4610 191
+ 2393 1
= 4612 248
imp 4613 89
all 4614
imp 4615 89
+ 3625 112
= 4617 312
= 350 3809
imp 4619 89
all 4620
imp 4621 89
+ 3814 127
= 17 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4622 4628
imp 4629 89
imp 4630 89
imp 3806 4631
imp 4632 89
imp 4633 89
imp 266 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 1628
imp 4643 89
imp 4644 89
imp 1513 4645
imp 4646 89
imp 4647 89
imp 4618 4648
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
imp 4616 4662
imp 4663 89
imp 4611 4664
imp 4665 89
imp 4666 2447
imp 4667 89
imp 4668 89
imp 4606 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 2175
imp 4678 89
imp 4679 89
imp 702 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4533 4688
all 4689
imp 4690 89
imp 4528 4691
imp 4692 89
imp 4693 89
imp 2064 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
= 2282 127
imp 4703 89
all 4704
imp 4705 89
imp 4706 191
= 128 1121
imp 4708 89
all 4709
imp 4710 89
= 1477 2292
imp 2330 2118
imp 4713 89
imp 4714 89
imp 4712 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4711 4729
imp 4730 89
imp 4707 4731
imp 4732 89
imp 4733 2151
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 2175
imp 4739 89
imp 4740 89
imp 702 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 2487 4749
all 4750
imp 4751 89
imp 1400 4752
imp 4753 89
imp 4754 89
imp 2064 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 2585
imp 4702 4764
all 4765
all 4766
all 4767
imp 4511 4768
imp 4456 4769
imp 4440 4770
= 267 2140
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
= 4447 1045
imp 4777 89
all 4778
imp 4779 89
+ 341 5
= 4781 267
imp 4780 4782
+ 1045 1
= 4784 267
imp 4785 89
all 4786
imp 4787 89
imp 4788 1471
imp 4789 89
imp 4783 4790
imp 4791 89
= 2488 267
imp 4793 89
all 4794
imp 4795 89
imp 4796 191
+ 1129 112
= 4798 1158
= 350 3045
imp 4800 89
all 4801
imp 4802 89
+ 3050 127
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 4811 89
imp 3042 4812
imp 4813 89
imp 4814 89
imp 266 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 1628
imp 4824 89
imp 4825 89
imp 2533 4826
imp 4827 89
imp 4828 89
imp 4799 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4780 4843
imp 4844 89
imp 4797 4845
imp 4846 89
+ 1121 248
s 4848
* 4849 5
s 4850
= 350 4851
imp 4852 89
all 4853
imp 4854 89
* 1 4851
+ 4856 127
= 17 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4855 4862
imp 4863 89
+ 2383 389
= 7 4865
imp 4866 89
all 4867
imp 4868 89
+ 3626 1
= 4870 389
imp 4871 89
all 4872
imp 4873 89
imp 4874 191
= 1114 3625
imp 4876 89
all 4877
imp 4878 89
= 1119 3353
v n30
= 169 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 306
all 4886
all 4887
s 4098
* 4889 5
s 4890
= 311 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 248
= 17 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
imp 4904 89
imp 4888 4905
imp 4906 89
imp 4907 89
imp 266 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 2333
imp 4917 89
imp 4918 89
imp 4880 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4879 4933
imp 4934 89
imp 4875 4935
imp 4936 89
imp 4937 2770
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
= 311 3192
imp 4943 89
all 4944
imp 4945 89
imp 4946 191
+ 3192 1
= 4948 248
imp 4949 89
all 4950
imp 4951 89
+ 2294 112
= 4953 312
= 350 4108
imp 4955 89
all 4956
imp 4957 89
+ 4113 127
= 17 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
imp 4966 89
imp 4105 4967
imp 4968 89
imp 4969 89
imp 266 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 1628
imp 4979 89
imp 4980 89
imp 1513 4981
imp 4982 89
imp 4983 89
imp 4954 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4952 4998
imp 4999 89
imp 4947 5000
imp 5001 89
imp 5002 2447
imp 5003 89
imp 5004 89
imp 4942 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 2175
imp 5014 89
imp 5015 89
imp 702 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 4869 5024
all 5025
imp 5026 89
imp 4864 5027
imp 5028 89
imp 5029 89
imp 2064 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 2839
all 5039
all 5040
all 5041
imp 4847 5042
imp 4792 5043
imp 4776 5044
all 5045
= 113 1166
imp 5047 89
all 5048
imp 5049 89
= 18 1045
imp 5050 5051
+ 1166 1
= 5053 112
imp 5054 89
all 5055
imp 5056 89
imp 5057 1471
imp 5058 89
imp 5052 5059
imp 5060 89
= 3181 112
imp 5062 89
all 5063
imp 5064 89
imp 5065 191
= 1781 1121
imp 3227 1858
imp 5068 89
imp 5069 89
imp 5067 5070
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
imp 5081 89
all 5082
imp 5083 89
imp 5050 5084
imp 5085 89
imp 5066 5086
imp 5087 89
+ 3361 1
= 5089 389
imp 5090 89
all 5091
imp 5092 89
imp 5093 191
= 1114 2294
imp 5095 89
all 5096
imp 5097 89
= 1119 3543
v n31
= 169 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 306
all 5105
all 5106
s 4545
* 5108 5
s 5109
= 311 5110
imp 5111 89
all 5112
imp 5113 89
* 1 5110
+ 5115 248
= 17 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5114 5121
imp 5122 89
imp 5123 89
imp 5107 5124
imp 5125 89
imp 5126 89
imp 266 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 2333
imp 5136 89
imp 5137 89
imp 5099 5138
imp 5139 89
imp 5140 89
all 5141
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
imp 5098 5152
imp 5153 89
imp 5094 5154
imp 5155 89
imp 5156 2770
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 2450
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 2175
imp 5170 89
imp 5171 89
imp 702 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 2281 5180
all 5181
imp 5182 89
imp 2276 5183
imp 5184 89
imp 5185 89
imp 2064 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 2839
all 5195
all 5196
all 5197
imp 5088 5198
imp 5061 5199
imp 2253 5200
all 5201
all 5202
mp 2850 2905 2905
spec 2849 312 5204
spec 5203 351 5205
spec 5046 127 5206
spec 4771 17 5207
mp 3290 5208 2905
mp 4435 5209 2905
mp 4423 5210 2905
spec 4357 349 5211
spec 4063 248 5212
spec 3766 5 5213
* 387 5
s 5215
= 2069 5216
imp 5217 89
all 5218
imp 5219 89
* 1 5216
+ 5221 341
= 17 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 5220 5227
imp 5228 89
= 7 127
imp 5230 89
all 5231
imp 5232 89
imp 5233 3699
all 5234
imp 5235 89
imp 5229 5236
imp 5237 89
imp 5238 89
imp 2064 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
+ 351 349
= 1053 1
s 4424
= 2261 1
+ 127 351
+ 51 5252
+ 312 310
= 1 5254
= 5254 1
+ 51 127
+ 351 5257
+ 51 248
+ 312 5259
= 5260 1
+ 51 4424
+ 51 2260
= 5263 470
+ 1 312
= 4363 5265
spec 15 351 2905
spec 5266 127 5267
refl 5262
law 5269
subst 5264 4424 5252 5268 5270
+ 312 470
+ 51 4363
= 5272 5273
+ 341 8
+ 5 4427
= 5275 5276
all 5277
spec 34 351 2905
spec 5278 51 5279
spec 5274 127 5280
subst 5261 5262 5253 5271 5281
= 5254 4363
= 310 1
+ 127 51
+ 1 248
= 2877 5286
spec 15 127 2905
spec 5287 51 5288
+ 248 51
= 1 5290
= 5290 1
+ 127 0
s 5293
+ 248 0
s 5295
= 5296 193
add0 127
law 5298
refl 5294
law 5300
subst 5297 5293 127 5299 5301
addS 127 0
law 5303
subst 5292 5294 349 5302 5304
refl 5285
law 5306
subst 5291 5285 349 5305 5307
subst 5284 5285 5257 5289 5308
refl 5248
law 5310
subst 5283 349 5257 5309 5311
subst 5256 5258 5253 5282 5312
subst 5255 5248 5253 5313 5311
+ 5252 51
+ 248 312
+ 5316 51
= 5317 1
+ 51 351
+ 127 5319
+ 248 470
+ 51 2877
= 5321 5322
+ 389 8
+ 5 1114
= 5324 5325
all 5326
spec 34 127 2905
spec 5327 51 5328
spec 5323 351 5329
+ 351 51
+ 127 5331
+ 312 51
+ 248 5333
= 5334 2877
spec 5266 51 5267
refl 5332
law 5337
subst 5335 5331 5319 5336 5338
+ 5316 1
+ 248 4363
= 5340 5341
+ 389 5
+ 5343 1
= 5344 5324
all 5345
spec 23 127 2905
spec 5346 351 5347
spec 5342 51 5348
subst 5318 5332 5320 5339 5349
subst 5318 5320 5253 5330 5350
s 5252
= 1 5317
+ 5252 0
s 5354
+ 5316 0
s 5356
= 5357 193
add0 5252
law 5359
refl 5355
law 5361
subst 5358 5354 5252 5360 5362
addS 5252 0
law 5364
subst 5318 5355 5352 5363 5365
refl 5315
law 5367
subst 5353 5315 5352 5366 5368
= 2261 193
refl 5250
law 5371
subst 5370 4424 5252 5268 5372
subst 5251 5352 5315 5369 5373
subst 5251 5315 5253 5351 5374
subst 5251 5253 5248 5314 5375
= 1053 193
= 1 2260
refl 4424
law 5379
subst 5378 4424 312 2905 5380
refl 313
law 5382
subst 5377 312 4424 5381 5383
subst 5249 5250 5248 5376 5384
subst 5247 313 5248 5385 2905
mp 3510 5214 5386
mp 3319 5387 2905
refl 248
law 5389
subst 3293 248 69 5388 5390
= 492 586
= 1 5
= 1 17
s 2615
* 5395 5
s 5396
= 388 5397
imp 5398 89
all 5399
imp 5400 89
* 1 5397
+ 5402 112
= 17 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5401 5408
imp 5409 89
= 7 3145
imp 5411 89
all 5412
imp 5413 89
+ 1597 1
= 5415 127
imp 5416 89
all 5417
imp 5418 89
imp 5419 191
= 128 1521
imp 5421 89
all 5422
imp 5423 89
= 1477 1130
= 169 3200
imp 5426 89
all 5427
imp 5428 89
imp 5429 306
all 5430
all 5431
s 3043
* 5433 5
s 5434
= 311 5435
imp 5436 89
all 5437
imp 5438 89
* 1 5435
+ 5440 248
= 17 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5439 5446
imp 5447 89
imp 5448 89
imp 5432 5449
imp 5450 89
imp 5451 89
imp 266 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 2118
imp 5461 89
imp 5462 89
imp 5425 5463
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
imp 5474 89
all 5475
imp 5476 89
imp 5424 5477
imp 5478 89
imp 5420 5479
imp 5480 89
imp 5481 2212
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 2175
imp 5487 89
imp 5488 89
imp 702 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5414 5497
all 5498
imp 5499 89
imp 5410 5500
imp 5501 89
imp 5502 89
imp 2064 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
= 350 5397
imp 5512 89
all 5513
imp 5514 89
+ 5402 127
= 17 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5515 5521
imp 5522 89
imp 5481 2151
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 2175
imp 5529 89
imp 5530 89
imp 702 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5414 5539
all 5540
imp 5541 89
imp 5523 5542
imp 5543 89
imp 5544 89
imp 2064 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
s 3145
* 5554 5
s 5555
= 311 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 248
= 17 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
= 7 3714
imp 5570 89
all 5571
imp 5572 89
+ 1668 1
= 5574 127
imp 5575 89
all 5576
imp 5577 89
imp 5578 191
= 128 1486
imp 5580 89
all 5581
imp 5582 89
= 1477 2951
= 169 2394
imp 5585 89
all 5586
imp 5587 89
imp 5588 306
all 5589
all 5590
s 2506
* 5592 5
s 5593
= 311 5594
imp 5595 89
all 5596
imp 5597 89
* 1 5594
+ 5599 248
= 17 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5598 5605
imp 5606 89
imp 5607 89
imp 5591 5608
imp 5609 89
imp 5610 89
imp 266 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 2118
imp 5620 89
imp 5621 89
imp 5584 5622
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
imp 5583 5636
imp 5637 89
imp 5579 5638
imp 5639 89
imp 5640 2151
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 2175
imp 5646 89
imp 5647 89
imp 702 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5573 5656
all 5657
imp 5658 89
imp 5569 5659
imp 5660 89
imp 5661 89
imp 2064 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
= 388 5556
imp 5671 89
all 5672
imp 5673 89
+ 5561 112
= 17 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
imp 5640 2212
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 2175
imp 5688 89
imp 5689 89
imp 702 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5573 5698
all 5699
imp 5700 89
imp 5682 5701
imp 5702 89
imp 5703 89
imp 2064 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 2359
imp 5670 5713
s 3714
* 5715 5
s 5716
= 350 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 127
= 17 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
= 7 1931
imp 5731 89
all 5732
imp 5733 89
s 1167
+ 5735 1
= 5736 127
imp 5737 89
all 5738
imp 5739 89
imp 5740 191
= 128 1167
imp 5742 89
all 5743
imp 5744 89
= 1477 2088
= 169 4086
imp 5747 89
all 5748
imp 5749 89
imp 5750 306
all 5751
all 5752
s 3200
* 5754 5
s 5755
= 311 5756
imp 5757 89
all 5758
imp 5759 89
* 1 5756
+ 5761 248
= 17 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5760 5767
imp 5768 89
imp 5769 89
imp 5753 5770
imp 5771 89
imp 5772 89
imp 266 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 2118
imp 5782 89
imp 5783 89
imp 5746 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5745 5798
imp 5799 89
imp 5741 5800
imp 5801 89
imp 5802 2151
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 2175
imp 5808 89
imp 5809 89
imp 702 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5734 5818
all 5819
imp 5820 89
imp 5730 5821
imp 5822 89
imp 5823 89
imp 2064 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
= 388 5717
imp 5833 89
all 5834
imp 5835 89
+ 5722 112
= 17 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5836 5842
imp 5843 89
imp 5802 2212
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 2175
imp 5850 89
imp 5851 89
imp 702 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5734 5860
all 5861
imp 5862 89
imp 5844 5863
imp 5864 89
imp 5865 89
imp 2064 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 104
imp 5832 5875
all 5876
mp 2763 2905 2905
spec 2762 112 5878
spec 5877 5 5879
spec 5714 1 5880
* 2159 5
s 5882
= 311 5883
imp 5884 89
all 5885
imp 5886 89
* 1 5883
+ 5888 248
= 17 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5887 5894
imp 5895 89
= 7 349
imp 5897 89
all 5898
imp 5899 89
= 1107 127
imp 5901 89
all 5902
imp 5903 89
imp 5904 191
= 128 351
imp 5906 89
all 5907
imp 5908 89
= 1477 267
imp 1157 2118
imp 5911 89
imp 5912 89
imp 5910 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5909 5927
imp 5928 89
imp 5905 5929
imp 5930 89
imp 5931 2151
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 2175
imp 5937 89
imp 5938 89
imp 702 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5900 5947
all 5948
imp 5949 89
imp 5896 5950
imp 5951 89
imp 5952 89
imp 2064 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
subst 5961 127 387 2905 2905
mp 5553 5881 5962
= 350 5883
imp 5964 89
all 5965
imp 5966 89
+ 5888 127
= 17 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5967 5973
imp 5974 89
imp 5931 2212
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 2175
imp 5981 89
imp 5982 89
imp 702 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5900 5991
all 5992
imp 5993 89
imp 5975 5994
imp 5995 89
imp 5996 89
imp 2064 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
subst 6005 127 387 2905 2905
mp 5511 5963 6006
refl 5
law 6008
subst 5394 5 1 6007 6009
refl 1
law 6011
subst 5393 1 5 6010 6012
refl 69
law 6014
subst 5392 5 1 6013 6015
subst 3292 69 248 5391 6016
= 2069 3323
imp 6018 89
all 6019
imp 6020 89
+ 3328 341
= 17 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6021 6027
imp 6028 89
imp 3409 2367
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 3477
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 2175
imp 6043 89
imp 6044 89
imp 702 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 3341 6053
all 6054
imp 6055 89
imp 6029 6056
imp 6057 89
imp 6058 89
imp 2064 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
= 3025 3513
imp 6068 89
all 6069
imp 6070 89
+ 3518 267
= 17 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
imp 3600 2367
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 3680
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 2175
imp 6093 89
imp 6094 89
imp 702 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 3531 6103
all 6104
imp 6105 89
imp 6079 6106
imp 6107 89
imp 6108 89
imp 2064 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 3733 3264
all 6118
imp 6119 89
imp 3729 6120
imp 6121 89
imp 6122 89
imp 2064 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
= 351 492
imp 6131 6132
imp 6117 6133
imp 3855 2367
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 3923
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 2175
imp 6148 89
imp 6149 89
imp 702 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 3787 6158
all 6159
imp 6160 89
imp 3782 6161
imp 6162 89
imp 6163 89
imp 2064 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 4028 2212
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 2175
imp 6178 89
imp 6179 89
imp 702 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 3972 6188
all 6189
imp 6190 89
imp 3968 6191
imp 6192 89
imp 6193 89
imp 2064 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 4060
imp 6172 6203
all 6204
imp 4154 2367
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 4222
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 2175
imp 6219 89
imp 6220 89
imp 702 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 4085 6229
all 6230
imp 6231 89
imp 4080 6232
imp 6233 89
imp 6234 89
imp 2064 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 4321 2212
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 2175
imp 6249 89
imp 6250 89
imp 702 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 2487 6259
all 6260
imp 6261 89
imp 1400 6262
imp 6263 89
imp 6264 89
imp 2064 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 4353
imp 6243 6274
all 6275
all 6276
imp 4601 2367
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 4669
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 2175
imp 6291 89
imp 6292 89
imp 702 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 4533 6301
all 6302
imp 6303 89
imp 4528 6304
imp 6305 89
imp 6306 89
imp 2064 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 4733 2212
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 2175
imp 6321 89
imp 6322 89
imp 702 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 2487 6331
all 6332
imp 6333 89
imp 1400 6334
imp 6335 89
imp 6336 89
imp 2064 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 2585
imp 6315 6346
all 6347
all 6348
all 6349
imp 4511 6350
imp 4456 6351
imp 4440 6352
imp 4937 2367
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 5005
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 2175
imp 6367 89
imp 6368 89
imp 702 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 4869 6377
all 6378
imp 6379 89
imp 4864 6380
imp 6381 89
imp 6382 89
imp 2064 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 2586
all 6392
all 6393
all 6394
imp 4847 6395
imp 4792 6396
imp 4776 6397
all 6398
imp 5156 2367
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 2450
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 2175
imp 6413 89
imp 6414 89
imp 702 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 2281 6423
all 6424
imp 6425 89
imp 2276 6426
imp 6427 89
imp 6428 89
imp 2064 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 2586
all 6438
all 6439
all 6440
imp 5088 6441
imp 5061 6442
imp 2253 6443
all 6444
all 6445
mp 2597 2905 2905
spec 2596 312 6447
spec 6446 351 6448
spec 6399 127 6449
spec 6353 17 6450
mp 3290 6451 2905
mp 4435 6452 2905
mp 4423 6453 2905
spec 6277 349 6454
spec 6205 389 6455
spec 6134 1 6456
= 3025 5216
imp 6458 89
all 6459
imp 6460 89
+ 5221 267
= 17 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6461 6467
imp 6468 89
imp 5233 6103
all 6470
imp 6471 89
imp 6469 6472
imp 6473 89
imp 6474 89
imp 2064 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
subst 6483 313 5248 5385 2905
mp 6067 6457 6484
mp 3178 6485 2905
subst 3291 70 248 6017 6486
mp 3285 2905 6487
intro 6488
= 586 1
imp 6131 3764
imp 3713 6491
imp 3956 6203
all 6493
imp 4255 6274
all 6495
all 6496
imp 4702 6346
all 6498
all 6499
all 6500
imp 4511 6501
imp 4456 6502
imp 4439 6503
imp 5038 2586
all 6505
all 6506
all 6507
imp 4847 6508
imp 4792 6509
imp 4775 6510
all 6511
imp 5194 2586
all 6513
all 6514
all 6515
imp 5088 6516
imp 5061 6517
imp 2252 6518
all 6519
all 6520
mp 2874 2905 2905
spec 2873 312 6522
spec 6521 351 6523
spec 6512 127 6524
spec 6504 17 6525
mp 3289 6526 2905
mp 4435 6527 2905
mp 4423 6528 2905
spec 6497 349 6529
spec 6494 248 6530
spec 6492 1 6531
mp 3510 6532 5386
mp 3178 6533 2905
subst 3293 248 70 6534 5390
= 492 148
refl 70
law 6537
subst 6536 1 5 6010 6538
subst 6490 70 248 6535 6539
imp 3763 6132
imp 6117 6541
imp 6172 4061
all 6543
imp 6243 4354
all 6545
all 6546
imp 6315 4764
all 6548
all 6549
all 6550
imp 4511 6551
imp 4456 6552
imp 4439 6553
imp 6391 2839
all 6555
all 6556
all 6557
imp 4847 6558
imp 4792 6559
imp 4775 6560
all 6561
imp 6437 2839
all 6563
all 6564
all 6565
imp 5088 6566
imp 5061 6567
imp 2252 6568
all 6569
all 6570
mp 2862 2905 2905
spec 2861 312 6572
spec 6571 351 6573
spec 6562 127 6574
spec 6554 17 6575
mp 3289 6576 2905
mp 4435 6577 2905
mp 4423 6578 2905
spec 6547 349 6579
spec 6544 389 6580
spec 6542 5 6581
mp 6067 6582 6484
mp 3319 6583 2905
subst 3291 69 248 6540 6584
mp 3285 2905 6585
intro 6586
mp 3290 6489 6587
intro 6588
dne 6589
mp 3285 2905 6590
intro 6591
gen 6592
mp 3180 3284 6593
intro 6594
dne 6595
mp 3144 2905 6596
intro 6597
gen 6598
mp 3123 3143 6599
intro 6600
dne 6601
mp 3005 2905 6602
intro 6603
gen 6604
mp 2932 3004 6605
intro 6606
dne 6607
intro 6608
+ 127 5
+ 127 193
= 6610 6611
+ 1 6
= 42 6613
= 17 6
imp 6614 6615
+ 1 112
= 6617 13
= 112 5
imp 6618 6619
all 6620
spec 46 5 2905
spec 6621 193 6622
spec 6616 127 6623
+ 248 17
= 6625 1
= 389 1
+ 310 5
= 6628 1
+ 1 127
+ 51 6630
+ 248 6
= 1 6632
= 6632 1
+ 127 470
+ 51 5
+ 248 6636
= 6637 1
+ 51 128
+ 51 708
= 6640 470
spec 5287 1 5288
refl 6639
law 6643
subst 6641 128 6630 6642 6644
spec 5323 1 5329
subst 6638 6639 6631 6645 6646
= 6632 2877
= 6 1
+ 1 51
spec 15 1 2905
spec 14 51 6651
+ 5 51
= 1 6653
= 6653 1
+ 1 0
s 6656
+ 5 0
s 6658
= 6659 193
add0 1
law 6661
refl 6657
law 6663
subst 6660 6656 1 6662 6664
addS 1 0
law 6666
subst 6655 6657 193 6665 6667
refl 6650
law 6669
subst 6654 6650 193 6668 6670
subst 6649 6650 470 6652 6671
refl 6611
law 6673
subst 6648 193 470 6672 6674
subst 6634 6635 6631 6647 6675
subst 6633 6611 6631 6676 6674
+ 5257 1
+ 5259 5
= 6679 1
+ 5259 1
= 6681 5322
+ 6636 1
+ 51 8
= 6683 6684
all 6685
spec 23 51 2905
spec 6686 127 6687
spec 6682 1 6688
subst 6680 6639 6631 6645 6689
= 6628 13
refl 350
law 6692
subst 6691 349 5257 5309 6693
subst 6629 6678 6631 6690 6694
subst 6629 6631 6611 6677 6695
= 1 6628
subst 6697 350 248 2905 6693
subst 6627 350 6611 6696 6698
subst 6626 248 6611 6699 2905
mp 6612 6624 6700
mp 194 6609 6701
mp 2908 2905 6702
intro 6703
gen 6704
mp 1586 2905 6705
intro 6706
dne 6707
intro 6708
mp 2876 2905 2905
intro 6710
intro 6711
mp 2884 2905 6712
intro 6713
dne 6714
= 128 349
imp 6716 89
all 6717
imp 6718 89
= 2877 310
imp 6720 89
all 6721
imp 6722 89
= 311 5
imp 6724 89
all 6725
imp 6726 89
= 2877 5
imp 6728 89
all 6729
imp 6730 89
imp 6727 6731
imp 6723 6732
= 1114 5
imp 6734 89
all 6735
imp 6736 89
imp 108 6737
imp 2897 6738
all 6739
spec 125 112 2905
spec 6740 387 6741
spec 6733 127 6742
spec 102 112 2905
mp 6719 6743 6744
mp 1587 6745 2905
mp 1476 6715 6746
mp 1777 6709 6747
mp 37 2905 6748
intro 6749
gen 6750
mp 2887 2907 6751
intro 6752
dne 6753
intro 6754
intro 6755
intro 6756
gen 6757
gen 6758
gen 6759
gen 6760
intro 6761
intro 6762
intro 6763
intro 6764
intro 6765
intro 6766
intro 6767
intro 6768
intro 2905
mp 2875 6769 6770
intro 6771
mp 2863 6772 6770
intro 6773
mp 2851 6774 6770
intro 6775
mp 2764 6776 6770
intro 6777
mp 2598 6778 6770
intro 6779
mp 2248 6780 6770
intro 6781
mp 2206 6782 6770
intro 6783
+ 2159 1
= 6785 17
imp 6786 89
all 6787
imp 6788 89
imp 6789 191
= 25 387
imp 6791 89
all 6792
imp 6793 89
= 1043 390
= 311 1933
imp 6796 89
all 6797
imp 6798 89
+ 1938 248
= 17 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6799 6805
imp 6806 89
imp 6807 89
imp 1930 6808
imp 6809 89
imp 6810 89
imp 266 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 1745
imp 6820 89
imp 6821 89
imp 6795 6822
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
imp 6794 6836
imp 6837 89
imp 6790 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
all 6843
imp 2051 6844
all 6845
imp 479 191
= 25 0
imp 6848 89
all 6849
imp 6850 89
= 1043 0
= 311 253
imp 6853 89
all 6854
imp 6855 89
+ 258 248
= 17 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6856 6862
imp 6863 89
imp 6864 89
imp 457 6865
imp 6866 89
imp 6867 89
imp 266 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 1745
imp 6877 89
imp 6878 89
imp 6852 6879
imp 6880 89
imp 6881 89
all 6882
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
imp 6851 6893
imp 6894 89
imp 6847 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
all 6900
ind 2051
imp 483 245
imp 216 89
all 6904
imp 6905 89
= 247 0
imp 6876 426
imp 6908 89
imp 6909 89
imp 6907 6910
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
imp 6906 6924
imp 6925 89
imp 6903 6926
imp 6927 89
spec 6898 0 2905
imp 483 6928
spec 449 0 2905
spec 6930 1 6931
= 0 1
imp 6933 89
imp 6934 483
imp 97 6935
spec 210 0 2905
spec 6936 1 6937
spec 97 1 2905
mp 97 6938 6939
refl 0
law 6941
subst 191 0 1 2905 6942
mp 191 2905 6943
intro 6944
mp 6934 6940 6945
mp 483 6932 6946
mp 6928 6929 6947
intro 6948
mp 6900 2905 6949
intro 6950
imp 483 1241
imp 6876 1890
imp 6953 89
imp 6954 89
imp 6907 6955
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
imp 6966 89
all 6967
imp 6968 89
imp 6906 6969
imp 6970 89
imp 6952 6971
imp 6972 89
spec 6898 51 2905
subst 5393 1 0 2905 6012
spec 1322 0 2905
subst 6973 0 1 6975 6976
mp 6973 6974 6977
intro 6978
mp 6900 2905 6979
intro 6980
mp 192 6951 6981
intro 6982
dne 6983
gen 6984
mp 6901 6902 6985
spec 198 1 2905
mp 192 6987 2905
= 1983 112
imp 6989 89
all 6990
imp 6991 89
imp 6992 191
= 113 349
imp 6994 89
all 6995
imp 6996 89
= 1781 352
imp 2017 1858
imp 6999 89
imp 7000 89
imp 6998 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 6997 7015
imp 7016 89
imp 6993 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
= 350 17
imp 7023 89
all 7024
imp 7025 89
imp 7026 191
= 25 127
imp 7028 89
all 7029
imp 7030 89
= 1043 351
imp 1806 1745
imp 7033 89
imp 7034 89
imp 7032 7035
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
imp 7046 89
all 7047
imp 7048 89
imp 7031 7049
imp 7050 89
imp 7027 7051
imp 7052 89
imp 7053 89
all 7054
= 311 17
imp 7056 89
all 7057
imp 7058 89
imp 7059 191
= 25 248
imp 7061 89
all 7062
imp 7063 89
= 1043 312
imp 1513 1745
imp 7066 89
imp 7067 89
imp 7065 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7064 7082
imp 7083 89
imp 7060 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
spec 7089 1 2905
= 1654 127
imp 7091 89
all 7092
imp 7093 89
imp 7094 191
= 128 310
imp 7096 89
all 7097
imp 7098 89
= 1477 313
imp 1695 2118
imp 7101 89
imp 7102 89
imp 7100 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7099 7117
imp 7118 89
imp 7095 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
= 311 387
imp 7125 89
all 7126
imp 7127 89
imp 7128 191
= 388 248
imp 7130 89
all 7131
imp 7132 89
= 1922 312
imp 1513 1961
imp 7135 89
imp 7136 89
imp 7134 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7133 7151
imp 7152 89
imp 7129 7153
imp 7154 89
imp 7155 89
all 7156
+ 390 1
= 7158 17
imp 7159 89
all 7160
imp 7161 89
imp 7162 191
= 1043 341
= 311 1169
imp 7165 89
all 7166
imp 7167 89
+ 1174 248
= 17 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
imp 7176 89
imp 1165 7177
imp 7178 89
imp 7179 89
imp 266 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 1745
imp 7189 89
imp 7190 89
imp 7164 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 2891 7205
imp 7206 89
imp 7163 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
spec 7212 6 2905
+ 2615 1
= 7214 248
imp 7215 89
all 7216
imp 7217 89
imp 7218 191
= 2877 390
imp 7220 89
all 7221
imp 7222 89
+ 312 112
= 7224 1053
= 169 2951
imp 7226 89
all 7227
imp 7228 89
imp 7229 306
all 7230
all 7231
* 5735 5
s 7233
= 311 7234
imp 7235 89
all 7236
imp 7237 89
* 1 7234
+ 7239 248
= 17 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7238 7245
imp 7246 89
imp 7247 89
imp 7232 7248
imp 7249 89
imp 7250 89
imp 266 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
= 350 1488
imp 7260 89
all 7261
imp 7262 89
+ 1493 127
= 17 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7263 7269
imp 7270 89
imp 7271 89
imp 1485 7272
imp 7273 89
imp 7274 89
imp 266 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 1628
imp 7284 89
imp 7285 89
imp 7259 7286
imp 7287 89
imp 7288 89
imp 7225 7289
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
imp 7223 7303
imp 7304 89
imp 7219 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7094 216
imp 1548 1702
imp 7312 89
imp 7313 89
imp 1695 7314
imp 7315 89
imp 7316 89
imp 7100 7317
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
imp 7099 7331
imp 7332 89
imp 7311 7333
imp 7334 89
spec 7308 8 2905
= 7214 5
imp 7337 89
all 7338
imp 7339 89
= 18 0
imp 7340 7341
= 8 390
imp 7343 89
all 7344
imp 7345 89
= 247 1053
+ 389 248
* 59 7348
= 7349 17
imp 7350 89
imp 417 7351
imp 7352 89
imp 7353 89
imp 379 7354
imp 7355 89
imp 7356 89
imp 7259 7357
imp 7358 89
imp 7359 89
imp 7347 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7346 7374
imp 7375 89
imp 7342 7376
imp 7377 89
= 1 127
refl 112
law 7380
subst 7379 112 168 2905 7381
= 311 112
imp 7383 89
all 7384
imp 7385 89
imp 7386 1471
= 113 248
imp 7388 89
all 7389
imp 7390 89
= 1781 312
imp 1513 1833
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
= 7158 127
imp 7414 89
all 7415
imp 7416 89
imp 7417 2362
= 128 389
imp 7419 89
all 7420
imp 7421 89
= 1477 341
imp 1548 4399
imp 7424 89
imp 7425 89
imp 7188 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7422 7443
imp 7444 89
imp 7418 7445
imp 7446 89
= 7158 349
imp 7448 89
all 7449
imp 7450 89
imp 7451 191
= 350 389
imp 7453 89
all 7454
imp 7455 89
= 1588 341
imp 7188 1631
imp 7458 89
imp 7459 89
imp 7457 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7456 7474
imp 7475 89
imp 7452 7476
imp 7477 89
= 7214 349
imp 7479 89
all 7480
imp 7481 89
imp 7482 6848
= 350 390
imp 7484 89
all 7485
imp 7486 89
= 1588 1053
+ 389 127
* 59 7489
= 7490 17
imp 7491 89
imp 417 7492
imp 7493 89
imp 7494 89
imp 1624 7495
imp 7496 89
imp 7497 89
imp 7259 7498
imp 7499 89
imp 7500 89
imp 7488 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7487 7515
imp 7516 89
imp 7483 7517
imp 7518 89
imp 7478 7519
imp 7447 7520
= 1107 248
imp 7522 89
all 7523
imp 7524 89
imp 7525 1471
= 2877 351
imp 7527 89
all 7528
imp 7529 89
= 7224 267
imp 7283 1554
imp 7532 89
imp 7533 89
imp 1157 7534
imp 7535 89
imp 7536 89
imp 7531 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7530 7551
imp 7552 89
imp 7526 7553
imp 7554 89
= 1107 310
imp 7556 89
all 7557
imp 7558 89
imp 7559 191
= 311 351
imp 7561 89
all 7562
imp 7563 89
+ 313 112
= 7565 267
= 350 1670
imp 7567 89
all 7568
imp 7569 89
+ 1675 127
= 17 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 89
imp 1667 7579
imp 7580 89
imp 7581 89
imp 266 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 1628
imp 7591 89
imp 7592 89
imp 1157 7593
imp 7594 89
imp 7595 89
imp 7566 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7564 7610
imp 7611 89
imp 7560 7612
imp 7613 89
+ 3145 1
= 7615 310
imp 7616 89
all 7617
imp 7618 89
imp 7619 216
= 311 352
imp 7621 89
all 7622
imp 7623 89
= 7565 1521
= 169 2088
imp 7626 89
all 7627
imp 7628 89
imp 7629 306
all 7630
all 7631
s 1130
* 7633 5
s 7634
= 311 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 248
= 17 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
imp 7648 89
imp 7632 7649
imp 7650 89
imp 7651 89
imp 266 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7590 1702
imp 7661 89
imp 7662 89
imp 7660 7663
imp 7664 89
imp 7665 89
imp 7625 7666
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
imp 7677 89
all 7678
imp 7679 89
imp 7624 7680
imp 7681 89
imp 7620 7682
imp 7683 89
imp 7614 7684
imp 7555 7685
all 7686
= 2933 112
imp 7688 89
all 7689
imp 7690 89
imp 7691 1471
= 113 312
imp 7693 89
all 7694
imp 7695 89
= 1781 1045
imp 2978 1833
imp 7698 89
imp 7699 89
imp 7697 7700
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
imp 7711 89
all 7712
imp 7713 89
imp 7696 7714
imp 7715 89
imp 7692 7716
imp 7717 89
= 2933 387
imp 7719 89
all 7720
imp 7721 89
imp 7722 191
= 388 312
imp 7724 89
all 7725
imp 7726 89
= 1922 1045
imp 2978 1961
imp 7729 89
imp 7730 89
imp 7728 7731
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
imp 7742 89
all 7743
imp 7744 89
imp 7727 7745
imp 7746 89
imp 7723 7747
imp 7748 89
+ 3714 1
= 7750 387
imp 7751 89
all 7752
imp 7753 89
imp 7754 216
= 388 313
imp 7756 89
all 7757
imp 7758 89
= 1922 1486
= 169 3043
imp 7761 89
all 7762
imp 7763 89
imp 7764 306
all 7765
all 7766
s 2951
* 7768 5
s 7769
= 311 7770
imp 7771 89
all 7772
imp 7773 89
* 1 7770
+ 7775 248
= 17 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7774 7781
imp 7782 89
imp 7783 89
imp 7767 7784
imp 7785 89
imp 7786 89
imp 266 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 2020
imp 7796 89
imp 7797 89
imp 7760 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7759 7812
imp 7813 89
imp 7755 7814
imp 7815 89
imp 7749 7816
imp 7718 7817
all 7818
all 7819
spec 2046 127 2905
spec 7820 17 7821
spec 7687 5 7822
spec 7521 1 7823
mp 7413 7824 2905
mp 7155 7825 2905
subst 7378 168 112 7382 7826
mp 7335 7336 7827
intro 7828
mp 7310 2905 7829
intro 7830
gen 7831
mp 7157 7213 7832
intro 7833
dne 7834
mp 7124 2905 7835
intro 7836
gen 7837
mp 7055 7090 7838
intro 7839
dne 7840
mp 7022 2905 7841
intro 7842
gen 7843
mp 196 6988 7844
intro 7845
dne 7846
mp 6843 2905 7847
intro 7848
+ 290 1
= 7850 5
imp 7851 89
all 7852
imp 7853 89
imp 7854 1241
= 8 168
imp 7856 89
all 7857
imp 7858 89
= 247 310
= 169 1521
imp 7861 89
all 7862
imp 7863 89
imp 7864 306
all 7865
all 7866
= 311 3716
imp 7868 89
all 7869
imp 7870 89
+ 3721 248
= 17 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7871 7877
imp 7878 89
imp 7879 89
imp 7867 7880
imp 7881 89
imp 7882 89
imp 266 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 1890
imp 7892 89
imp 7893 89
imp 7860 7894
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
imp 7859 7908
imp 7909 89
imp 7855 7910
imp 7911 89
spec 6841 51 2905
= 6785 5
imp 7914 89
all 7915
imp 7916 89
imp 7917 1241
= 8 387
imp 7919 89
all 7920
imp 7921 89
= 247 390
imp 6819 1890
imp 7924 89
imp 7925 89
imp 7923 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7922 7940
imp 7941 89
imp 7918 7942
imp 7943 89
spec 1322 6 2905
subst 7944 0 1 6975 7945
mp 7912 7913 7946
intro 7947
mp 6843 2905 7948
intro 7949
mp 192 7849 7950
intro 7951
dne 7952
gen 7953
intro 7954
gen 7955
mp 6846 6986 7956
mp 2052 6784 7957
intro 7958
imp 1775 89
imp 2908 89
= 17 112
imp 7962 89
= 112 1
imp 7964 89
= 350 5
imp 7966 89
all 7967
imp 7968 89
imp 7965 7969
imp 863 7970
spec 210 17 2905
spec 7971 112 7972
imp 6727 89
imp 2892 89
all 7975
imp 7976 89
imp 7974 7977
spec 1326 112 2905
spec 7978 17 7979
mp 7960 7980 2905
mp 1780 7973 7981
= 1 112
refl 17
law 7984
subst 7983 17 112 2905 7985
mp 2908 2905 7986
intro 7987
mp 7963 7982 7988
imp 1658 7341
imp 1624 7354
imp 7991 89
imp 7992 89
imp 1695 7993
imp 7994 89
imp 7995 89
imp 1660 7996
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
imp 795 8010
imp 8011 89
imp 7990 8012
imp 8013 89
imp 1582 1471
imp 1624 1554
imp 8016 89
imp 8017 89
imp 1513 8018
imp 8019 89
imp 8020 89
imp 1589 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 1587 8035
imp 8036 89
imp 8015 8037
imp 8038 89
imp 1470 2362
imp 1513 7426
imp 8041 89
imp 8042 89
imp 1478 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 1476 8057
imp 8058 89
imp 8040 8059
imp 8060 89
+ 349 5
= 8062 248
= 7158 248
imp 8064 89
all 8065
imp 8066 89
= 112 0
imp 8067 8068
= 2877 389
imp 8070 89
all 8071
imp 8072 89
= 7224 341
* 59 351
= 8075 17
imp 8076 89
imp 417 8077
imp 8078 89
imp 8079 89
imp 7283 8080
imp 8081 89
imp 8082 89
imp 7188 8083
imp 8084 89
imp 8085 89
imp 8074 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8073 8100
imp 8101 89
imp 8069 8102
imp 8103 89
= 7158 310
imp 8105 89
all 8106
imp 8107 89
imp 8108 191
= 311 389
imp 8110 89
all 8111
imp 8112 89
= 7565 341
imp 7188 7593
imp 8115 89
imp 8116 89
imp 8114 8117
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
imp 8113 8131
imp 8132 89
imp 8109 8133
imp 8134 89
= 7214 310
imp 8136 89
all 8137
imp 8138 89
= 113 0
imp 8139 8140
= 311 390
imp 8142 89
all 8143
imp 8144 89
= 7565 1053
* 59 4424
= 8147 17
imp 8148 89
imp 417 8149
imp 8150 89
imp 8151 89
imp 7590 8152
imp 8153 89
imp 8154 89
imp 7259 8155
imp 8156 89
imp 8157 89
imp 8146 8158
imp 8159 89
imp 8160 89
all 8161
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
imp 8145 8172
imp 8173 89
imp 8141 8174
imp 8175 89
imp 8135 8176
imp 8104 8177
imp 8063 8178
+ 310 17
= 8180 389
imp 1111 1471
imp 1194 1554
imp 8183 89
imp 8184 89
imp 1157 8185
imp 8186 89
imp 8187 89
imp 1120 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 1118 8202
imp 8203 89
imp 8182 8204
imp 8205 89
= 1107 390
imp 8207 89
all 8208
imp 8209 89
imp 8210 191
= 7158 351
imp 8212 89
all 8213
imp 8214 89
+ 1053 112
= 8216 267
= 350 7234
imp 8218 89
all 8219
imp 8220 89
+ 7239 127
= 17 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8221 8227
imp 8228 89
imp 8229 89
imp 7232 8230
imp 8231 89
imp 8232 89
imp 266 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 1628
imp 8242 89
imp 8243 89
imp 1157 8244
imp 8245 89
imp 8246 89
imp 8217 8247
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
imp 8258 89
all 8259
imp 8260 89
imp 8215 8261
imp 8262 89
imp 8211 8263
imp 8264 89
= 7615 390
imp 8266 89
all 8267
imp 8268 89
imp 8269 216
= 7158 352
imp 8271 89
all 8272
imp 8273 89
= 8216 1521
imp 8241 1702
imp 8276 89
imp 8277 89
imp 7660 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8274 8295
imp 8296 89
imp 8270 8297
imp 8298 89
imp 8265 8299
imp 8206 8300
imp 8181 8301
all 8302
+ 390 17
= 8304 351
= 2933 351
imp 8306 89
all 8307
imp 8308 89
imp 8309 1471
+ 351 1
= 8311 312
imp 8312 89
all 8313
imp 8314 89
+ 267 112
= 8316 1045
= 350 1132
imp 8318 89
all 8319
imp 8320 89
+ 1137 127
= 17 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 8321 8327
imp 8328 89
imp 8329 89
imp 1128 8330
imp 8331 89
imp 8332 89
imp 266 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 1554
imp 8342 89
imp 8343 89
imp 2978 8344
imp 8345 89
imp 8346 89
imp 8317 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8315 8361
imp 8362 89
imp 8310 8363
imp 8364 89
= 2933 352
imp 8366 89
all 8367
imp 8368 89
imp 8369 191
= 1107 312
imp 8371 89
all 8372
imp 8373 89
+ 1521 112
= 8375 1045
= 350 7635
imp 8377 89
all 8378
imp 8379 89
+ 7640 127
= 17 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8380 8386
imp 8387 89
imp 8388 89
imp 7632 8389
imp 8390 89
imp 8391 89
imp 266 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 1628
imp 8401 89
imp 8402 89
imp 2978 8403
imp 8404 89
imp 8405 89
imp 8376 8406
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
imp 8374 8420
imp 8421 89
imp 8370 8422
imp 8423 89
= 7750 352
imp 8425 89
all 8426
imp 8427 89
imp 8428 216
= 1107 313
imp 8430 89
all 8431
imp 8432 89
= 8375 1486
imp 8400 1702
imp 8435 89
imp 8436 89
imp 7795 8437
imp 8438 89
imp 8439 89
imp 8434 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8433 8454
imp 8455 89
imp 8429 8456
imp 8457 89
imp 8424 8458
imp 8365 8459
imp 8305 8460
all 8461
all 8462
= 1465 312
imp 2073 1471
imp 2115 1557
imp 8466 89
imp 8467 89
imp 2079 8468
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
imp 2078 8482
imp 8483 89
imp 8465 8484
imp 8485 89
= 2069 349
imp 8487 89
all 8488
imp 8489 89
imp 8490 191
= 350 341
imp 8492 89
all 8493
imp 8494 89
= 1588 1166
imp 2115 1631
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
= 2620 349
imp 8518 89
all 8519
imp 8520 89
imp 8521 216
= 350 1053
imp 8523 89
all 8524
imp 8525 89
= 1588 1167
imp 2665 1705
imp 8528 89
imp 8529 89
imp 8527 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8526 8544
imp 8545 89
imp 8522 8546
imp 8547 89
imp 8517 8548
imp 8486 8549
imp 8464 8550
all 8551
all 8552
all 8553
spec 1733 127 2905
spec 8554 112 8555
spec 8463 1 8556
spec 8303 17 8557
spec 8179 5 8558
mp 1918 8559 2905
mp 8061 8560 2905
mp 8039 8561 2905
mp 8014 2905 8562
intro 8563
gen 8564
mp 1920 7989 8565
intro 8566
dne 8567
mp 2041 2905 8568
intro 8569
imp 1658 191
imp 1695 1631
imp 8572 89
imp 8573 89
imp 1660 8574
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
imp 795 8588
imp 8589 89
imp 8571 8590
imp 8591 89
= 1 18
= 13 51
= 388 112
imp 8595 89
all 8596
imp 8597 89
imp 8598 1241
= 113 112
imp 8600 89
all 8601
imp 8602 89
= 1781 389
imp 1830 1298
imp 8605 89
imp 8606 89
imp 1080 8607
imp 8608 89
imp 8609 89
imp 8604 8610
imp 8611 89
imp 8612 89
all 8613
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
imp 8603 8624
imp 8625 89
imp 8599 8626
imp 8627 89
imp 8598 1471
imp 1080 1833
imp 8630 89
imp 8631 89
imp 8604 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8603 8646
imp 8647 89
imp 8629 8648
imp 8649 89
= 350 127
imp 8651 89
all 8652
imp 8653 89
imp 8654 2362
= 128 127
imp 8656 89
all 8657
imp 8658 89
= 1477 351
imp 1806 7426
imp 8661 89
imp 8662 89
imp 8660 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8659 8677
imp 8678 89
imp 8655 8679
imp 8680 89
imp 8654 191
imp 1806 2118
imp 8683 89
imp 8684 89
imp 8660 8685
imp 8686 89
imp 8687 89
all 8688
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
imp 8659 8699
imp 8700 89
imp 8682 8701
imp 8702 89
imp 8703 2359
imp 8681 8704
= 311 248
imp 8706 89
all 8707
imp 8708 89
imp 8709 1471
= 2877 248
imp 8711 89
all 8712
imp 8713 89
= 7224 312
imp 1513 7534
imp 8716 89
imp 8717 89
imp 8715 8718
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
imp 8714 8732
imp 8733 89
imp 8710 8734
imp 8735 89
imp 8709 191
imp 1513 7286
imp 8738 89
imp 8739 89
imp 8715 8740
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
imp 8751 89
all 8752
imp 8753 89
imp 8714 8754
imp 8755 89
imp 8737 8756
imp 8757 89
imp 8758 104
imp 8736 8759
all 8760
= 7158 112
imp 8762 89
all 8763
imp 8764 89
imp 8765 1471
= 113 389
imp 8767 89
all 8768
imp 8769 89
= 1781 341
imp 7188 1833
imp 8772 89
imp 8773 89
imp 8771 8774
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
imp 8770 8788
imp 8789 89
imp 8766 8790
imp 8791 89
imp 8765 191
imp 7188 1858
imp 8794 89
imp 8795 89
imp 8771 8796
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
imp 8807 89
all 8808
imp 8809 89
imp 8770 8810
imp 8811 89
imp 8793 8812
imp 8813 89
imp 8814 104
imp 8792 8815
all 8816
all 8817
spec 1884 17 2905
spec 8818 17 8819
spec 8761 5 8820
spec 8705 51 8821
imp 5233 2362
= 1477 127
imp 1268 7426
imp 8825 89
imp 8826 89
imp 8824 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 863 8841
imp 8842 89
imp 8823 8843
imp 8844 89
subst 8845 112 17 2905 2905
mp 8650 8822 8846
spec 1911 17 2905
mp 8628 8847 8848
subst 5394 5 51 8849 6009
= 470 51
imp 1652 191
imp 1582 8852
imp 7209 191
imp 7162 8854
all 8855
spec 1770 112 2905
spec 8856 168 8857
spec 8853 1 8858
subst 7379 112 17 2905 7381
spec 92 168 2905
subst 5900 17 112 8860 8861
mp 1916 8859 8862
mp 1982 8863 2905
subst 5393 1 0 8864 6012
add0 51
law 8866
subst 8851 0 1 8865 8867
subst 8594 51 5 8850 8868
refl 8
law 8870
subst 8593 8 51 8869 8871
imp 5900 1241
= 1588 127
imp 1624 1298
imp 8875 89
imp 8876 89
imp 1268 8877
imp 8878 89
imp 8879 89
imp 8874 8880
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
imp 8891 89
all 8892
imp 8893 89
imp 7969 8894
imp 8895 89
imp 8873 8896
imp 8897 89
= 387 193
refl 168
law 8900
subst 8899 17 112 8860 8901
spec 1911 168 2905
subst 8898 168 387 8902 8903
subst 8592 51 8 8872 8904
mp 2041 2905 8905
intro 8906
mp 7961 8570 8907
intro 8908
dne 8909
mp 2041 2905 8910
intro 8911
= 13 0
imp 1470 191
imp 1513 2118
imp 8915 89
imp 8916 89
imp 1478 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 1476 8931
imp 8932 89
imp 8914 8933
imp 8934 89
imp 8935 191
imp 1470 8936
spec 8856 17 8857
spec 8937 5 8938
mp 1775 8939 2905
mp 1854 8940 2905
subst 5394 5 0 8941 6009
= 2 0
= 113 387
imp 8944 89
all 8945
imp 8946 89
imp 863 6727
imp 1470 8948
= 7158 5
imp 8950 89
all 8951
imp 8952 89
imp 108 8953
imp 7162 8954
all 8955
spec 125 387 2905
spec 8956 17 8957
spec 8949 168 8958
mp 1775 8959 2905
spec 102 17 2905
mp 8947 8960 8961
mp 1916 8859 8962
mp 1982 8963 2905
subst 5393 1 0 8964 6012
add0 0
law 8966
subst 8943 0 1 8965 8967
subst 8913 0 5 8942 8968
subst 8593 8 0 8969 8871
= 1654 5
imp 8971 89
all 8972
imp 8973 89
imp 8974 245
= 8 310
imp 8976 89
all 8977
imp 8978 89
= 247 313
imp 1695 426
imp 8981 89
imp 8982 89
imp 8980 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8979 8997
imp 8998 89
imp 8975 8999
imp 9000 89
imp 8974 9001
spec 449 387 2905
spec 9002 168 9003
= 1654 6
imp 9005 89
all 9006
imp 9007 89
imp 6727 9008
spec 175 387 2905
spec 9009 17 9010
mp 1775 9011 2905
mp 1987 9004 9012
subst 8592 0 8 8970 9013
mp 2041 2905 9014
intro 9015
mp 7960 8912 9016
intro 9017
dne 9018
intro 9019
intro 9020
gen 9021
gen 9022
gen 9023
gen 9024
mp 2047 7959 9025
intro 9026
spec 1041 1 2905
= 169 17
imp 9029 89
all 9030
imp 9031 89
imp 9032 1241
= 25 17
imp 9034 89
all 9035
imp 9036 89
= 1043 248
imp 1104 1298
imp 9039 89
imp 9040 89
imp 340 9041
imp 9042 89
imp 9043 89
imp 9038 9044
imp 9045 89
imp 9046 89
all 9047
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
imp 9037 9058
imp 9059 89
imp 9033 9060
imp 9061 89
* 52 51
= 9063 1
= 6658 5
+ 17 0
= 9066 17
= 1293 5
imp 9068 8628
imp 1351 9069
imp 1447 9070
imp 1447 9071
imp 9067 9072
+ 112 0
= 9074 112
= 311 392
imp 9076 89
all 9077
imp 9078 89
+ 397 248
= 17 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9079 9085
imp 9086 89
imp 9087 89
imp 386 9088
imp 9089 89
imp 9090 89
imp 266 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
= 350 392
imp 9100 89
all 9101
imp 9102 89
+ 397 127
= 17 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9103 9109
imp 9110 89
imp 9111 89
imp 386 9112
imp 9113 89
imp 9114 89
imp 266 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 8654 1241
imp 1548 1298
imp 9125 89
imp 9126 89
imp 1806 9127
imp 9128 89
imp 9129 89
imp 8660 9130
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
imp 9141 89
all 9142
imp 9143 89
imp 8659 9144
imp 9145 89
imp 9124 9146
imp 9147 89
imp 1294 9148
imp 1351 9149
imp 9123 9150
imp 9099 9151
imp 9075 9152
all 9153
= 5293 127
imp 8709 1241
imp 7283 1298
imp 9157 89
imp 9158 89
imp 1513 9159
imp 9160 89
imp 9161 89
imp 8715 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 8714 9176
imp 9177 89
imp 9156 9178
imp 9179 89
imp 1294 9180
imp 1351 9181
imp 379 9182
imp 1268 9183
imp 9155 9184
all 9185
all 9186
= 7158 389
imp 9188 89
all 9189
imp 9190 89
imp 9191 1241
= 1114 389
imp 9193 89
all 9194
imp 9195 89
= 1119 341
imp 1194 1298
imp 9198 89
imp 9199 89
imp 7188 9200
imp 9201 89
imp 9202 89
imp 9197 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9196 9217
imp 9218 89
imp 9192 9219
imp 9220 89
imp 1294 9221
imp 417 9222
imp 1104 9223
imp 340 9224
imp 9038 9225
all 9226
all 9227
all 9228
= 1107 351
imp 9230 89
all 9231
imp 9232 89
imp 9233 1112
= 8311 351
imp 9235 89
all 9236
imp 9237 89
= 8316 267
imp 8341 1200
imp 9240 89
imp 9241 89
imp 1157 9242
imp 9243 89
imp 9244 89
imp 9239 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9238 9259
imp 9260 89
imp 9234 9261
imp 9262 89
imp 1106 9263
imp 417 9264
imp 1830 9265
imp 1080 9266
imp 8604 9267
all 9268
all 9269
all 9270
all 9271
= 2933 389
imp 9273 89
all 9274
imp 9275 89
imp 9276 1112
= 1114 312
imp 9278 89
all 9279
imp 9280 89
= 1119 1045
imp 2978 1203
imp 9283 89
imp 9284 89
imp 9282 9285
imp 9286 89
imp 9287 89
all 9288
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
imp 9281 9299
imp 9300 89
imp 9277 9301
imp 9302 89
imp 1106 9303
imp 417 9304
imp 1104 9305
imp 1806 9306
imp 7032 9307
all 9308
all 9309
all 9310
all 9311
all 9312
spec 1235 5 2905
spec 9313 5 9314
spec 9272 51 9315
spec 9229 0 9316
spec 9187 1 9317
spec 9154 1 9318
spec 9073 51 9319
add0 5
law 9321
mp 9065 9320 9322
mp 997 9323 2905
mp 997 9324 2905
mp 469 9325 2905
* 5 51
* 9327 51
= 9328 1
spec 53 1 2905
= 9328 52
refl 9063
law 9332
subst 9331 52 1 9330 9333
subst 9329 52 1 9330 9334
mp 9064 9326 9335
mp 9062 2905 9336
intro 9337
gen 9338
mp 1040 9028 9339
intro 9340
dne 9341
gen 9342
mp 1912 9027 9343
intro 9344
= 388 315
imp 9346 89
all 9347
imp 9348 89
+ 320 112
= 17 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9349 9355
imp 9356 89
imp 9357 89
imp 309 9358
imp 9359 89
imp 9360 89
imp 266 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
spec 1041 127 2905
imp 417 89
all 9373
spec 1041 17 2905
= 69 193
imp 9376 89
all 9377
= 59 0
imp 9379 89
spec 198 59 2905
= 0 59
imp 483 6934
spec 189 0 2905
spec 9383 59 9384
= 470 148
imp 9386 89
all 9387
imp 9388 89
imp 483 9389
imp 726 9390
spec 490 5 2905
spec 9391 1 9392
= 388 1523
imp 9394 89
all 9395
imp 9396 89
+ 1528 112
= 17 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 9397 9403
imp 9404 89
imp 9405 89
imp 1520 9406
imp 9407 89
imp 9408 89
imp 266 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 483
spec 1736 389 2905
spec 9418 5 9419
mp 1830 9420 2905
mp 479 9393 9421
= 388 354
imp 9423 89
all 9424
imp 9425 89
+ 359 112
= 17 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9426 9432
imp 9433 89
imp 9434 89
imp 348 9435
imp 9436 89
imp 9437 89
imp 266 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 483
spec 1736 112 2905
spec 9447 1 9448
mp 417 9449 2905
mp 483 9422 9450
mp 487 9385 9451
= 1 69
refl 59
law 9454
subst 9453 59 0 2905 9455
mp 9382 9452 9456
intro 9457
mp 9380 9381 9458
* 389 193
* 248 193
= 9460 9461
* 351 193
= 9463 9460
= 351 389
imp 9464 9465
* 312 193
= 9467 221
= 312 5
imp 9468 9469
all 9470
spec 229 389 2905
spec 9471 248 9472
spec 9466 1 9473
* 351 1
* 389 1
= 9475 9476
* 351 586
= 9478 1
* 69 389
* 248 69
* 586 351
= 9482 1
= 127 1
* 69 248
* 586 389
= 9486 1
* 17 248
* 5 9488
* 389 586
= 1 9490
= 9490 1
* 5 17
* 248 9493
* 17 112
* 389 9495
= 9496 1
* 248 17
* 5 9498
* 389 112
* 17 9500
= 9501 70
* 1 389
= 9476 9503
spec 66 248 2905
spec 9504 17 9505
refl 9499
law 9507
subst 9502 9498 9488 9506 9508
* 5 248
* 9510 17
* 17 389
* 9512 1
* 17 9476
= 9513 9514
* 148 1
* 112 59
= 9516 9517
all 9518
spec 86 5 2905
spec 9519 248 9520
spec 9515 17 9521
* 248 5
* 9523 17
* 389 17
* 9525 112
* 1 112
= 9526 9527
spec 9504 5 9505
refl 9524
law 9530
subst 9528 9523 9510 9529 9531
= 1 9526
* 9525 1
* 389 70
= 9534 9535
* 351 5
* 9537 1
* 351 59
= 9538 9539
all 9540
spec 86 248 2905
spec 9541 5 9542
spec 9536 17 9543
subst 9533 9524 9494 9544 9531
subst 9497 9524 9511 9532 9545
subst 9497 9511 9499 9522 9546
subst 9497 9499 9489 9509 9547
= 9490 9476
= 492 9527
spec 66 17 2905
spec 9550 5 9551
refl 9481
law 9553
subst 9549 69 9493 9552 9554
subst 9492 9494 9489 9548 9555
subst 9491 9481 9489 9556 9554
* 9493 248
* 9495 1
* 17 492
= 9559 9560
spec 9519 17 9520
spec 9561 248 9562
= 9486 9503
refl 9485
law 9565
subst 9564 69 9493 9552 9566
subst 9487 9558 9489 9563 9567
subst 9487 9489 9481 9557 9568
= 1 9486
= 7158 1488
imp 9571 89
all 9572
imp 9573 89
+ 1493 389
= 17 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9574 9580
imp 9581 89
imp 9582 89
imp 1485 9583
imp 9584 89
imp 9585 89
imp 266 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 4361 4452
* 59 341
= 9596 17
imp 9597 89
imp 417 9598
imp 9599 89
imp 9600 89
imp 4393 9601
imp 9602 89
imp 9603 89
imp 2115 9604
imp 9605 89
imp 9606 89
imp 4369 9607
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
imp 4367 9621
imp 9622 89
imp 9595 9623
imp 9624 89
= 389 0
imp 4460 9626
* 59 267
= 9628 17
imp 9629 89
imp 417 9630
imp 9631 89
imp 9632 89
imp 4487 9633
imp 9634 89
imp 9635 89
imp 3070 9636
imp 9637 89
imp 9638 89
imp 4463 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 4444 9653
imp 9654 89
imp 9627 9655
imp 9656 89
= 1107 1169
imp 9658 89
all 9659
imp 9660 89
+ 1174 351
= 17 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 9661 9667
imp 9668 89
imp 9669 89
imp 1165 9670
imp 9671 89
imp 9672 89
imp 266 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
* 492 389
= 9682 127
imp 9369 9683
imp 9594 9684
imp 9681 9685
imp 4445 9686
imp 9657 9687
= 351 0
imp 4796 9689
* 59 1045
= 9691 17
imp 9692 89
imp 417 9693
imp 9694 89
imp 9695 89
imp 4823 9696
imp 9697 89
imp 9698 89
imp 2533 9699
imp 9700 89
imp 9701 89
imp 4799 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 4780 9716
imp 9717 89
imp 9690 9718
imp 9719 89
= 2277 267
= 2933 1132
imp 9722 89
all 9723
imp 9724 89
+ 1137 312
= 17 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9725 9731
imp 9732 89
imp 9733 89
imp 1128 9734
imp 9735 89
imp 9736 89
imp 266 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
= 388 1055
imp 9746 89
all 9747
imp 9748 89
+ 1060 112
= 17 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9749 9755
imp 9756 89
imp 9757 89
imp 1052 9758
imp 9759 89
imp 9760 89
imp 266 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
= 8075 248
imp 9769 9770
imp 1194 9771
imp 9745 9772
imp 9721 9773
imp 9720 9774
all 9775
= 3181 1045
imp 9777 89
all 9778
imp 9779 89
= 312 0
imp 9780 9781
= 4784 1166
imp 9783 89
all 9784
imp 9785 89
+ 1158 112
= 9787 1121
= 350 2508
imp 9789 89
all 9790
imp 9791 89
+ 2513 127
= 17 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9792 9798
imp 9799 89
imp 9800 89
imp 2505 9801
imp 9802 89
imp 9803 89
imp 266 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
* 59 1166
= 9813 17
imp 9814 89
imp 417 9815
imp 9816 89
imp 9817 89
imp 9812 9818
imp 9819 89
imp 9820 89
imp 3227 9821
imp 9822 89
imp 9823 89
imp 9788 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9786 9838
imp 9839 89
imp 9782 9840
imp 9841 89
+ 267 351
= 9843 1045
imp 9417 1196
imp 8341 9845
imp 2978 9846
imp 9844 9847
imp 9842 9848
all 9849
all 9850
= 3973 1166
imp 9852 89
all 9853
imp 9854 89
= 341 0
imp 9855 9856
= 5053 1129
imp 9858 89
all 9859
imp 9860 89
+ 1121 112
= 9862 2383
= 350 3202
imp 9864 89
all 9865
imp 9866 89
+ 3207 127
= 17 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 9867 9873
imp 9874 89
imp 9875 89
imp 3199 9876
imp 9877 89
imp 9878 89
imp 266 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
* 59 1129
= 9888 17
imp 9889 89
imp 417 9890
imp 9891 89
imp 9892 89
imp 9887 9893
imp 9894 89
imp 9895 89
imp 4007 9896
imp 9897 89
imp 9898 89
imp 9863 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9861 9913
imp 9914 89
imp 9857 9915
imp 9916 89
imp 417 9597
imp 4393 9918
imp 2115 9919
imp 4369 9920
imp 9917 9921
all 9922
all 9923
all 9924
= 4256 1129
imp 9926 89
all 9927
imp 9928 89
imp 9929 1112
= 2378 1158
imp 9931 89
all 9932
imp 9933 89
= 2384 2080
imp 2421 1200
imp 9936 89
imp 9937 89
imp 4300 9938
imp 9939 89
imp 9940 89
imp 9935 9941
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
imp 9934 9955
imp 9956 89
imp 9930 9957
imp 9958 89
imp 4487 1453
imp 3070 9960
imp 4463 9961
imp 9959 9962
all 9963
all 9964
all 9965
all 9966
imp 2286 1112
imp 2330 1203
imp 9969 89
imp 9970 89
imp 2293 9971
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
imp 2291 9985
imp 9986 89
imp 9968 9987
imp 9988 89
= 1043 1158
imp 2533 1454
imp 9990 9991
imp 9989 9992
all 9993
all 9994
all 9995
all 9996
all 9997
spec 1463 312 2905
spec 9998 351 9999
spec 9967 248 10000
spec 9925 127 10001
spec 9851 112 10002
spec 9776 17 10003
spec 9688 5 10004
mp 9625 10005 2905
mp 4425 10006 2905
mp 9594 10007 2905
mp 1806 10008 2905
mp 379 10009 2905
subst 9570 9485 112 10010 9566
subst 9484 9485 9481 9569 10011
imp 4361 9626
imp 4393 9633
imp 10014 89
imp 10015 89
imp 2115 10016
imp 10017 89
imp 10018 89
imp 4369 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 4367 10033
imp 10034 89
imp 10013 10035
imp 10036 89
imp 4460 9689
imp 4487 9696
imp 10039 89
imp 10040 89
imp 3070 10041
imp 10042 89
imp 10043 89
imp 4463 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 4444 10058
imp 10059 89
imp 10038 10060
imp 10061 89
* 492 351
= 10063 127
imp 9369 10064
imp 9594 10065
imp 9681 10066
imp 4445 10067
imp 10062 10068
imp 4796 9781
imp 4823 9818
imp 10071 89
imp 10072 89
imp 2533 10073
imp 10074 89
imp 10075 89
imp 4799 10076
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
imp 4780 10090
imp 10091 89
imp 10070 10092
imp 10093 89
= 1195 248
imp 9769 10095
imp 1194 10096
imp 9745 10097
imp 9721 10098
imp 10094 10099
all 10100
imp 9780 9856
imp 9812 9893
imp 10103 89
imp 10104 89
imp 3227 10105
imp 10106 89
imp 10107 89
imp 9788 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 9786 10122
imp 10123 89
imp 10102 10124
imp 10125 89
imp 9417 9597
imp 8341 10127
imp 2978 10128
imp 9844 10129
imp 10126 10130
all 10131
all 10132
= 267 0
imp 9855 10134
* 59 1158
= 10136 17
imp 10137 89
imp 417 10138
imp 10139 89
imp 10140 89
imp 9887 10141
imp 10142 89
imp 10143 89
imp 4007 10144
imp 10145 89
imp 10146 89
imp 9863 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 9861 10161
imp 10162 89
imp 10135 10163
imp 10164 89
imp 417 9629
imp 4393 10166
imp 2115 10167
imp 4369 10168
imp 10165 10169
all 10170
all 10171
all 10172
spec 9967 389 10000
spec 10173 127 10174
spec 10133 112 10175
spec 10101 17 10176
spec 10069 5 10177
mp 10037 10178 2905
mp 4425 10179 2905
mp 9594 10180 2905
mp 1806 10181 2905
mp 379 10182 2905
subst 9483 112 9481 10012 10183
* 5 9512
= 1 9482
* 9493 389
spec 9561 389 9562
* 1 351
= 9482 10189
refl 9480
law 10191
subst 10190 69 9493 9552 10192
subst 9483 10187 10185 10188 10193
subst 10186 9480 10185 10194 10192
* 389 9493
* 351 9495
= 10197 1
* 5 9525
* 351 112
* 17 10200
= 10201 70
= 9475 10189
spec 66 389 2905
spec 10203 17 10204
refl 10199
law 10206
subst 10202 9525 9512 10205 10207
* 5 389
* 10209 17
* 17 351
* 10211 1
* 17 9475
= 10212 10213
spec 9519 389 9520
spec 10214 17 10215
* 389 5
* 10217 17
* 351 17
* 10219 112
= 10220 9527
spec 10203 5 10204
refl 10218
law 10223
subst 10221 10217 10209 10222 10224
= 1 10220
* 10219 1
* 351 70
= 10227 10228
* 312 5
* 10230 1
* 312 59
= 10231 10232
all 10233
spec 86 389 2905
spec 10234 5 10235
spec 10229 17 10236
subst 10226 10218 10196 10237 10224
subst 10198 10218 10210 10225 10238
subst 10198 10210 10199 10216 10239
subst 10198 10199 10185 10208 10240
= 9478 9475
* 389 69
refl 10243
law 10244
subst 10242 69 9493 9552 10245
subst 9479 10196 10185 10241 10246
subst 9479 10185 9480 10195 10247
subst 9479 9480 9481 10184 10248
subst 9477 69 193 2905 10249
mp 9462 9474 10250
mp 3285 2905 10251
intro 10252
gen 10253
mp 9378 9459 10254
intro 10255
dne 10256
mp 3144 2905 10257
intro 10258
gen 10259
mp 9374 9375 10260
intro 10261
dne 10262
mp 3005 2905 10263
intro 10264
gen 10265
mp 9371 9372 10266
intro 10267
dne 10268
mp 2908 2905 10269
intro 10270
gen 10271
mp 9371 9372 10272
intro 10273
dne 10274
mp 37 2905 10275
intro 10276
gen 10277
mp 1779 7981 10278
intro 10279
dne 10280
mp 104 2905 10281
intro 10282
spec 8937 1 8938
mp 1775 10284 2905
mp 1879 10285 2905
subst 5393 1 0 10286 6012
subst 2359 0 1 10287 8941
mp 104 2905 10288
intro 10289
mp 7960 10283 10290
intro 10291
dne 10292
intro 10293
intro 10294
gen 10295
gen 10296
gen 10297
gen 10298
mp 1885 9345 10299
intro 10300
mp 1742 2905 2905
intro 10302
intro 10303
mp 1765 2905 10304
intro 10305
dne 10306
mp 1741 10307 2905
intro 10308
intro 10309
gen 10310
gen 10311
gen 10312
mp 1771 10301 10313
intro 10314
imp 1378 483
all 10316
imp 1736 10317
all 10318
imp 1351 483
all 10320
ind 1736
spec 1353 1 2905
mp 1351 10323 2905
subst 5393 1 51 10324 6012
spec 474 0 2905
subst 483 51 1 10325 10326
intro 10327
gen 10328
mp 10321 10322 10329
= 169 352
imp 10331 89
all 10332
imp 10333 89
imp 10334 306
all 10335
all 10336
* 1653 5
s 10338
= 388 10339
imp 10340 89
all 10341
imp 10342 89
* 1 10339
+ 10344 112
= 17 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 10343 10350
imp 10351 89
imp 10352 89
imp 10337 10353
imp 10354 89
imp 10355 89
imp 266 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
= 5 541
imp 10365 89
imp 417 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10364 10371
spec 1422 5 2905
spec 10372 1 10373
mp 1378 10374 2905
subst 5394 5 1413 2905 6009
= 470 387
imp 10377 89
all 10378
imp 10379 89
= 470 349
imp 10381 89
all 10382
imp 10383 89
= 470 796
imp 10385 89
all 10386
imp 10387 89
imp 483 10388
imp 10384 10389
spec 490 168 2905
spec 10390 1 10391
spec 474 17 2905
mp 10380 10392 10393
imp 417 483
spec 10395 1 2905
mp 1412 10396 2905
mp 483 10394 10397
subst 483 1413 5 10376 10398
intro 10399
mp 1414 2905 2905
intro 10401
intro 10402
mp 1416 2905 10403
intro 10404
dne 10405
mp 1414 10400 10406
intro 10407
mp 1412 2905 2905
intro 10409
intro 10410
mp 1416 2905 10411
intro 10412
dne 10413
mp 1412 10408 10414
intro 10415
mp 1417 10416 2905
mp 479 2905 10417
intro 10418
gen 10419
mp 1419 10375 10420
intro 10421
dne 10422
intro 10423
gen 10424
intro 10425
gen 10426
mp 10319 10330 10427
mp 1737 10315 10428
intro 10429
imp 8139 7341
imp 7590 7354
imp 10432 89
imp 10433 89
imp 7259 10434
imp 10435 89
imp 10436 89
imp 8146 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 8145 10451
imp 10452 89
imp 10431 10453
imp 10454 89
+ 112 17
= 10456 0
imp 8269 10457
+ 351 389
* 59 10459
= 10460 17
imp 10461 89
imp 417 10462
imp 10463 89
imp 10464 89
imp 8241 10465
imp 10466 89
imp 10467 89
imp 7660 10468
imp 10469 89
imp 10470 89
imp 8275 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 8274 10485
imp 10486 89
imp 10458 10487
imp 10488 89
imp 8428 6907
+ 312 351
* 59 10491
= 10492 17
imp 10493 89
imp 417 10494
imp 10495 89
imp 10496 89
imp 8400 10497
imp 10498 89
imp 10499 89
imp 7795 10500
imp 10501 89
imp 10502 89
imp 8434 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 8433 10517
imp 10518 89
imp 10490 10519
imp 10520 89
* 310 1
* 391 10522
* 10523 247
* 352 17
= 10524 10525
* 313 112
s 10527
+ 10528 1
= 10529 3716
imp 10530 89
all 10531
imp 10532 89
+ 3721 10527
= 17 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10533 10539
imp 10540 89
imp 10541 89
imp 7867 10542
imp 10543 89
imp 10544 89
imp 266 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
* 1053 127
s 10554
+ 10555 1
= 10556 1933
imp 10557 89
all 10558
imp 10559 89
+ 1938 10554
= 17 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10560 10566
imp 10567 89
imp 10568 89
imp 1930 10569
imp 10570 89
imp 10571 89
imp 266 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
* 1521 248
s 10581
+ 10582 1
= 10583 1599
imp 10584 89
all 10585
imp 10586 89
+ 1604 10581
= 17 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10587 10593
imp 10594 89
imp 10595 89
imp 1596 10596
imp 10597 89
imp 10598 89
imp 266 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
+ 390 310
= 10608 352
+ 352 390
= 10610 313
* 1486 389
s 10612
+ 10613 1
= 10614 1670
imp 10615 89
all 10616
imp 10617 89
+ 1675 10612
= 17 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10618 10624
imp 10625 89
imp 10626 89
imp 1667 10627
imp 10628 89
imp 10629 89
imp 266 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 3968 89
imp 1930 10639
imp 10640 89
imp 10641 89
imp 266 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
* 10525 1
* 10651 1696
= 10652 10527
= 2620 313
imp 10654 89
all 10655
imp 10656 89
= 1696 0
imp 10657 10658
= 2933 1053
imp 10660 89
all 10661
imp 10662 89
+ 1486 112
= 10664 1167
= 350 7770
imp 10666 89
all 10667
imp 10668 89
+ 7775 127
= 17 10670
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 10669 10675
imp 10676 89
imp 10677 89
imp 7767 10678
imp 10679 89
imp 10680 89
imp 266 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
+ 341 312
* 59 10690
= 10691 17
imp 10692 89
imp 417 10693
imp 10694 89
imp 10695 89
imp 10689 10696
imp 10697 89
imp 10698 89
imp 2665 10699
imp 10700 89
imp 10701 89
imp 10665 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10663 10716
imp 10717 89
imp 10659 10718
imp 10719 89
imp 10653 10720
imp 10650 10721
imp 10607 10722
imp 10638 10723
imp 10611 10724
+ 313 352
= 10726 1053
* 1167 351
s 10728
+ 10729 1
= 10730 7234
imp 10731 89
all 10732
imp 10733 89
+ 7239 10728
= 17 10735
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 10734 10740
imp 10741 89
imp 10742 89
imp 7232 10743
imp 10744 89
imp 10745 89
imp 266 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
= 388 1599
imp 10755 89
all 10756
imp 10757 89
+ 1604 112
= 17 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
imp 10758 10764
imp 10765 89
imp 10766 89
imp 1596 10767
imp 10768 89
imp 10769 89
imp 266 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
= 7349 10554
= 5415 1053
imp 10780 89
all 10781
imp 10782 89
= 7348 0
imp 10783 10784
= 2069 1521
imp 10786 89
all 10787
imp 10788 89
+ 1167 112
= 10790 1130
= 350 2640
imp 10792 89
all 10793
imp 10794 89
+ 2645 127
= 17 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10795 10801
imp 10802 89
imp 10803 89
imp 2637 10804
imp 10805 89
imp 10806 89
imp 266 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
+ 267 341
* 59 10816
= 10817 17
imp 10818 89
imp 417 10819
imp 10820 89
imp 10821 89
imp 10815 10822
imp 10823 89
imp 10824 89
imp 5460 10825
imp 10826 89
imp 10827 89
imp 10791 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10789 10842
imp 10843 89
imp 10785 10844
imp 10845 89
imp 10779 10846
imp 10778 10847
imp 7590 10848
imp 10754 10849
imp 10727 10850
all 10851
+ 1053 313
= 10853 1521
= 388 1670
imp 10855 89
all 10856
imp 10857 89
+ 1675 112
= 17 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10858 10864
imp 10865 89
imp 10866 89
imp 1667 10867
imp 10868 89
imp 10869 89
imp 266 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
= 5574 1521
imp 10879 89
all 10880
imp 10881 89
= 10459 0
imp 10882 10883
= 3025 1486
imp 10885 89
all 10886
imp 10887 89
+ 1130 112
= 10889 2951
= 350 5435
imp 10891 89
all 10892
imp 10893 89
+ 5440 127
= 17 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10894 10900
imp 10901 89
imp 10902 89
imp 5432 10903
imp 10904 89
imp 10905 89
imp 266 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
+ 1045 267
* 59 10915
= 10916 17
imp 10917 89
imp 417 10918
imp 10919 89
imp 10920 89
imp 10914 10921
imp 10922 89
imp 10923 89
imp 5619 10924
imp 10925 89
imp 10926 89
imp 10890 10927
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
imp 10938 89
all 10939
imp 10940 89
imp 10888 10941
imp 10942 89
imp 10884 10943
imp 10944 89
imp 10461 10945
imp 10878 10946
imp 8241 10947
imp 7660 10948
imp 10854 10949
all 10950
all 10951
= 5736 1486
imp 10953 89
all 10954
imp 10955 89
= 10491 0
imp 10956 10957
= 2488 1167
imp 10959 89
all 10960
imp 10961 89
+ 2951 112
= 10963 2088
= 350 5594
imp 10965 89
all 10966
imp 10967 89
+ 5599 127
= 17 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 89
imp 5591 10977
imp 10978 89
imp 10979 89
imp 266 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
+ 1166 1045
* 59 10989
= 10990 17
imp 10991 89
imp 417 10992
imp 10993 89
imp 10994 89
imp 10988 10995
imp 10996 89
imp 10997 89
imp 5781 10998
imp 10999 89
imp 11000 89
imp 10964 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 10962 11015
imp 11016 89
imp 10958 11017
imp 11018 89
imp 10493 11019
imp 417 11020
imp 8400 11021
imp 7795 11022
imp 8434 11023
all 11024
all 11025
all 11026
+ 7633 1
= 11028 1167
imp 11029 89
all 11030
imp 11031 89
imp 11032 1112
= 3181 1130
imp 11034 89
all 11035
imp 11036 89
+ 2088 112
= 11038 3043
= 169 2303
imp 11040 89
all 11041
imp 11042 89
imp 11043 306
all 11044
all 11045
s 2394
* 11047 5
s 11048
= 311 11049
imp 11050 89
all 11051
imp 11052 89
* 1 11049
+ 11054 248
= 17 11055
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 11053 11060
imp 11061 89
imp 11062 89
imp 11046 11063
imp 11064 89
imp 11065 89
imp 266 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
= 350 5756
imp 11075 89
all 11076
imp 11077 89
+ 5761 127
= 17 11079
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 11078 11084
imp 11085 89
imp 11086 89
imp 5753 11087
imp 11088 89
imp 11089 89
imp 266 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 1200
imp 11099 89
imp 11100 89
imp 11074 11101
imp 11102 89
imp 11103 89
imp 11039 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11037 11118
imp 11119 89
imp 11033 11120
imp 11121 89
imp 1106 11122
imp 417 11123
imp 10689 11124
imp 2665 11125
imp 10665 11126
all 11127
all 11128
all 11129
all 11130
= 1043 1130
+ 7768 1
= 11133 389
imp 11134 89
all 11135
imp 11136 89
imp 11137 1112
= 1114 2951
imp 11139 89
all 11140
imp 11141 89
= 1119 2506
= 169 3626
imp 11144 89
all 11145
imp 11146 89
imp 11147 306
all 11148
all 11149
s 4086
* 11151 5
s 11152
= 311 11153
imp 11154 89
all 11155
imp 11156 89
* 1 11153
+ 11158 248
= 17 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11157 11164
imp 11165 89
imp 11166 89
imp 11150 11167
imp 11168 89
imp 11169 89
imp 266 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 1203
imp 11179 89
imp 11180 89
imp 11143 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11142 11195
imp 11196 89
imp 11138 11197
imp 11198 89
imp 1106 11199
imp 417 11200
imp 1104 11201
imp 5460 11202
imp 11132 11203
all 11204
all 11205
all 11206
all 11207
all 11208
spec 1235 352 2905
spec 11209 390 11210
spec 11131 247 11211
spec 11027 310 11212
spec 10952 10525 11213
spec 10852 391 11214
spec 10725 10522 11215
= 10610 1
+ 390 248
s 11218
+ 352 389
s 11220
= 11221 193
refl 11219
law 11223
subst 11222 11218 351 2905 11224
+ 248 389
+ 51 11226
+ 51 11227
= 1 11221
= 11221 1
+ 11227 51
+ 389 351
+ 51 11232
+ 11233 51
= 11234 1
+ 11226 51
+ 51 11236
+ 11232 51
+ 51 11238
= 11239 470
= 11238 1
+ 51 389
+ 248 11242
+ 389 470
+ 51 1114
= 11244 11245
+ 351 8
+ 5 8311
= 11247 11248
all 11249
spec 34 248 2905
spec 11250 51 11251
spec 11246 389 11252
+ 389 51
+ 248 11254
+ 389 5331
= 11256 1114
+ 1 351
= 8311 11258
spec 15 389 2905
spec 11259 51 11260
refl 11255
law 11262
subst 11257 11254 11242 11261 11263
+ 11232 1
+ 389 8311
= 11265 11266
+ 351 5
+ 11268 1
= 11269 11247
all 11270
spec 23 248 2905
spec 11271 389 11272
spec 11267 51 11273
subst 11241 11255 11243 11264 11274
subst 11241 11243 11227 11253 11275
refl 11237
law 11277
subst 11240 11236 11227 11276 11278
+ 11233 1
+ 51 11265
= 11280 11281
spec 6686 11226 6687
spec 11282 51 11283
subst 11235 11237 11228 11279 11284
s 11227
= 1 11234
+ 11227 0
s 11288
+ 11233 0
s 11290
= 11291 193
add0 11227
law 11293
refl 11289
law 11295
subst 11292 11288 11227 11294 11296
addS 11227 0
law 11298
subst 11235 11289 11286 11297 11299
refl 11231
law 11301
subst 11287 11231 11286 11300 11302
= 11220 1
+ 11242 248
+ 5319 389
= 11306 1
+ 51 7348
+ 51 10459
= 11309 470
spec 11259 248 11260
refl 11308
law 11312
subst 11310 7348 11226 11311 11313
+ 5319 1
+ 51 8311
= 11315 11316
spec 6686 389 6687
spec 11317 248 11318
subst 11307 11308 11227 11314 11319
+ 1 389
= 11220 11321
= 352 1
= 1 5331
= 5331 1
+ 389 0
s 11326
+ 351 0
s 11328
= 11329 193
add0 389
law 11331
refl 11327
law 11333
subst 11330 11326 389 11332 11334
addS 389 0
law 11336
subst 11325 11327 390 11335 11337
refl 11254
law 11339
subst 11324 11254 390 11338 11340
subst 11323 11254 11242 11261 11341
refl 11218
law 11343
subst 11322 390 11242 11342 11344
subst 11304 11305 11227 11320 11345
subst 11222 11218 11227 11346 11224
subst 11230 11286 11231 11303 11347
subst 11230 11231 11228 11285 11348
subst 11229 11219 11228 11349 11224
+ 11242 5259
+ 5319 11242
= 11352 1
+ 389 5259
+ 51 11354
+ 351 11242
+ 51 11356
= 11357 470
= 11356 1
+ 351 470
= 11360 11316
+ 312 8
+ 5 4363
= 11362 11363
all 11364
spec 34 389 2905
spec 11365 51 11366
spec 11361 248 11367
subst 11359 11308 11227 11314 11368
refl 11355
law 11370
subst 11358 11354 11227 11369 11371
spec 11317 5259 11318
subst 11353 11355 11228 11372 11373
+ 11242 310
+ 5319 390
= 11376 11315
= 390 1
= 1114 11321
spec 15 248 2905
spec 11379 51 11380
= 1 11254
= 11254 1
= 11327 193
add0 248
law 11385
refl 5296
law 11387
subst 11384 5295 248 11386 11388
addS 248 0
law 11390
subst 11383 5296 310 11389 11391
refl 5290
law 11393
subst 11382 5290 310 11392 11394
subst 11378 5290 5259 11381 11395
refl 11375
law 11397
subst 11377 310 5259 11396 11398
+ 1 390
= 10610 11400
refl 10608
law 11402
subst 11401 390 11242 11342 11403
subst 11217 11375 11351 11399 11404
subst 11217 11351 11228 11374 11405
subst 11217 11228 11219 11350 11406
subst 11217 11219 352 11225 11407
mp 10609 11216 11408
= 388 1488
imp 11410 89
all 11411
imp 11412 89
+ 1493 112
= 17 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11413 11419
imp 11420 89
imp 11421 89
imp 1485 11422
imp 11423 89
imp 11424 89
imp 266 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
* 1486 112
s 11434
+ 11435 1
= 11436 1670
imp 11437 89
all 11438
imp 11439 89
+ 1675 11434
= 17 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11440 11446
imp 11447 89
imp 11448 89
imp 1667 11449
imp 11450 89
imp 11451 89
imp 266 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11433 11460
spec 1037 351 2905
spec 11461 17 11462
mp 1806 11463 2905
mp 10607 11409 11464
* 1521 112
s 11466
+ 11467 1
= 11468 1599
imp 11469 89
all 11470
imp 11471 89
+ 1604 11466
= 17 11473
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 11472 11478
imp 11479 89
imp 11480 89
imp 1596 11481
imp 11482 89
imp 11483 89
imp 266 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 9417 11492
spec 1037 389 2905
spec 11493 5 11494
mp 1830 11495 2905
mp 10580 11465 11496
* 1053 112
s 11498
+ 11499 1
= 11500 1933
imp 11501 89
all 11502
imp 11503 89
+ 1938 11498
= 17 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11504 11510
imp 11511 89
imp 11512 89
imp 1930 11513
imp 11514 89
imp 11515 89
imp 266 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 9769 11524
spec 1037 248 2905
spec 11525 1 11526
mp 9369 11527 2905
mp 10553 11497 11528
* 10525 391
* 11530 1696
= 11531 1
* 5 10522
* 11533 127
* 390 11534
* 391 1
* 11536 112
* 310 11537
+ 11535 11538
* 17 391
* 11540 248
* 352 11541
* 10525 5
* 11543 127
* 390 11544
+ 11542 11545
= 11546 1
* 390 17
* 310 17
+ 11548 11549
* 352 112
* 390 112
+ 11551 11552
* 193 112
= 11553 11554
= 1 312
= 1 11220
subst 11557 11218 351 2905 11344
refl 351
law 11559
subst 11556 351 11218 11558 11560
= 11553 1
+ 9488 9512
+ 17 11563
+ 17 11564
* 11219 17
* 11221 112
= 1 11567
= 11567 1
* 11228 17
+ 51 11233
* 11571 112
= 11572 1
* 51 17
* 11227 17
+ 11574 11575
* 51 112
* 11233 112
+ 11577 11578
= 11579 1
+ 17 11575
+ 112 11578
= 11582 113
= 11578 1
* 11226 17
+ 11574 11585
* 11232 112
+ 11577 11587
= 11588 1
+ 17 11585
+ 112 11587
= 11591 113
= 11587 1
+ 9498 9525
+ 9500 10200
= 11595 1
+ 9488 9525
* 112 389
+ 11598 10200
+ 11598 1
= 11599 11600
refl 11597
law 11602
subst 11601 9525 9512 10205 11603
+ 1 10200
= 11595 11605
refl 11594
law 11607
subst 11606 9498 9488 9506 11608
subst 11596 11597 11563 11604 11609
* 11232 1
+ 9476 9475
= 11611 11612
* 11268 1
+ 9475 59
= 11614 11615
all 11616
spec 80 248 2905
spec 11617 389 11618
spec 11613 17 11619
subst 11593 11594 11563 11610 11620
refl 11590
law 11622
subst 11592 11585 11563 11621 11623
+ 1 11587
= 11588 11625
spec 56 17 2905
refl 11586
law 11628
subst 11626 11574 17 11627 11629
subst 11589 11590 11564 11624 11630
* 11233 1
+ 55 11611
= 11632 11633
* 6636 1
+ 55 59
= 11635 11636
all 11637
spec 80 51 2905
spec 11638 11226 11639
spec 11634 17 11640
subst 11584 11586 11564 11631 11641
refl 11581
law 11643
subst 11583 11575 11564 11642 11644
+ 1 11578
= 11579 11646
refl 11576
law 11648
subst 11647 11574 17 11627 11649
subst 11580 11581 11565 11645 11650
* 11571 1
+ 55 11632
= 11652 11653
spec 11638 11227 11639
spec 11654 17 11655
subst 11573 11576 11565 11651 11656
= 11567 9527
refl 11566
law 11659
subst 11658 11219 11228 11349 11660
subst 11569 11570 11565 11657 11661
subst 11568 11566 11565 11662 11660
+ 17 9512
+ 17 9488
+ 11664 11665
* 112 351
+ 112 11667
+ 112 11598
+ 11668 11669
= 11670 1
+ 9512 11665
+ 17 11672
+ 11667 11669
+ 112 11674
= 11675 113
= 11674 1
+ 9512 9488
+ 17 11678
+ 11667 11598
+ 112 11680
= 11681 113
+ 11667 1
+ 1 11667
= 11683 11684
spec 15 9512 2905
spec 11685 9488 11686
refl 11679
law 11688
subst 11682 11678 11563 11687 11689
+ 11667 113
+ 112 11683
= 11691 11692
* 127 312
+ 11694 8
+ 11694 1
+ 5 11696
= 11695 11697
all 11698
spec 34 9512 2905
spec 11699 17 11700
spec 11693 9488 11701
subst 11677 11679 11564 11690 11702
refl 11673
law 11704
subst 11676 11672 11564 11703 11705
+ 11668 1
= 11707 11692
+ 6610 1
+ 127 8
= 11709 11710
all 11711
spec 23 17 2905
spec 11712 9512 11713
spec 11708 11665 11714
subst 11671 11673 11565 11706 11715
+ 11664 11549
+ 11668 11552
= 11718 11707
= 11552 1
* 5259 17
* 11242 112
= 11722 1
+ 11574 9498
+ 11577 9500
= 11725 1
+ 17 9498
+ 112 9500
= 11728 113
refl 11727
law 11730
subst 11729 9498 9488 9506 11731
+ 1 9500
= 11725 11733
refl 11724
law 11735
subst 11734 11574 17 11627 11736
subst 11726 11727 11665 11732 11737
* 11242 1
+ 55 9476
= 11739 11740
spec 11638 248 11639
spec 11741 17 11742
subst 11723 11724 11665 11738 11743
= 11552 9527
refl 11549
law 11746
subst 11745 310 5259 11396 11747
subst 11720 11721 11665 11744 11748
refl 11717
law 11750
subst 11719 11549 11665 11749 11751
+ 1 11552
= 11553 11753
= 11551 1
* 11242 17
* 5319 112
= 11757 1
+ 11574 9525
+ 11577 10200
= 11760 1
+ 17 9525
+ 112 10200
= 11763 113
refl 11762
law 11765
subst 11764 9525 9512 10205 11766
= 11760 11605
refl 11759
law 11769
subst 11768 11574 17 11627 11770
subst 11761 11762 11664 11767 11771
* 5319 1
+ 55 9475
= 11773 11774
spec 11638 389 11639
spec 11775 17 11776
subst 11758 11759 11664 11772 11777
= 11551 9527
refl 11548
law 11780
subst 11779 390 11242 11342 11781
subst 11755 11756 11664 11778 11782
refl 11550
law 11784
subst 11754 11548 11664 11783 11785
subst 11562 11717 11666 11752 11786
subst 11562 11666 11565 11716 11787
subst 11562 11565 11566 11663 11788
subst 11555 11218 351 11561 11789
* 352 1
+ 11791 11545
= 11792 11553
= 1 11541
+ 389 310
= 11795 351
imp 8309 1112
imp 2978 9242
imp 11798 89
imp 11799 89
imp 8317 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 8315 11814
imp 11815 89
imp 11797 11816
imp 11817 89
+ 351 390
= 11819 312
* 70 248
= 11821 112
imp 10650 11822
imp 1806 11823
imp 9594 11824
imp 11820 11825
imp 9625 11826
+ 312 352
= 11828 341
= 4394 127
imp 10778 11830
imp 7283 11831
imp 9681 11832
imp 11829 11833
imp 9657 11834
all 11835
+ 341 313
= 11837 267
imp 10878 8076
imp 1194 11839
imp 1157 11840
imp 11838 11841
imp 9720 11842
all 11843
all 11844
imp 417 1196
imp 8341 11846
imp 2978 11847
imp 8317 11848
imp 9842 11849
all 11850
all 11851
all 11852
imp 9855 1112
imp 9887 1200
imp 11855 89
imp 11856 89
imp 4007 11857
imp 11858 89
imp 11859 89
imp 9863 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 9861 11874
imp 11875 89
imp 11854 11876
imp 11877 89
imp 4393 1453
imp 2115 11879
imp 4369 11880
imp 11878 11881
all 11882
all 11883
all 11884
all 11885
= 4256 389
imp 11887 89
all 11888
imp 11889 89
imp 11890 1112
= 1114 1158
imp 11892 89
all 11893
imp 11894 89
= 1119 2080
imp 4300 1203
imp 11897 89
imp 11898 89
imp 11896 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11895 11913
imp 11914 89
imp 11891 11915
imp 11916 89
= 1043 1129
imp 3070 1454
imp 11918 11919
imp 11917 11920
all 11921
all 11922
all 11923
all 11924
all 11925
spec 1463 351 2905
spec 11926 389 11927
spec 11886 127 11928
spec 11853 310 11929
spec 11845 17 11930
spec 11836 5 11931
spec 11827 10522 11932
mp 11818 11933 2905
= 11819 1
subst 11557 11218 11227 11346 11344
= 11819 8311
refl 11795
law 11938
subst 11937 310 5259 11396 11939
subst 11935 11354 11227 11369 11940
subst 11935 11227 11218 11936 11941
subst 11935 11218 351 2905 11942
mp 11796 11934 11943
mp 1806 11944 2905
mp 1830 11945 2905
mp 10553 11946 11528
refl 11534
law 11948
subst 11794 11534 17 11947 11949
* 390 1
+ 11551 11951
= 11952 11553
= 1 11544
= 11218 351
imp 8369 8068
imp 8400 8080
imp 11957 89
imp 11958 89
imp 2978 11959
imp 11960 89
imp 11961 89
imp 8376 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 8374 11976
imp 11977 89
imp 11956 11978
imp 11979 89
= 2069 313
imp 11981 89
all 11982
imp 11983 89
imp 11984 1112
= 2933 341
imp 11986 89
all 11987
imp 11988 89
= 10664 1166
imp 10689 1200
imp 11991 89
imp 11992 89
imp 2115 11993
imp 11994 89
imp 11995 89
imp 11990 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 11989 12010
imp 12011 89
imp 11985 12012
imp 12013 89
= 11220 312
* 10651 127
= 12016 112
imp 9769 12017
imp 10607 12018
imp 9594 12019
imp 12015 12020
imp 12014 12021
= 3025 1053
imp 12023 89
all 12024
imp 12025 89
imp 12026 4452
= 2069 267
imp 12028 89
all 12029
imp 12030 89
= 10790 1129
imp 10815 9601
imp 12033 89
imp 12034 89
imp 3070 12035
imp 12036 89
imp 12037 89
imp 12032 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12031 12052
imp 12053 89
imp 12027 12054
imp 12055 89
+ 313 351
= 12057 341
= 1549 127
imp 9417 12059
imp 7590 12060
imp 9681 12061
imp 12058 12062
imp 12056 12063
all 12064
= 2488 1521
imp 12066 89
all 12067
imp 12068 89
imp 12069 9626
= 3025 1045
imp 12071 89
all 12072
imp 12073 89
= 10889 1158
imp 10914 9633
imp 12076 89
imp 12077 89
imp 2533 12078
imp 12079 89
imp 12080 89
imp 12075 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12074 12095
imp 12096 89
imp 12070 12097
imp 12098 89
+ 1053 312
= 12100 267
imp 11433 4395
imp 8241 12102
imp 1157 12103
imp 12101 12104
imp 12099 12105
all 12106
all 12107
= 3181 1486
imp 12109 89
all 12110
imp 12111 89
imp 12112 9689
= 2488 1166
imp 12114 89
all 12115
imp 12116 89
= 10963 1121
imp 10988 9696
imp 12119 89
imp 12120 89
imp 3227 12121
imp 12122 89
imp 12123 89
imp 12118 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12117 12138
imp 12139 89
imp 12113 12140
imp 12141 89
imp 417 8076
imp 8400 12143
imp 2978 12144
imp 8376 12145
imp 12142 12146
all 12147
all 12148
all 12149
= 3973 1167
imp 12151 89
all 12152
imp 12153 89
imp 12154 1112
= 3181 1129
imp 12156 89
all 12157
imp 12158 89
= 11038 2383
imp 4007 11101
imp 12161 89
imp 12162 89
imp 12160 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12159 12177
imp 12178 89
imp 12155 12179
imp 12180 89
imp 10689 1453
imp 2115 12182
imp 11990 12183
imp 12181 12184
all 12185
all 12186
all 12187
all 12188
spec 11926 390 11927
spec 12189 112 12190
spec 12150 248 12191
spec 12108 17 12192
spec 12065 391 12193
spec 12022 1 12194
mp 11980 12195 2905
mp 11955 12196 2905
mp 1806 12197 2905
mp 10580 12198 11496
mp 9369 12199 2905
refl 11537
law 12201
subst 11954 11537 17 12200 12202
subst 11953 17 11537 12203 11785
subst 11793 17 11534 11950 12204
subst 11547 11550 10525 11790 12205
* 5 112
* 1 12207
* 112 248
* 5 12209
* 1 12210
* 248 389
* 112 12212
* 5 12213
* 1 12214
* 5 11598
* 1 12216
* 5 127
* 1 12218
* 127 248
* 5 12220
* 1 12221
* 127 12212
* 5 12223
* 1 12224
* 127 389
* 5 12226
* 1 12227
+ 12225 12228
+ 12222 12229
+ 12219 12230
+ 12217 12231
+ 12215 12232
+ 12211 12233
+ 12208 12234
= 1 11546
+ 12215 12217
+ 12211 12237
+ 12208 12238
+ 12231 12239
* 17 12212
* 5 12241
* 389 351
* 248 12243
* 17 12244
* 5 12245
* 248 351
* 17 12247
* 5 12248
+ 12246 12249
+ 12242 12250
+ 9489 12251
* 17 127
* 5 12253
* 17 12226
* 5 12255
* 127 12243
* 17 12257
* 5 12258
* 127 351
* 17 12260
* 5 12261
+ 12259 12262
+ 12256 12263
+ 12254 12264
+ 12252 12265
= 12266 1
+ 12217 12230
+ 12215 12268
+ 12211 12269
+ 12208 12270
+ 12219 12271
+ 12262 12251
+ 12259 12273
+ 12256 12274
+ 12254 12275
+ 9489 12276
= 12277 1
+ 12219 12270
+ 12208 12279
+ 9489 12275
+ 12254 12281
+ 12254 1
= 12282 12283
= 12281 1
+ 12219 12269
+ 12211 12286
+ 9489 12274
+ 12256 12288
+ 12256 1
= 12289 12290
= 12288 1
+ 12219 12268
+ 12215 12293
+ 9489 12273
+ 12259 12295
+ 12259 1
= 12296 12297
+ 12262 1
+ 9489 12299
+ 9489 1
+ 12262 12301
= 12300 12302
* 17 11598
+ 12304 8
+ 12304 1
+ 5 12306
= 12305 12307
all 12308
spec 34 12219 2905
spec 12309 12217 12310
spec 12303 12230 12311
refl 12294
law 12313
subst 12298 12293 12232 12312 12314
+ 9489 12297
+ 12259 12301
= 12316 12317
spec 12309 12215 12310
spec 12318 12268 12319
subst 12292 12294 12233 12315 12320
refl 12287
law 12322
subst 12291 12286 12233 12321 12323
+ 9489 12290
+ 12256 12301
= 12325 12326
spec 12309 12211 12310
spec 12327 12269 12328
subst 12285 12287 12234 12324 12329
refl 12280
law 12331
subst 12284 12279 12234 12330 12332
+ 9489 12283
+ 12254 12301
= 12334 12335
spec 12309 12208 12310
spec 12336 12270 12337
subst 12278 12280 12235 12333 12338
+ 12230 12239
+ 12219 12340
+ 12251 12265
+ 9489 12342
= 12343 12301
= 12342 1
+ 12217 12229
+ 12215 12346
+ 12211 12347
+ 12208 12348
+ 12222 12349
+ 12262 12250
+ 12259 12351
+ 12256 12352
+ 12254 12353
+ 12242 12354
= 12355 1
+ 12222 12348
+ 12208 12357
+ 12242 12353
+ 12254 12359
= 12360 12283
= 12359 1
+ 12222 12347
+ 12211 12363
+ 12242 12352
+ 12256 12365
= 12366 12290
= 12365 1
+ 12222 12346
+ 12215 12369
+ 12242 12351
+ 12259 12371
= 12372 12297
+ 12242 12299
+ 12242 1
+ 12262 12375
= 12374 12376
* 112 12243
* 17 12378
+ 12379 8
+ 12379 1
+ 5 12381
= 12380 12382
all 12383
spec 34 12222 2905
spec 12384 12217 12385
spec 12377 12229 12386
refl 12370
law 12388
subst 12373 12369 12268 12387 12389
+ 12242 12297
+ 12259 12375
= 12391 12392
spec 12384 12215 12385
spec 12393 12346 12394
subst 12368 12370 12269 12390 12395
refl 12364
law 12397
subst 12367 12363 12269 12396 12398
+ 12242 12290
+ 12256 12375
= 12400 12401
spec 12384 12211 12385
spec 12402 12347 12403
subst 12362 12364 12270 12399 12404
refl 12358
law 12406
subst 12361 12357 12270 12405 12407
+ 12242 12283
+ 12254 12375
= 12409 12410
spec 12384 12208 12385
spec 12411 12348 12412
subst 12356 12358 12271 12408 12413
+ 12229 12239
+ 12222 12415
+ 12250 12265
+ 12242 12417
= 12418 12375
= 12417 1
+ 12217 12228
+ 12215 12421
+ 12211 12422
+ 12208 12423
+ 12225 12424
+ 12262 12249
+ 12259 12426
+ 12256 12427
+ 12254 12428
+ 12246 12429
= 12430 1
+ 12225 12423
+ 12208 12432
+ 12246 12428
+ 12254 12434
= 12435 12283
= 12434 1
+ 12225 12422
+ 12211 12438
+ 12246 12427
+ 12256 12440
= 12441 12290
= 12440 1
+ 12225 12421
+ 12215 12444
+ 12246 12426
+ 12259 12446
= 12447 12297
+ 12246 12299
+ 12246 1
+ 12262 12450
= 12449 12451
* 351 312
* 389 12453
* 112 12454
* 17 12455
+ 12456 8
+ 12456 1
+ 5 12458
= 12457 12459
all 12460
spec 34 12225 2905
spec 12461 12217 12462
spec 12452 12228 12463
refl 12445
law 12465
subst 12448 12444 12346 12464 12466
+ 12246 12297
+ 12259 12450
= 12468 12469
spec 12461 12215 12462
spec 12470 12421 12471
subst 12443 12445 12347 12467 12472
refl 12439
law 12474
subst 12442 12438 12347 12473 12475
+ 12246 12290
+ 12256 12450
= 12477 12478
spec 12461 12211 12462
spec 12479 12422 12480
subst 12437 12439 12348 12476 12481
refl 12433
law 12483
subst 12436 12432 12348 12482 12484
+ 12246 12283
+ 12254 12450
= 12486 12487
spec 12461 12208 12462
spec 12488 12423 12489
subst 12431 12433 12349 12485 12490
+ 12228 12239
+ 12225 12492
+ 12249 12265
+ 12246 12494
= 12495 12450
= 12494 1
+ 12228 12238
+ 12208 12498
+ 12249 12264
+ 12254 12500
= 12501 12283
= 12500 1
+ 12228 12237
+ 12211 12504
+ 12249 12263
+ 12256 12506
= 12507 12290
= 12506 1
+ 12228 12217
+ 12215 12510
+ 12249 12262
+ 12259 12512
= 12513 12297
+ 12249 1
+ 1 12249
= 12515 12516
spec 15 12228 2905
spec 12517 12217 12518
refl 12511
law 12520
subst 12514 12510 12421 12519 12521
+ 12249 12297
+ 12259 12515
= 12523 12524
* 389 312
* 112 12526
* 17 12527
+ 12528 8
+ 12528 1
+ 5 12530
= 12529 12531
all 12532
spec 34 12228 2905
spec 12533 12215 12534
spec 12525 12217 12535
subst 12509 12511 12422 12522 12536
refl 12505
law 12538
subst 12508 12504 12422 12537 12539
+ 12249 12290
+ 12256 12515
= 12541 12542
spec 12533 12211 12534
spec 12543 12237 12544
subst 12503 12505 12423 12540 12545
refl 12499
law 12547
subst 12502 12498 12423 12546 12548
+ 12249 12283
+ 12254 12515
= 12550 12551
spec 12533 12208 12534
spec 12552 12238 12553
subst 12497 12499 12424 12549 12554
refl 12493
law 12556
subst 12496 12492 12424 12555 12557
+ 12250 1
+ 12246 12515
= 12559 12560
+ 12456 5
+ 12562 1
= 12563 12457
all 12564
spec 23 12225 2905
spec 12565 12228 12566
spec 12561 12239 12567
subst 12420 12493 12425 12558 12568
subst 12420 12425 12349 12491 12569
refl 12416
law 12571
subst 12419 12415 12349 12570 12572
+ 12251 1
+ 12242 12559
= 12574 12575
+ 12379 5
+ 12577 1
= 12578 12380
all 12579
spec 23 12222 2905
spec 12580 12229 12581
spec 12576 12239 12582
subst 12345 12416 12350 12573 12583
subst 12345 12350 12271 12414 12584
refl 12341
law 12586
subst 12344 12340 12271 12585 12587
+ 12252 1
+ 9489 12574
= 12589 12590
+ 12304 5
+ 12592 1
= 12593 12305
all 12594
spec 23 12219 2905
spec 12595 12230 12596
spec 12591 12239 12597
subst 12267 12341 12272 12588 12598
subst 12267 12272 12235 12339 12599
+ 12231 11538
+ 12252 11545
= 12602 12589
= 11545 1
+ 12208 12217
* 5259 12605
+ 12254 12262
* 11242 12607
= 12608 1
+ 12211 12215
+ 12605 12610
+ 12256 12259
+ 12607 12612
= 12613 1
+ 12217 12610
+ 12208 12615
+ 12262 12612
+ 12254 12617
= 12618 12283
= 12617 1
+ 12217 12215
+ 12211 12621
+ 12262 12259
+ 12256 12623
= 12624 12290
+ 1 12262
= 12299 12626
spec 15 12217 2905
spec 12627 12215 12628
refl 12622
law 12630
subst 12625 12621 12237 12629 12631
+ 12262 12290
+ 12256 12299
= 12633 12634
* 248 312
* 112 12636
* 17 12637
+ 12638 8
+ 12638 1
+ 5 12640
= 12639 12641
all 12642
spec 34 12217 2905
spec 12643 12211 12644
spec 12635 12215 12645
subst 12620 12622 12238 12632 12646
refl 12616
law 12648
subst 12619 12615 12238 12647 12649
+ 12607 1
+ 12254 12299
= 12651 12652
* 17 12209
+ 12654 5
+ 12655 1
+ 12654 8
= 12656 12657
all 12658
spec 23 12208 2905
spec 12659 12217 12660
spec 12653 12610 12661
subst 12614 12616 12239 12650 12662
* 51 12605
* 248 12605
+ 12664 12665
* 51 12607
* 389 12607
+ 12667 12668
= 12669 1
+ 12605 12665
+ 12607 12668
= 12672 12651
= 12668 1
* 248 12208
* 248 12217
+ 12675 12676
* 389 12254
* 389 12262
+ 12678 12679
= 12680 1
+ 12211 12676
+ 12256 12679
= 12683 12290
= 12679 1
* 248 12216
* 1 12686
* 389 12261
* 5 12688
= 12689 59
= 12688 1
* 248 11598
* 5 12692
* 389 12260
* 17 12694
= 12695 70
= 12694 1
* 12209 389
* 12226 1
* 127 9476
= 12699 12700
* 9523 1
* 248 59
= 12702 12703
all 12704
spec 86 112 2905
spec 12705 248 12706
spec 12701 389 12707
* 248 112
* 12709 389
* 389 127
* 12711 351
= 12712 10189
spec 9504 112 9505
refl 12710
law 12715
subst 12713 12709 12209 12714 12716
= 1 12712
* 12711 1
* 389 4059
= 12719 12720
spec 9541 112 9542
spec 12721 389 12722
subst 12718 12710 12692 12723 12716
subst 12697 12710 12698 12717 12724
subst 12697 12698 12213 12708 12725
refl 12693
law 12727
subst 12696 12692 12213 12726 12728
* 9510 11598
spec 9515 11598 9521
* 9523 11598
* 9525 12260
* 1 12260
= 12733 12734
refl 12732
law 12736
subst 12735 9523 9510 9529 12737
= 1 12733
spec 9536 11598 9543
subst 12739 12732 12686 12740 12737
subst 12691 12732 12730 12738 12741
subst 12691 12730 12693 12731 12742
subst 12691 12693 12214 12729 12743
refl 12687
law 12745
subst 12690 12686 12214 12744 12746
* 1 248
* 12748 12216
* 10209 1
* 5 9476
= 12750 12751
spec 86 1 2905
spec 85 248 12753
spec 12752 12216 12754
* 4352 12216
* 10217 12261
* 1 12261
= 12757 12758
spec 9504 1 9505
refl 12756
law 12761
subst 12759 4352 12748 12760 12762
= 1 12757
* 10217 1
* 389 59
= 12765 12766
spec 9541 1 9542
spec 12767 12216 12768
subst 12764 12756 12676 12769 12762
subst 12685 12756 12749 12763 12770
subst 12685 12749 12687 12755 12771
subst 12685 12687 12215 12747 12772
refl 12682
law 12774
subst 12684 12676 12215 12773 12775
+ 1 12679
= 12680 12777
= 12678 1
* 248 12207
* 1 12780
* 389 12253
* 5 12782
= 12783 59
= 12782 1
* 5 12709
* 17 12711
= 12787 70
refl 12786
law 12789
subst 12788 12709 12209 12714 12790
* 9510 112
spec 9515 112 9521
* 9523 112
* 9525 127
* 1 127
= 12795 12796
refl 12794
law 12798
subst 12797 9523 9510 9529 12799
= 1 12795
spec 9536 112 9543
subst 12801 12794 12780 12802 12799
subst 12785 12794 12792 12800 12803
subst 12785 12792 12786 12793 12804
subst 12785 12786 12210 12791 12805
refl 12781
law 12807
subst 12784 12780 12210 12806 12808
* 12748 12207
spec 12752 12207 12754
* 4352 12207
* 10217 12253
* 1 12253
= 12813 12814
refl 12812
law 12816
subst 12815 4352 12748 12760 12817
= 1 12813
spec 12767 12207 12768
subst 12819 12812 12675 12820 12817
subst 12779 12812 12810 12818 12821
subst 12779 12810 12781 12811 12822
subst 12779 12781 12211 12809 12823
refl 12677
law 12825
subst 12778 12675 12211 12824 12826
subst 12681 12682 12610 12776 12827
* 389 12283
+ 12678 9476
= 12829 12830
* 351 8
+ 9537 9475
= 12832 12833
all 12834
spec 74 248 2905
spec 12835 12208 12836
spec 12831 12217 12837
subst 12674 12677 12610 12828 12838
refl 12671
law 12840
subst 12673 12665 12610 12839 12841
+ 1 12668
= 12669 12843
= 12667 1
* 51 12208
* 51 12217
+ 12846 12847
* 51 12254
* 51 12262
+ 12849 12850
= 12851 1
+ 12208 12847
+ 12254 12850
= 12854 12283
spec 56 12217 2905
refl 12853
law 12857
subst 12855 12847 12217 12856 12858
+ 1 12850
= 12851 12860
spec 56 12208 2905
refl 12848
law 12863
subst 12861 12846 12208 12862 12864
subst 12852 12853 12605 12859 12865
* 51 12283
+ 12849 55
= 12867 12868
* 51 8
+ 252 55
= 12870 12871
all 12872
spec 74 51 2905
spec 12873 12208 12874
spec 12869 12217 12875
subst 12845 12848 12605 12866 12876
refl 12666
law 12878
subst 12844 12664 12605 12877 12879
subst 12670 12671 12611 12842 12880
spec 11741 12605 11742
subst 12609 12666 12611 12881 12882
subst 12609 12611 12239 12663 12883
* 5259 11537
* 11242 11544
= 12886 11739
= 11544 1
* 1 10209
+ 64 12889
* 12890 112
* 5 10211
+ 9493 12892
* 12893 127
= 12894 1
* 64 112
* 12889 112
+ 12896 12897
* 9493 127
* 12892 127
+ 12899 12900
= 12901 1
+ 12208 12897
+ 12254 12900
= 12904 12283
= 12900 1
* 10209 112
* 1 12907
* 10211 127
* 5 12909
= 12910 59
= 12909 1
* 5 9500
* 351 127
* 17 12914
= 12915 70
spec 10203 112 10204
refl 12913
law 12918
subst 12916 9500 11598 12917 12919
spec 10214 112 10215
subst 12912 12913 12216 12920 12921
refl 12908
law 12923
subst 12911 12907 12216 12922 12924
* 12892 1
* 5 10212
= 12926 12927
spec 85 10209 12753
spec 12928 112 12929
subst 12906 12908 12217 12925 12930
refl 12903
law 12932
subst 12905 12897 12217 12931 12933
+ 1 12900
= 12901 12935
* 9493 1
* 5 70
= 12937 12938
spec 85 5 12753
spec 12939 112 12940
refl 12898
law 12942
subst 12936 12896 12208 12941 12943
subst 12902 12903 12605 12934 12944
* 12893 1
+ 12937 12926
= 12946 12947
+ 9495 5
* 12949 1
+ 9559 59
= 12950 12951
all 12952
spec 80 64 2905
spec 12953 12889 12954
spec 12948 112 12955
subst 12895 12898 12605 12945 12956
= 11544 12796
= 11543 1
+ 5 10209
* 12960 1
+ 17 10211
* 12962 5
= 12963 1
+ 59 12750
* 10211 5
+ 69 12966
= 12967 1
+ 64 12750
+ 9493 12966
+ 9493 1
= 12970 12971
= 12966 1
* 5 9503
* 5 351
* 17 12975
= 12976 1
* 64 389
spec 12939 389 12940
* 69 351
= 12980 10189
* 1 17
= 70 12982
spec 66 5 2905
spec 12983 1 12984
refl 4394
law 12986
subst 12981 59 64 12985 12987
= 1 12980
spec 9519 1 9520
spec 84 389 12990
subst 12989 4394 12974 12991 12987
subst 12977 4394 12978 12988 12992
subst 12977 12978 12889 12979 12993
* 17 9537
= 12995 70
spec 10203 1 10204
refl 12751
law 12998
subst 12996 9476 9503 12997 12999
spec 10214 1 10215
subst 12973 12751 12974 13000 13001
subst 12973 12974 12889 12994 13002
refl 12969
law 13004
subst 12972 12750 12889 13003 13005
+ 1 12966
= 12967 13007
refl 12965
law 13009
subst 13008 59 64 12985 13010
subst 12968 12969 12890 13006 13011
* 12962 1
+ 70 10212
= 13013 13014
* 135 1
+ 492 59
= 13016 13017
all 13018
spec 80 5 2905
spec 13019 10209 13020
spec 13015 1 13021
subst 12964 12965 12890 13012 13022
= 11543 64
= 10525 1
* 11242 5
* 5319 17
= 13027 1
+ 252 10217
+ 11574 10219
= 13030 1
+ 5 10217
+ 17 10219
= 13033 25
refl 13032
law 13035
subst 13034 10217 10209 10222 13036
+ 1 10219
= 13030 13038
spec 56 5 2905
refl 13029
law 13041
subst 13039 252 5 13040 13042
subst 13031 13032 12960 13037 13043
spec 11775 5 11776
subst 13028 13029 12960 13044 13045
= 10525 12982
refl 391
law 13048
subst 13047 390 11242 11342 13049
subst 13025 13026 12960 13046 13050
refl 11536
law 13052
subst 13024 391 12960 13051 13053
subst 12959 12961 12890 13023 13054
subst 12958 11536 12890 13055 12202
subst 12888 12891 12605 12957 13056
refl 12885
law 13058
subst 12887 11537 12605 13057 13059
* 1 11544
= 11545 13061
refl 11538
law 13063
subst 13062 310 5259 11396 13064
subst 12604 12885 12606 13060 13065
subst 12604 12606 12239 12884 13066
refl 12601
law 13068
subst 12603 11538 12239 13067 13069
+ 1 11545
= 11546 13071
= 11542 1
+ 12219 12222
* 11242 13074
+ 9489 12242
* 5319 13076
= 13077 1
+ 13074 12229
+ 13076 1
+ 9489 12375
= 13080 13081
spec 12595 12222 12596
spec 13082 12229 13083
* 51 13074
* 389 13074
+ 13085 13086
* 51 13076
* 351 13076
+ 13088 13089
= 13090 1
+ 13074 13086
+ 13076 13089
= 13093 13080
= 13089 1
+ 12228 12225
spec 12517 12225 12518
* 389 12219
* 389 12222
+ 13098 13099
* 351 9489
* 351 12242
+ 13101 13102
= 13103 1
+ 12228 13099
+ 12249 13102
= 13106 12515
= 13102 1
* 389 12221
* 1 13109
* 351 12241
* 5 13111
= 13112 59
= 13111 1
* 389 12220
* 5 13115
* 351 12212
* 17 13117
= 13118 70
= 13117 1
* 389 248
* 127 13121
* 351 389
* 248 13123
= 13124 4352
spec 10203 248 10204
refl 13122
law 13127
subst 13125 13121 12212 13126 13128
* 12226 248
* 12247 1
* 248 9475
= 13131 13132
all 12767
spec 86 127 2905
spec 13134 389 13135
spec 13133 248 13136
* 12711 248
* 351 248
* 13139 389
= 13140 9503
spec 10203 127 10204
refl 13138
law 13143
subst 13141 12711 12226 13142 13144
= 1 13140
* 13139 1
* 351 4352
= 13147 13148
spec 10234 127 10235
spec 13149 248 13150
subst 13146 13138 13115 13151 13144
subst 13120 13138 13130 13145 13152
subst 13120 13130 13122 13137 13153
subst 13120 13122 12223 13129 13154
refl 13116
law 13156
subst 13119 13115 12223 13155 13157
* 10209 12220
spec 10214 12220 10215
* 10217 12220
* 10219 12212
* 1 12212
= 13162 13163
refl 13161
law 13165
subst 13164 10217 10209 10222 13166
= 1 13162
spec 10229 12220 10236
subst 13168 13161 13109 13169 13166
subst 13114 13161 13159 13167 13170
subst 13114 13159 13116 13160 13171
subst 13114 13116 12224 13158 13172
refl 13110
law 13174
subst 13113 13109 12224 13173 13175
* 9503 12221
* 12975 1
* 5 9475
= 13178 13179
spec 85 389 12753
spec 13180 12221 13181
* 9476 12221
* 9537 12241
* 1 12241
= 13184 13185
refl 13183
law 13187
subst 13186 9476 9503 12997 13188
= 1 13184
spec 10234 1 10235
spec 9540 12221 13191
subst 13190 13183 13099 13192 13188
subst 13108 13183 13177 13189 13193
subst 13108 13177 13110 13182 13194
subst 13108 13110 12225 13176 13195
refl 13105
law 13197
subst 13107 13099 12225 13196 13198
+ 1 13102
= 13103 13200
= 13101 1
* 389 12218
* 1 13203
* 351 9488
* 5 13205
= 13206 59
= 13205 1
* 5 12711
* 17 13139
= 13210 70
refl 13209
law 13212
subst 13211 12711 12226 13142 13213
* 10209 127
spec 10214 127 10215
* 10217 127
* 10219 248
= 13218 12748
refl 13217
law 13220
subst 13219 10217 10209 10222 13221
= 1 13218
spec 10229 127 10236
subst 13223 13217 13203 13224 13221
subst 13208 13217 13215 13222 13225
subst 13208 13215 13209 13216 13226
subst 13208 13209 12227 13214 13227
refl 13204
law 13229
subst 13207 13203 12227 13228 13230
* 9503 12218
spec 13180 12218 13181
* 9476 12218
* 9537 9488
* 1 9488
= 13235 13236
refl 13234
law 13238
subst 13237 9476 9503 12997 13239
= 1 13235
spec 9540 12218 13191
subst 13241 13234 13098 13242 13239
subst 13202 13234 13232 13240 13243
subst 13202 13232 13204 13233 13244
subst 13202 13204 12228 13231 13245
refl 13100
law 13247
subst 13201 13098 12228 13246 13248
subst 13104 13105 13096 13199 13249
* 351 12301
+ 13101 9475
= 13251 13252
* 312 8
* 312 1
+ 10230 13255
= 13254 13256
all 13257
spec 74 389 2905
spec 13258 12219 13259
spec 13253 12222 13260
subst 13095 13100 13096 13250 13261
subst 13095 13096 12229 13097 13262
refl 13092
law 13264
subst 13094 13086 12229 13263 13265
+ 1 13089
= 13090 13267
= 13088 1
* 51 12219
* 51 12222
+ 13270 13271
* 51 9489
* 51 12242
+ 13273 13274
= 13275 1
+ 12219 13271
+ 9489 13274
= 13278 12301
spec 56 12222 2905
refl 13277
law 13281
subst 13279 13271 12222 13280 13282
+ 1 13274
= 13275 13284
spec 56 12219 2905
refl 13272
law 13287
subst 13285 13270 12219 13286 13288
subst 13276 13277 13074 13283 13289
* 51 12301
+ 13273 55
= 13291 13292
spec 12873 12219 12874
spec 13293 12222 13294
subst 13269 13272 13074 13290 13295
refl 13087
law 13297
subst 13268 13085 13074 13296 13298
subst 13091 13092 13079 13266 13299
spec 11775 13074 11776
subst 13078 13087 13079 13300 13301
subst 13078 13079 12231 13084 13302
* 11242 11534
* 5319 11541
= 13305 11773
= 11541 1
* 1 9510
+ 64 13308
* 13309 127
+ 9493 10185
* 13311 248
= 13312 1
* 64 127
* 13308 127
+ 13314 13315
* 10185 248
+ 9558 13317
= 13318 1
+ 12219 13315
+ 9489 13317
= 13321 12301
= 13317 1
* 9510 127
* 1 13324
* 9512 248
* 5 13326
= 13327 59
= 13326 1
* 248 127
* 5 13330
* 17 13121
= 13332 70
spec 9504 127 9505
refl 13331
law 13335
subst 13333 13330 12220 13334 13336
spec 9515 127 9521
subst 13329 13331 12221 13337 13338
refl 13325
law 13340
subst 13328 13324 12221 13339 13341
* 10185 1
* 5 9513
= 13343 13344
spec 85 9510 12753
spec 13345 127 13346
subst 13323 13325 12222 13342 13347
refl 13320
law 13349
subst 13322 13315 12222 13348 13350
+ 1 13317
= 13318 13352
spec 12939 127 12940
refl 13316
law 13355
subst 13353 13314 12219 13354 13356
subst 13319 13320 13074 13351 13357
* 13311 1
+ 12937 13343
= 13359 13360
spec 12953 13308 12954
spec 13361 127 13362
subst 13313 13316 13074 13358 13363
= 11541 12748
= 11540 1
+ 1 12748
* 5 13367
* 17 12960
= 13369 1
* 5 12748
+ 59 13371
* 17 10209
+ 69 13373
= 13374 1
+ 64 13371
+ 9493 13373
= 13377 12971
= 13373 1
* 64 248
spec 12939 248 12940
= 9480 9503
refl 1549
law 13383
subst 13382 59 64 12985 13384
= 1 9480
spec 84 248 12990
subst 13386 1549 13371 13387 13384
subst 13379 1549 13380 13385 13388
subst 13379 13380 13308 13381 13389
refl 13376
law 13391
subst 13378 13371 13308 13390 13392
+ 1 13373
= 13374 13394
refl 13372
law 13396
subst 13395 59 64 12985 13397
subst 13375 13376 13309 13393 13398
* 112 8
+ 148 492
= 13400 13401
all 13402
spec 74 5 2905
spec 13403 1 13404
spec 72 12748 13405
subst 13370 13372 13309 13399 13406
= 11540 70
= 391 1
* 5259 1
= 13026 1
+ 55 4352
= 13029 1
+ 1 4352
= 13032 8
refl 13414
law 13416
subst 13415 4352 12748 12760 13417
+ 1 10217
= 13029 13419
spec 56 1 2905
refl 13412
law 13422
subst 13420 55 1 13421 13423
subst 13413 13414 13367 13418 13424
spec 11741 1 11742
subst 13411 13412 13367 13425 13426
= 391 64
refl 10522
law 13429
subst 13428 310 5259 11396 13430
subst 13409 13410 13367 13427 13431
refl 11533
law 13433
subst 13408 10522 13367 13432 13434
subst 13366 13368 13309 13407 13435
subst 13365 11533 13309 13436 11949
subst 13307 13310 13074 13364 13437
refl 13304
law 13439
subst 13306 11534 13074 13438 13440
* 1 11541
= 11542 13442
refl 11535
law 13444
subst 13443 390 11242 11342 13445
subst 13073 13304 13075 13441 13446
subst 13073 13075 12231 13303 13447
refl 11539
law 13449
subst 13072 11535 12231 13448 13450
subst 11547 12601 12240 13070 13451
subst 11547 12240 12235 12600 13452
subst 12236 11539 12235 13453 13450
* 5 12212
* 1 13455
+ 13456 12889
+ 13308 13457
+ 64 13458
+ 112 127
* 13459 13460
* 17 12243
* 5 13462
+ 13463 12892
+ 10185 13464
+ 9493 13465
+ 127 248
* 13466 13467
= 13468 1
+ 12208 12219
+ 13470 12270
+ 12254 9489
+ 13472 12275
= 13473 1
+ 13472 1
= 13475 12335
spec 12659 12219 12660
spec 13476 12270 13477
subst 13474 12280 12235 12333 13478
* 64 13460
* 13458 13460
+ 13480 13481
* 9493 13467
* 13465 13467
+ 13483 13484
= 13485 1
+ 13470 13481
+ 13472 13484
= 13488 13475
= 13484 1
+ 12211 12222
+ 13491 12347
+ 12256 12242
+ 13493 12352
= 13494 1
+ 13493 1
= 13496 12401
* 112 12247
* 17 13498
+ 13499 5
+ 13500 1
+ 13499 8
= 13501 13502
all 13503
spec 23 12211 2905
spec 13504 12222 13505
spec 13497 12347 13506
subst 13495 12364 12270 12399 13507
* 13308 13460
* 13457 13460
+ 13509 13510
* 10185 13467
* 13464 13467
+ 13512 13513
= 13514 1
+ 13491 13510
+ 13493 13513
= 13517 13496
= 13513 1
+ 12215 12225
+ 13520 12421
+ 12259 12246
+ 13522 12426
= 13523 1
+ 13522 1
= 13525 12469
* 248 12453
* 112 13527
* 17 13528
+ 13529 5
+ 13530 1
+ 13529 8
= 13531 13532
all 13533
spec 23 12215 2905
spec 13534 12225 13535
spec 13526 12421 13536
subst 13524 12445 12347 12467 13537
* 13456 13460
* 12889 13460
+ 13539 13540
* 13463 13467
* 12892 13467
+ 13542 13543
= 13544 1
+ 13520 13540
+ 13522 13543
= 13547 13525
= 13543 1
* 12889 127
+ 12897 13550
* 12892 248
+ 12900 13552
= 13553 1
+ 12217 13550
+ 12262 13552
= 13556 12299
= 13552 1
* 1 13215
* 10211 248
* 5 13560
= 13561 59
= 13560 1
subst 13563 13209 12227 13214 13216
refl 13559
law 13565
subst 13562 13215 12227 13564 13566
spec 12928 127 12929
subst 13558 13559 12228 13567 13568
refl 13555
law 13570
subst 13557 13550 12228 13569 13571
+ 1 13552
= 13553 13573
refl 13551
law 13575
subst 13574 12897 12217 12931 13576
subst 13554 13555 12421 13572 13577
* 12892 128
+ 12900 12926
= 13579 13580
* 112 312
* 17 13582
* 13583 8
* 13583 5
* 13583 1
+ 13585 13586
= 13584 13587
all 13588
spec 74 12889 2905
spec 13589 112 13590
spec 13581 127 13591
subst 13549 13551 12421 13578 13592
refl 13546
law 13594
subst 13548 13540 12421 13593 13595
+ 1 13543
= 13544 13597
= 13542 1
* 13456 112
* 13456 127
+ 13600 13601
* 13463 127
* 13463 248
+ 13603 13604
= 13605 1
+ 12215 13601
+ 12259 13604
= 13608 12297
= 13604 1
* 13455 127
* 1 13611
* 13462 248
* 5 13613
= 13614 59
= 13613 1
* 12212 127
* 5 13617
* 12243 248
* 17 13619
= 13620 70
= 13619 1
* 248 12226
* 389 12247
= 13624 1
* 12220 389
* 12212 1
* 248 9476
= 13627 13628
spec 13134 248 13135
spec 13629 389 13630
* 13330 389
* 13121 351
= 13633 10189
refl 13632
law 13635
subst 13634 13330 12220 13334 13636
= 1 13633
* 13121 1
* 389 4352
= 13639 13640
spec 9541 127 9542
spec 13641 389 13642
subst 13638 13632 13623 13643 13636
subst 13625 13632 13626 13637 13644
subst 13625 13626 12223 13631 13645
* 248 12711
* 389 13139
= 13648 9476
refl 13647
law 13650
subst 13649 12711 12226 13142 13651
* 12243 1
* 389 9475
= 13653 13654
spec 9541 389 9542
spec 13655 127 13656
subst 13622 13647 13623 13652 13657
subst 13622 13623 12223 13646 13658
refl 13618
law 13660
subst 13621 13617 12223 13659 13661
* 13462 1
* 17 13653
= 13663 13664
spec 9519 12212 9520
spec 13665 127 13666
subst 13616 13618 12224 13662 13667
refl 13612
law 13669
subst 13615 13611 12224 13668 13670
* 13463 1
* 5 13663
= 13672 13673
spec 85 13455 12753
spec 13674 127 13675
subst 13610 13612 12225 13671 13676
refl 13607
law 13678
subst 13609 13601 12225 13677 13679
+ 1 13604
= 13605 13681
= 13603 1
* 13455 112
* 1 13684
* 13462 127
* 5 13686
= 13687 59
= 13686 1
* 12212 112
* 5 13690
* 12243 127
* 17 13692
= 13693 70
= 13692 1
* 248 9500
* 389 12914
= 13697 9476
refl 13696
law 13699
subst 13698 9500 11598 12917 13700
spec 13655 112 13656
subst 13695 13696 12692 13701 13702
subst 13695 12692 12213 12726 13703
refl 13691
law 13705
subst 13694 13690 12213 13704 13706
spec 13665 112 13666
subst 13689 13691 12214 13707 13708
refl 13685
law 13710
subst 13688 13684 12214 13709 13711
spec 13674 112 13675
subst 13683 13685 12215 13712 13713
refl 13602
law 13715
subst 13682 13600 12215 13714 13716
subst 13606 13607 13520 13680 13717
* 13463 128
+ 13603 13672
= 13719 13720
* 112 12453
* 17 13722
* 13723 8
* 13723 5
* 13723 1
+ 13725 13726
= 13724 13727
all 13728
spec 74 13456 2905
spec 13729 112 13730
spec 13721 127 13731
subst 13599 13602 13520 13718 13732
refl 13541
law 13734
subst 13598 13539 13520 13733 13735
subst 13545 13546 13521 13596 13736
* 13464 1
+ 13672 12926
= 13738 13739
+ 13723 5
* 13741 1
+ 13726 59
= 13742 13743
all 13744
spec 80 13456 2905
spec 13745 12889 13746
spec 13740 13460 13747
subst 13519 13541 13521 13737 13748
subst 13519 13521 12347 13538 13749
refl 13516
law 13751
subst 13518 13510 12347 13750 13752
+ 1 13513
= 13514 13754
= 13512 1
* 13308 112
+ 13757 13315
* 10185 127
+ 13759 13317
= 13760 1
+ 12211 13315
+ 12256 13317
= 13763 12290
refl 13762
law 13765
subst 13764 13315 12222 13348 13766
= 13760 13352
= 13759 1
* 1 12792
* 9512 127
* 5 13771
= 13772 59
= 13771 1
subst 13774 12786 12210 12791 12793
refl 13770
law 13776
subst 13773 12792 12210 13775 13777
spec 13345 112 13346
subst 13769 13770 12211 13778 13779
refl 13758
law 13781
subst 13768 13757 12211 13780 13782
subst 13761 13762 13491 13767 13783
* 10185 128
+ 13759 13343
= 13785 13786
* 17 11667
* 13788 8
* 13788 5
* 13788 1
+ 13790 13791
= 13789 13792
all 13793
spec 74 13308 2905
spec 13794 112 13795
spec 13787 127 13796
subst 13756 13758 13491 13784 13797
refl 13511
law 13799
subst 13755 13509 13491 13798 13800
subst 13515 13516 13492 13753 13801
* 13465 1
+ 13343 13738
= 13803 13804
+ 13788 5
* 13806 1
+ 13791 59
= 13807 13808
all 13809
spec 80 13308 2905
spec 13810 13457 13811
spec 13805 13460 13812
subst 13490 13511 13492 13802 13813
subst 13490 13492 12270 13508 13814
refl 13487
law 13816
subst 13489 13481 12270 13815 13817
+ 1 13484
= 13485 13819
= 13483 1
+ 12896 13314
+ 12899 9558
= 13823 1
+ 12208 13314
+ 12254 9558
= 13826 12283
refl 13825
law 13828
subst 13827 13314 12219 13354 13829
+ 1 9558
= 13823 13831
refl 13822
law 13833
subst 13832 12896 12208 12941 13834
subst 13824 13825 13470 13830 13835
* 9493 128
+ 12899 12937
= 13837 13838
* 9495 8
* 9495 5
+ 13841 9559
= 13840 13842
all 13843
spec 74 64 2905
spec 13844 112 13845
spec 13839 127 13846
subst 13821 13822 13470 13836 13847
refl 13482
law 13849
subst 13820 13480 13470 13848 13850
subst 13486 13487 13471 13818 13851
* 13466 1
+ 12937 13803
= 13853 13854
spec 12953 13458 12954
spec 13855 13460 13856
subst 13469 13482 13471 13852 13857
subst 13469 13471 12235 13479 13858
* 13459 247
* 13466 1696
= 13861 13853
spec 5287 112 5288
refl 13860
law 13864
subst 13862 247 13460 13863 13865
* 1 1696
= 11531 13867
= 11530 1
* 12960 13367
* 12962 12960
= 13871 1
+ 13309 13457
+ 13311 1
+ 10185 1
+ 9493 13875
= 13874 13876
+ 12949 1
+ 9495 8
= 13878 13879
all 13880
spec 23 64 2905
spec 13881 13308 13882
spec 13877 13457 13883
* 10209 13367
+ 13368 13885
* 10211 12960
+ 13369 13887
= 13888 1
+ 13309 13885
+ 13311 13887
= 13891 13874
= 13887 1
+ 12889 13456
+ 12892 1
+ 1 12892
= 13895 13896
spec 15 12889 2905
spec 13897 13456 13898
* 10209 12748
+ 12750 13900
* 10211 10209
+ 12966 13902
= 13903 1
+ 12889 13900
+ 12892 13902
= 13906 13895
= 13902 1
* 5 13163
* 5 12243
* 17 13910
= 13911 1
* 64 12212
spec 12939 12212 12940
* 59 12212
* 69 12243
* 1 12243
= 13916 13917
refl 13915
law 13919
subst 13918 59 64 12985 13920
= 1 13916
spec 84 12212 12990
subst 13922 13915 13909 13923 13920
subst 13912 13915 13913 13921 13924
subst 13912 13913 13456 13914 13925
* 389 12748
* 5 13927
* 351 10209
* 17 13929
= 13930 70
= 13929 1
* 1 13121
* 5 13123
= 13934 59
refl 13933
law 13936
subst 13935 13121 12212 13126 13937
* 9503 248
spec 13180 248 13181
* 9476 248
* 9537 389
= 13942 9503
refl 13941
law 13944
subst 13943 9476 9503 12997 13945
= 1 13942
spec 9540 248 13191
subst 13947 13941 13927 13948 13945
subst 13932 13941 13939 13946 13949
subst 13932 13939 13933 13940 13950
subst 13932 13933 13163 13938 13951
refl 13928
law 13953
subst 13931 13927 13163 13952 13954
spec 10214 12748 10215
subst 13908 13928 13909 13955 13956
subst 13908 13909 13456 13926 13957
refl 13905
law 13959
subst 13907 13900 13456 13958 13960
+ 1 13902
= 13903 13962
refl 13901
law 13964
subst 13963 12750 12889 13003 13965
subst 13904 13905 13894 13961 13966
* 10211 8
+ 12966 10212
= 13968 13969
* 13582 8
* 13582 5
* 13582 1
+ 13972 13973
= 13971 13974
all 13975
spec 74 10209 2905
spec 13976 1 13977
spec 13970 12748 13978
subst 13893 13901 13894 13967 13979
subst 13893 13894 13457 13899 13980
refl 13890
law 13982
subst 13892 13885 13457 13981 13983
+ 1 13887
= 13888 13985
refl 13886
law 13987
subst 13986 13368 13309 13407 13988
subst 13889 13890 13873 13984 13989
spec 13015 13367 13021
subst 13872 13886 13873 13990 13991
subst 13872 13873 13459 13884 13992
* 12960 10522
* 12962 391
= 13995 13013
refl 13994
law 13997
subst 13996 10522 13367 13432 13998
* 1 391
= 11530 14000
refl 10523
law 14002
subst 14001 391 12960 13051 14003
subst 13869 13994 13870 13999 14004
subst 13869 13870 13459 13993 14005
refl 10524
law 14007
subst 13868 10523 13459 14006 14008
subst 11532 13860 13461 13866 14009
subst 11532 13461 12235 13859 14010
subst 11532 12235 11539 13454 14011
subst 11532 11539 10525 12206 14012
mp 10526 11529 14013
mp 10521 2905 14014
intro 14015
gen 14016
mp 9371 9372 14017
intro 14018
dne 14019
mp 10489 2905 14020
intro 14021
gen 14022
mp 9371 9372 14023
intro 14024
dne 14025
mp 10455 2905 14026
intro 14027
gen 14028
mp 9371 9372 14029
intro 14030
dne 14031
intro 14032
intro 14033
intro 14034
gen 14035
gen 14036
gen 14037
gen 14038
gen 14039
mp 1734 10430 14040
intro 14041
mp 1221 2905 2905
intro 14043
intro 14044
mp 1223 2905 14045
intro 14046
dne 14047
spec 1116 112 2905
mp 1044 14049 2905
intro 14050
mp 1118 14048 14051
= 9485 112
= 9486 127
* 127 112
* 14055 351
= 14056 248
* 13330 312
= 14058 389
* 13121 341
= 14060 1
= 1 351
= 2069 1132
imp 14063 89
all 14064
imp 14065 89
+ 1137 341
= 17 14067
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
imp 14066 14072
imp 14073 89
imp 14074 89
imp 1128 14075
imp 14076 89
imp 14077 89
imp 266 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
= 3025 2953
imp 14087 89
all 14088
imp 14089 89
+ 2958 267
= 17 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 14090 14096
imp 14097 89
imp 14098 89
imp 2950 14099
imp 14100 89
imp 14101 89
imp 266 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
= 388 2953
imp 14111 89
all 14112
imp 14113 89
+ 2958 112
= 17 14115
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 14114 14120
imp 14121 89
imp 14122 89
imp 2950 14123
imp 14124 89
imp 14125 89
imp 266 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 3291
imp 14110 14135
= 388 2090
imp 14137 89
all 14138
imp 14139 89
+ 2095 112
= 17 14141
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
imp 14140 14146
imp 14147 89
imp 14148 89
imp 2087 14149
imp 14150 89
imp 14151 89
imp 266 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 14160 104
imp 4487 14161
all 14162
spec 1451 267 2905
spec 14163 389 14164
spec 14136 17 14165
mp 14086 14166 2905
mp 1157 14167 2905
refl 389
law 14169
subst 14062 389 17 14168 14170
* 12748 341
= 14172 112
= 2933 1169
imp 14174 89
all 14175
imp 14176 89
+ 1174 312
= 17 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 14177 14183
imp 14184 89
imp 14185 89
imp 1165 14186
imp 14187 89
imp 14188 89
imp 266 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
= 388 1132
imp 14198 89
all 14199
imp 14200 89
+ 1137 112
= 17 14202
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 14201 14207
imp 14208 89
imp 14209 89
imp 1128 14210
imp 14211 89
imp 14212 89
imp 266 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 6627
imp 14086 14222
imp 14134 104
imp 4393 14224
all 14225
spec 1451 341 2905
spec 14226 248 14227
spec 14223 5 14228
mp 14197 14229 2905
mp 1194 14230 2905
subst 3293 248 5 14231 5390
* 70 341
= 14233 112
= 1 248
= 1107 1523
imp 14236 89
all 14237
imp 14238 89
+ 1528 351
= 17 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 14239 14245
imp 14246 89
imp 14247 89
imp 1520 14248
imp 14249 89
imp 14250 89
imp 266 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
= 2933 1488
imp 14260 89
all 14261
imp 14262 89
+ 1493 312
= 17 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14263 14269
imp 14270 89
imp 14271 89
imp 1485 14272
imp 14273 89
imp 14274 89
imp 266 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
= 248 1
imp 11433 14284
imp 14283 14285
= 388 1169
imp 14287 89
all 14288
imp 14289 89
+ 1174 112
= 17 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14290 14296
imp 14297 89
imp 14298 89
imp 1165 14299
imp 14300 89
imp 14301 89
imp 266 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 104
imp 1194 14311
all 14312
spec 1451 351 2905
spec 14313 127 14314
spec 14286 1 14315
mp 14259 14316 2905
imp 744 306
all 14318
all 14319
= 350 5216
imp 14321 89
all 14322
imp 14323 89
+ 5221 127
= 17 14325
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 14324 14330
imp 14331 89
imp 14332 89
imp 14320 14333
imp 14334 89
imp 14335 89
imp 266 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
+ 341 351
= 1119 14345
= 6630 5265
= 127 312
imp 14347 14348
= 5286 13
= 248 5
imp 14350 14351
all 14352
spec 46 112 2905
spec 14353 351 14354
spec 14349 341 14355
+ 267 127
= 14357 1
+ 267 312
= 1 14359
refl 14345
law 14361
subst 14360 14345 267 2905 14362
subst 14358 267 14345 14363 2905
mp 14346 14356 14364
subst 14344 112 351 14365 2905
mp 9417 14317 14366
refl 127
law 14368
subst 14235 127 1 14367 14369
subst 14234 1 127 14370 2905
subst 14173 5 248 14232 14371
subst 14061 17 389 14171 14372
intro 14373
mp 1196 2905 2905
intro 14375
intro 14376
mp 1198 2905 14377
intro 14378
dne 14379
mp 1196 14374 14380
intro 14381
mp 417 2905 2905
intro 14383
intro 14384
mp 1198 2905 14385
intro 14386
dne 14387
mp 417 14382 14388
intro 14389
mp 1199 2905 2905
intro 14391
intro 14392
mp 1201 2905 14393
intro 14394
dne 14395
mp 1199 14390 14396
intro 14397
mp 1194 2905 2905
intro 14399
intro 14400
mp 1201 2905 14401
intro 14402
dne 14403
mp 1194 14398 14404
intro 14405
mp 1202 2905 2905
intro 14407
intro 14408
mp 1204 2905 14409
intro 14410
dne 14411
mp 1202 14406 14412
intro 14413
mp 1157 2905 2905
intro 14415
intro 14416
mp 1204 2905 14417
intro 14418
dne 14419
mp 1157 14414 14420
intro 14421
mp 1205 2905 2905
intro 14423
intro 14424
mp 1207 2905 14425
intro 14426
dne 14427
mp 1205 14422 14428
intro 14429
mp 1120 2905 2905
intro 14431
intro 14432
mp 1207 2905 14433
intro 14434
dne 14435
mp 1120 14430 14436
intro 14437
mp 1208 14438 2905
mp 14059 2905 14439
intro 14440
gen 14441
mp 1210 2905 14442
intro 14443
dne 14444
mp 14057 2905 14445
intro 14446
gen 14447
mp 1213 2905 14448
intro 14449
dne 14450
mp 14054 2905 14451
intro 14452
gen 14453
mp 1216 2905 14454
intro 14455
dne 14456
mp 14053 2905 14457
intro 14458
gen 14459
mp 1219 14052 14460
intro 14461
dne 14462
intro 14463
intro 14464
intro 14465
intro 14466
intro 14467
gen 14468
gen 14469
gen 14470
gen 14471
gen 14472
gen 14473
gen 14474
mp 1464 14042 14475
intro 14476
= 350 10339
imp 14478 89
all 14479
imp 14480 89
+ 10344 127
= 17 14482
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 14481 14487
imp 14488 89
imp 14489 89
imp 10337 14490
imp 14491 89
imp 14492 89
imp 266 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 10364 104
imp 14501 14502
all 14503
all 14504
imp 1451 14505
all 14506
imp 1351 104
imp 1292 14508
all 14509
all 14510
ind 1451
spec 1353 5 2905
mp 1292 14513 2905
subst 2359 51 1 10325 14514
intro 14515
intro 14516
gen 14517
gen 14518
mp 14511 14512 14519
= 17 541
imp 14521 89
imp 417 14522
imp 14523 89
imp 14524 89
all 14525
= 169 313
imp 14527 89
all 14528
imp 14529 89
imp 14530 306
all 14531
all 14532
imp 3020 89
imp 14533 14534
imp 14535 89
imp 14536 89
imp 266 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
= 5 799
imp 14546 89
imp 9446 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14545 14552
spec 1422 17 2905
spec 14553 5 14554
mp 14501 14555 2905
= 17 799
imp 14557 89
imp 9446 14558
imp 14559 89
imp 14560 89
all 14561
= 350 3007
imp 14563 89
all 14564
imp 14565 89
+ 3012 127
= 17 14567
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 14566 14572
imp 14573 89
imp 14574 89
imp 14533 14575
imp 14576 89
imp 14577 89
imp 266 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
= 169 1053
imp 14587 89
all 14588
imp 14589 89
imp 14590 306
all 14591
all 14592
imp 3160 89
imp 14593 14594
imp 14595 89
imp 14596 89
imp 266 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
= 5 10522
imp 14606 89
imp 9369 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 14605 14612
spec 1422 112 2905
spec 14613 5 14614
mp 14586 14615 2905
= 11549 1
mp 14557 2905 2905
intro 14618
intro 14619
mp 14559 2905 14620
intro 14621
dne 14622
subst 7983 17 799 14623 7985
= 11549 10522
imp 9369 2359
imp 340 14626
imp 9769 104
imp 1830 14628
all 14629
spec 14630 5 2905
spec 14627 1 14631
= 112 796
imp 14633 89
imp 379 14634
mp 379 2905 2905
intro 14636
intro 14637
mp 14635 2905 14638
intro 14639
dne 14640
mp 379 14632 14641
mp 9446 2905 2905
intro 14643
intro 14644
mp 14559 2905 14645
intro 14646
dne 14647
mp 9446 14642 14648
refl 796
law 14650
subst 14625 5 1 14649 14651
subst 14617 799 17 14624 14652
mp 14633 2905 2905
intro 14654
intro 14655
mp 14635 2905 14656
intro 14657
dne 14658
subst 9484 796 17 14653 14659
mp 2908 2905 14660
intro 14661
gen 14662
mp 14562 14616 14663
intro 14664
dne 14665
mp 37 2905 14666
intro 14667
gen 14668
mp 14526 14556 14669
intro 14670
dne 14671
intro 14672
intro 14673
gen 14674
gen 14675
intro 14676
gen 14677
mp 14507 14520 14678
mp 1452 14477 14679
intro 14680
imp 14526 89
= 112 799
imp 14683 89
imp 9446 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
s 11549
= 7 14690
imp 14691 89
all 14692
imp 14693 89
* 1 14690
+ 14695 5
= 112 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 14694 14701
imp 14702 89
imp 14703 89
all 14704
= 248 279
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 277 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
all 14715
spec 573 5 2905
spec 14716 1 14717
spec 571 112 14718
= 127 10522
imp 14720 89
imp 9369 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
spec 14724 1 2905
= 127 259
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 257 14732
imp 14733 89
= 389 279
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
imp 277 14739
imp 14740 89
= 389 298
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 296 14746
imp 14747 89
imp 14741 14748
imp 383 14749
all 14750
all 14751
= 169 392
imp 14753 89
all 14754
imp 14755 89
+ 397 17
= 127 14757
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 14756 14762
imp 14763 89
imp 14764 89
imp 14752 14765
imp 14766 89
imp 14767 89
imp 14734 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
spec 9444 17 2905
s 11574
= 251 14775
imp 14776 89
all 14777
imp 14778 89
* 1 14775
+ 14780 51
= 112 14781
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
imp 14779 14786
imp 14787 89
* 290 127
s 14789
= 289 14790
imp 14791 89
all 14792
imp 14793 89
* 1 14790
+ 14795 287
= 248 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 14794 14801
imp 14802 89
imp 972 14803
imp 1382 14804
all 14805
all 14806
imp 14807 14704
imp 14808 89
imp 14809 89
imp 14788 14810
imp 14811 89
spec 14771 5 2905
mp 14788 2905 2905
= 7 617
imp 14815 89
all 14816
imp 14817 89
* 1 617
+ 14819 5
= 389 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 14818 14825
imp 14826 89
+ 5216 1
* 2159 248
s 14829
= 14828 14830
imp 14831 89
all 14832
imp 14833 89
* 1 14830
+ 14835 5215
= 389 14836
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 14834 14841
imp 14842 89
imp 14827 14843
imp 7759 14844
* 290 389
s 14846
= 289 14847
imp 14848 89
all 14849
imp 14850 89
* 1 14847
+ 14852 287
= 351 14853
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
imp 14851 14858
imp 14859 89
imp 759 14860
imp 14590 14861
all 14862
spec 14863 5 2905
spec 14845 1 14864
= 8311 352
imp 14866 89
all 14867
imp 14868 89
= 4363 5
imp 14870 89
all 14871
imp 14872 89
= 388 5
imp 14874 89
all 14875
imp 14876 89
imp 14873 14877
imp 7727 14878
imp 108 7969
imp 7026 14880
all 14881
spec 125 6 2905
spec 14882 389 14883
spec 14879 390 14884
mp 1382 14885 2905
spec 102 389 2905
mp 14869 14886 14887
mp 10334 14865 14888
mp 972 14889 2905
intro 14890
intro 14891
gen 14892
gen 14893
mp 14807 2905 14894
mp 14703 14895 2905
intro 14896
mp 14809 14814 14897
intro 14898
mp 14812 14813 14899
intro 14900
mp 14773 14774 14901
intro 14902
mp 9446 2905 14903
+ 1387 1
* 1653 17
s 14906
= 14905 14907
imp 14908 89
all 14909
imp 14910 89
* 1 14907
+ 14912 1386
= 112 14913
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 14911 14918
imp 14919 89
= 350 14907
imp 14921 89
all 14922
imp 14923 89
+ 14912 127
= 112 14925
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
imp 14924 14930
imp 14931 89
* 2615 112
s 14933
= 311 14934
imp 14935 89
all 14936
imp 14937 89
* 1 14934
+ 14939 248
= 127 14940
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14938 14945
imp 14946 89
= 7 14934
imp 14948 89
all 14949
imp 14950 89
+ 14939 5
= 127 14952
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 14951 14957
imp 14958 89
imp 14959 9484
imp 14947 14960
* 3145 127
s 14962
= 169 14963
imp 14964 89
all 14965
imp 14966 89
* 1 14963
+ 14968 17
= 248 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14967 14974
imp 14975 89
= 7 14963
imp 14977 89
all 14978
imp 14979 89
+ 14968 5
= 248 14981
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 14980 14986
imp 14987 89
imp 14988 104
imp 14976 14989
all 14990
= 169 617
imp 14992 89
all 14993
imp 14994 89
+ 14819 17
= 389 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 14995 15001
imp 15002 89
imp 14827 104
imp 15003 15004
all 15005
all 15006
= 351 695
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 693 15012
imp 15013 89
= 351 845
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 844 15019
imp 15020 89
imp 15021 104
imp 15014 15022
all 15023
all 15024
all 15025
spec 858 17 2905
spec 15026 5 15027
spec 15007 349 15028
spec 14991 112 15029
spec 14961 799 15030
mp 14932 15031 2905
= 311 310
imp 15033 89
all 15034
imp 15035 89
= 7158 390
imp 15037 89
all 15038
imp 15039 89
s 11552
= 7 15041
imp 15042 89
all 15043
imp 15044 89
* 1 15041
+ 15046 5
= 127 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 15045 15052
imp 15053 89
+ 392 1
= 15055 14934
imp 15056 89
all 15057
imp 15058 89
+ 14939 391
= 127 15060
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15059 15065
imp 15066 89
imp 15054 15067
imp 15040 15068
imp 10334 14804
all 15070
spec 15071 127 2905
spec 15069 1 15072
spec 92 349 2905
mp 15036 15073 15074
mp 14703 15075 2905
mp 14920 15032 15076
mp 14683 14904 15077
intro 15078
mp 14686 14727 15079
intro 15080
mp 14726 2905 15081
intro 15082
gen 15083
mp 14705 14719 15084
intro 15085
dne 15086
intro 15087
mp 1366 2905 2905
intro 15089
intro 15090
mp 1368 2905 15091
intro 15092
dne 15093
mp 1366 15088 15094
intro 15095
mp 1004 2905 2905
intro 15097
intro 15098
mp 1368 2905 15099
intro 15100
dne 15101
mp 1004 15096 15102
intro 15103
mp 1369 2905 2905
intro 15105
intro 15106
mp 1371 2905 15107
intro 15108
dne 15109
mp 1369 15104 15110
intro 15111
mp 266 2905 2905
intro 15113
intro 15114
mp 1371 2905 15115
intro 15116
dne 15117
mp 266 15112 15118
intro 15119
mp 1372 15120 2905
mp 14689 2905 15121
intro 15122
gen 15123
mp 1374 2905 15124
intro 15125
dne 15126
mp 14682 2905 15127
intro 15128
gen 15129
mp 1377 2905 15130
intro 15131
dne 15132
intro 15133
gen 15134
gen 15135
mp 1423 14681 15136
intro 15137
= 5 51
= 17 51
= 350 14775
imp 15141 89
all 15142
imp 15143 89
+ 14780 127
= 112 15145
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 15144 15150
imp 15151 89
= 7 14775
imp 15153 89
all 15154
imp 15155 89
+ 14780 5
= 112 15157
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 15156 15162
imp 15163 89
imp 15164 7964
imp 15152 15165
s 11577
= 169 15167
imp 15168 89
all 15169
imp 15170 89
* 1 15167
+ 15172 17
= 127 15173
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 15171 15178
imp 15179 89
= 7 15167
imp 15181 89
all 15182
imp 15183 89
+ 15172 5
= 127 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 15184 15190
imp 15191 89
imp 15192 104
imp 15180 15193
all 15194
= 389 695
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
imp 693 15200
imp 15201 89
= 389 845
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 844 15207
imp 15208 89
imp 15209 104
imp 15202 15210
all 15211
all 15212
all 15213
spec 858 5 2905
spec 15214 1 15215
spec 856 0 15216
spec 15195 17 15217
spec 15166 51 15218
mp 1339 15219 2905
mp 266 15220 2905
intro 15221
mp 1339 2905 2905
intro 15223
intro 15224
mp 1341 2905 15225
intro 15226
dne 15227
mp 1339 15222 15228
intro 15229
mp 457 2905 2905
intro 15231
intro 15232
mp 1341 2905 15233
intro 15234
dne 15235
mp 457 15230 15236
intro 15237
mp 1342 2905 2905
intro 15239
intro 15240
mp 1344 2905 15241
intro 15242
dne 15243
mp 1342 15238 15244
intro 15245
mp 1344 2905 15115
intro 15247
dne 15248
mp 266 15246 15249
intro 15250
mp 1345 15251 2905
mp 15140 2905 15252
intro 15253
gen 15254
mp 1347 2905 15255
intro 15256
dne 15257
mp 15139 2905 15258
intro 15259
gen 15260
mp 1350 2905 15261
intro 15262
dne 15263
intro 15264
gen 15265
mp 1354 15138 15266
intro 15267
imp 204 89
spec 790 1 2905
spec 789 5 15270
mp 15269 15271 2905
mp 186 2905 15272
intro 15273
dne 15274
intro 15275
gen 15276
gen 15277
mp 1327 15268 15278
intro 15279
imp 454 1241
= 2 17
imp 15282 89
all 15283
imp 15284 89
= 1243 248
imp 340 1301
imp 15287 89
imp 15288 89
imp 15286 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 15285 15303
imp 15304 89
imp 15281 15305
imp 15306 89
* 55 51
= 15308 1
+ 0 5
= 15310 5
+ 0 17
= 15312 17
= 15308 5
= 388 0
imp 15315 89
all 15316
imp 15317 89
imp 15318 1241
= 2 112
imp 15320 89
all 15321
imp 15322 89
= 1243 389
imp 1080 1301
imp 15325 89
imp 15326 89
imp 15324 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 15323 15341
imp 15342 89
imp 15319 15343
imp 15344 89
imp 15314 15345
imp 1412 15346
imp 469 15347
imp 1447 15348
imp 15313 15349
= 1243 112
= 350 0
imp 15352 89
all 15353
imp 15354 89
imp 15355 1241
= 2 127
imp 15357 89
all 15358
imp 15359 89
= 1243 351
imp 1806 1301
imp 15362 89
imp 15363 89
imp 15361 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15360 15378
imp 15379 89
imp 15356 15380
imp 15381 89
imp 1294 15382
imp 417 15383
imp 1292 15384
imp 9099 15385
imp 15351 15386
all 15387
+ 0 127
= 15389 127
= 311 0
imp 15391 89
all 15392
imp 15393 89
imp 15394 1241
= 2 248
imp 15396 89
all 15397
imp 15398 89
= 1243 312
imp 1513 1301
imp 15401 89
imp 15402 89
imp 15400 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
imp 15399 15417
imp 15418 89
imp 15395 15419
imp 15420 89
imp 1294 15421
imp 9446 15422
imp 1292 15423
imp 1268 15424
imp 15390 15425
all 15426
all 15427
= 7158 0
imp 15429 89
all 15430
imp 15431 89
imp 15432 1241
= 2 389
imp 15434 89
all 15435
imp 15436 89
= 1243 341
imp 7188 1301
imp 15439 89
imp 15440 89
imp 15438 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15437 15455
imp 15456 89
imp 15433 15457
imp 15458 89
imp 1294 15459
imp 417 15460
imp 1292 15461
imp 340 15462
imp 15286 15463
all 15464
all 15465
all 15466
= 1107 0
imp 15468 89
all 15469
imp 15470 89
imp 15471 1112
= 2 351
imp 15473 89
all 15474
imp 15475 89
= 1243 267
imp 1292 1200
imp 15478 89
imp 15479 89
imp 1157 15480
imp 15481 89
imp 15482 89
imp 15477 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 15476 15497
imp 15498 89
imp 15472 15499
imp 15500 89
imp 1106 15501
imp 417 15502
imp 1292 15503
imp 1080 15504
imp 15324 15505
all 15506
all 15507
all 15508
all 15509
spec 9313 0 9314
spec 15510 51 15511
spec 15467 5 15512
spec 15428 1 15513
spec 15388 51 15514
spec 15350 1 15515
spec 3 5 2905
mp 15311 15516 15517
mp 997 15518 2905
mp 469 15519 2905
mp 997 15520 2905
* 252 51
= 15522 1
= 15522 52
refl 15308
law 15525
subst 15524 55 1 13421 15526
subst 15523 52 1 9330 15527
mp 15309 15521 15528
mp 15307 2905 15529
intro 15530
gen 15531
mp 1040 9028 15532
intro 15533
dne 15534
gen 15535
mp 1323 15280 15536
intro 15537
spec 181 389 2905
= 8311 5
imp 15540 89
all 15541
imp 15542 89
= 2933 5
imp 15544 89
all 15545
imp 15546 89
imp 15543 15547
imp 8309 15548
= 2069 17
imp 15550 89
all 15551
imp 15552 89
= 2069 5
imp 15554 89
all 15555
imp 15556 89
imp 108 15557
imp 15553 15558
all 15559
spec 125 390 2905
spec 15560 248 15561
spec 15549 389 15562
mp 1111 15563 2905
mp 1118 15564 14051
mp 9233 15539 15565
intro 15566
dne 15567
intro 15568
mp 1113 2905 15569
+ 312 389
= 15571 341
imp 9769 8077
imp 15573 89
imp 15574 89
imp 7283 15575
imp 15576 89
imp 15577 89
imp 7188 15578
imp 15579 89
imp 15580 89
imp 15572 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
spec 1218 112 2905
+ 351 248
= 15594 312
= 1107 1488
imp 15596 89
all 15597
imp 15598 89
+ 1493 351
= 17 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 15599 15605
imp 15606 89
imp 15607 89
imp 1485 15608
imp 15609 89
imp 15610 89
imp 266 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
imp 11830 89
imp 9369 15620
imp 15621 89
imp 15622 89
imp 1548 15623
imp 15624 89
imp 15625 89
imp 15619 15626
imp 15627 89
imp 15628 89
imp 15595 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
spec 15590 17 2905
= 7489 351
= 7158 1523
imp 15640 89
all 15641
imp 15642 89
+ 1528 389
= 17 15644
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 15643 15649
imp 15650 89
imp 15651 89
imp 1520 15652
imp 15653 89
imp 15654 89
imp 266 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 11822 89
imp 9446 15664
imp 15665 89
imp 15666 89
imp 1080 15667
imp 15668 89
imp 15669 89
imp 15663 15670
imp 15671 89
imp 15672 89
imp 15639 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
spec 15635 5 2905
spec 15676 1 2905
mp 1044 2905 2905
mp 1080 2905 2905
mp 1104 2905 2905
mp 1106 14383 2905
intro 15684
mp 1627 15683 15685
intro 15686
mp 1744 15682 15687
intro 15688
mp 1747 15681 15689
intro 15690
mp 1750 15680 15691
intro 15692
mp 15678 15679 15693
intro 15694
mp 15637 15638 15695
intro 15696
mp 15592 15593 15697
intro 15698
intro 15699
mp 1221 15570 15700
intro 15701
intro 15702
intro 15703
intro 15704
intro 15705
intro 15706
gen 15707
gen 15708
gen 15709
gen 15710
gen 15711
gen 15712
gen 15713
mp 1236 15538 15714
intro 15715
imp 1378 89
all 15717
imp 15718 89
imp 1041 15719
all 15720
imp 1351 89
all 15722
imp 15723 89
ind 1041
spec 15722 51 2905
mp 469 15726 2905
intro 15727
mp 15724 15725 15728
imp 10364 89
all 15730
imp 15731 89
spec 15730 58 2905
* 310 112
s 15734
+ 15735 1
= 15736 10339
imp 15737 89
all 15738
imp 15739 89
+ 10344 15734
= 17 15741
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 15740 15746
imp 15747 89
imp 15748 89
imp 10337 15749
imp 15750 89
imp 15751 89
imp 266 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 1412 15760
spec 1037 5 2905
spec 15761 1 15762
mp 997 15763 2905
mp 1035 15733 15764
intro 15765
mp 15732 2905 15766
intro 15767
gen 15768
mp 1040 2905 15769
intro 15770
dne 15771
intro 15772
gen 15773
mp 15721 15729 15774
mp 1042 15716 15775
intro 15776
* 310 127
s 15778
+ 15779 1
= 15780 10339
imp 15781 89
all 15782
imp 15783 89
+ 10344 15778
= 17 15785
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
imp 15784 15790
imp 15791 89
imp 15792 89
imp 10337 15793
imp 15794 89
imp 15795 89
imp 266 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
* 390 248
s 15805
+ 15806 1
= 15807 3007
imp 15808 89
all 15809
imp 15810 89
+ 3012 15805
= 17 15812
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
imp 15811 15817
imp 15818 89
imp 15819 89
imp 14533 15820
imp 15821 89
imp 15822 89
imp 266 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
= 7 614
imp 15832 89
all 15833
imp 15834 89
* 1 614
+ 15836 5
= 389 15837
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15835 15842
imp 15843 89
imp 15844 286
imp 14530 15845
all 15846
all 15847
imp 15848 89
imp 15819 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 759 286
imp 14590 15857
all 15858
all 15859
imp 15860 89
imp 3160 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
* 387 17
= 341 918
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 916 15875
imp 15876 89
imp 15877 286
imp 910 15878
all 15879
all 15880
imp 15881 89
imp 906 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
all 15890
all 15891
spec 941 5 2905
spec 15892 1 15893
spec 939 387 15894
spec 15869 15870 15895
* 352 389
s 15897
+ 15898 1
= 15899 3147
imp 15900 89
all 15901
imp 15902 89
+ 3152 15897
= 17 15904
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
imp 15903 15909
imp 15910 89
imp 15911 89
imp 14593 15912
imp 15913 89
imp 15914 89
imp 266 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
* 313 351
s 15924
+ 15925 1
= 15926 3716
imp 15927 89
all 15928
imp 15929 89
+ 3721 15924
= 17 15931
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 15930 15936
imp 15937 89
imp 15938 89
imp 7867 15939
imp 15940 89
imp 15941 89
imp 266 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
= 112 259
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 257 15955
imp 15956 89
= 248 298
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 296 15962
imp 15963 89
imp 14712 15964
imp 14590 15965
all 15966
all 15967
= 112 15904
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
imp 15903 15973
imp 15974 89
imp 15975 89
imp 15968 15976
imp 15977 89
imp 15978 89
imp 15957 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
spec 15948 5 2905
spec 15982 1 2905
= 251 15167
imp 15987 89
all 15988
imp 15989 89
+ 15172 51
= 127 15991
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
imp 15990 15996
imp 15997 89
= 470 390
imp 15999 89
all 16000
imp 16001 89
= 470 352
imp 16003 89
all 16004
imp 16005 89
* 51 127
s 16007
= 7 16008
imp 16009 89
all 16010
imp 16011 89
* 1 16008
+ 16013 5
= 248 16014
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
imp 16012 16019
imp 16020 89
imp 16021 15164
imp 16006 16022
spec 15847 0 2905
spec 16023 51 16024
spec 474 248 2905
mp 16002 16025 16026
mp 15998 16027 2905
mp 266 2905 16028
= 5 351
imp 16030 89
* 290 248
s 16032
= 289 16033
imp 16034 89
all 16035
imp 16036 89
* 1 16033
+ 16038 287
= 389 16039
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
imp 16037 16044
imp 16045 89
= 7850 313
imp 16047 89
all 16048
imp 16049 89
= 6785 1053
imp 16051 89
all 16052
imp 16053 89
* 2159 389
s 16055
= 7 16056
imp 16057 89
all 16058
imp 16059 89
* 1 16056
+ 16061 5
= 351 16062
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
imp 16060 16067
imp 16068 89
= 7 2161
imp 16070 89
all 16071
imp 16072 89
+ 2166 5
= 248 16074
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
imp 16073 16079
imp 16080 89
imp 16069 16081
imp 16054 16082
imp 925 15844
imp 7864 16084
all 16085
spec 16086 6 2905
spec 16083 58 16087
= 6785 6
imp 16089 89
all 16090
imp 16091 89
imp 14877 16092
spec 175 6 2905
spec 16093 351 16094
mp 383 16095 2905
mp 16050 16088 16096
= 388 341
imp 16098 89
all 16099
imp 16100 89
* 387 389
s 16102
= 7 16103
imp 16104 89
all 16105
imp 16106 89
* 1 16103
+ 16108 5
= 351 16109
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 16107 16114
imp 16115 89
= 14828 16056
imp 16117 89
all 16118
imp 16119 89
+ 16061 5215
= 351 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 16120 16126
imp 16127 89
imp 16116 16128
imp 16101 16129
* 290 351
s 16131
= 289 16132
imp 16133 89
all 16134
imp 16135 89
* 1 16132
+ 16137 287
= 312 16138
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 16136 16143
imp 16144 89
imp 925 16145
imp 271 16146
all 16147
spec 16148 5 2905
spec 16130 1 16149
mp 383 16150 2905
all 16086
imp 1927 958
all 16153
all 16154
= 388 1053
imp 16156 89
all 16157
imp 16158 89
imp 852 16116
imp 16159 16160
imp 16155 16161
* 168 341
s 16163
= 7 16164
imp 16165 89
all 16166
imp 16167 89
* 1 16164
+ 16169 5
= 267 16170
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
imp 16168 16175
imp 16176 89
imp 16177 925
imp 1593 16178
all 16179
all 16180
imp 15844 925
imp 7864 16182
imp 16181 16183
all 16184
* 168 267
s 16186
= 7 16187
imp 16188 89
all 16189
imp 16190 89
* 1 16187
+ 16192 5
= 1045 16193
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 16191 16198
imp 16199 89
imp 16200 957
imp 744 16201
all 16202
all 16203
imp 759 957
imp 965 16205
imp 16204 16206
all 16207
all 16208
* 168 1045
s 16210
= 7 16211
imp 16212 89
all 16213
imp 16214 89
* 1 16211
+ 16216 5
= 1166 16217
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 16215 16222
imp 16223 89
= 267 752
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
imp 750 16229
imp 16230 89
imp 16224 16231
imp 744 16232
all 16233
all 16234
= 312 871
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 869 16240
imp 16241 89
imp 16242 16177
imp 965 16243
imp 16235 16244
all 16245
all 16246
all 16247
* 168 1166
s 16249
= 7 16250
imp 16251 89
all 16252
imp 16253 89
* 1 16250
+ 16255 5
= 1129 16256
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 16254 16261
imp 16262 89
imp 16263 759
imp 744 16264
all 16265
all 16266
imp 972 16200
imp 965 16268
imp 16267 16269
all 16270
all 16271
all 16272
all 16273
= 1158 950
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
imp 948 16279
imp 16280 89
imp 16281 759
imp 744 16282
all 16283
all 16284
= 1166 752
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 750 16290
imp 16291 89
imp 972 16292
imp 965 16293
imp 16285 16294
all 16295
all 16296
all 16297
all 16298
all 16299
spec 981 248 2905
spec 16300 127 16301
spec 16274 112 16302
spec 16248 17 16303
spec 16209 352 16304
spec 16185 5 16305
spec 16162 1 16306
mp 16152 16307 2905
mp 14530 16308 2905
mp 286 16309 2905
mp 15844 16151 16310
mp 16046 16097 16311
intro 16312
imp 2359 89
imp 16314 14877
imp 121 16315
spec 210 5 2905
spec 16316 351 16317
= 388 6
imp 16319 89
all 16320
imp 16321 89
imp 16322 121
spec 506 5 2905
spec 16323 351 16324
mp 14530 16325 2905
mp 2942 16318 16326
mp 16031 16327 2905
mp 383 16313 16328
mp 305 2905 16329
intro 16330
* 6 17
s 16332
+ 16333 1
s 6
* 16335 127
s 16336
= 16334 16337
imp 16338 89
all 16339
imp 16340 89
* 1 16337
+ 16342 16332
= 248 16343
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 16341 16348
imp 16349 89
subst 5394 5 351 2905 6009
+ 1055 1
* 1931 127
s 16353
= 16352 16354
imp 16355 89
all 16356
imp 16357 89
* 1 16354
+ 16359 1054
= 248 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
imp 16358 16365
imp 16366 89
= 7 10528
imp 16368 89
all 16369
imp 16370 89
* 1 10528
+ 16372 5
= 127 16373
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
imp 16371 16378
imp 16379 89
= 1107 10528
imp 16381 89
all 16382
imp 16383 89
+ 16372 351
= 127 16385
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 16384 16390
imp 16391 89
= 2933 10555
imp 16393 89
all 16394
imp 16395 89
* 1 10555
+ 16397 312
= 248 16398
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 16396 16403
imp 16404 89
= 7 10555
imp 16406 89
all 16407
imp 16408 89
+ 16397 5
= 248 16410
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 16409 16415
imp 16416 89
imp 16417 3291
imp 16405 16418
= 169 10582
imp 16420 89
all 16421
imp 16422 89
* 1 10582
+ 16424 17
= 389 16425
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
imp 16423 16430
imp 16431 89
= 7 10582
imp 16433 89
all 16434
imp 16435 89
+ 16424 5
= 389 16437
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 16436 16442
imp 16443 89
imp 16444 104
imp 16432 16445
all 16446
= 169 16103
imp 16448 89
all 16449
imp 16450 89
+ 16108 17
= 351 16452
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
imp 16451 16457
imp 16458 89
imp 16116 104
imp 16459 16460
all 16461
all 16462
= 312 695
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 693 16468
imp 16469 89
= 312 845
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
imp 844 16475
imp 16476 89
imp 16477 104
imp 16470 16478
all 16479
all 16480
all 16481
spec 858 112 2905
spec 16482 17 16483
spec 16463 351 16484
spec 16447 389 16485
spec 16419 1 16486
* 313 248
s 16488
= 1107 16489
imp 16490 89
all 16491
imp 16492 89
* 1 16489
+ 16494 351
= 389 16495
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
imp 16493 16500
imp 16501 89
= 2933 313
imp 16503 89
all 16504
imp 16505 89
= 2069 1053
imp 16507 89
all 16508
imp 16509 89
* 1053 389
s 16511
= 7 16512
imp 16513 89
all 16514
imp 16515 89
* 1 16512
+ 16517 5
= 351 16518
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
imp 16516 16523
imp 16524 89
imp 16525 16417
imp 16510 16526
spec 16086 351 2905
spec 16527 389 16528
spec 92 352 2905
mp 16506 16529 16530
mp 16502 16531 2905
mp 16392 16487 16532
= 169 658
imp 16534 89
all 16535
imp 16536 89
* 1 658
+ 16538 17
= 248 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16537 16544
imp 16545 89
subst 16546 5 351 2905 2905
mp 16380 16533 16547
subst 16367 389 1 16548 2905
subst 16350 351 5 16351 16549
mp 305 2905 16550
intro 16551
mp 16031 16331 16552
intro 16553
dne 16554
intro 16555
intro 16556
gen 16557
gen 16558
mp 14533 2905 16559
mp 15819 16560 2905
intro 16561
mp 15822 16029 16562
intro 16563
mp 15825 15986 16564
intro 16565
mp 15984 15985 16566
intro 16567
intro 16568
mp 15848 2905 2905
intro 16570
intro 16571
mp 15850 2905 16572
intro 16573
dne 16574
mp 15848 16569 16575
intro 16576
mp 15819 2905 2905
intro 16578
intro 16579
mp 15850 2905 16580
intro 16581
dne 16582
mp 15819 16577 16583
intro 16584
mp 15851 16585 2905
mp 15950 2905 16586
intro 16587
gen 16588
mp 15853 2905 16589
intro 16590
dne 16591
mp 15923 2905 16592
intro 16593
gen 16594
mp 15856 15896 16595
intro 16596
dne 16597
intro 16598
mp 906 2905 2905
intro 16600
intro 16601
mp 987 2905 16602
intro 16603
dne 16604
mp 906 16599 16605
intro 16606
mp 985 2905 2905
intro 16608
intro 16609
mp 987 2905 16610
intro 16611
dne 16612
mp 985 16607 16613
intro 16614
mp 988 2905 2905
intro 16616
intro 16617
mp 990 2905 16618
intro 16619
dne 16620
mp 988 16615 16621
intro 16622
mp 990 2905 15115
intro 16624
dne 16625
mp 266 16623 16626
intro 16627
mp 991 16628 2905
mp 15831 2905 16629
intro 16630
gen 16631
mp 993 2905 16632
intro 16633
dne 16634
mp 15804 2905 16635
intro 16636
gen 16637
mp 996 2905 16638
intro 16639
dne 16640
intro 16641
gen 16642
gen 16643
mp 1038 15777 16644
intro 16645
* 387 351
s 16647
= 7 16648
imp 16649 89
all 16650
imp 16651 89
* 1 16648
+ 16653 5
= 312 16654
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
imp 16652 16659
imp 16660 89
imp 16661 89
all 16662
imp 957 89
all 16664
imp 16665 89
= 267 279
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 277 16671
imp 16672 89
imp 16673 89
all 16674
imp 16675 89
all 16676
spec 573 389 2905
spec 16677 248 16678
spec 16666 5 16679
= 169 16648
imp 16681 89
all 16682
imp 16683 89
+ 16653 17
= 312 16685
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 16684 16690
imp 16691 89
* 349 312
s 16693
= 7 16694
imp 16695 89
all 16696
imp 16697 89
* 1 16694
+ 16699 5
= 341 16700
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
imp 16698 16705
imp 16706 89
* 349 389
s 16708
= 169 16709
imp 16710 89
all 16711
imp 16712 89
* 1 16709
+ 16714 17
= 351 16715
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
imp 16713 16720
imp 16721 89
= 7 16709
imp 16723 89
all 16724
imp 16725 89
+ 16714 5
= 351 16727
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 16726 16732
imp 16733 89
imp 16734 104
imp 16722 16735
* 310 351
s 16737
= 169 16738
imp 16739 89
all 16740
imp 16741 89
* 1 16738
+ 16743 17
= 312 16744
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
imp 16742 16749
imp 16750 89
= 7 16738
imp 16752 89
all 16753
imp 16754 89
+ 16743 5
= 312 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 16755 16761
imp 16762 89
imp 16763 104
imp 16751 16764
all 16765
* 387 312
s 16767
= 169 16768
imp 16769 89
all 16770
imp 16771 89
* 1 16768
+ 16773 17
= 341 16774
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 16772 16779
imp 16780 89
= 7 16768
imp 16782 89
all 16783
imp 16784 89
+ 16773 5
= 341 16786
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 16785 16791
imp 16792 89
imp 16793 104
imp 16781 16794
all 16795
all 16796
= 267 695
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
imp 693 16802
imp 16803 89
= 267 845
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
imp 844 16809
imp 16810 89
imp 16811 104
imp 16804 16812
all 16813
all 16814
all 16815
spec 858 248 2905
spec 16816 127 16817
spec 16797 17 16818
spec 16766 1 16819
spec 16736 5 16820
imp 16707 16734
imp 1587 16822
imp 910 16178
all 16824
spec 16825 17 2905
spec 16823 1 16826
mp 1921 16827 2905
mp 16661 16828 2905
mp 14827 16821 16829
mp 15003 16830 2905
subst 16707 1 5 16831 2905
mp 16692 2905 16832
intro 16833
gen 16834
mp 16663 16680 16835
intro 16836
dne 16837
intro 16838
intro 16839
intro 16840
gen 16841
gen 16842
gen 16843
gen 16844
gen 16845
gen 16846
gen 16847
mp 982 16646 16848
intro 16849
imp 601 522
imp 483 16851
all 16852
+ 6625 1
= 16854 5
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 16853 16859
imp 16860 89
imp 16861 89
imp 483 16862
imp 16863 89
imp 16864 89
all 16865
+ 1781 1
= 16867 5
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
imp 525 16872
imp 16873 89
imp 16874 89
imp 483 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
spec 535 113 2905
spec 16880 5 16881
imp 957 286
imp 1382 16883
all 16884
all 16885
imp 16886 89
imp 1435 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 925 878
imp 910 16896
all 16897
all 16898
imp 16899 89
all 16900
imp 7977 522
imp 483 16902
all 16903
imp 957 878
imp 1382 16905
all 16906
all 16907
imp 16908 89
all 16909
imp 16910 89
imp 6737 16911
imp 16904 16912
imp 483 16913
imp 16177 878
imp 744 16915
all 16916
all 16917
imp 16918 89
all 16919
imp 16920 89
imp 15543 16921
imp 525 16922
imp 483 16923
all 16924
= 1045 752
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
imp 750 16930
imp 16931 89
imp 16932 878
imp 744 16933
all 16934
all 16935
imp 16936 89
all 16937
imp 16938 89
imp 14873 16939
imp 525 16940
imp 483 16941
all 16942
all 16943
spec 891 127 2905
spec 16944 112 16945
spec 16925 17 16946
spec 16914 1 16947
mp 483 16948 2905
mp 16853 16949 2905
= 2877 6625
imp 16951 89
all 16952
imp 16953 89
= 1114 1781
imp 16955 89
all 16956
imp 16957 89
imp 16871 6737
imp 16958 16959
= 8311 17
imp 16961 89
all 16962
imp 16963 89
imp 108 15543
imp 16964 16965
all 16966
spec 125 127 2905
spec 16967 6610 16968
spec 16960 1 16969
= 6610 6610
spec 16952 5 2905
refl 6610
law 16973
mp 16971 16972 16974
intro 16975
mp 16954 16970 16976
mp 16858 16977 2905
mp 6731 16950 16978
imp 16177 286
imp 383 16980
all 16981
all 16982
imp 16983 89
imp 9087 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
= 350 15735
imp 16993 89
all 16994
imp 16995 89
* 1 15735
+ 16997 127
= 5 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16996 17003
imp 17004 89
= 127 15837
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 15835 17010
imp 17011 89
= 112 15837
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 15835 17017
imp 17018 89
imp 17012 17019
imp 1382 17020
all 17021
all 17022
imp 17023 89
imp 17005 17024
imp 17025 89
imp 17026 89
all 17027
imp 7977 649
imp 483 17029
all 17030
= 8 389
imp 17032 89
all 17033
imp 17034 89
imp 17035 730
imp 483 17036
all 17037
* 390 127
s 17039
= 169 17040
imp 17041 89
all 17042
imp 17043 89
* 1 17040
+ 17045 17
= 5 17046
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
imp 17044 17051
imp 17052 89
= 248 752
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
imp 750 17058
imp 17059 89
imp 17060 766
imp 383 17061
all 17062
all 17063
imp 17064 89
imp 17053 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 518 17070
imp 17038 17071
imp 726 17072
imp 518 605
imp 483 17074
all 17075
= 5 14996
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
imp 14995 17081
imp 17082 89
= 389 918
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
imp 916 17088
imp 17089 89
= 112 918
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
imp 916 17095
imp 17096 89
imp 17090 17097
imp 744 17098
all 17099
all 17100
imp 17101 89
imp 17083 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 601 17107
imp 17076 17108
imp 597 17109
all 17110
spec 782 1 2905
spec 781 5 17112
spec 17111 112 17113
spec 17073 17 17114
mp 479 17115 2905
mp 17031 17116 2905
= 16867 17
imp 17118 89
all 17119
imp 17120 89
= 113 1781
imp 17122 89
all 17123
imp 17124 89
= 128 4424
imp 17126 89
all 17127
imp 17128 89
+ 4424 1
= 17130 5
imp 17131 89
all 17132
imp 17133 89
imp 17134 863
imp 17129 17135
= 2877 17
imp 17137 89
all 17138
imp 17139 89
imp 108 6731
imp 17140 17141
all 17142
spec 125 17 2905
spec 17143 6625 17144
spec 17136 5 17145
+ 17 248
= 17147 6625
spec 17123 248 2905
= 113 6617
spec 15 17 2905
spec 17150 248 17151
mp 17148 17149 17152
intro 17153
mp 17125 17146 17154
mp 17121 17155 2905
mp 117 17117 17156
= 7158 354
imp 17158 89
all 17159
imp 17160 89
+ 359 389
= 17 17162
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 17161 17167
imp 17168 89
imp 16200 286
imp 345 17170
all 17171
all 17172
imp 17173 89
imp 17169 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
spec 17180 1 2905
imp 957 17019
imp 1382 17184
all 17185
all 17186
imp 17187 89
imp 17005 17188
imp 17189 89
spec 16987 17 2905
mp 17005 2905 2905
= 248 16109
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 16107 17197
imp 17198 89
= 127 16109
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 16107 17204
imp 17205 89
imp 17199 17206
imp 7727 17207
= 248 918
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
imp 916 17213
imp 17214 89
imp 17090 17215
imp 345 17216
all 17217
spec 17218 5 2905
spec 17208 1 17219
mp 1382 17220 2905
* 387 341
s 17222
= 7 17223
imp 17224 89
all 17225
imp 17226 89
* 1 17223
+ 17228 5
= 267 17229
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
imp 17227 17234
imp 17235 89
imp 17236 17199
imp 7727 17237
imp 16200 17090
imp 345 17239
all 17240
spec 17241 5 2905
spec 17238 1 17242
mp 1382 17243 2905
mp 957 17244 2905
mp 17012 17221 17245
intro 17246
intro 17247
gen 17248
gen 17249
mp 17187 17192 17250
intro 17251
mp 17190 17191 17252
intro 17253
mp 16989 17183 17254
intro 17255
intro 17256
mp 17023 2905 2905
intro 17258
intro 17259
mp 17025 2905 17260
intro 17261
dne 17262
mp 17023 17257 17263
intro 17264
intro 17192
intro 17266
mp 17025 2905 17267
intro 17268
dne 17269
mp 17005 17265 17270
intro 17271
mp 17026 17272 2905
mp 17182 2905 17273
intro 17274
gen 17275
mp 17028 17157 17276
intro 17277
dne 17278
mp 16992 2905 17279
intro 17280
gen 17281
mp 16901 16979 17282
intro 17283
dne 17284
intro 17285
mp 16858 2905 2905
intro 17287
intro 17288
mp 16860 2905 17289
intro 17290
dne 17291
mp 16858 17286 17292
intro 17293
mp 16853 2905 2905
intro 17295
intro 17296
mp 16860 2905 17297
intro 17298
dne 17299
mp 16853 17294 17300
intro 17301
mp 16861 2905 2905
intro 17303
intro 17304
mp 16863 2905 17305
intro 17306
dne 17307
mp 16861 17302 17308
intro 17309
mp 483 2905 2905
intro 17311
intro 17312
mp 16863 2905 17313
intro 17314
dne 17315
mp 483 17310 17316
intro 17317
mp 16864 17318 2905
mp 16895 2905 17319
intro 17320
gen 17321
mp 16866 16882 17322
intro 17323
dne 17324
gen 17325
gen 17326
gen 17327
gen 17328
mp 942 16850 17329
intro 17330
= 169 127
imp 17332 89
all 17333
imp 17334 89
imp 925 17019
imp 17335 17336
all 17337
all 17338
imp 17339 89
all 17340
imp 17341 89
imp 518 17342
all 17343
spec 17343 5 2905
spec 92 5 2905
mp 9037 17345 17346
intro 17347
= 169 349
imp 17349 89
all 17350
imp 17351 89
imp 17352 17336
all 17353
all 17354
imp 17355 89
all 17356
imp 17357 89
imp 656 17358
imp 17343 17359
all 17360
imp 454 879
all 17362
all 17363
imp 17364 89
all 17365
imp 17366 89
imp 15285 17367
ind 17343
= 0 279
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 277 17374
imp 17375 89
imp 15844 17376
imp 454 17377
all 17378
all 17379
spec 17365 0 2905
spec 181 5 2905
imp 97 14877
imp 15318 17383
spec 14882 0 14883
spec 17384 5 17385
mp 454 17386 2905
spec 97 5 2905
mp 15285 17387 17388
mp 9032 17382 17389
intro 17390
dne 17391
intro 17392
intro 17393
gen 17394
gen 17395
mp 17380 17381 17396
intro 17397
intro 17398
mp 17368 17369 17399
mp 518 2905 2905
= 169 310
imp 17402 89
all 17403
imp 17404 89
imp 957 766
imp 17405 17406
all 17407
all 17408
imp 17409 89
all 17410
imp 17411 89
imp 16116 89
all 17413
imp 925 89
all 17415
imp 17416 89
= 341 279
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
imp 277 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
all 17427
spec 573 248 2905
spec 17428 127 17429
spec 17417 5 17430
imp 16177 17097
imp 1001 17432
all 17433
all 17434
imp 17435 89
all 17436
imp 17437 89
* 349 248
s 17439
= 169 17440
imp 17441 89
all 17442
imp 17443 89
* 1 17440
+ 17445 17
= 5 17446
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 17444 17451
imp 17452 89
imp 17215 17097
imp 910 17454
all 17455
all 17456
imp 17457 89
imp 17453 17458
imp 17459 89
imp 17460 89
all 17461
= 470 248
imp 17463 89
all 17464
imp 17465 89
= 59 389
imp 17467 89
all 17468
imp 17469 89
imp 7977 17470
imp 483 17471
all 17472
* 310 389
s 17474
= 169 17475
imp 17476 89
all 17477
imp 17478 89
* 1 17475
+ 17480 17
= 5 17481
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
imp 17479 17486
imp 17487 89
= 389 950
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 948 17493
imp 17494 89
= 112 950
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
imp 948 17500
imp 17501 89
imp 17495 17502
imp 1382 17503
all 17504
all 17505
imp 17506 89
imp 17488 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 7977 17512
imp 17473 17513
imp 17466 17514
= 470 389
imp 17516 89
all 17517
imp 17518 89
= 59 351
imp 17520 89
all 17521
imp 17522 89
imp 518 17523
imp 483 17524
all 17525
= 5 16685
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
imp 16684 17531
imp 17532 89
= 351 16170
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
imp 16168 17538
imp 17539 89
= 112 16170
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
imp 16168 17545
imp 17546 89
imp 17540 17547
imp 744 17548
all 17549
all 17550
imp 17551 89
imp 17533 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
imp 17035 17557
imp 17526 17558
imp 17519 17559
all 17560
= 312 752
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 750 17566
imp 17567 89
imp 17568 766
imp 744 17569
all 17570
all 17571
imp 17572 89
imp 740 17573
imp 17574 89
imp 17575 89
all 17576
imp 17577 89
imp 518 17578
imp 733 17579
imp 726 17580
all 17581
all 17582
spec 782 5 2905
spec 17583 112 17584
spec 17561 17 17585
spec 17515 1 17586
mp 597 17587 2905
= 8 351
imp 17589 89
all 17590
imp 17591 89
imp 17592 17470
imp 483 17593
spec 17594 1 2905
mp 483 17595 2905
imp 6731 108
imp 7064 17597
spec 125 1 2905
spec 124 112 17599
spec 17598 248 17600
mp 601 17601 2905
mp 7422 17602 2905
mp 17035 17596 17603
intro 17604
intro 17605
gen 17606
mp 608 17588 17607
= 8311 127
imp 17609 89
all 17610
imp 17611 89
imp 14873 108
imp 2942 17613
spec 124 389 17599
spec 17614 112 17615
* 349 351
s 17617
= 7 17618
imp 17619 89
all 17620
imp 17621 89
* 1 17618
+ 17623 5
= 312 17624
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 17622 17629
imp 17630 89
= 8 312
imp 17632 89
all 17633
imp 17634 89
imp 17631 17635
= 8 341
imp 17637 89
all 17638
imp 17639 89
imp 957 17640
all 17641
= 8 267
imp 17643 89
all 17644
imp 17645 89
imp 16673 17646
all 17647
all 17648
spec 787 389 2905
spec 17649 248 17650
spec 17642 17 17651
spec 17636 1 17652
mp 16116 17653 2905
mp 17592 17616 17654
mp 17612 17655 2905
mp 601 17608 17656
imp 16200 17502
imp 10334 17658
all 17659
all 17660
imp 17661 89
all 17662
imp 17663 89
spec 17662 1 2905
= 5 248
imp 17666 89
= 388 351
imp 17668 89
all 17669
imp 17670 89
= 389 16786
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 16785 17676
imp 17677 89
= 127 16786
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
imp 16785 17683
imp 17684 89
imp 17678 17685
imp 17671 17686
= 248 16170
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
imp 16168 17692
imp 17693 89
imp 17540 17694
imp 383 17695
all 17696
spec 17697 5 2905
spec 17687 1 17698
mp 910 17699 2905
* 387 267
s 17701
= 7 17702
imp 17703 89
all 17704
imp 17705 89
* 1 17702
+ 17707 5
= 1045 17708
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 17706 17713
imp 17714 89
imp 17715 17678
imp 17671 17716
imp 16224 17540
imp 383 17718
all 17719
spec 17720 5 2905
spec 17717 1 17721
mp 910 17722 2905
mp 16177 17723 2905
mp 17215 17700 17724
intro 17725
spec 16316 248 16317
spec 16323 248 16324
mp 1001 17728 2905
mp 2891 17727 17729
mp 17667 17730 2905
mp 910 17726 17731
mp 17097 2905 17732
intro 17733
* 6 312
s 17735
= 169 17736
imp 17737 89
all 17738
imp 17739 89
* 1 17736
+ 17741 17
= 127 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 17740 17747
imp 17748 89
subst 5394 5 248 2905 6009
* 390 341
s 17751
= 7 17752
imp 17753 89
all 17754
imp 17755 89
* 1 17752
+ 17757 5
= 267 17758
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 17756 17763
imp 17764 89
* 352 312
s 17766
= 7 17767
imp 17768 89
all 17769
imp 17770 89
* 1 17767
+ 17772 5
= 127 17773
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
imp 17771 17778
imp 17779 89
= 350 17752
imp 17781 89
all 17782
imp 17783 89
+ 17757 127
= 267 17785
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
imp 17784 17790
imp 17791 89
* 352 267
s 17793
= 311 17794
imp 17795 89
all 17796
imp 17797 89
* 1 17794
+ 17799 248
= 1045 17800
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
imp 17798 17805
imp 17806 89
= 7 17794
imp 17808 89
all 17809
imp 17810 89
+ 17799 5
= 1045 17812
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 17811 17817
imp 17818 89
imp 17819 9484
imp 17807 17820
* 313 1045
s 17822
= 169 17823
imp 17824 89
all 17825
imp 17826 89
* 1 17823
+ 17828 17
= 1166 17829
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 17827 17834
imp 17835 89
= 7 17823
imp 17837 89
all 17838
imp 17839 89
+ 17828 5
= 1166 17841
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
imp 17840 17846
imp 17847 89
imp 17848 104
imp 17836 17849
all 17850
* 387 1166
s 17852
= 169 17853
imp 17854 89
all 17855
imp 17856 89
* 1 17853
+ 17858 17
= 1129 17859
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 17857 17864
imp 17865 89
= 7 17853
imp 17867 89
all 17868
imp 17869 89
+ 17858 5
= 1129 17871
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
imp 17870 17876
imp 17877 89
imp 17878 104
imp 17866 17879
all 17880
all 17881
= 1158 695
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 693 17887
imp 17888 89
= 1158 845
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
imp 844 17894
imp 17895 89
imp 17896 104
imp 17889 17897
all 17898
all 17899
all 17900
spec 858 341 2905
spec 17901 312 17902
spec 17882 248 17903
spec 17851 112 17904
spec 17821 1 17905
mp 17792 17906 2905
mp 17765 17907 2905
subst 17780 112 1 17908 2905
intro 17909
* 6 267
s 17911
= 169 17912
imp 17913 89
all 17914
imp 17915 89
* 1 17912
+ 17917 17
= 1045 17918
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
imp 17916 17923
imp 17924 89
subst 3293 248 5 17750 5390
subst 17925 5 248 17926 2905
mp 17765 17910 17927
subst 17749 248 5 17750 17928
mp 17097 2905 17929
intro 17930
mp 17667 17734 17931
intro 17932
dne 17933
intro 17934
intro 17935
gen 17936
gen 17937
mp 17435 17665 17938
intro 17939
intro 17940
mp 17457 2905 2905
intro 17942
intro 17943
mp 17459 2905 17944
intro 17945
dne 17946
mp 17457 17941 17947
intro 17948
mp 17453 2905 2905
intro 17950
intro 17951
mp 17459 2905 17952
intro 17953
dne 17954
mp 17453 17949 17955
intro 17956
mp 17460 17957 2905
mp 17664 2905 17958
intro 17959
gen 17960
mp 17462 17657 17961
intro 17962
dne 17963
mp 17438 2905 17964
intro 17965
gen 17966
mp 17414 17431 17967
intro 17968
dne 17969
mp 17412 2905 17970
intro 17971
gen 17972
mp 17341 17401 17973
intro 17974
dne 17975
intro 17976
= 25 168
imp 17978 89
all 17979
imp 17980 89
imp 186 108
imp 17981 17982
spec 124 193 17599
spec 17983 17 17984
spec 102 1 2905
mp 102 17985 17986
mp 656 17987 2905
mp 518 17977 17988
intro 17989
intro 17990
gen 17991
mp 17361 17400 17992
mp 17344 17348 17993
intro 17994
intro 17995
intro 17996
gen 17997
gen 17998
gen 17999
gen 18000
mp 892 17331 18001
intro 18002
+ 703 5
= 18004 248
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
imp 844 18009
imp 18010 89
+ 703 17
= 18012 248
imp 18013 89
all 18014
imp 18015 89
imp 18016 89
imp 693 18017
imp 18018 89
= 388 17440
imp 18020 89
all 18021
imp 18022 89
* 17440 1
+ 18024 112
= 18025 389
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 18023 18030
imp 18031 89
= 7 17440
imp 18033 89
all 18034
imp 18035 89
+ 18024 5
= 18037 389
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 18036 18042
imp 18043 89
imp 18044 2359
imp 18032 18045
* 17475 1
+ 18047 17
= 18048 351
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
imp 17479 18053
imp 18054 89
= 7 17475
imp 18056 89
all 18057
imp 18058 89
+ 18047 5
= 18060 351
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 18059 18065
imp 18066 89
imp 18067 104
imp 18055 18068
all 18069
= 815 312
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 814 18075
imp 18076 89
= 542 312
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
imp 540 18082
imp 18083 89
imp 18084 104
imp 18077 18085
all 18086
all 18087
spec 834 127 2905
spec 18088 272 18089
spec 18070 5 18090
spec 18046 1 18091
+ 17445 5
= 389 18093
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
imp 18036 18098
imp 18099 89
imp 18100 18044
* 746 1
+ 18102 5
= 18103 351
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
imp 750 18108
imp 18109 89
imp 759 18110
all 18111
= 312 279
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 277 18117
imp 18118 89
= 556 312
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
imp 277 18124
imp 18125 89
imp 18119 18126
all 18127
all 18128
spec 839 127 2905
spec 18129 112 18130
spec 18112 17 18131
spec 18101 5 18132
mp 702 18133 2905
mp 18019 18092 18134
spec 18101 1 18132
mp 852 18136 2905
mp 18011 18135 18137
intro 18138
intro 18139
gen 18140
gen 18141
gen 18142
gen 18143
gen 18144
mp 859 18003 18145
intro 18146
mp 277 2905 2905
intro 18148
intro 18149
mp 285 2905 18150
intro 18151
dne 18152
mp 277 2905 18153
mp 283 2905 2905
intro 18155
intro 18156
mp 285 2905 18157
intro 18158
dne 18159
spec 18014 1 2905
* 661 5
+ 18162 17
= 18163 1
subst 14235 127 279 2905 14369
= 18163 42
= 703 694
spec 66 273 2905
spec 18167 1 18168
refl 556
law 18170
subst 18166 555 278 18169 18171
subst 18164 279 127 18165 18172
mp 557 18161 18173
intro 18174
mp 18016 2905 18175
intro 18176
gen 18177
mp 282 18160 18178
intro 18179
dne 18180
mp 560 18154 18181
intro 18182
intro 18183
gen 18184
gen 18185
gen 18186
gen 18187
mp 840 18147 18188
intro 18189
imp 801 89
all 18191
+ 796 17
= 797 18193
= 6630 6617
imp 18195 3005
spec 14353 17 14354
spec 18196 796 18197
+ 11549 127
= 18199 1
+ 10522 112
+ 11549 112
= 18201 18202
imp 518 2359
imp 121 18204
spec 214 5 2905
spec 18205 1 18206
= 388 310
imp 18208 89
all 18209
imp 18210 89
+ 1386 112
= 18212 389
+ 10522 127
= 18214 389
imp 18215 204
imp 18213 18216
imp 7487 18217
+ 391 127
= 18219 351
+ 11951 248
= 18221 351
imp 18222 204
imp 18220 18223
imp 7624 18224
all 18225
= 7158 313
imp 18227 89
all 18228
imp 18229 89
+ 353 248
= 18231 312
+ 11791 17
= 18233 312
imp 18234 204
imp 18232 18235
imp 18230 18236
all 18237
all 18238
+ 314 112
= 18240 341
* 313 1
+ 18242 17
= 18243 341
imp 18244 204
imp 18241 18245
imp 8526 18246
all 18247
all 18248
all 18249
= 797 267
= 800 267
imp 18252 204
imp 18251 18253
imp 795 18254
all 18255
all 18256
all 18257
all 18258
spec 809 248 2905
spec 18259 127 18260
spec 18250 17 18261
spec 18239 112 18262
spec 18226 1 18263
spec 18218 5 18264
mp 18211 18265 2905
mp 801 18266 2905
mp 798 18267 2905
mp 108 18207 18268
= 18199 389
= 18201 389
imp 18271 518
imp 18270 18272
imp 8145 18273
+ 391 248
= 18275 351
+ 11951 127
= 18277 351
imp 18278 204
imp 18276 18279
imp 8274 18280
all 18281
+ 353 389
= 18283 312
imp 18284 18235
imp 8433 18285
all 18286
all 18287
spec 18250 112 18261
spec 18288 17 18289
spec 18282 5 18290
spec 18274 1 18291
mp 795 18292 2905
mp 798 18293 2905
mp 801 18294 2905
mp 204 18269 18295
subst 5394 5 1 18296 6009
subst 5393 1 5 18297 6012
refl 18193
law 18299
subst 18203 5 1 18298 18300
= 1 18212
refl 800
law 18303
subst 18302 800 248 2905 18304
subst 6627 800 18193 18301 18305
subst 18200 248 18193 18306 2905
mp 18194 18198 18307
mp 2908 2905 18308
intro 18309
gen 18310
mp 18192 2905 18311
intro 18312
dne 18313
mp 37 2905 18314
intro 18315
gen 18316
mp 818 2905 18317
intro 18318
dne 18319
intro 18320
mp 826 2905 2905
intro 18322
intro 18323
mp 828 2905 18324
intro 18325
dne 18326
mp 826 18321 18327
intro 18328
mp 540 2905 2905
intro 18330
intro 18331
mp 828 2905 18332
intro 18333
dne 18334
mp 540 18329 18335
intro 18336
mp 829 18337 2905
intro 18338
mp 819 2905 2905
intro 18340
intro 18341
mp 821 2905 18342
intro 18343
dne 18344
mp 819 18339 18345
intro 18346
mp 814 2905 2905
intro 18348
intro 18349
mp 821 2905 18350
intro 18351
dne 18352
mp 814 18347 18353
intro 18354
mp 822 18355 2905
intro 18356
intro 18357
gen 18358
gen 18359
gen 18360
gen 18361
mp 835 18190 18362
intro 18363
s 18199
+ 18365 1
= 18366 18199
imp 18367 89
all 18368
imp 18369 89
spec 181 797 2905
+ 18212 1
= 18372 18199
imp 18373 89
all 18374
imp 18375 89
= 18366 18212
imp 18377 89
all 18378
imp 18379 89
+ 11552 248
s 18381
+ 18382 1
+ 11548 127
= 18383 18384
imp 18385 89
all 18386
imp 18387 89
+ 18384 1
= 18389 5
imp 18390 89
all 18391
imp 18392 89
= 18383 5
imp 18394 89
all 18395
imp 18396 89
imp 18393 18397
imp 18388 18398
* 352 127
+ 18400 389
s 18401
+ 18402 1
= 18403 17
imp 18404 89
all 18405
imp 18406 89
= 18403 5
imp 18408 89
all 18409
imp 18410 89
imp 108 18411
imp 18407 18412
all 18413
s 797
spec 125 18415 2905
spec 18414 800 18416
spec 18399 797 18417
+ 11549 310
+ 18419 1
= 18420 18212
imp 18421 89
all 18422
imp 18423 89
= 18366 18419
imp 18425 89
all 18426
imp 18427 89
+ 11552 390
= 18383 18429
imp 18430 89
all 18431
imp 18432 89
+ 18429 1
= 18434 5
imp 18435 89
all 18436
imp 18437 89
imp 18438 18397
imp 18433 18439
+ 796 349
spec 18414 18441 18416
spec 18440 800 18442
+ 11549 349
+ 18444 1
= 18445 18419
imp 18446 89
all 18447
imp 18448 89
= 18366 18444
imp 18450 89
all 18451
imp 18452 89
+ 11552 310
= 18383 18454
imp 18455 89
all 18456
imp 18457 89
+ 18454 1
= 18459 5
imp 18460 89
all 18461
imp 18462 89
imp 18463 18397
imp 18458 18464
+ 796 387
spec 18414 18466 18416
spec 18465 18441 18467
= 18415 18466
= 18365 1
imp 18470 18397
spec 110 18415 2905
spec 18471 18466 18472
= 1 18444
addS 796 112
law 18475
refl 18466
law 18477
subst 18474 18466 18415 18476 18478
mp 18469 18473 18479
mp 18453 18468 18480
+ 11549 1
= 18482 11549
imp 18483 89
all 18484
imp 18485 89
+ 11552 1
= 18487 11552
imp 18488 89
all 18489
imp 18490 89
+ 11552 5
= 18459 18492
imp 18493 89
all 18494
imp 18495 89
imp 6727 18496
imp 18491 18497
+ 18400 1
= 18499 18400
imp 18500 89
all 18501
imp 18502 89
+ 18400 17
+ 18504 1
+ 18400 5
= 18505 18506
imp 18507 89
all 18508
imp 18509 89
imp 108 18510
imp 18503 18511
all 18512
+ 16488 1
= 18514 112
imp 18515 89
all 18516
imp 18517 89
+ 16488 17
+ 18519 1
= 18520 135
imp 18521 89
all 18522
imp 18523 89
imp 108 18524
imp 18518 18525
all 18526
all 18527
spec 144 796 2905
spec 18528 796 18529
spec 18513 387 18530
spec 18498 349 18531
spec 92 796 2905
mp 18486 18532 18533
mp 795 18534 2905
mp 18449 18481 18535
mp 18428 18443 18536
+ 1386 1
= 18538 18212
imp 18539 89
all 18540
imp 18541 89
= 18420 1386
imp 18543 89
all 18544
imp 18545 89
= 18434 11548
imp 18547 89
all 18548
imp 18549 89
+ 11548 1
= 18551 5
imp 18552 89
all 18553
imp 18554 89
imp 18555 18438
imp 18550 18556
+ 18400 352
+ 18558 1
= 18559 17
imp 18560 89
all 18561
imp 18562 89
= 18559 5
imp 18564 89
all 18565
imp 18566 89
imp 108 18567
imp 18563 18568
all 18569
spec 125 18441 2905
spec 18570 799 18571
spec 18557 800 18572
* 310 168
+ 18574 1
= 18575 1386
imp 18576 89
all 18577
imp 18578 89
= 18420 18574
imp 18580 89
all 18581
imp 18582 89
* 390 387
= 18434 18584
imp 18585 89
all 18586
imp 18587 89
+ 18584 1
= 18589 5
imp 18590 89
all 18591
imp 18592 89
imp 18593 18438
imp 18588 18594
* 349 6
spec 18570 18596 18571
spec 18595 799 18597
= 18441 18596
= 18419 1
imp 18600 18438
spec 110 18441 2905
spec 18601 18596 18602
= 1 18574
mulS 349 5
law 18605
refl 18596
law 18607
subst 18604 18596 18441 18606 18608
mp 18599 18603 18609
mp 18583 18598 18610
= 18589 391
imp 18612 89
all 18613
imp 18614 89
imp 14877 18615
imp 15040 18616
= 1107 352
imp 18618 89
all 18619
imp 18620 89
+ 10525 1
= 18622 353
imp 18623 89
all 18624
imp 18625 89
imp 108 18626
imp 18621 18627
all 18628
* 313 17
+ 18630 1
= 18631 148
imp 18632 89
all 18633
imp 18634 89
imp 108 18635
imp 7691 18636
all 18637
all 18638
spec 157 349 2905
spec 18639 349 18640
spec 18629 6 18641
spec 18617 1 18642
mp 15036 18643 15074
mp 186 18644 2905
mp 18579 18611 18645
mp 18546 18573 18646
= 800 800
spec 18540 17 2905
mp 18648 18649 18304
intro 18650
mp 18542 18647 18651
mp 18424 18537 18652
mp 18380 18418 18653
= 800 797
= 18212 1
imp 18656 18393
spec 110 800 2905
spec 18657 797 18658
= 1 18199
refl 797
law 18661
subst 18660 797 248 2905 18662
subst 18656 248 797 18663 2905
mp 18655 18659 18664
mp 18376 18654 18665
mp 18370 18371 18666
intro 18667
mp 186 18668 15272
intro 18669
dne 18670
intro 18671
intro 18672
intro 18673
gen 18674
gen 18675
gen 18676
gen 18677
gen 18678
gen 18679
mp 810 18364 18680
intro 18681
imp 5393 89
spec 210 1 2905
spec 209 5 18684
imp 526 518
spec 206 5 2905
spec 18686 1 18687
mp 200 18688 2905
mp 204 18685 18689
imp 2359 121
spec 110 5 2905
spec 18691 1 18692
subst 5393 1 5 2905 6012
mp 104 18693 18694
mp 108 2905 18695
intro 18696
mp 18683 18690 18697
intro 18698
gen 18699
gen 18700
mp 791 18682 18701
intro 18702
+ 5 278
= 18704 127
spec 7062 278 2905
* 5 661
+ 17 18707
= 18708 1
= 25 42
spec 15 5 2905
spec 18710 278 18711
subst 18709 279 127 18165 18712
mp 18705 18706 18713
intro 18714
mp 7064 2905 18715
intro 18716
gen 18717
mp 282 18160 18718
intro 18719
dne 18720
intro 18721
gen 18722
gen 18723
gen 18724
gen 18725
mp 788 18703 18726
intro 18727
* 6 248
s 18729
* 18730 1
* 17440 17
s 18732
= 18731 18733
imp 18734 89
all 18735
imp 18736 89
imp 5233 18737
all 18738
imp 18739 89
all 18740
imp 204 605
imp 483 18742
all 18743
* 6 389
s 18745
* 18746 1
* 16103 17
s 18748
= 18747 18749
imp 18750 89
all 18751
imp 18752 89
imp 656 18753
all 18754
imp 18755 89
all 18756
imp 18757 89
imp 18744 18758
imp 597 18759
spec 675 17 2905
spec 18760 5 18761
mp 726 18762 2905
mp 733 18763 2905
+ 17445 112
= 5 18765
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
imp 18023 18770
imp 18771 89
imp 925 17097
imp 910 18773
all 18774
all 18775
imp 18776 89
imp 18772 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
s 18162
* 660 248
+ 18784 17
* 18783 18785
+ 248 18786
= 18787 695
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
imp 693 18792
imp 18793 89
* 17475 112
s 18795
* 17474 351
+ 18797 127
* 18796 18798
+ 351 18799
= 18800 752
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
imp 750 18805
imp 18806 89
imp 759 18807
imp 744 18808
all 18809
all 18810
imp 18811 89
imp 18794 18812
imp 18813 89
s 555
* 272 127
+ 18816 5
* 18815 18817
+ 127 18818
spec 18780 18819 2905
= 25 660
imp 18821 89
all 18822
imp 18823 89
imp 121 16322
spec 175 5 2905
spec 18825 272 18826
= 128 660
imp 18828 89
all 18829
imp 18830 89
imp 6731 121
imp 7391 18832
= 128 17
imp 18834 89
all 18835
imp 18836 89
imp 108 863
imp 18837 18838
all 18839
spec 125 5 2905
spec 18840 112 18841
spec 18833 272 18842
mp 7031 18843 2905
+ 16007 1
= 18845 660
imp 18846 89
all 18847
imp 18848 89
= 128 16007
imp 18850 89
all 18851
imp 18852 89
* 51 248
= 2877 18854
imp 18855 89
all 18856
imp 18857 89
+ 18854 1
= 18859 5
imp 18860 89
all 18861
imp 18862 89
imp 18863 6731
imp 18858 18864
spec 6740 11577 6741
spec 18865 272 18866
= 112 11577
imp 9484 6731
spec 110 112 2905
spec 18869 11577 18870
= 1 16007
spec 56 112 2905
refl 11577
law 18874
subst 18872 11577 112 18873 18875
mp 18868 18871 18876
mp 18853 18867 18877
= 18859 796
imp 18879 89
all 18880
imp 18881 89
imp 6731 18882
imp 10384 18883
= 470 310
imp 18885 89
all 18886
imp 18887 89
+ 11574 1
= 18889 1386
imp 18890 89
all 18891
imp 18892 89
imp 108 18893
imp 18888 18894
all 18895
= 18889 148
imp 18897 89
all 18898
imp 18899 89
imp 108 18900
imp 726 18901
all 18902
all 18903
spec 157 51 2905
spec 18904 168 18905
spec 18896 112 18906
spec 18884 112 18907
mp 10380 18908 10393
spec 92 112 2905
mp 8659 18909 18910
mp 18849 18878 18911
mp 18831 18844 18912
mp 18824 18827 18913
mp 693 2905 18914
* 1 18817
+ 18916 127
* 18917 273
+ 18918 5
= 18819 18919
spec 18789 18917 2905
s 703
* 18922 18785
+ 248 18923
* 1 18785
+ 18925 248
* 18926 661
+ 18927 17
= 18924 18928
s 18024
* 17439 389
+ 18931 5
* 18930 18932
+ 389 18933
* 1 18932
+ 18935 389
* 18936 17440
+ 18937 5
= 18934 18938
all 18939
s 18047
* 17474 17
+ 18942 5
* 18941 18943
+ 17 18944
* 1 18943
+ 18946 17
* 18947 17475
+ 18948 5
= 18945 18949
all 18950
all 18951
spec 688 272 2905
spec 18952 127 18953
spec 18940 5 18954
spec 18929 1 18955
mp 18920 18921 18956
intro 18957
mp 18791 18915 18958
intro 18959
mp 18794 2905 18960
= 18102 18799
imp 18962 89
all 18963
imp 18964 89
* 16648 1
= 18966 5
imp 18967 89
all 18968
imp 18969 89
+ 312 5
= 18971 16685
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
imp 16684 18976
imp 18977 89
imp 18970 18978
imp 16692 18979
+ 18931 112
* 18733 18981
= 169 16694
imp 18983 89
all 18984
imp 18985 89
+ 16699 17
= 341 18987
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
imp 18986 18992
imp 18993 89
* 16694 1
= 18995 5
imp 18996 89
all 18997
imp 18998 89
= 4781 18987
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
imp 18986 19004
imp 19005 89
imp 18999 19006
imp 18994 19007
all 19008
= 169 17223
imp 19010 89
all 19011
imp 19012 89
+ 17228 17
= 267 19014
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
imp 19013 19019
imp 19020 89
* 17223 1
= 19022 5
imp 19023 89
all 19024
imp 19025 89
+ 267 5
= 19027 19014
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
imp 19013 19032
imp 19033 89
imp 19026 19034
imp 19021 19035
all 19036
all 19037
= 1045 695
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
imp 693 19043
imp 19044 89
+ 1045 5
= 19046 695
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 693 19051
imp 19052 89
imp 707 19053
imp 19045 19054
all 19055
all 19056
all 19057
spec 721 389 2905
spec 19058 248 19059
spec 19038 5 19060
spec 19009 1 19061
spec 18980 18982 19062
mp 759 19063 2905
= 18102 18796
imp 19065 89
all 19066
imp 19067 89
* 390 351
s 19069
* 19070 127
s 19071
= 18966 19072
imp 19073 89
all 19074
imp 19075 89
* 19072 5
= 18966 19077
imp 19078 89
all 19079
imp 19080 89
imp 19076 19081
= 18995 17
imp 19083 89
all 19084
imp 19085 89
= 18995 69
imp 19087 89
all 19088
imp 19089 89
imp 19086 19090
all 19091
spec 503 18730 2905
spec 19092 18733 19093
spec 19082 18981 19094
* 6 351
s 19096
* 19097 1
= 19098 19072
imp 19099 89
all 19100
imp 19101 89
imp 2487 19102
spec 19103 5 2905
mp 744 19104 2905
mp 19068 19095 19105
mp 18965 19064 19106
intro 19107
intro 19108
gen 19109
gen 19110
mp 18811 18961 19111
intro 19112
mp 18814 18820 19113
intro 19114
mp 18782 2905 19115
intro 19116
gen 19117
mp 18741 18764 19118
intro 19119
dne 19120
intro 19121
intro 19122
intro 19123
gen 19124
gen 19125
gen 19126
gen 19127
mp 783 18728 19128
intro 19129
mp 693 2905 2905
intro 19131
intro 19132
mp 701 2905 19133
intro 19134
dne 19135
mp 693 2905 19136
mp 699 2905 2905
intro 19138
intro 19139
mp 701 2905 19140
intro 19141
dne 19142
+ 389 17
= 19144 18765
imp 19145 89
all 19146
imp 19147 89
= 18024 17
imp 19149 89
all 19150
+ 17480 127
= 1477 19152
imp 19153 89
all 19154
imp 19155 89
* 8 17440
+ 19157 112
= 19144 19158
spec 19154 8 2905
* 18 17475
+ 19161 127
= 6617 19162
* 5 17440
+ 19164 112
subst 14062 389 19165 2905 14170
* 17 17475
+ 19167 127
+ 19168 1
= 19169 19162
* 17475 5
= 1 19171
refl 18024
law 19173
subst 19172 18024 17 2905 19174
subst 7983 17 18024 19175 7985
+ 19168 19171
= 19177 1
* 1 12220
+ 9510 112
+ 12221 19180
+ 5 19181
+ 12748 19182
+ 19179 19183
+ 1 19184
= 1 19162
= 19162 1
+ 12221 9510
+ 5 19188
+ 12748 19189
+ 19179 19190
+ 1 19191
+ 19192 112
+ 12241 9512
+ 17 19194
+ 10209 19195
+ 13455 19196
+ 5 19197
+ 19198 127
= 19199 1
+ 19191 112
+ 1 19201
+ 19197 127
+ 5 19203
= 19204 8
= 19203 1
+ 19190 112
+ 19179 19207
+ 19196 127
+ 13455 19209
+ 13455 1
= 19210 19211
= 19209 1
+ 19189 112
+ 12748 19214
+ 19195 127
+ 10209 19216
+ 10209 1
= 19217 19218
= 19216 1
+ 19188 112
+ 5 19221
+ 19194 127
+ 17 19223
= 19224 25
+ 19194 1
+ 9512 1
+ 12241 19227
= 19226 19228
+ 12378 5
+ 19230 1
+ 12378 8
= 19231 19232
all 19233
spec 23 12221 2905
spec 19234 9510 19235
spec 19229 112 19236
refl 19222
law 19238
subst 19225 19221 19181 19237 19239
+ 19195 1
+ 17 19226
= 19241 19242
+ 112 8
= 159 19244
all 19245
spec 23 5 2905
spec 19246 19188 19247
spec 19243 112 19248
subst 19220 19222 19182 19240 19249
refl 19215
law 19251
subst 19219 19214 19182 19250 19252
+ 19196 1
+ 10209 19241
= 19254 19255
+ 10211 5
+ 19257 1
+ 10211 8
= 19258 19259
all 19260
spec 23 12748 2905
spec 19261 19189 19262
spec 19256 112 19263
subst 19213 19215 19183 19253 19264
refl 19208
law 19266
subst 19212 19207 19183 19265 19267
+ 19197 1
+ 13455 19254
= 19269 19270
+ 13462 5
+ 19272 1
+ 13462 8
= 19273 19274
all 19275
spec 23 19179 2905
spec 19276 19190 19277
spec 19271 112 19278
subst 19206 19208 19184 19268 19279
refl 19202
law 19281
subst 19205 19201 19184 19280 19282
+ 19198 1
+ 5 19269
= 19284 19285
spec 23 1 2905
spec 22 19191 19287
spec 19286 112 19288
subst 19200 19202 19185 19283 19289
= 19162 6630
= 19161 1
+ 12220 248
+ 51 19293
* 13 19294
+ 5 17
+ 12212 389
+ 51 19297
* 19296 19298
= 19299 1
+ 19179 12748
+ 1 19301
+ 19302 19189
+ 13455 10209
+ 5 19304
+ 19305 19195
= 19306 1
+ 19301 19189
+ 1 19308
+ 19304 19195
+ 5 19310
= 19311 8
+ 19304 1
+ 13455 19218
= 19313 19314
spec 19276 12748 19277
spec 19315 19189 19316
refl 19309
law 19318
subst 19312 19308 19191 19317 19319
+ 19305 1
+ 5 19313
= 19321 19322
spec 22 19301 19287
spec 19323 19189 19324
subst 19307 19309 19192 19320 19325
* 1 19294
* 5 19294
+ 19327 19328
* 5 19298
* 17 19298
+ 19330 19331
= 19332 1
+ 19302 19328
+ 19305 19331
= 19335 19321
= 19331 1
* 5 19293
+ 9327 19338
* 17 51
* 17 19297
+ 19340 19341
= 19342 1
+ 5 19338
+ 17 19341
= 19345 25
+ 12212 1
* 17 19347
+ 12241 70
= 19348 19349
spec 13403 12220 13404
spec 19350 248 19351
refl 19344
law 19353
subst 19346 19338 19188 19352 19354
+ 1 19341
= 19342 19356
spec 53 5 2905
refl 19339
law 19359
subst 19357 9327 5 19358 19360
subst 19343 19344 19189 19355 19361
* 17 470
+ 19340 70
= 19363 19364
spec 13403 51 13404
spec 19365 19293 19366
subst 19337 19339 19189 19362 19367
refl 19334
law 19369
subst 19336 19328 19189 19368 19370
+ 1 19331
= 19332 19372
= 19330 1
* 1 19293
+ 52 19375
* 5 19297
+ 9327 19377
= 19378 1
+ 1 19375
+ 5 19377
= 19381 8
* 5 19347
+ 13455 59
= 19383 19384
spec 74 1 2905
spec 73 12220 19386
spec 19385 248 19387
refl 19380
law 19389
subst 19382 19375 19301 19388 19390
+ 1 19377
= 19378 19392
refl 19376
law 19394
subst 19393 52 1 9330 19395
subst 19379 19380 19302 19391 19396
* 5 470
+ 9327 59
= 19398 19399
spec 73 51 19386
spec 19400 19293 19401
subst 19374 19376 19302 19397 19402
refl 19329
law 19404
subst 19373 19327 19302 19403 19405
subst 19333 19334 19303 19371 19406
* 19296 1
+ 59 70
= 19408 19409
spec 80 1 2905
spec 79 5 19411
spec 19410 19294 19412
subst 19300 19329 19303 19407 19413
subst 19300 19303 19192 19326 19414
* 13 17440
* 19296 17475
= 19417 19408
= 17475 1
+ 19293 51
+ 19297 51
= 19421 1
+ 12220 5259
+ 12212 470
+ 51 19347
= 19424 19425
+ 12243 8
+ 12243 1
+ 5 19428
= 19427 19429
all 19430
spec 34 12220 2905
spec 19431 51 19432
spec 19426 248 19433
+ 12220 5290
+ 12212 11254
= 19436 19347
refl 19435
law 19438
subst 19437 5290 5259 11381 19439
+ 19297 1
+ 12212 1114
= 19441 19442
+ 12243 5
+ 19444 1
= 19445 19427
all 19446
spec 23 12220 2905
spec 19447 248 19448
spec 19443 51 19449
subst 19422 19435 19423 19440 19450
subst 19422 19423 19294 19434 19451
s 19293
= 1 19421
+ 19293 0
s 19455
+ 19297 0
s 19457
= 19458 193
add0 19293
law 19460
refl 19456
law 19462
subst 19459 19455 19293 19461 19463
addS 19293 0
law 19465
subst 19422 19456 19453 19464 19466
refl 19420
law 19468
subst 19454 19420 19453 19467 19469
= 17475 193
= 17474 1
* 5257 248
* 5259 389
= 19474 1
+ 248 12220
spec 11379 12220 11380
+ 18854 12220
* 51 389
+ 19479 12212
+ 1 12212
= 19480 19481
spec 56 248 2905
refl 19478
law 19484
subst 19482 18854 248 19483 19485
= 13410 13412
spec 11638 127 11639
spec 19487 248 19488
subst 19475 19478 19476 19486 19489
subst 19475 19476 19293 19477 19490
= 17474 9503
refl 17439
law 19493
subst 19492 349 5257 5309 19494
subst 19472 19473 19293 19491 19495
refl 17440
law 19497
subst 19471 17439 19293 19496 19498
subst 19419 19453 19420 19470 19499
subst 19419 19420 19294 19452 19500
refl 19416
law 19502
subst 19418 17440 19294 19501 19503
= 19161 17480
spec 18710 1 18711
refl 19157
law 19507
subst 19505 8 13 19506 19508
subst 19292 19416 19295 19504 19509
subst 19292 19295 19192 19415 19510
refl 19158
law 19512
subst 19291 19157 19192 19511 19513
subst 19187 19193 19185 19290 19514
subst 19186 19158 19185 19515 19513
+ 19182 19302
+ 9512 127
+ 12241 19518
+ 17 19519
+ 19520 19305
= 19521 1
+ 12748 19181
+ 19179 19523
+ 1 19524
+ 5 19525
+ 10209 19519
+ 13455 19527
+ 5 19528
+ 17 19529
= 19530 1
+ 5 19524
+ 1 19532
+ 17 19528
+ 5 19534
= 19535 8
= 19534 1
+ 5 19523
+ 19179 19538
+ 17 19527
+ 13455 19540
= 19541 19211
+ 17 19218
+ 10209 25
= 19543 19544
+ 5 113
= 19244 19546
all 19547
spec 34 5 2905
spec 19548 12748 19549
spec 19545 19181 19550
refl 19539
law 19552
subst 19542 19538 19183 19551 19553
+ 17 19211
+ 13455 25
= 19555 19556
spec 19548 19179 19549
spec 19557 19523 19558
subst 19537 19539 19184 19554 19559
refl 19533
law 19561
subst 19536 19532 19184 19560 19562
spec 19548 1 19549
spec 32 19524 19564
subst 19531 19533 19185 19563 19565
+ 19181 19302
+ 5 19567
+ 19519 19305
+ 17 19569
= 19570 25
= 19569 1
+ 12748 19180
+ 19179 19573
+ 1 19574
+ 12221 19575
+ 10209 19518
+ 13455 19577
+ 5 19578
+ 12241 19579
= 19580 1
+ 12221 19574
+ 1 19582
+ 12241 19578
+ 5 19584
= 19585 8
= 19584 1
+ 12221 19573
+ 19179 19588
+ 12241 19577
+ 13455 19590
= 19591 19211
+ 12241 19218
+ 12241 1
+ 10209 19594
= 19593 19595
+ 12378 1
+ 5 19597
= 19232 19598
all 19599
spec 34 12221 2905
spec 19600 12748 19601
spec 19596 19180 19602
refl 19589
law 19604
subst 19592 19588 19523 19603 19605
+ 12241 19211
+ 13455 19594
= 19607 19608
spec 19600 19179 19601
spec 19609 19573 19610
subst 19587 19589 19524 19606 19611
refl 19583
law 19613
subst 19586 19582 19524 19612 19614
+ 12241 8
+ 5 19594
= 19616 19617
spec 19600 1 19601
spec 19618 19574 19619
subst 19581 19583 19525 19615 19620
+ 19180 19302
+ 12221 19622
+ 19518 19305
+ 12241 19624
= 19625 19594
= 19624 1
+ 12748 112
+ 19179 19628
+ 1 19629
+ 9510 19630
+ 10209 127
+ 13455 19632
+ 5 19633
+ 9512 19634
= 19635 1
+ 9510 19629
+ 1 19637
+ 9512 19633
+ 5 19639
= 19640 8
= 19639 1
+ 9510 19628
+ 19179 19643
+ 9512 19632
+ 13455 19645
= 19646 19211
+ 9512 19218
+ 10209 19227
= 19648 19649
+ 11667 8
+ 5 11683
= 19651 19652
all 19653
spec 34 9510 2905
spec 19654 12748 19655
spec 19650 112 19656
refl 19644
law 19658
subst 19647 19643 19573 19657 19659
+ 9512 19211
+ 13455 19227
= 19661 19662
spec 19654 19179 19655
spec 19663 19628 19664
subst 19642 19644 19574 19660 19665
refl 19638
law 19667
subst 19641 19637 19574 19666 19668
+ 9512 8
+ 5 19227
= 19670 19671
spec 19654 1 19655
spec 19672 19629 19673
subst 19636 19638 19575 19669 19674
+ 112 19302
+ 9510 19676
+ 127 19305
+ 9512 19678
= 19679 19227
= 19678 1
+ 112 19301
+ 1 19682
+ 127 19304
+ 5 19684
= 19685 8
= 19684 1
+ 112 12748
+ 19179 19688
+ 127 10209
+ 13455 19690
= 19691 19211
= 128 6630
spec 15 112 2905
spec 19693 12748 19694
refl 19689
law 19696
subst 19692 19688 19628 19695 19697
+ 127 19211
+ 13455 128
= 19699 19700
+ 248 8
+ 5 2877
= 19702 19703
all 19704
spec 34 112 2905
spec 19705 19179 19706
spec 19701 12748 19707
subst 19687 19689 19629 19698 19708
refl 19683
law 19710
subst 19686 19682 19629 19709 19711
+ 5 128
= 11710 19713
spec 19705 1 19706
spec 19714 19301 19715
subst 19681 19683 19630 19712 19716
refl 19677
law 19718
subst 19680 19676 19630 19717 19719
+ 19518 1
+ 9512 128
= 19721 19722
+ 11667 5
+ 19724 1
= 19725 19651
all 19726
spec 23 9510 2905
spec 19727 112 19728
spec 19723 19302 19729
subst 19627 19677 19631 19720 19730
subst 19627 19631 19575 19675 19731
refl 19623
law 19733
subst 19626 19622 19575 19732 19734
+ 19519 1
+ 12241 19721
= 19736 19737
spec 19234 19180 19235
spec 19738 19302 19739
subst 19572 19623 19576 19735 19740
subst 19572 19576 19525 19621 19741
refl 19568
law 19743
subst 19571 19567 19525 19742 19744
+ 19520 1
+ 17 19736
= 19746 19747
spec 19246 19181 19247
spec 19748 19302 19749
subst 19522 19568 19526 19745 19750
subst 19522 19526 19185 19566 19751
+ 19182 18024
+ 19520 19171
= 19754 19746
= 19171 1
* 19294 1
* 19298 5
= 19758 1
* 19293 1
+ 55 19760
* 19297 5
+ 252 19762
= 19763 1
+ 1 19760
+ 5 19762
= 19766 8
= 19762 1
* 12220 1
+ 19769 4352
* 12212 5
+ 19771 10217
= 19772 1
+ 19179 4352
+ 13455 10217
= 19775 19211
refl 19774
law 19777
subst 19776 4352 12748 12760 19778
= 19772 13419
= 19771 1
* 127 12748
* 248 10209
= 19783 1
* 12796 248
* 9510 1
* 5 4352
= 19786 19787
spec 85 127 12753
spec 19788 248 19789
* 4059 248
* 9523 389
= 19792 9503
= 4352 12748
spec 66 127 2905
spec 19794 1 19795
refl 19791
law 19797
subst 19793 4059 12796 19796 19798
= 1 19792
spec 13134 1 13135
spec 12704 248 19801
subst 19800 19791 19782 19802 19798
subst 19784 19791 19785 19799 19803
subst 19784 19785 19179 19790 19804
* 127 4352
* 248 10217
= 19807 4352
refl 19806
law 19809
subst 19808 4352 12748 12760 19810
spec 13629 1 13630
subst 19781 19806 19782 19811 19812
subst 19781 19782 19179 19805 19813
refl 19770
law 19815
subst 19780 19769 19179 19814 19816
subst 19773 19774 19301 19779 19817
* 19297 1
+ 13627 9476
= 19819 19820
* 19444 1
+ 13653 59
= 19822 19823
all 19824
spec 80 12220 2905
spec 19825 248 19826
spec 19821 1 19827
subst 19768 19770 19301 19818 19828
refl 19765
law 19830
subst 19767 19760 19301 19829 19831
+ 1 19762
= 19763 19833
refl 19761
law 19835
subst 19834 55 1 13421 19836
subst 19764 19765 19302 19832 19837
* 19298 1
+ 55 19819
= 19839 19840
spec 11638 19293 11639
spec 19841 1 19842
subst 19759 19761 19302 19838 19843
= 19171 64
subst 19845 17440 19294 19501 19174
subst 19756 19757 19302 19844 19846
refl 19753
law 19848
subst 19755 18024 19302 19847 19849
+ 1 19171
= 19177 19851
= 19168 1
= 19168 6630
= 19167 1
= 19167 70
refl 19164
law 19857
subst 19856 17440 19294 19501 19858
subst 19855 19328 19189 19368 19859
refl 19165
law 19861
subst 19854 19164 19189 19860 19862
subst 19853 19214 19182 19250 19863
+ 19165 18024
refl 19865
law 19866
subst 19852 19165 19182 19864 19867
subst 19178 19753 19517 19850 19868
subst 19178 19517 19185 19752 19869
subst 19178 19185 19158 19516 19870
subst 19170 18024 17 19176 19871
subst 19163 19165 389 19166 19872
mp 19159 19160 19873
intro 19874
mp 19156 2905 19875
intro 19876
gen 19877
mp 19151 2905 19878
intro 19879
dne 19880
mp 19148 2905 19881
intro 19882
gen 19883
mp 698 19143 19884
intro 19885
dne 19886
mp 712 19137 19887
intro 19888
intro 19889
intro 19890
gen 19891
gen 19892
gen 19893
gen 19894
gen 19895
mp 722 19130 19896
intro 19897
+ 14055 17
* 893 19899
+ 112 19900
= 19901 1
* 1 9495
* 112 112
* 17 19904
* 1 19905
+ 17 9495
+ 5 19907
+ 19906 19908
+ 19903 19909
+ 12208 19910
+ 64 19911
* 5 19899
+ 19913 112
* 19914 349
+ 19915 17
= 1 19916
= 19916 1
+ 19906 19907
+ 19903 19919
+ 12208 19920
+ 64 19921
+ 19922 5
* 112 127
* 5 19924
* 127 127
* 112 19926
* 5 19927
+ 112 19924
+ 19928 19929
+ 19925 19930
+ 12254 19931
+ 9493 19932
+ 19933 17
= 19934 1
+ 19921 5
+ 64 19936
+ 19932 17
+ 9493 19938
= 19939 12971
= 19938 1
+ 19920 5
+ 12208 19942
+ 19931 17
+ 12254 19944
= 19945 12283
= 19944 1
+ 19919 5
+ 19903 19948
+ 19930 17
+ 19925 19950
+ 19925 1
= 19951 19952
= 19950 1
+ 19907 5
+ 19906 19955
+ 19929 17
+ 19928 19957
+ 19928 1
= 19958 19959
= 19957 1
+ 5 9495
+ 17 19962
+ 112 25
+ 17 113
= 19964 19965
all 19714
spec 34 17 2905
spec 19967 5 19968
spec 19966 9495 19969
+ 17 12949
+ 19924 17
+ 112 19972
= 19973 113
+ 19924 1
+ 1 19924
= 19975 19976
spec 15 9495 2905
spec 19977 5 19978
refl 19971
law 19980
subst 19974 12949 19962 19979 19981
+ 19929 1
+ 112 19975
= 19983 19984
spec 11712 9495 11713
spec 19985 5 19986
subst 19961 19971 19963 19982 19987
subst 19961 19963 19908 19970 19988
refl 19956
law 19990
subst 19960 19955 19908 19989 19991
+ 19930 1
+ 19928 19983
= 19993 19994
* 248 248
* 127 19996
* 17 19997
+ 19998 5
+ 19999 1
+ 19998 8
= 20000 20001
all 20002
spec 23 19906 2905
spec 20003 19907 20004
spec 19995 5 20005
subst 19954 19956 19909 19992 20006
refl 19949
law 20008
subst 19953 19948 19909 20007 20009
+ 19931 1
+ 19925 19993
= 20011 20012
* 17 12220
+ 20014 5
+ 20015 1
+ 20014 8
= 20016 20017
all 20018
spec 23 19903 2905
spec 20019 19919 20020
spec 20013 5 20021
subst 19947 19949 19910 20010 20022
refl 19943
law 20024
subst 19946 19942 19910 20023 20025
+ 19932 1
+ 12254 20011
= 20027 20028
spec 12659 19920 12660
spec 20029 5 20030
subst 19941 19943 19911 20026 20031
refl 19937
law 20033
subst 19940 19936 19911 20032 20034
+ 19933 1
+ 9493 20027
= 20036 20037
spec 13881 19921 13882
spec 20038 5 20039
subst 19935 19937 19912 20035 20040
= 19916 42
= 19915 1
+ 19903 17
+ 64 20044
+ 51 112
* 20045 20046
+ 19925 112
+ 9493 20048
* 20049 5257
= 20050 1
+ 64 12208
+ 20052 19920
+ 9493 12254
+ 20054 1
+ 9493 12283
= 20055 20056
spec 13881 12208 13882
spec 20057 19920 20058
* 64 20046
* 20044 20046
+ 20060 20061
* 9493 5257
* 20048 5257
+ 20063 20064
= 20065 1
+ 20052 20061
+ 20054 20064
= 20068 20055
= 20064 1
+ 19903 19906
+ 20071 19907
+ 19925 19928
+ 20073 1
+ 19925 19959
= 20074 20075
spec 20019 19906 20020
spec 20076 19907 20077
* 19903 20046
* 17 20046
+ 20079 20080
* 19925 5257
* 112 5257
+ 20082 20083
= 20084 1
+ 20071 20080
+ 20073 20083
= 20087 20074
= 20083 1
+ 19340 9495
* 112 51
+ 20091 19924
= 20092 19976
spec 53 17 2905
refl 20090
law 20095
subst 20093 19340 17 20094 20096
* 112 470
+ 20091 492
= 20098 20099
* 127 8
* 127 5
+ 20102 4059
= 20101 20103
all 20104
spec 74 17 2905
spec 20105 51 20106
spec 20100 112 20107
subst 20089 20090 19907 20097 20108
refl 20086
law 20110
subst 20088 20080 19907 20109 20111
+ 1 20083
= 20084 20113
= 20082 1
* 19903 51
* 19903 112
+ 20116 20117
* 19925 51
* 19925 127
+ 20119 20120
= 20121 1
+ 19903 20117
+ 19925 20120
= 20124 19952
= 20120 1
* 9495 112
* 1 20127
* 19924 127
* 5 20129
= 20130 59
* 19924 1
* 112 4059
= 20132 20133
* 20102 1
* 127 59
= 20135 20136
all 20137
spec 86 17 2905
spec 20138 112 20139
spec 20134 112 20140
refl 20128
law 20142
subst 20131 20127 19905 20141 20143
* 19925 1
* 5 20132
= 20145 20146
spec 85 9495 12753
spec 20147 112 20148
subst 20126 20128 19906 20144 20149
refl 20123
law 20151
subst 20125 20117 19906 20150 20152
+ 1 20120
= 20121 20154
spec 53 19903 2905
refl 20118
law 20157
subst 20155 20116 19903 20156 20158
subst 20122 20123 20071 20153 20159
* 19925 470
+ 20119 20145
= 20161 20162
* 20014 8
* 20014 5
* 20014 1
+ 20165 20166
= 20164 20167
all 20168
spec 74 19903 2905
spec 20169 51 20170
spec 20163 112 20171
subst 20115 20118 20071 20160 20172
refl 20081
law 20174
subst 20114 20079 20071 20173 20175
subst 20085 20086 20072 20112 20176
* 20048 1
+ 20145 492
= 20178 20179
* 20015 1
+ 20166 59
= 20181 20182
all 20183
spec 80 19903 2905
spec 20184 17 20185
spec 20180 20046 20186
subst 20070 20081 20072 20177 20187
subst 20070 20072 19920 20078 20188
refl 20067
law 20190
subst 20069 20061 19920 20189 20191
+ 1 20064
= 20065 20193
= 20063 1
* 64 51
+ 20196 12896
* 9493 51
+ 20198 12899
= 20199 1
+ 64 12896
+ 9493 12899
= 20202 12971
refl 20201
law 20204
subst 20203 12896 12208 12941 20205
+ 1 12899
= 20199 20207
spec 53 64 2905
refl 20197
law 20210
subst 20208 20196 64 20209 20211
subst 20200 20201 20052 20206 20212
* 9493 470
+ 20198 12937
= 20214 20215
spec 13844 51 13845
spec 20216 112 20217
subst 20195 20197 20052 20213 20218
refl 20062
law 20220
subst 20194 20060 20052 20219 20221
subst 20066 20067 20053 20192 20222
* 20049 1
+ 12937 20178
= 20224 20225
spec 12953 20044 12954
spec 20226 20046 20227
subst 20051 20062 20053 20223 20228
subst 20051 20053 19922 20059 20229
* 20045 387
* 20049 349
= 20232 20224
= 349 1
+ 112 51
spec 19693 51 19694
= 1 5285
= 5285 1
s 9074
= 5294 193
add0 112
law 20241
refl 20239
law 20243
subst 20240 9074 112 20242 20244
addS 112 0
law 20246
subst 20238 20239 387 20245 20247
refl 20235
law 20249
subst 20237 20235 387 20248 20250
subst 20234 20235 20046 20236 20251
refl 20231
law 20253
subst 20233 387 20046 20252 20254
* 1 349
= 19915 20256
= 19914 1
+ 64 19903
+ 20259 17
+ 9493 19925
+ 20261 1
+ 9493 19952
= 20262 20263
spec 13881 19903 13882
spec 20264 17 20265
= 19914 6617
= 19913 1
* 1 19962
* 5 25
+ 9493 59
= 20270 20271
spec 73 5 19386
spec 20272 9495 20273
= 19913 59
= 19899 1
= 19899 42
= 4059 12796
spec 66 112 2905
spec 20278 17 20279
refl 678
law 20281
subst 20277 586 9495 20280 20282
subst 20276 12949 19962 19979 20283
refl 681
law 20285
subst 20275 678 19962 20284 20286
subst 20268 20269 20259 20274 20287
refl 682
law 20289
subst 20267 681 20259 20288 20290
subst 20258 20260 20045 20266 20291
refl 683
law 20293
subst 20257 682 20045 20292 20294
subst 20043 20231 20047 20255 20295
subst 20043 20047 19922 20230 20296
refl 684
law 20298
subst 20042 683 19922 20297 20299
subst 19918 19923 19912 20041 20300
subst 19917 684 19912 20301 20299
+ 19906 19962
+ 19903 20303
+ 12208 20304
+ 64 20305
+ 17 20306
+ 17 19924
+ 19928 20308
+ 19925 20309
+ 12254 20310
+ 9493 20311
+ 112 20312
= 20313 1
+ 17 20305
+ 64 20315
+ 112 20311
+ 9493 20317
= 20318 12971
= 20317 1
+ 17 20304
+ 12208 20321
+ 112 20310
+ 12254 20323
= 20324 12283
= 20323 1
+ 17 20303
+ 19903 20327
+ 112 20309
+ 19925 20329
= 20330 19952
= 20329 1
+ 19906 19963
+ 112 20308
+ 19928 20334
= 20335 19959
refl 20333
law 20337
subst 20336 19963 19908 19970 20338
+ 112 19959
+ 19928 113
= 20340 20341
spec 19967 19906 19968
spec 20342 19962 20343
subst 20332 20333 19909 20339 20344
refl 20328
law 20346
subst 20331 20327 19909 20345 20347
+ 112 19952
+ 19925 113
= 20349 20350
spec 19967 19903 19968
spec 20351 20303 20352
subst 20326 20328 19910 20348 20353
refl 20322
law 20355
subst 20325 20321 19910 20354 20356
+ 112 12283
+ 12254 113
= 20358 20359
spec 19967 12208 19968
spec 20360 20304 20361
subst 20320 20322 19911 20357 20362
refl 20316
law 20364
subst 20319 20315 19911 20363 20365
+ 112 12971
+ 9493 113
= 20367 20368
spec 19967 64 19968
spec 20369 20305 20370
subst 20314 20316 19912 20366 20371
= 19901 113
= 19900 1
+ 1 9527
+ 51 20375
* 20376 19962
+ 5 12218
+ 51 20378
* 20379 20308
= 20380 1
+ 12208 20071
+ 64 20382
+ 19962 20383
+ 12254 20073
+ 9493 20385
+ 20308 20386
= 20387 1
+ 19906 9495
+ 19903 20389
+ 12208 20390
+ 64 20391
+ 5 20392
+ 19928 19924
+ 19925 20394
+ 12254 20395
+ 9493 20396
+ 17 20397
= 20398 1
+ 5 20391
+ 64 20400
+ 17 20396
+ 9493 20402
= 20403 12971
= 20402 1
+ 5 20390
+ 12208 20406
+ 17 20395
+ 12254 20408
= 20409 12283
= 20408 1
+ 5 20389
+ 19903 20412
+ 17 20394
+ 19925 20414
= 20415 19952
+ 17 19959
+ 19928 25
= 20417 20418
spec 19548 19906 19549
spec 20419 9495 20420
refl 20413
law 20422
subst 20416 20412 20303 20421 20423
+ 17 19952
+ 19925 25
= 20425 20426
spec 19548 19903 19549
spec 20427 20389 20428
subst 20411 20413 20304 20424 20429
refl 20407
law 20431
subst 20410 20406 20304 20430 20432
+ 17 12283
+ 12254 25
= 20434 20435
spec 19548 12208 19549
spec 20436 20390 20437
subst 20405 20407 20305 20433 20438
refl 20401
law 20440
subst 20404 20400 20305 20439 20441
+ 17 12971
+ 9493 25
= 20443 20444
spec 19548 64 19549
spec 20445 20391 20446
subst 20399 20401 20306 20442 20447
+ 9495 20383
+ 5 20449
+ 19924 20386
+ 17 20451
= 20452 25
= 20451 1
+ 9495 20382
+ 64 20455
+ 19924 20385
+ 9493 20457
= 20458 12971
= 20457 1
+ 9495 20071
+ 12208 20461
+ 19924 20073
+ 12254 20463
= 20464 12283
= 20463 1
+ 9495 19906
+ 19903 20467
+ 19924 19928
+ 19925 20469
= 20470 19952
spec 19977 19906 19978
refl 20468
law 20473
subst 20471 20467 20389 20472 20474
+ 19924 19952
+ 19925 19975
= 20476 20477
+ 12220 8
+ 12220 1
+ 5 20480
= 20479 20481
all 20482
spec 34 9495 2905
spec 20483 19903 20484
spec 20478 19906 20485
subst 20466 20468 20390 20475 20486
refl 20462
law 20488
subst 20465 20461 20390 20487 20489
+ 19924 12283
+ 12254 19975
= 20491 20492
spec 20483 12208 20484
spec 20493 20071 20494
subst 20460 20462 20391 20490 20495
refl 20456
law 20497
subst 20459 20455 20391 20496 20498
+ 19924 12971
+ 9493 19975
= 20500 20501
spec 20483 64 20484
spec 20502 20382 20503
subst 20454 20456 20392 20499 20504
refl 20450
law 20506
subst 20453 20449 20392 20505 20507
+ 20308 1
+ 17 19975
= 20509 20510
spec 19246 9495 19247
spec 20511 20383 20512
subst 20388 20450 20393 20508 20513
subst 20388 20393 20306 20448 20514
* 51 19962
* 20375 19962
+ 20516 20517
* 51 20308
* 20378 20308
+ 20519 20520
= 20521 1
+ 19962 20517
+ 20308 20520
= 20524 20509
= 20520 1
+ 12208 19906
+ 20259 20527
+ 12254 19928
+ 20261 20529
= 20530 1
+ 19903 20527
+ 64 20532
+ 19925 20529
+ 9493 20534
= 20535 12971
+ 19925 12283
+ 12254 19952
= 20537 20538
+ 20014 1
+ 5 20540
= 20017 20541
all 20542
spec 34 19903 2905
spec 20543 12208 20544
spec 20539 19906 20545
refl 20533
law 20547
subst 20536 20532 20382 20546 20548
spec 20264 20527 20265
subst 20531 20533 20383 20549 20550
* 9527 19962
+ 20269 20552
* 5 20308
* 12218 20308
+ 20554 20555
= 20556 1
+ 20259 20552
+ 20261 20555
= 20559 20262
= 20555 1
* 9527 5
* 9527 9495
+ 20562 20563
* 12218 17
* 12218 19924
+ 20565 20566
= 20567 1
+ 12208 20563
+ 12254 20566
= 20570 12283
= 20566 1
* 112 9495
* 1 20573
* 127 19924
* 5 20575
= 20576 59
= 20575 1
* 586 112
* 14055 127
= 20580 12796
refl 20579
law 20582
subst 20581 586 9495 20280 20583
= 1 20580
* 14055 1
* 127 492
= 20586 20587
spec 12705 17 12706
spec 20588 112 20589
subst 20585 20579 20573 20590 20583
subst 20578 20579 20127 20584 20591
subst 20578 20127 19905 20141 20592
refl 20574
law 20594
subst 20577 20573 19905 20593 20595
* 12218 1
* 5 4059
= 20597 20598
spec 85 112 12753
spec 20599 9495 20600
subst 20572 20574 19906 20596 20601
refl 20569
law 20603
subst 20571 20563 19906 20602 20604
+ 1 20566
= 20567 20606
= 20565 1
* 1 148
* 5 146
= 20610 59
spec 20278 5 20279
refl 20609
law 20613
subst 20611 148 12207 20612 20614
spec 20599 5 20600
subst 20608 20609 12208 20615 20616
refl 20564
law 20618
subst 20607 20562 12208 20617 20619
subst 20568 20569 20527 20605 20620
* 12218 25
+ 20565 20597
= 20622 20623
* 9488 8
* 9488 5
* 9488 1
+ 20626 20627
= 20625 20628
all 20629
spec 74 9527 2905
spec 20630 5 20631
spec 20624 9495 20632
subst 20561 20564 20527 20621 20633
refl 20558
law 20635
subst 20560 20552 20527 20634 20636
+ 1 20555
= 20556 20638
refl 20553
law 20640
subst 20639 20269 20259 20274 20641
subst 20557 20558 20528 20637 20642
* 20378 1
+ 59 20597
= 20644 20645
spec 79 9527 19411
spec 20646 19962 20647
subst 20526 20553 20528 20643 20648
subst 20526 20528 20383 20551 20649
refl 20523
law 20651
subst 20525 20517 20383 20650 20652
+ 1 20520
= 20521 20654
= 20519 1
* 51 9495
+ 252 20657
* 51 19924
+ 11574 20659
= 20660 1
+ 5 20657
+ 17 20659
= 20663 25
spec 56 9495 2905
refl 20662
law 20666
subst 20664 20657 9495 20665 20667
+ 1 20659
= 20660 20669
refl 20658
law 20671
subst 20670 252 5 13040 20672
subst 20661 20662 19962 20668 20673
* 51 25
+ 11574 55
= 20675 20676
spec 12873 5 12874
spec 20677 9495 20678
subst 20656 20658 19962 20674 20679
refl 20518
law 20681
subst 20655 20516 19962 20680 20682
subst 20522 20523 20384 20653 20683
* 20379 1
+ 55 20644
= 20685 20686
spec 11638 20375 11639
spec 20687 19962 20688
subst 20381 20518 20384 20684 20689
subst 20381 20384 20306 20515 20690
* 20376 678
* 20379 19899
= 20693 20685
refl 20692
law 20695
subst 20694 678 19962 20284 20696
* 1 19899
= 19900 20698
= 893 1
+ 20375 51
+ 20378 51
= 20702 1
+ 51 9527
+ 1 20704
+ 5 470
= 20706 6684
spec 34 1 2905
spec 33 51 20708
spec 20707 9527 20709
+ 9527 51
+ 1 20711
+ 12218 51
+ 5 20713
= 20714 8
+ 12218 1
+ 1 12218
= 20716 20717
spec 15 9527 2905
spec 20718 51 20719
refl 20712
law 20721
subst 20715 20711 20704 20720 20722
+ 20378 1
+ 5 20716
= 20724 20725
spec 22 9527 19287
spec 20726 51 20727
subst 20703 20712 20705 20723 20728
subst 20703 20705 20376 20710 20729
s 20375
= 1 20702
+ 20375 0
s 20733
+ 20378 0
s 20735
= 20736 193
add0 20375
law 20738
refl 20734
law 20740
subst 20737 20733 20375 20739 20741
addS 20375 0
law 20743
subst 20703 20734 20731 20742 20744
refl 20701
law 20746
subst 20732 20701 20731 20745 20747
= 893 193
= 796 1
* 20046 1
* 5257 5
= 20752 1
+ 55 492
+ 252 20102
= 20755 1
+ 1 492
+ 5 20102
= 20758 8
spec 20278 1 20279
refl 20757
law 20761
subst 20759 492 9527 20760 20762
+ 1 20102
= 20755 20764
refl 20754
law 20766
subst 20765 55 1 13421 20767
subst 20756 20757 20375 20763 20768
* 5257 1
+ 55 4059
= 20770 20771
spec 11638 112 11639
spec 20772 1 20773
subst 20753 20754 20375 20769 20774
= 796 64
refl 541
law 20777
subst 20776 387 20046 20252 20778
subst 20750 20751 20375 20775 20779
refl 677
law 20781
subst 20749 541 20375 20780 20782
subst 20700 20731 20701 20748 20783
subst 20700 20701 20376 20730 20784
refl 679
law 20786
subst 20699 677 20376 20785 20787
subst 20374 20692 20377 20697 20788
subst 20374 20377 20306 20691 20789
refl 680
law 20791
subst 20373 679 20306 20790 20792
subst 19902 20307 19912 20372 20793
subst 19902 19912 684 20302 20794
gen 20795
gen 20796
gen 20797
gen 20798
mp 689 19898 20799
intro 20800
imp 656 18737
all 20802
imp 20803 89
all 20804
imp 20805 89
imp 204 20806
all 20807
spec 20807 1 2905
spec 92 1 2905
mp 92 20809 20810
intro 20811
imp 540 18737
all 20813
imp 20814 89
all 20815
imp 20816 89
imp 612 20817
imp 20807 20818
all 20819
imp 1240 667
all 20821
imp 20822 89
all 20823
imp 20824 89
imp 97 20825
ind 20807
* 6 112
s 20828
* 20829 1
* 273 0
s 20831
= 20830 20832
imp 20833 89
all 20834
imp 20835 89
imp 1240 20836
all 20837
spec 20823 0 2905
spec 181 1 2905
imp 97 186
imp 454 20841
imp 108 14877
imp 1741 20843
all 20844
spec 125 193 2905
spec 20845 0 20846
spec 20842 1 20847
mp 1240 20848 2905
mp 97 20849 6939
mp 180 20840 20850
intro 20851
dne 20852
intro 20853
gen 20854
mp 20838 20839 20855
intro 20856
intro 20857
mp 20826 20827 20858
spec 17983 5 17984
mp 102 20860 17986
mp 612 20861 2905
mp 204 2905 20862
* 17475 17
s 20864
= 18747 20865
imp 20866 89
all 20867
imp 20868 89
imp 5900 20869
all 20870
imp 20871 89
all 20872
imp 20873 89
* 617 5
= 20875 18930
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
all 20880
* 746 5
= 20882 18941
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
imp 5233 20889
imp 8659 20890
imp 17473 20891
imp 17466 20892
imp 17035 17523
imp 483 20894
all 20895
* 912 5
s 18966
= 20897 20898
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 612 20905
imp 7064 20906
imp 20896 20907
imp 17519 20908
all 20909
= 470 351
imp 20911 89
all 20912
imp 20913 89
= 59 312
imp 20915 89
all 20916
imp 20917 89
imp 601 20918
imp 483 20919
all 20920
* 944 5
* 16768 1
s 20923
= 20922 20924
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 612 20931
imp 234 20932
imp 20921 20933
imp 20914 20934
all 20935
all 20936
spec 633 112 2905
spec 20937 17 20938
spec 20910 17 20939
spec 20893 5 20940
mp 597 20941 2905
mp 608 20942 2905
spec 92 17 2905
mp 8603 20943 20944
mp 965 20945 2905
= 7 310
imp 20947 89
all 20948
imp 20949 89
* 19070 17
s 20951
= 19098 20952
imp 20953 89
all 20954
imp 20955 89
imp 20950 20956
all 20957
imp 20958 89
all 20959
imp 20960 89
= 7 390
imp 20962 89
all 20963
imp 20964 89
* 17736 1
* 17767 17
s 20967
= 20966 20968
imp 20969 89
all 20970
imp 20971 89
imp 20965 20972
all 20973
imp 20974 89
all 20975
imp 20976 89
* 127 20952
+ 20978 17
* 19070 20979
s 20980
= 19098 20981
imp 20982 89
all 20983
imp 20984 89
imp 20950 20985
all 20986
* 17 18930
+ 20988 1
spec 20975 20989 2905
* 944 1
= 20991 5
imp 20992 89
all 20993
imp 20994 89
s 19171
* 18796 20996
* 112 20996
+ 20998 5
* 17475 20999
s 21000
= 1 20981
* 19070 1
s 21003
* 127 21004
+ 21005 1
* 19070 21006
s 21007
* 19072 21004
= 21008 21009
* 17767 1
s 21011
* 5 21012
+ 21013 1
* 17767 21014
s 21015
* 17767 5
s 21017
* 21018 21012
= 21016 21019
all 21020
spec 644 17475 2905
spec 21021 112 21022
spec 21010 5 21023
refl 21001
law 21025
subst 21002 21001 20997 21024 21026
imp 7379 89
* 19072 20952
= 19098 21029
imp 21030 89
all 21031
imp 21032 89
* 17767 248
s 21034
= 20991 21035
imp 21036 89
all 21037
imp 21038 89
* 21035 5
= 20991 21040
imp 21041 89
all 21042
imp 21043 89
imp 21039 21044
= 19022 17
imp 21046 89
all 21047
imp 21048 89
= 19022 69
imp 21050 89
all 21051
imp 21052 89
imp 21049 21053
all 21054
* 193 389
s 21056
spec 503 21057 2905
spec 21055 18796 21058
spec 21045 20996 21059
= 20966 21035
imp 21061 89
all 21062
imp 21063 89
imp 2487 21064
spec 21065 1 2905
spec 209 127 18684
spec 506 1 2905
spec 505 127 21068
mp 20950 21069 2905
mp 7977 21067 21070
mp 21028 21071 2905
mp 2068 21066 21072
mp 19102 21060 21073
mp 21033 2905 21074
intro 21075
* 17767 112
s 21077
* 21035 21078
= 20966 21079
imp 21080 89
all 21081
imp 21082 89
subst 5393 1 127 2905 6012
* 390 312
s 21085
* 21086 1
= 21087 5
imp 21088 89
all 21089
imp 21090 89
* 20996 18796
= 1 21029
* 19072 1
* 1 19072
= 21094 21095
spec 66 18796 2905
spec 21096 20996 21097
refl 20997
law 21099
subst 21093 20997 21092 21098 21100
* 16738 1
= 21102 20952
imp 21103 89
all 21104
imp 21105 89
= 21087 21078
imp 21107 89
all 21108
imp 21109 89
* 21078 5
= 21087 21111
imp 21112 89
all 21113
imp 21114 89
imp 21110 21115
* 352 341
s 21117
* 21118 1
= 21119 17
imp 21120 89
all 21121
imp 21122 89
= 21119 69
imp 21124 89
all 21125
imp 21126 89
imp 21123 21127
all 21128
spec 503 16709 2905
spec 21129 20996 21130
spec 21116 18796 21131
* 16709 17
= 21133 20996
spec 21104 17 2905
mp 21134 21135 2905
intro 21136
mp 21106 21132 21137
subst 21091 21092 20997 21101 21138
subst 21083 127 1 21084 21139
mp 21033 2905 21140
intro 21141
mp 21028 21076 21142
intro 21143
dne 21144
subst 20995 20997 21001 21027 21145
intro 21146
gen 21147
mp 20987 20990 21148
intro 21149
mp 20977 2905 21150
intro 21151
gen 21152
mp 20878 2905 21153
intro 21154
dne 21155
mp 20961 2905 21156
intro 21157
gen 21158
mp 20881 20946 21159
intro 21160
dne 21161
mp 20874 2905 21162
intro 21163
gen 21164
mp 20805 20863 21165
intro 21166
dne 21167
intro 21168
intro 21169
gen 21170
mp 20820 20859 21171
mp 20808 20812 21172
intro 21173
intro 21174
gen 21175
gen 21176
mp 676 20801 21177
intro 21178
s 148
* 17 21180
+ 21181 5
* 112 21182
s 21183
= 21184 1
* 17 17
* 5 21186
* 1 21187
+ 12982 9493
+ 21188 21189
+ 51 21190
s 586
* 21192 21180
= 1 21193
= 21193 1
+ 51 9493
+ 51 12982
* 21196 21197
+ 51 9495
+ 51 12207
* 21199 21200
= 21201 1
+ 21188 9493
+ 21197 21203
* 5 19905
+ 21205 9495
+ 21200 21206
= 21207 1
+ 12982 21203
+ 51 21209
+ 12207 21206
+ 51 21211
= 21212 470
+ 21205 1
+ 12207 21214
+ 12207 1
+ 21205 21216
= 21215 21217
+ 12253 8
+ 12253 1
+ 5 21220
= 21219 21221
all 21222
spec 34 12982 2905
spec 21223 21188 21224
spec 21218 9493 21225
refl 21210
law 21227
subst 21213 21209 21190 21226 21228
+ 21200 1
+ 51 21216
= 21230 21231
spec 6686 12982 6687
spec 21232 21203 21233
subst 21208 21210 21191 21229 21234
* 51 21197
* 9493 21197
+ 21236 21237
* 51 21200
* 9495 21200
+ 21239 21240
= 21241 1
+ 21197 21237
+ 21200 21240
= 21244 21230
= 21240 1
+ 9493 21188
+ 9495 1
+ 1 9495
= 21248 21249
spec 15 9493 2905
spec 21250 21188 21251
* 9493 12982
+ 20198 21253
* 9495 51
* 9495 12207
+ 21255 21256
= 21257 1
+ 9493 21253
+ 9495 21256
= 21260 21248
= 21256 1
* 1 21186
* 5 21263
* 5 19904
* 17 21265
= 21266 1
* 64 21186
spec 12939 21186 12940
* 59 21186
* 69 19904
* 1 19904
= 21271 21272
refl 21270
law 21274
subst 21273 59 64 12985 21275
= 1 21271
spec 84 21186 12990
subst 21277 21270 21264 21278 21275
subst 21267 21270 21268 21276 21279
subst 21267 21268 21188 21269 21280
* 17 12982
* 5 21282
* 112 12207
* 17 21284
= 21285 70
= 21284 1
* 12982 17
* 12207 1
* 5 492
= 21289 21290
spec 85 17 12753
spec 21291 17 21292
* 70 17
* 148 112
= 21295 9527
spec 9550 1 9551
refl 21294
law 21298
subst 21296 70 12982 21297 21299
= 1 21295
spec 20138 1 20139
spec 9518 17 21302
subst 21301 21294 21282 21303 21299
subst 21287 21294 21288 21300 21304
subst 21287 21288 21263 21293 21305
refl 21283
law 21307
subst 21286 21282 21263 21306 21308
spec 9561 12982 9562
subst 21262 21283 21264 21309 21310
subst 21262 21264 21188 21281 21311
refl 21259
law 21313
subst 21261 21253 21188 21312 21314
+ 1 21256
= 21257 21316
spec 53 9493 2905
refl 21254
law 21319
subst 21317 20198 9493 21318 21320
subst 21258 21259 21247 21315 21321
* 9495 470
+ 21255 9559
= 21323 21324
* 19924 8
* 19924 5
+ 21327 20132
= 21326 21328
all 21329
spec 74 9493 2905
spec 21330 51 21331
spec 21325 12982 21332
subst 21246 21254 21247 21322 21333
subst 21246 21247 21203 21252 21334
refl 21243
law 21336
subst 21245 21237 21203 21335 21337
+ 1 21240
= 21241 21339
= 21239 1
* 51 51
* 51 12982
+ 21342 21343
* 51 12207
+ 21342 21345
= 21346 1
+ 51 21343
+ 51 21345
= 21349 470
spec 56 12982 2905
refl 21348
law 21352
subst 21350 21343 12982 21351 21353
+ 1 21345
= 21346 21355
spec 56 51 2905
refl 21344
law 21358
subst 21356 21342 51 21357 21359
subst 21347 21348 21197 21354 21360
* 51 470
+ 21342 55
= 21362 21363
spec 12873 51 12874
spec 21364 12982 21365
subst 21341 21344 21197 21361 21366
refl 21238
law 21368
subst 21340 21236 21197 21367 21369
subst 21242 21243 21204 21338 21370
* 21199 1
+ 55 9559
= 21372 21373
spec 11638 9493 11639
spec 21374 21197 21375
subst 21202 21238 21204 21371 21376
subst 21202 21204 21191 21235 21377
* 21196 635
* 21199 21180
= 21380 21372
= 21180 1
+ 12982 51
+ 1 12207
= 21216 21384
spec 15 12982 2905
spec 21385 51 21386
s 12982
+ 12207 51
= 1 21389
= 21389 1
+ 12982 0
s 21392
+ 12207 0
s 21394
= 21395 193
add0 12982
law 21397
refl 21393
law 21399
subst 21396 21392 12982 21398 21400
addS 12982 0
law 21402
subst 21391 21393 21388 21401 21403
refl 21383
law 21405
subst 21390 21383 21388 21404 21406
= 21180 193
refl 635
law 21409
subst 21408 70 12982 21297 21410
subst 21382 21388 21383 21407 21411
subst 21382 21383 21197 21387 21412
refl 21379
law 21414
subst 21381 635 21197 21413 21415
* 1 21180
= 21193 21417
= 21192 1
+ 9493 51
spec 21250 51 21251
s 9493
+ 9495 51
= 1 21423
= 21423 1
+ 9493 0
s 21426
+ 9495 0
s 21428
= 21429 193
add0 9493
law 21431
refl 21427
law 21433
subst 21430 21426 9493 21432 21434
addS 9493 0
law 21436
subst 21425 21427 21422 21435 21437
refl 21420
law 21439
subst 21424 21420 21422 21438 21440
= 21192 193
refl 640
law 21443
subst 21442 69 9493 9552 21444
subst 21419 21422 21420 21441 21445
subst 21419 21420 21196 21421 21446
refl 641
law 21448
subst 21418 640 21196 21447 21449
subst 21195 21379 21198 21416 21450
subst 21195 21198 21191 21378 21451
subst 21194 641 21191 21452 21449
+ 21190 51
+ 12207 9495
+ 21205 21455
+ 21456 51
= 21457 1
+ 51 21189
+ 21188 21459
+ 21205 470
+ 51 21214
= 21461 21462
* 17 19927
+ 21464 8
+ 21464 1
+ 5 21466
= 21465 21467
all 21468
spec 34 21188 2905
spec 21469 51 21470
spec 21463 21189 21471
+ 21189 51
+ 21188 21473
+ 21455 51
+ 21205 21475
= 21476 21214
= 21475 1
+ 12982 21196
+ 12207 470
= 21480 21231
spec 21223 51 21224
spec 21481 9493 21482
+ 12982 21420
+ 12207 21423
= 21485 21216
refl 21484
law 21487
subst 21486 21420 21196 21421 21488
+ 21455 1
+ 12207 21248
= 21490 21491
+ 12253 5
+ 21493 1
= 21494 21219
all 21495
spec 23 12982 2905
spec 21496 9493 21497
spec 21492 51 21498
subst 21478 21484 21479 21489 21499
subst 21478 21479 21459 21483 21500
refl 21474
law 21502
subst 21477 21473 21459 21501 21503
+ 21456 1
+ 21205 21490
= 21505 21506
+ 21464 5
+ 21508 1
= 21509 21465
all 21510
spec 23 21188 2905
spec 21511 21189 21512
spec 21507 51 21513
subst 21458 21474 21460 21504 21514
subst 21458 21460 21191 21472 21515
s 21190
= 1 21457
+ 21190 0
s 21519
+ 21456 0
s 21521
= 21522 193
add0 21190
law 21524
refl 21520
law 21526
subst 21523 21519 21190 21525 21527
addS 21190 0
law 21529
subst 21458 21520 21517 21528 21530
refl 21454
law 21532
subst 21518 21454 21517 21531 21533
= 21184 193
= 21183 1
* 1 9493
+ 21537 5
+ 1 21538
* 17 21539
* 5 9495
+ 21541 17
+ 5 21542
* 112 21543
= 21544 1
* 17 21538
+ 70 21546
* 112 21542
+ 148 21548
= 21549 1
+ 12982 21546
+ 12207 21548
= 21552 21216
= 21548 1
* 17 21537
+ 21555 69
* 112 21541
+ 21557 586
= 21558 1
+ 21188 69
+ 21205 586
= 21561 21214
refl 21560
law 21563
subst 21562 69 9493 9552 21564
+ 1 586
= 21558 21566
= 21557 1
* 17 9493
* 1 21569
* 5 20573
= 21571 59
= 20573 1
* 9493 17
spec 9561 17 9562
* 69 17
= 20579 9527
refl 21576
law 21578
subst 21577 69 9493 9552 21579
= 1 20579
* 586 1
* 112 70
= 21582 21583
spec 20138 5 20139
spec 21584 17 21585
subst 21581 21576 21569 21586 21579
subst 21573 21576 21574 21580 21587
subst 21573 21574 21187 21575 21588
refl 21570
law 21590
subst 21572 21569 21187 21589 21591
* 12982 9493
spec 21291 9493 21292
* 70 9493
* 148 9495
= 21596 19903
refl 21595
law 21598
subst 21597 70 12982 21297 21599
= 1 21596
spec 9518 9493 21302
subst 21601 21595 21555 21602 21599
subst 21568 21595 21593 21600 21603
subst 21568 21593 21570 21594 21604
subst 21568 21570 21188 21592 21605
refl 21556
law 21607
subst 21567 21555 21188 21606 21608
subst 21559 21560 21203 21565 21609
+ 21541 1
* 112 21611
+ 21557 492
= 21612 21613
spec 20105 21537 20106
spec 21614 5 21615
subst 21554 21556 21203 21610 21616
refl 21551
law 21618
subst 21553 21546 21203 21617 21619
+ 1 21548
= 21549 21621
refl 21547
law 21623
subst 21622 70 12982 21297 21624
subst 21550 21551 21209 21620 21625
spec 20105 1 20106
spec 13402 21538 21627
subst 21545 21547 21209 21626 21628
subst 21545 21209 21190 21226 21629
= 21183 492
= 21182 1
+ 21538 1
+ 21542 5
= 21634 1
+ 21537 13
+ 21541 8
+ 5 21611
= 21637 21638
* 17 19924
+ 21640 8
+ 21640 1
+ 5 21642
= 21641 21643
all 21644
spec 34 21537 2905
spec 21645 1 21646
spec 21639 5 21647
+ 21537 8
+ 21541 18
= 21650 21611
refl 21649
law 21652
subst 21651 8 13 19506 21653
+ 21542 1
+ 21541 25
= 21655 21656
+ 21640 5
+ 21658 1
= 21659 21641
all 21660
spec 23 21537 2905
spec 21661 5 21662
spec 21657 1 21663
subst 21635 21649 21636 21654 21664
subst 21635 21636 21539 21648 21665
= 21182 13
= 21181 1
* 5 21197
* 17 21200
= 21670 1
+ 5 21537
spec 18710 21537 18711
* 5 12982
+ 9327 21674
* 17 12207
+ 19340 21676
= 21677 1
+ 5 21674
+ 17 21676
= 21680 25
= 21676 1
* 64 17
spec 12939 17 12940
* 59 17
* 69 112
= 21686 9527
refl 21685
law 21688
subst 21687 59 64 12985 21689
= 1 21686
spec 84 17 12990
subst 21691 21685 21674 21692 21689
subst 21682 21685 21683 21690 21693
subst 21682 21683 21537 21684 21694
refl 21679
law 21696
subst 21681 21674 21537 21695 21697
+ 1 21676
= 21677 21699
refl 21675
law 21701
subst 21700 9327 5 19358 21702
subst 21678 21679 21672 21698 21703
spec 19365 12982 19366
subst 21671 21675 21672 21704 21705
subst 21671 21672 21538 21673 21706
= 21181 70
refl 636
law 21709
subst 21708 635 21197 21413 21710
subst 21668 21669 21538 21707 21711
refl 637
law 21713
subst 21667 636 21538 21712 21714
subst 21632 21633 21539 21666 21715
refl 638
law 21717
subst 21631 637 21539 21716 21718
subst 21536 21540 21190 21630 21719
refl 639
law 21721
subst 21535 638 21190 21720 21722
subst 21185 21517 21454 21534 21723
subst 21185 21454 21191 21516 21724
subst 21185 21191 641 21453 21725
gen 21726
gen 21727
gen 21728
mp 645 21179 21729
intro 21730
* 16103 5
* 16709 1
s 21733
= 21732 21734
imp 21735 89
all 21736
imp 21737 89
imp 21738 89
all 21739
imp 21740 89
= 58 248
imp 21742 89
all 21743
spec 17472 193 2905
spec 474 1 2905
mp 474 21745 21746
imp 863 186
imp 17335 21748
spec 20845 17 20846
spec 21749 112 21750
+ 193 5
= 21752 17
spec 654 5 2905
+ 6 17
= 21755 1
+ 51 13
+ 168 5
= 1 21758
= 21758 1
+ 51 17
+ 21761 5
= 21762 1
+ 51 18
= 21764 470
refl 6684
law 21766
subst 21765 8 13 19506 21767
+ 21761 1
+ 51 25
= 21769 21770
spec 6686 5 6687
spec 21771 1 21772
subst 21763 6684 21757 21768 21773
= 21758 13
= 168 1
spec 18710 51 18711
+ 17 51
= 1 21778
= 21778 1
s 9066
= 21781 193
refl 6659
law 21783
subst 21782 6658 5 9322 21784
addS 5 0
law 21786
subst 21780 6659 6 21785 21787
refl 6653
law 21789
subst 21779 6653 6 21788 21790
subst 21776 6653 6636 21777 21791
refl 7
law 21793
subst 21775 6 6636 21792 21794
subst 21760 6683 21757 21774 21795
subst 21759 7 21757 21796 21794
+ 470 5
spec 6686 1 6687
spec 6685 5 21799
= 21755 42
refl 21752
law 21802
subst 21801 193 470 6672 21803
subst 21756 21798 21757 21800 21804
subst 21756 21757 7 21797 21805
subst 21756 7 17 2905 21806
mp 21753 21754 21807
intro 21808
mp 656 21751 21809
mp 1780 21810 2905
mp 5233 21747 21811
* 17618 5
s 21102
= 21813 21814
imp 21815 89
all 21816
imp 21817 89
imp 21818 89
all 21819
imp 21820 89
* 16103 1
* 16102 16102
* 16102 21823
s 21824
= 21822 21825
imp 21826 89
all 21827
= 470 16102
imp 21829 89
all 21830
imp 21831 89
spec 584 613 2905
spec 10390 248 10391
mp 10380 21834 10393
mp 17519 21835 2905
mp 21832 21833 21836
* 310 312
s 21838
* 21839 5
s 21087
= 21840 21841
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
* 349 17
* 349 17617
* 21849 21850
+ 21851 5
* 17618 21852
= 21853 21814
imp 21854 89
all 21855
imp 21856 89
* 387 16102
* 5215 21858
+ 21859 1
spec 21846 21860 2905
* 16103 21860
* 16709 21859
s 21863
= 21862 21864
spec 21855 21859 2905
= 21853 1
* 16103 21859
+ 21868 21822
* 17618 21851
+ 21870 21813
= 21871 1
+ 21868 21825
* 17617 17617
* 17617 21874
s 21875
+ 21870 21876
= 21877 1
* 745 21859
s 21879
+ 21868 21880
* 16647 21851
s 21882
+ 21870 21883
= 21884 1
+ 16103 745
* 21886 21859
s 21887
+ 17618 16647
* 21889 21851
s 21890
* 1 21851
s 21892
= 21891 21893
= 1 16738
= 16738 1
+ 387 168
* 21897 389
s 21898
+ 349 387
* 21900 351
s 21901
= 21902 1
+ 16102 745
s 21904
= 1 21889
+ 17618 1
+ 17617 1
s 21908
= 21907 21909
spec 11 16102 2905
spec 21910 745 21911
refl 21886
law 21913
subst 21906 21886 21905 21912 21914
= 21902 193
* 21900 1
+ 799 541
= 21917 21918
* 6628 1
+ 10522 59
= 21920 21921
all 21922
spec 80 387 2905
spec 21923 168 21924
spec 21919 389 21925
refl 21899
law 21927
subst 21916 21898 21904 21926 21928
subst 21903 21905 21886 21915 21929
s 10189
= 16738 21931
s 1465
= 1 21900
addS 387 17
law 21935
refl 21897
law 21937
subst 21934 21897 21933 21936 21938
= 310 193
+ 349 112
= 1 21941
refl 1465
law 21943
subst 21942 1465 127 2905 21944
refl 349
law 21946
subst 21940 127 1465 21945 21947
subst 5284 21933 21897 21939 21948
refl 16709
law 21950
subst 21932 349 21897 21949 21951
subst 21896 21899 21886 21930 21952
subst 21895 16709 21886 21953 21951
refl 21888
law 21955
subst 21894 21886 16709 21954 21956
+ 21868 21879
s 21958
+ 21870 21882
s 21960
= 21961 193
= 1 21890
* 21889 1
* 17618 1
* 16647 1
+ 21965 21966
= 21964 21967
+ 21839 5
* 21969 1
* 21839 1
+ 21971 59
= 21970 21972
all 21973
spec 80 16103 2905
spec 21974 745 21975
spec 21968 21859 21976
refl 21887
law 21978
subst 21963 21887 21958 21977 21979
refl 21959
law 21981
subst 21962 21958 21887 21980 21982
addS 21868 21879
law 21984
subst 21885 21959 21888 21983 21985
subst 21885 21888 21864 21957 21986
+ 21870 193
= 21877 21988
= 1 21882
= 21882 1
* 168 5215
* 389 21858
* 21992 21993
* 351 21850
* 1 21995
= 21996 21875
* 387 21849
= 1 21998
= 21998 1
* 387 287
* 349 15870
= 22002 799
refl 22001
law 22004
subst 22003 287 389 2905 22005
+ 21541 12207
+ 9493 22007
+ 5 22008
= 1 22002
= 22002 1
+ 5 9493
* 20046 22012
* 5257 19907
= 22014 1
+ 22012 22007
+ 19907 1
+ 17 21248
= 22017 22018
spec 19246 9493 19247
spec 22019 22007 22020
* 51 22012
* 112 22012
+ 22022 22023
* 51 19907
* 127 19907
+ 22025 22026
= 22027 1
+ 22012 22023
+ 19907 22026
= 22030 22017
= 22026 1
+ 12207 21541
+ 1 12253
= 21220 22034
spec 15 12207 2905
spec 22035 21541 22036
* 112 9493
+ 148 22038
* 127 9495
+ 146 22040
= 22041 1
+ 12207 22038
+ 12253 22040
= 22044 21220
= 22040 1
* 5 586
* 17 14055
= 22048 70
refl 22047
law 22050
subst 22049 586 9495 20280 22051
* 12207 17
* 12253 1
* 17 4059
= 22054 22055
spec 9519 112 9520
spec 22056 17 22057
* 148 17
* 146 112
= 22060 9527
refl 22059
law 22062
subst 22061 148 12207 20612 22063
= 1 22060
* 146 1
* 127 70
= 22066 22067
spec 12705 5 12706
spec 22068 17 22069
subst 22065 22059 22038 22070 22063
subst 22046 22059 22053 22064 22071
subst 22046 22053 22047 22058 22072
subst 22046 22047 21541 22052 22073
refl 22043
law 22075
subst 22045 22038 21541 22074 22076
+ 1 22040
= 22041 22078
refl 22039
law 22080
subst 22079 148 12207 20612 22081
subst 22042 22043 22033 22077 22082
* 127 25
+ 146 4059
= 22084 22085
* 248 8
+ 9523 4352
= 22087 22088
all 22089
spec 74 112 2905
spec 22090 5 22091
spec 22086 9493 22092
subst 22032 22039 22033 22083 22093
subst 22032 22033 22007 22037 22094
refl 22029
law 22096
subst 22031 22023 22007 22095 22097
+ 1 22026
= 22027 22099
= 22025 1
* 51 9493
+ 252 22102
+ 11574 20657
= 22104 1
+ 5 22102
+ 17 20657
= 22107 25
spec 56 9493 2905
refl 22106
law 22110
subst 22108 22102 9493 22109 22111
+ 1 20657
= 22104 22113
refl 22103
law 22115
subst 22114 252 5 13040 22116
subst 22105 22106 22012 22112 22117
spec 20677 9493 20678
subst 22101 22103 22012 22118 22119
refl 22024
law 22121
subst 22100 22022 22012 22120 22122
subst 22028 22029 22016 22098 22123
spec 20772 22012 20773
subst 22015 22024 22016 22124 22125
subst 22015 22016 22009 22021 22126
* 20046 287
* 5257 15870
= 22129 20770
= 15870 1
* 21761 5
* 20046 17
= 22133 1
+ 252 69
+ 11574 586
= 22136 1
+ 5 69
+ 17 586
= 22139 25
refl 22138
law 22141
subst 22140 69 9493 9552 22142
= 22136 21566
refl 22135
law 22145
subst 22144 252 5 13040 22146
subst 22137 22138 22012 22143 22147
= 20751 20754
spec 11638 17 11639
spec 22149 5 22150
subst 22134 22135 22012 22148 22151
= 15870 12982
= 387 1
spec 17150 51 17151
= 1 20235
= 20235 1
= 20239 193
add0 17
law 22159
refl 21781
law 22161
subst 22158 9066 17 22160 22162
addS 17 0
law 22164
subst 22157 21781 168 22163 22165
refl 21778
law 22167
subst 22156 21778 168 22166 22168
subst 22154 21778 21761 22155 22169
refl 287
law 22171
subst 22153 168 21761 22170 22172
subst 22131 22132 22012 22152 22173
refl 22128
law 22175
subst 22130 287 22012 22174 22176
* 1 15870
= 22002 22178
subst 22179 387 20046 20252 22005
subst 22011 22128 22013 22177 22180
subst 22011 22013 22009 22127 22181
subst 22010 22001 22009 22182 22005
+ 5 12207
* 21761 22184
+ 17 12253
* 20046 22186
= 22187 1
+ 9493 21541
+ 22184 22189
+ 9495 21640
+ 22186 22191
= 22192 1
+ 12207 22189
+ 5 22194
+ 12253 22191
+ 17 22196
= 22197 25
= 22196 1
+ 9493 22033
+ 12253 21640
+ 9495 22201
= 22202 21248
refl 22200
law 22204
subst 22203 22033 22007 22037 22205
+ 12253 21248
+ 9495 21220
= 22207 22208
+ 12209 8
+ 12209 1
+ 5 22211
= 22210 22212
all 22213
spec 34 12207 2905
spec 22214 9493 22215
spec 22209 21541 22216
subst 22199 22200 22008 22206 22217
refl 22195
law 22219
subst 22198 22194 22008 22218 22220
+ 22186 1
+ 17 21220
= 22222 22223
spec 19246 12207 19247
spec 22224 22189 22225
subst 22193 22195 22009 22221 22226
* 51 22184
* 17 22184
+ 22228 22229
* 51 22186
* 112 22186
+ 22231 22232
= 22233 1
+ 22184 22229
+ 22186 22232
= 22236 22222
= 22232 1
+ 69 21676
* 112 12253
+ 586 22240
= 22241 1
+ 9493 21676
+ 9495 22240
= 22244 21248
= 22240 1
* 9493 112
spec 9561 112 9562
* 586 127
= 22249 12796
refl 21686
law 22251
subst 22250 69 9493 9552 22252
= 1 22249
spec 21584 112 21585
subst 22254 21686 21676 22255 22252
subst 22246 21686 22247 22253 22256
subst 22246 22247 21541 22248 22257
refl 22243
law 22259
subst 22245 21676 21541 22258 22260
+ 1 22240
= 22241 22262
refl 22239
law 22264
subst 22263 69 9493 9552 22265
subst 22242 22243 22189 22261 22266
* 112 25
+ 586 492
= 22268 22269
spec 20105 5 20106
spec 22270 12207 22271
subst 22238 22239 22189 22267 22272
refl 22235
law 22274
subst 22237 22229 22189 22273 22275
+ 1 22232
= 22233 22277
= 22231 1
+ 252 21345
* 51 12253
+ 11574 22281
= 22282 1
+ 5 21345
+ 17 22281
= 22285 25
spec 56 12207 2905
refl 22284
law 22288
subst 22286 21345 12207 22287 22289
+ 1 22281
= 22282 22291
refl 22280
law 22293
subst 22292 252 5 13040 22294
subst 22283 22284 22184 22290 22295
spec 20677 12207 20678
subst 22279 22280 22184 22296 22297
refl 22230
law 22299
subst 22278 22228 22184 22298 22300
subst 22234 22235 22190 22276 22301
spec 22149 22184 22150
subst 22188 22230 22190 22302 22303
subst 22188 22190 22009 22227 22304
* 21761 5215
* 20046 21849
= 22307 20751
= 21849 1
* 20046 5
* 5257 17
= 22311 1
+ 252 148
+ 11574 146
= 22314 1
+ 5 148
+ 17 146
= 22317 25
refl 22316
law 22319
subst 22318 148 12207 20612 22320
+ 1 146
= 22314 22322
refl 22313
law 22324
subst 22323 252 5 13040 22325
subst 22315 22316 22184 22321 22326
spec 20772 5 20773
subst 22312 22313 22184 22327 22328
= 21849 12982
refl 5215
law 22331
subst 22330 387 20046 20252 22332
subst 22309 22310 22184 22329 22333
refl 22306
law 22335
subst 22308 5215 22184 22334 22336
* 1 21849
= 21998 22338
refl 21992
law 22340
subst 22339 168 21761 22170 22341
subst 22000 22306 22185 22337 22342
subst 22000 22185 22009 22305 22343
subst 22000 22009 22001 22183 22344
subst 22000 22001 16102 22006 22345
subst 21999 21992 16102 22346 22341
* 17617 1
= 22348 21875
= 1 21995
= 21995 1
* 389 387
* 22352 16102
* 351 349
* 22354 17617
* 1 17617
= 22355 22356
spec 10203 387 10204
refl 22353
law 22359
subst 22357 22352 16102 22358 22360
= 1 22355
* 22354 1
* 351 799
= 22363 22364
spec 10234 387 10235
spec 22365 16102 22366
subst 22362 22353 21993 22367 22360
subst 22351 22353 21823 22361 22368
refl 21993
law 22370
subst 22350 21993 21823 22369 22371
refl 21824
law 22373
subst 22349 21823 21993 22372 22374
subst 21997 16102 21992 22347 22375
* 21849 1
* 16647 22377
* 21998 9475
= 22378 22379
* 16693 59
* 796 13255
= 22381 22382
all 22383
* 11549 59
* 1386 70
= 22385 22386
all 22387
all 22388
spec 592 168 2905
spec 22389 389 22390
spec 22384 5215 22391
spec 22380 21858 22392
subst 21991 21994 21824 22376 22393
refl 21879
law 22395
subst 21990 21879 21824 22394 22396
refl 21873
law 22398
subst 21989 21824 21879 22397 22399
subst 21878 21881 21864 21987 22400
+ 21870 1
= 21871 22402
refl 21869
law 22404
subst 22403 21822 21825 2905 22405
subst 21872 21873 21864 22401 22406
+ 21851 1
* 17618 22408
+ 21870 21965
= 22409 22410
* 21839 8
+ 21840 21971
= 22412 22413
all 22414
spec 74 16103 2905
spec 22415 21859 22416
spec 22411 1 22417
subst 21867 21869 21864 22407 22418
mp 21865 21866 22419
intro 22420
mp 21857 21861 22421
intro 22422
mp 21848 2905 22423
intro 22424
gen 22425
mp 21828 21837 22426
intro 22427
dne 22428
mp 21821 2905 22429
intro 22430
gen 22431
mp 21744 21812 22432
intro 22433
dne 22434
mp 21741 2905 22435
intro 22436
gen 22437
mp 611 2905 22438
intro 22439
dne 22440
intro 22441
intro 22442
intro 22443
intro 22444
gen 22445
gen 22446
gen 22447
gen 22448
mp 634 21731 22449
intro 22450
* 14055 69
= 22452 1
* 112 83
* 112 69
* 127 22455
= 22456 1
* 112 12938
* 146 148
= 1 22459
spec 22068 70 22069
refl 588
law 22462
subst 22460 588 22458 22461 22463
= 22456 4059
= 22455 1
* 17 148
= 1 22467
= 22467 1
= 22467 70
refl 12938
law 22471
subst 22470 70 12982 21297 22472
subst 22469 21674 21537 21695 22473
subst 22468 12938 21537 22474 22472
* 17 64
= 22038 1
* 1 69
= 22047 59
refl 22478
law 22480
subst 22479 69 9493 9552 22481
* 12982 5
spec 21291 5 21292
* 70 5
= 22059 12982
refl 22485
law 22487
subst 22486 70 12982 21297 22488
= 1 22059
spec 9518 5 21302
subst 22490 22485 22476 22491 22488
subst 22477 22485 22483 22489 22492
subst 22477 22483 22478 22484 22493
subst 22477 22478 21537 22482 22494
= 22455 492
refl 83
law 22497
subst 22496 59 64 12985 22498
subst 22466 22476 21537 22495 22499
subst 22466 21537 12938 22475 22500
refl 22454
law 22502
subst 22465 83 12938 22501 22503
subst 22457 22458 588 22464 22504
spec 20588 59 20589
subst 22453 22454 588 22505 22506
gen 22507
gen 22508
gen 22509
gen 22510
mp 593 22451 22511
intro 22512
spec 575 1 2905
mp 483 22514 2905
* 17 21186
s 22516
= 1413 22517
imp 22518 89
all 22519
imp 22520 89
s 59
* 6 22522
= 22523 579
spec 22519 22522 2905
s 64
* 193 22526
* 1 1
* 1 22528
s 22529
= 22527 22530
subst 5394 5 193 2905 6009
* 6 5
s 22533
* 16335 22534
= 22535 1
+ 22528 22529
+ 22528 22537
+ 22528 22538
+ 1 22539
+ 1 22540
+ 1 22541
+ 51 22542
+ 51 22543
* 193 193
* 193 22545
s 22546
* 6 6
* 6 22548
s 22549
= 1 22550
= 22550 1
+ 22543 51
+ 577 578
+ 577 22554
+ 577 22555
+ 5 22556
+ 5 22557
+ 5 22558
+ 51 22559
+ 22560 51
= 22561 1
+ 22542 51
+ 51 22563
+ 22559 51
+ 51 22565
= 22566 470
= 22565 1
+ 51 22541
+ 1 22569
spec 20707 22541 20709
+ 22541 51
+ 1 22572
+ 22558 51
+ 5 22574
= 22575 8
= 22574 1
+ 51 22540
+ 1 22578
spec 20707 22540 20709
+ 22540 51
+ 1 22581
+ 22557 51
+ 5 22583
= 22584 8
= 22583 1
+ 51 22539
+ 1 22587
spec 20707 22539 20709
+ 22539 51
+ 1 22590
+ 22556 51
+ 5 22592
= 22593 8
= 22592 1
+ 51 22538
+ 22528 22596
+ 577 470
+ 577 1
+ 51 22599
= 22598 22600
+ 21186 8
+ 21186 1
+ 5 22603
= 22602 22604
all 22605
spec 34 22528 2905
spec 22606 51 22607
spec 22601 22538 22608
+ 22538 51
+ 22528 22610
+ 22555 51
+ 577 22612
= 22613 22599
= 22612 1
+ 51 22537
+ 22528 22616
spec 22601 22537 22608
+ 22537 51
+ 22528 22619
+ 22554 51
+ 577 22621
= 22622 22599
= 22621 1
+ 51 22529
+ 22528 22625
spec 22601 22529 22608
+ 22529 51
+ 22528 22628
+ 578 51
+ 577 22630
= 22631 22599
+ 578 1
+ 1 578
= 22633 22634
spec 15 22529 2905
spec 22635 51 22636
refl 22629
law 22638
subst 22632 22628 22625 22637 22639
+ 22554 1
+ 577 22633
= 22641 22642
+ 21186 5
+ 22644 1
= 22645 22602
all 22646
spec 23 22528 2905
spec 22647 22529 22648
spec 22643 51 22649
subst 22624 22629 22626 22640 22650
subst 22624 22626 22616 22627 22651
refl 22620
law 22653
subst 22623 22619 22616 22652 22654
+ 22555 1
+ 577 22641
= 22656 22657
spec 22647 22537 22648
spec 22658 51 22659
subst 22615 22620 22617 22655 22660
subst 22615 22617 22596 22618 22661
refl 22611
law 22663
subst 22614 22610 22596 22662 22664
+ 22556 1
+ 577 22656
= 22666 22667
spec 22647 22538 22648
spec 22668 51 22669
subst 22595 22611 22597 22665 22670
subst 22595 22597 22587 22609 22671
refl 22591
law 22673
subst 22594 22590 22587 22672 22674
+ 22557 1
+ 5 22666
= 22676 22677
spec 22 22539 19287
spec 22678 51 22679
subst 22586 22591 22588 22675 22680
subst 22586 22588 22578 22589 22681
refl 22582
law 22683
subst 22585 22581 22578 22682 22684
+ 22558 1
+ 5 22676
= 22686 22687
spec 22 22540 19287
spec 22688 51 22689
subst 22577 22582 22579 22685 22690
subst 22577 22579 22569 22580 22691
refl 22573
law 22693
subst 22576 22572 22569 22692 22694
+ 22559 1
+ 5 22686
= 22696 22697
spec 22 22541 19287
spec 22698 51 22699
subst 22568 22573 22570 22695 22700
subst 22568 22570 22543 22571 22701
refl 22564
law 22703
subst 22567 22563 22543 22702 22704
+ 22560 1
+ 51 22696
= 22706 22707
spec 6686 22542 6687
spec 22708 51 22709
subst 22562 22564 22544 22705 22710
s 22543
= 1 22561
+ 22543 0
s 22714
+ 22560 0
s 22716
= 22717 193
add0 22543
law 22719
refl 22715
law 22721
subst 22718 22714 22543 22720 22722
addS 22543 0
law 22724
subst 22562 22715 22712 22723 22725
refl 22553
law 22727
subst 22713 22553 22712 22726 22728
= 22550 193
= 22549 1
+ 1 22528
+ 1 22732
+ 51 22733
* 470 22734
+ 5 577
+ 5 22736
+ 51 22737
* 6636 22738
= 22739 1
+ 1 22538
+ 22734 22741
+ 5 22555
+ 22738 22743
= 22744 1
+ 22733 22741
+ 51 22746
+ 22737 22743
+ 51 22748
= 22749 470
= 22748 1
+ 22732 22741
+ 1 22752
+ 22736 22743
+ 5 22754
= 22755 8
= 22754 1
+ 22528 22741
+ 1 22758
+ 577 22743
+ 5 22760
= 22761 8
+ 577 8
+ 5 22599
= 22763 22764
spec 22606 1 22607
spec 22765 22538 22766
refl 22759
law 22768
subst 22762 22758 22540 22767 22769
+ 22736 1
= 22771 22764
spec 22 22528 19287
spec 22772 22741 22773
subst 22757 22759 22541 22770 22774
refl 22753
law 22776
subst 22756 22752 22541 22775 22777
+ 22737 1
+ 5 22771
= 22779 22780
spec 22 22732 19287
spec 22781 22741 22782
subst 22751 22753 22542 22778 22783
refl 22747
law 22785
subst 22750 22746 22542 22784 22786
+ 22738 1
+ 51 22779
= 22788 22789
spec 6686 22733 6687
spec 22790 22741 22791
subst 22745 22747 22543 22787 22792
* 51 22734
* 1 22734
+ 22794 22795
* 51 22738
* 5 22738
+ 22797 22798
= 22799 1
+ 22734 22795
+ 22738 22798
= 22802 22788
= 22798 1
* 1 22733
+ 52 22805
* 5 22737
+ 9327 22807
= 22808 1
+ 1 22805
+ 5 22807
= 22811 8
= 22807 1
* 1 22732
+ 22528 22814
* 5 22736
+ 577 22816
= 22817 22599
* 5 8
+ 577 59
= 22819 22820
spec 73 1 19386
spec 22821 22528 22822
refl 22815
law 22824
subst 22818 22814 22537 22823 22825
spec 22821 22732 22822
subst 22813 22815 22538 22826 22827
refl 22810
law 22829
subst 22812 22805 22538 22828 22830
+ 1 22807
= 22808 22832
refl 22806
law 22834
subst 22833 52 1 9330 22835
subst 22809 22810 22741 22831 22836
spec 19400 22733 19401
subst 22804 22806 22741 22837 22838
refl 22801
law 22840
subst 22803 22795 22741 22839 22841
+ 1 22798
= 22799 22843
= 22797 1
* 51 22733
+ 21342 22846
* 51 22737
+ 21342 22848
= 22849 1
+ 51 22846
+ 51 22848
= 22852 470
= 22848 1
* 51 22732
+ 55 22855
* 51 22736
+ 252 22857
= 22858 1
+ 1 22855
+ 5 22857
= 22861 8
= 22857 1
* 51 22528
+ 55 22864
* 51 577
+ 252 22866
= 22867 1
+ 1 22864
+ 5 22866
= 22870 8
spec 56 22528 2905
refl 22869
law 22873
subst 22871 22864 22528 22872 22874
+ 1 22866
= 22867 22876
refl 22865
law 22878
subst 22877 55 1 13421 22879
subst 22868 22869 22732 22875 22880
spec 12873 1 12874
spec 12872 22528 22882
subst 22863 22865 22732 22881 22883
refl 22860
law 22885
subst 22862 22855 22732 22884 22886
+ 1 22857
= 22858 22888
refl 22856
law 22890
subst 22889 55 1 13421 22891
subst 22859 22860 22733 22887 22892
spec 12872 22732 22882
subst 22854 22856 22733 22893 22894
refl 22851
law 22896
subst 22853 22846 22733 22895 22897
+ 1 22848
= 22849 22899
refl 22847
law 22901
subst 22900 21342 51 21357 22902
subst 22850 22851 22734 22898 22903
spec 21364 22733 21365
subst 22845 22847 22734 22904 22905
refl 22796
law 22907
subst 22844 22794 22734 22906 22908
subst 22800 22801 22742 22842 22909
spec 11638 1 11639
spec 11637 22734 22911
subst 22740 22796 22742 22910 22912
subst 22740 22742 22543 22793 22913
* 470 22545
* 6636 22548
= 22916 11635
= 22548 1
* 470 470
* 6636 6636
= 22920 1
+ 470 22732
spec 6685 22732 21799
* 1 470
+ 21362 22924
* 51 6636
* 5 6636
+ 22926 22927
= 22928 1
+ 470 22924
+ 6636 22927
= 22931 6683
= 22927 1
+ 52 22528
+ 9327 577
+ 1 577
= 22935 22936
refl 22934
law 22938
subst 22937 52 1 9330 22939
spec 19400 1 19401
subst 22933 22934 22732 22940 22941
refl 22930
law 22943
subst 22932 22924 22732 22942 22944
+ 1 22927
= 22928 22946
= 22926 1
+ 21342 252
= 22949 1
+ 51 55
+ 51 252
= 22952 470
refl 22951
law 22954
subst 22953 55 1 13421 22955
+ 1 252
= 22949 22957
refl 21363
law 22959
subst 22958 21342 51 21357 22960
subst 22950 22951 470 22956 22961
spec 21364 1 21365
subst 22948 21363 470 22962 22963
refl 22925
law 22965
subst 22947 21362 470 22964 22966
subst 22929 22930 22922 22945 22967
spec 11637 470 22911
subst 22921 22925 22922 22968 22969
subst 22921 22922 22734 22923 22970
* 470 193
* 6636 6
= 22973 11635
refl 22972
law 22975
subst 22974 193 470 6672 22976
* 1 6
= 22548 22978
refl 22545
law 22980
subst 22979 193 470 6672 22981
subst 22918 22972 22919 22977 22982
subst 22918 22919 22734 22971 22983
refl 22915
law 22985
subst 22917 22545 22734 22984 22986
* 1 22548
= 22549 22988
refl 22546
law 22990
subst 22989 193 470 6672 22991
subst 22731 22915 22735 22987 22992
subst 22731 22735 22543 22914 22993
refl 22547
law 22995
subst 22730 22546 22543 22994 22996
subst 22552 22712 22553 22729 22997
subst 22552 22553 22544 22711 22998
subst 22551 22547 22544 22999 22996
+ 51 470
+ 51 22732
* 23001 23002
+ 51 6636
+ 51 22736
* 23004 23005
= 23006 1
+ 1 22741
+ 51 23008
+ 23002 23009
+ 5 22743
+ 51 23011
+ 23005 23012
= 23013 1
+ 22732 23009
+ 51 23015
+ 22736 23012
+ 51 23017
= 23018 470
= 23017 1
+ 22528 23009
+ 1 23021
+ 577 23012
+ 5 23023
= 23024 8
= 23023 1
+ 22528 23008
+ 51 23027
+ 577 23011
+ 51 23029
= 23030 470
= 23029 1
spec 22765 22741 22766
subst 23032 22759 22541 22770 23033
refl 23028
law 23035
subst 23031 23027 22541 23034 23036
spec 22601 23008 22608
subst 23026 23028 22569 23037 23038
refl 23022
law 23040
subst 23025 23021 22569 23039 23041
spec 22772 23009 22773
subst 23020 23022 22570 23042 23043
subst 23020 22570 22543 22571 23044
refl 23016
law 23046
subst 23019 23015 22543 23045 23047
+ 23005 1
+ 51 22771
= 23049 23050
spec 6686 22732 6687
spec 23051 23009 23052
subst 23014 23016 22544 23048 23053
* 51 23002
* 470 23002
+ 23055 23056
* 51 23005
* 6636 23005
+ 23058 23059
= 23060 1
+ 23002 23056
+ 23005 23059
= 23063 23049
= 23059 1
+ 1 22537
+ 23002 23066
+ 5 22554
+ 23005 23068
= 23069 1
+ 22732 23066
+ 51 23071
+ 22736 23068
+ 51 23073
= 23074 470
= 23073 1
+ 22528 23066
+ 1 23077
+ 577 23068
+ 5 23079
= 23080 8
spec 22765 22537 22766
refl 23078
law 23083
subst 23081 23077 22741 23082 23084
spec 22772 23066 22773
subst 23076 23078 23008 23085 23086
refl 23072
law 23088
subst 23075 23071 23008 23087 23089
spec 23051 23066 23052
subst 23070 23072 23009 23090 23091
* 1 23002
+ 23055 23093
* 5 23005
+ 23058 23095
= 23096 1
+ 23002 23093
+ 23005 23095
= 23099 23049
= 23095 1
+ 52 22814
+ 9327 22816
= 23103 1
+ 1 22814
+ 5 22816
= 23106 8
refl 23105
law 23108
subst 23107 22814 22537 22823 23109
+ 1 22816
= 23103 23111
refl 23102
law 23113
subst 23112 52 1 9330 23114
subst 23104 23105 23066 23110 23115
spec 19400 22732 19401
subst 23101 23102 23066 23116 23117
refl 23098
law 23119
subst 23100 23093 23066 23118 23120
+ 1 23095
= 23096 23122
= 23058 1
+ 21342 22855
+ 21342 22857
= 23126 1
+ 51 22855
+ 51 22857
= 23129 470
refl 23128
law 23131
subst 23130 22855 22732 22884 23132
= 23126 22888
refl 23125
law 23135
subst 23134 21342 51 21357 23136
subst 23127 23128 23002 23133 23137
spec 21364 22732 21365
subst 23124 23125 23002 23138 23139
refl 23094
law 23141
subst 23123 23055 23002 23140 23142
subst 23097 23098 23067 23121 23143
spec 11637 23002 22911
subst 23065 23094 23067 23144 23145
subst 23065 23067 23009 23092 23146
refl 23062
law 23148
subst 23064 23056 23009 23147 23149
+ 1 23059
= 23060 23151
refl 23057
law 23153
subst 23152 23055 23002 23140 23154
subst 23061 23062 23010 23150 23155
* 23004 1
+ 55 11635
= 23157 23158
spec 11638 470 11639
spec 23159 23002 23160
subst 23007 23057 23010 23156 23161
subst 23007 23010 22544 23054 23162
* 193 1
s 23164
* 23001 23165
* 23004 22534
= 23167 23157
= 22534 1
+ 22732 51
+ 22736 51
= 23171 1
+ 51 22528
+ 1 23173
spec 20707 22528 20709
+ 22528 51
+ 1 23176
+ 577 51
+ 5 23178
= 23179 8
= 22599 22936
spec 15 22528 2905
spec 23181 51 23182
refl 23177
law 23184
subst 23180 23176 23173 23183 23185
spec 22772 51 22773
subst 23172 23177 23174 23186 23187
subst 23172 23174 23002 23175 23188
s 22732
= 1 23171
+ 22732 0
s 23192
+ 22736 0
s 23194
= 23195 193
add0 22732
law 23197
refl 23193
law 23199
subst 23196 23192 22732 23198 23200
addS 22732 0
law 23202
subst 23172 23193 23190 23201 23203
refl 23170
law 23205
subst 23191 23170 23190 23204 23206
= 22534 193
= 22533 1
* 470 1
* 6636 5
= 23211 1
+ 55 22528
+ 252 577
= 23214 22936
refl 23213
law 23216
subst 23215 55 1 13421 23217
spec 11637 1 22911
subst 23212 23213 22732 23218 23219
= 22533 64
refl 23164
law 23222
subst 23221 193 470 6672 23223
subst 23209 23210 22732 23220 23224
refl 23165
law 23226
subst 23208 23164 22732 23225 23227
subst 23169 23190 23170 23207 23228
subst 23169 23170 23002 23189 23229
refl 23166
law 23231
subst 23168 23165 23002 23230 23232
* 1 22534
= 22535 23234
s 193
= 16335 1
+ 470 51
+ 6636 51
= 23239 1
+ 51 6650
+ 51 6653
= 23242 470
refl 23241
law 23244
subst 23243 6650 470 6652 23245
spec 6685 51 21799
subst 23240 23241 23001 23246 23247
s 470
= 1 23239
+ 470 0
s 23251
+ 6636 0
s 23253
= 23254 193
add0 470
law 23256
refl 23252
law 23258
subst 23255 23251 470 23257 23259
addS 470 0
law 23261
subst 23240 23252 23249 23260 23262
refl 23238
law 23264
subst 23250 23238 23249 23263 23265
= 16335 193
refl 23236
law 23268
subst 23267 193 470 6672 23269
subst 23237 23249 23238 23266 23270
subst 23237 23238 23001 23248 23271
* 23236 23165
refl 23273
law 23274
subst 23235 23236 23001 23272 23275
subst 22536 23166 23003 23233 23276
subst 22536 23003 22544 23163 23277
subst 22536 22544 22547 23000 23278
subst 22531 193 5 22532 23279
mp 22524 22525 23280
intro 23281
mp 22521 2905 23282
intro 23283
gen 23284
mp 196 22515 23285
intro 23286
dne 23287
intro 23288
gen 23289
mp 585 22513 23290
intro 23291
spec 9383 1 9384
mp 483 23293 2905
mp 6933 23294 6975
intro 23295
mp 192 6987 23296
intro 23297
gen 23298
mp 576 23292 23299
intro 23300
imp 563 89
all 23302
= 18004 17
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
imp 844 23308
imp 23309 89
imp 23310 89
all 23311
imp 23312 89
* 193 5
spec 553 23314 2905
spec 23313 17 23315
imp 852 89
all 23317
imp 23318 89
spec 23317 1 2905
imp 18011 852
* 614 1
+ 23322 5
= 23323 389
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
imp 15835 23328
imp 23329 89
imp 23330 15844
all 23331
= 556 351
imp 23333 89
all 23334
imp 23335 89
imp 23336 89
imp 277 23337
imp 23338 89
= 351 279
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
imp 277 23344
imp 23345 89
imp 23339 23346
all 23347
all 23348
spec 567 112 2905
spec 23349 17 23350
spec 23332 5 23351
spec 23321 1 23352
mp 563 23353 2905
mp 286 23320 23354
intro 23355
mp 23319 2905 23356
intro 23357
gen 23358
mp 23303 23316 23359
intro 23360
dne 23361
gen 23362
gen 23363
gen 23364
mp 574 23301 23365
intro 23366
mp 562 2905 18150
intro 23368
dne 23369
mp 277 2905 23370
mp 560 2905 2905
intro 23372
intro 23373
mp 562 2905 23374
intro 23375
dne 23376
spec 697 1 2905
= 1 18163
subst 23379 556 127 2905 18171
subst 14284 556 279 18172 23380
mp 280 23378 23381
intro 23382
mp 699 2905 23383
intro 23384
gen 23385
mp 559 23377 23386
intro 23387
dne 23388
mp 283 23371 23389
intro 23390
intro 23391
gen 23392
gen 23393
gen 23394
gen 23395
mp 568 23367 23396
intro 23397
= 542 168
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
imp 540 23403
imp 23404 89
imp 23405 89
all 23406
imp 23407 89
imp 552 23408
all 23409
= 7 168
imp 23411 89
all 23412
imp 23413 89
+ 1413 5
= 23415 0
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
imp 23414 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
ind 552
+ 58 0
= 23427 0
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
imp 474 23432
imp 23433 89
spec 23423 0 2905
mp 474 2905 21746
* 193 0
+ 23437 0
= 23438 0
spec 23429 0 2905
* 6 0
+ 23441 0
= 23442 1
mul0 193
law 23444
add0 23437
law 23446
subst 23443 23437 0 23445 23447
mp 23439 23440 23448
intro 23449
mp 23431 23436 23450
intro 23451
mp 23434 23435 23452
intro 23453
mp 23425 23426 23454
+ 799 5
= 23456 387
imp 23457 89
all 23458
imp 23459 89
imp 23460 89
imp 5900 23461
imp 23462 89
imp 23463 89
all 23464
imp 23465 89
mp 546 2905 2905
intro 23467
intro 23468
mp 548 2905 23469
intro 23470
dne 23471
+ 10522 5
= 23473 349
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
imp 20950 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
= 6 387
imp 23484 89
= 7850 349
imp 23486 89
all 23487
imp 23488 89
+ 799 168
= 23490 387
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
imp 23489 23495
imp 23496 89
spec 23481 6 2905
imp 21776 89
imp 23499 7917
imp 14877 23500
spec 210 6 2905
spec 23501 387 23502
mp 17352 23503 2905
mp 23485 23504 2905
mp 23489 2905 23505
+ 541 6
= 23507 168
spec 23492 1 2905
+ 796 168
= 23510 1
s 542
s 18193
= 23513 193
refl 23512
law 23515
subst 23514 542 17 2905 23516
addS 541 5
law 23518
subst 23511 23512 168 23517 23519
mp 23508 23509 23520
intro 23521
mp 23494 23506 23522
intro 23523
mp 23497 23498 23524
intro 23525
mp 23483 2905 23526
intro 23527
+ 799 0
= 23529 387
imp 23530 89
all 23531
imp 23532 89
imp 23533 89
imp 10384 23534
imp 23535 89
spec 23481 0 2905
spec 474 112 2905
mp 10384 2905 23538
* 387 193
+ 23540 0
= 23541 168
spec 23531 193 2905
+ 18596 0
= 23544 1
+ 541 387
= 18441 1
+ 64 1
+ 64 168
= 23548 23549
= 1 349
= 1 168
refl 6
law 23553
subst 23552 6 387 2905 23554
refl 387
law 23556
subst 23551 387 6 23555 23557
+ 58 6
refl 23559
law 23560
subst 23550 6 387 23558 23561
subst 23547 23507 168 23520 23562
mulS 387 1
law 23564
add0 23540
law 23566
subst 23545 23540 23546 23565 23567
subst 23545 23546 168 23563 23568
mp 23542 23543 23569
intro 23570
mp 23533 23539 23571
intro 23572
mp 23536 23537 23573
intro 23574
mp 23483 2905 23575
intro 23576
mp 23485 23528 23577
intro 23578
dne 23579
mp 23483 2905 23580
intro 23581
gen 23582
mp 545 23472 23583
intro 23584
dne 23585
intro 23586
mp 548 2905 18332
intro 23588
dne 23589
mp 540 23587 23590
mp 23466 2905 23591
intro 23592
gen 23593
mp 551 2905 23594
intro 23595
dne 23596
intro 23597
gen 23598
mp 23410 23455 23599
gen 23600
mp 554 23398 23601
intro 23602
imp 7922 522
imp 483 23604
all 23605
imp 23606 526
imp 23607 89
imp 23608 89
imp 483 23609
imp 23610 89
imp 23611 89
all 23612
imp 23613 89
imp 534 23614
all 23615
imp 6906 522
imp 483 23617
all 23618
imp 23619 200
imp 23620 89
imp 23621 89
imp 483 23622
imp 23623 89
imp 23624 89
all 23625
imp 23626 89
ind 534
= 59 168
imp 23629 89
all 23630
imp 23631 89
imp 6906 23632
imp 483 23633
all 23634
imp 102 89
imp 23635 23636
imp 23637 89
imp 23638 89
imp 474 23639
imp 23640 89
spec 23625 193 2905
= 470 0
imp 23643 89
all 23644
imp 23645 89
spec 181 0 2905
imp 108 483
imp 479 23648
all 23649
spec 125 51 2905
spec 23650 1 23651
spec 23649 0 23652
mp 483 23653 2905
mp 6906 23654 2905
mp 23646 23647 23655
intro 23656
dne 23657
intro 23658
intro 23659
gen 23660
mp 23635 2905 23661
mp 102 23662 17986
intro 23663
mp 23638 23436 23664
intro 23665
mp 23641 23642 23666
intro 23667
mp 23627 23628 23668
= 8 349
imp 23670 89
all 23671
imp 23672 89
imp 23673 522
imp 483 23674
all 23675
imp 863 89
imp 23676 23677
imp 23678 89
imp 23679 89
imp 483 23680
imp 23681 89
imp 23682 89
all 23683
imp 23684 89
* 5 168
= 470 23686
imp 23687 89
all 23688
imp 23689 89
* 17 387
= 59 23691
imp 23692 89
all 23693
imp 23694 89
imp 7922 23695
imp 483 23696
all 23697
= 113 23686
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
imp 23698 23703
imp 23704 89
imp 23705 89
imp 23690 23706
imp 23707 89
spec 23683 22978 2905
= 470 168
imp 23710 89
all 23711
imp 23712 89
spec 490 1 2905
spec 489 6 23714
mp 483 23715 2905
spec 474 5 2905
mp 23713 23716 23717
mp 23690 2905 23718
imp 23552 89
= 70 112
imp 23721 89
all 23722
imp 23723 89
= 70 148
imp 23725 89
all 23726
imp 23727 89
imp 23724 23728
spec 503 1 2905
spec 502 5 23730
spec 23729 168 23731
imp 601 649
imp 483 23733
spec 23734 1 2905
mp 483 23735 2905
spec 505 17 21068
spec 209 168 18684
mp 7922 23738 2905
mp 23720 23739 2905
mp 540 23737 23740
mp 518 23736 23741
mp 522 23732 23742
mp 23695 2905 23743
intro 23744
= 64 23686
spec 23693 5 2905
= 12982 23691
subst 5393 1 168 2905 6012
* 1 387
= 541 23750
spec 66 168 2905
spec 23751 5 23752
subst 23748 168 1 23749 23753
mp 23746 23747 23754
intro 23755
mp 23695 2905 23756
intro 23757
mp 23720 23745 23758
intro 23759
dne 23760
intro 23761
intro 23762
gen 23763
mp 23698 2905 23764
= 8 23686
imp 23766 89
all 23767
imp 23768 89
spec 17143 1 17144
spec 18839 22978 23770
mp 121 23771 2905
spec 513 1 2905
spec 512 6 23773
mp 23713 23774 23717
mp 23769 23772 23775
mp 23702 23765 23776
intro 23777
mp 23705 23719 23778
intro 23779
mp 23708 23709 23780
intro 23781
intro 23782
mp 121 2905 2905
intro 23784
intro 23785
mp 527 2905 23786
intro 23787
dne 23788
mp 121 23783 23789
intro 23790
mp 525 2905 2905
intro 23792
intro 23793
mp 527 2905 23794
intro 23795
dne 23796
mp 525 23791 23797
intro 23798
mp 528 2905 2905
intro 23800
intro 23801
mp 530 2905 23802
intro 23803
dne 23804
mp 528 23799 23805
intro 23806
mp 530 2905 17313
intro 23808
dne 23809
mp 483 23807 23810
intro 23811
mp 531 23812 2905
mp 23685 2905 23813
intro 23814
gen 23815
mp 533 2905 23816
intro 23817
dne 23818
intro 23819
gen 23820
mp 23616 23669 23821
gen 23822
mp 536 23603 23823
intro 23824
+ 19340 1
= 23826 69
imp 23827 89
all 23828
imp 23829 89
= 25 19340
imp 23831 89
all 23832
imp 23833 89
= 113 20091
imp 23835 89
all 23836
imp 23837 89
+ 20091 1
= 23839 5
imp 23840 89
all 23841
imp 23842 89
imp 23843 121
imp 23838 23844
spec 18840 9327 18841
spec 23845 59 23846
= 5 9327
spec 18691 9327 18692
= 1 19340
refl 9327
law 23851
subst 23850 9327 5 19358 23852
mp 23848 23849 23853
mp 23834 23847 23854
= 23839 148
imp 23856 89
all 23857
imp 23858 89
imp 483 23859
imp 8603 23860
= 147 20102
imp 23862 89
all 23863
imp 23864 89
imp 108 23865
imp 8659 23866
all 23867
= 2877 112
imp 23869 89
all 23870
imp 23871 89
+ 9498 1
= 23873 148
imp 23874 89
all 23875
imp 23876 89
imp 108 23877
imp 23872 23878
all 23879
all 23880
spec 157 5 2905
spec 23881 5 23882
spec 23868 51 23883
spec 23861 1 23884
mp 9037 23885 17346
mp 483 23886 2905
mp 23830 23855 23887
intro 23888
gen 23889
gen 23890
mp 514 23825 23891
intro 23892
+ 21778 1
= 23894 6653
imp 23895 89
all 23896
imp 23897 89
= 11709 18
imp 23899 89
all 23900
imp 23901 89
imp 23902 18837
all 23903
spec 166 5 2905
spec 23904 1 23905
spec 164 51 23906
= 169 6653
imp 23908 89
all 23909
imp 23910 89
= 23894 168
imp 23912 89
all 23913
imp 23914 89
+ 20235 1
= 23916 387
imp 23917 89
all 23918
imp 23919 89
= 23916 5
imp 23921 89
all 23922
imp 23923 89
imp 14877 23924
imp 23920 23925
+ 5285 1
= 23927 17
imp 23928 89
all 23929
imp 23930 89
= 23927 5
imp 23932 89
all 23933
imp 23934 89
imp 108 23935
imp 23931 23936
all 23937
spec 125 6653 2905
spec 23938 6 23939
spec 23926 6650 23940
= 6653 6
imp 21780 23924
spec 110 6653 2905
spec 23943 6 23944
subst 23552 6 6636 21792 23554
subst 21780 6636 6 23946 21777
mp 23942 23945 23947
mp 23915 23941 23948
= 7 6653
imp 23950 89
all 23951
imp 23952 89
= 388 168
imp 23954 89
all 23955
imp 23956 89
imp 186 14877
imp 23957 23958
spec 14882 193 14883
spec 23959 6650 23960
mp 173 23961 2905
= 193 6650
imp 6649 186
spec 110 193 2905
spec 23964 6650 23965
subst 6654 6650 470 6652 6670
subst 6649 470 6650 23967 6672
mp 23963 23966 23968
mp 23953 23962 23969
mp 23911 23949 23970
mp 23898 23907 23971
intro 23972
gen 23973
gen 23974
mp 507 23893 23975
intro 23976
= 4059 586
imp 23978 89
all 23979
imp 23980 89
* 112 64
= 23982 69
spec 23979 64 2905
* 127 9493
= 23985 1
* 492 5
* 20102 17
= 23988 12982
refl 23987
law 23990
subst 23989 492 17 2905 23991
= 1 23988
spec 12705 1 12706
spec 20137 5 23994
subst 23993 23987 23982 23995 23991
subst 23986 23987 69 23992 23996
mp 23983 23984 23997
intro 23998
mp 23981 2905 23999
intro 24000
gen 24001
mp 495 2905 24002
intro 24003
dne 24004
intro 24005
gen 24006
gen 24007
gen 24008
mp 504 23977 24009
intro 24010
+ 21342 1
= 24012 69
imp 24013 89
all 24014
imp 24015 89
= 470 21342
imp 24017 89
all 24018
imp 24019 89
= 24012 5
imp 24021 89
all 24022
imp 24023 89
imp 24024 483
imp 24020 24025
spec 23650 21342 23651
spec 24026 59 24027
= 51 21342
= 51 1
imp 24030 483
spec 110 51 2905
spec 24031 21342 24032
= 1 21342
refl 21342
law 24035
subst 24034 21342 51 21357 24036
mp 24029 24033 24037
mp 24020 24028 24038
= 24012 148
imp 24040 89
all 24041
imp 24042 89
imp 483 24043
imp 726 24044
= 18889 20102
imp 24046 89
all 24047
imp 24048 89
imp 108 24049
imp 597 24050
all 24051
spec 18904 5 18905
spec 24052 51 24053
spec 24045 1 24054
mp 479 24055 2905
mp 483 24056 2905
mp 24016 24039 24057
intro 24058
intro 24059
gen 24060
gen 24061
mp 491 24011 24062
intro 24063
imp 97 474
spec 175 0 2905
spec 24065 1 24066
mp 97 24067 6939
gen 24068
mp 475 24064 24069
intro 24070
= 51 259
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
imp 257 24076
imp 24077 89
= 51 279
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
imp 277 24083
imp 24084 89
= 51 298
imp 24086 89
all 24087
imp 24088 89
imp 24089 89
imp 296 24090
imp 24091 89
imp 24085 24092
imp 454 24093
all 24094
all 24095
imp 24078 89
imp 24096 24097
imp 24098 89
imp 24099 89
imp 24078 24100
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
spec 467 51 2905
s 21342
= 251 24107
imp 24108 89
all 24109
imp 24110 89
* 1 24107
+ 24112 51
= 51 24113
imp 24114 89
all 24115
imp 24116 89
imp 24117 89
imp 24111 24118
imp 24119 89
* 168 51
s 24121
= 7 24122
imp 24123 89
all 24124
imp 24125 89
* 1 24122
+ 24127 5
= 51 24128
imp 24129 89
all 24130
imp 24131 89
imp 24132 89
imp 24126 24133
imp 24134 89
* 290 51
s 24136
= 289 24137
imp 24138 89
all 24139
imp 24140 89
* 1 24137
+ 24142 287
= 51 24143
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
imp 24141 24148
imp 24149 89
imp 24135 24150
imp 454 24151
all 24152
all 24153
imp 24120 89
imp 24154 24155
imp 24156 89
imp 24157 89
imp 24120 24158
imp 24159 89
spec 24103 51 2905
+ 250 0
= 24162 24107
spec 24109 0 2905
= 24162 1
+ 51 51
= 1 24107
= 24107 1
= 1 24166
= 24166 1
+ 51 0
s 24171
= 24172 193
refl 24172
law 24174
subst 24173 24171 51 8867 24175
addS 51 0
law 24177
subst 24170 24172 250 24176 24178
refl 24166
law 24180
subst 24169 24166 250 24179 24181
= 24107 193
refl 24107
law 24184
subst 24183 21342 51 21357 24185
subst 24168 250 24166 24182 24186
subst 24167 24107 24166 24187 24185
+ 24166 0
add0 24166
law 24190
= 24162 6656
refl 24162
law 24193
subst 24192 250 24166 24182 24194
subst 24165 24189 24166 24191 24195
subst 24165 24166 24107 24188 24196
mp 24163 24164 24197
intro 24198
mp 24111 2905 24199
* 0 24107
+ 24201 51
= 51 24202
spec 24115 0 2905
= 1 24202
= 24202 1
+ 0 51
spec 3 51 2905
= 24202 6650
= 24201 1
* 0 24166
spec 49 24166 2905
= 24201 48
refl 24201
law 24214
subst 24213 24107 24166 24187 24215
subst 24210 24211 0 24212 24216
refl 24202
law 24218
subst 24209 24201 0 24217 24219
subst 24206 24207 51 24208 24220
subst 24205 24202 51 24221 24219
mp 24203 24204 24222
intro 24223
mp 24117 24200 24224
intro 24225
mp 24120 2905 24226
mp 24154 2905 17396
mp 24120 24228 24226
intro 24229
mp 24157 24227 24230
intro 24231
mp 24160 24161 24232
intro 24233
mp 24105 24106 24234
intro 24235
mp 469 24071 24236
intro 24237
intro 6942
mp 246 2905 24239
spec 14882 1 14883
spec 20844 5 24241
mp 186 24242 2905
mp 204 24243 2905
mp 9032 17382 24244
intro 24245
dne 24246
intro 24247
mp 444 24240 24248
intro 24249
intro 24250
gen 24251
gen 24252
mp 450 24238 24253
intro 24254
imp 1780 231
imp 132 191
imp 24257 89
imp 24256 24258
imp 24259 89
imp 24260 89
all 24261
imp 24262 89
spec 24261 1 2905
mp 235 2905 6770
mp 117 2905 2905
intro 24266
dne 24267
intro 24268
mp 236 24265 24269
intro 24270
mp 239 24264 24271
intro 24272
mp 24263 2905 24273
intro 24274
gen 24275
mp 203 18689 24276
intro 24277
dne 24278
mp 242 2905 24279
intro 24280
= 6656 5
imp 204 24282
imp 108 245
imp 24284 89
imp 24283 24285
imp 24286 89
spec 240 0 2905
= 6658 1
spec 214 1 2905
spec 213 5 24290
mp 204 24291 2905
mp 108 24292 2905
subst 24289 1 5 24293 6662
intro 24294
mp 24283 2905 24295
mp 24284 24296 24239
intro 24297
mp 24287 24288 24298
intro 24299
mp 242 2905 24300
intro 24301
mp 200 24281 24302
intro 24303
dne 24304
gen 24305
gen 24306
mp 244 24255 24307
intro 24308
imp 117 89
= 221 220
* 112 193
= 220 24312
imp 24313 7962
imp 1780 24314
= 24312 221
imp 24316 6619
imp 18837 24317
all 24318
spec 226 5 2905
spec 24319 17 24320
spec 24315 1 24321
imp 23677 601
spec 206 17 2905
spec 24323 5 24324
mp 24310 24325 2905
mp 234 24322 24326
* 112 6
= 1 24328
refl 220
law 24330
subst 24329 220 221 2905 24331
mp 24311 24327 24332
subst 5394 5 17 24333 6009
mp 37 2905 24334
intro 24335
= 24312 220
imp 24337 2908
imp 132 24338
* 127 193
= 24340 221
= 127 5
imp 24341 24342
imp 17140 24343
all 24344
spec 226 17 2905
spec 24345 5 24346
spec 24339 1 24347
mp 117 24348 2905
mp 222 24349 2905
mp 37 2905 24350
intro 24351
mp 24310 24336 24352
intro 24353
dne 24354
intro 24355
gen 24356
gen 24357
gen 24358
mp 230 24309 24359
intro 24360
= 22978 0
= 127 128
= 1 5293
refl 9074
law 24365
subst 24364 9074 112 20242 24366
subst 24363 0 1 6975 24367
subst 9484 113 17 2905 24368
intro 24369
= 23548 0
= 12971 0
imp 24372 191
spec 218 64 2905
spec 24373 1 24374
+ 9493 5
= 24376 1
= 1 23686
mulS 1 5
law 24379
refl 22978
law 24381
subst 24378 22978 23548 24380 24382
subst 24377 22978 0 2905 24383
mp 24371 24375 24384
mp 191 24370 24385
intro 24386
+ 24328 22978
+ 24328 0
= 24388 24389
+ 1 23686
= 24391 6656
= 23686 0
imp 24392 24393
+ 1 23691
= 24395 13
= 23691 5
imp 24396 24397
all 24398
spec 46 22978 2905
spec 24399 0 24400
spec 24394 24328 24401
* 127 168
+ 24403 23686
= 24404 1
* 113 6
* 6610 168
= 24407 1
* 17 6
* 112 168
= 24410 1
+ 24403 0
= 1 24412
add0 24328
law 24414
refl 24389
law 24416
subst 24413 24389 24328 24415 24417
= 1 24403
refl 24328
law 24420
subst 24419 24328 24409 2905 24421
subst 24411 24328 24389 24418 24422
* 1 168
= 24407 24424
refl 24406
law 24426
subst 24425 113 17 2905 24427
subst 24408 24409 24389 24423 24428
+ 12207 112
+ 64 24430
+ 1 24431
= 1 24407
* 6617 6636
+ 5 127
* 24435 21761
= 24436 1
+ 1 64
+ 24438 24430
+ 22012 1
+ 5 12971
= 24440 24441
spec 22 64 19287
spec 24442 24430 24443
* 1 6636
* 112 6636
+ 24445 24446
* 5 21761
* 127 21761
+ 24448 24449
= 24450 1
+ 24438 24446
+ 22012 24449
= 24453 24440
= 24449 1
+ 112 12207
spec 19693 12207 19694
+ 20091 148
* 127 51
+ 24459 146
= 24460 1
+ 112 148
+ 127 146
= 24463 128
refl 24462
law 24465
subst 24464 148 12207 20612 24466
= 24460 22322
spec 53 112 2905
refl 24458
law 24470
subst 24468 20091 112 24469 24471
subst 24461 24462 24456 24467 24472
* 127 470
+ 24459 4059
= 24474 24475
spec 22090 51 22091
spec 24476 5 24477
subst 24455 24458 24456 24473 24478
subst 24455 24456 24430 24457 24479
refl 24452
law 24481
subst 24454 24446 24430 24480 24482
+ 1 24449
= 24450 24484
= 24448 1
+ 52 64
+ 9327 9493
+ 1 9493
= 24488 24489
refl 24487
law 24491
subst 24490 52 1 9330 24492
spec 19400 5 19401
subst 24486 24487 24438 24493 24494
refl 24447
law 24496
subst 24485 24445 24438 24495 24497
subst 24451 24452 24439 24483 24498
* 24435 1
+ 59 4059
= 24500 24501
spec 79 112 19411
spec 24502 6636 24503
subst 24437 24447 24439 24499 24504
subst 24437 24439 24432 24444 24505
* 6617 6
* 24435 168
= 24508 24500
refl 24507
law 24510
subst 24509 6 6636 21792 24511
spec 19693 1 19694
subst 24425 113 6617 24513 24427
subst 24408 24507 24434 24512 24514
subst 24408 24434 24432 24506 24515
subst 24433 24406 24432 24516 24427
+ 24430 24438
+ 12253 127
+ 24519 22012
= 24520 1
+ 64 112
+ 1 24522
+ 12207 24523
+ 9493 127
+ 5 24525
+ 12253 24526
= 24527 1
+ 12207 24522
+ 1 24529
+ 12253 24525
+ 5 24531
= 24532 8
+ 12253 12971
+ 9493 21220
= 24534 24535
spec 22214 64 22215
spec 24536 112 24537
refl 24530
law 24539
subst 24533 24529 24431 24538 24540
spec 22214 1 22215
spec 21222 24522 24542
subst 24528 24530 24432 24541 24543
+ 112 24438
+ 12207 24545
+ 127 22012
+ 12253 24547
= 24548 21220
= 24547 1
+ 112 64
+ 1 24551
+ 127 9493
+ 5 24553
= 24554 8
spec 19693 64 19694
refl 24552
law 24557
subst 24555 24551 24522 24556 24558
spec 19714 64 19715
subst 24550 24552 24523 24559 24560
refl 24546
law 24562
subst 24549 24545 24523 24561 24563
+ 24519 1
+ 12253 128
= 24565 24566
+ 12209 5
+ 24568 1
= 24569 22210
all 24570
spec 23 12207 2905
spec 24571 112 24572
spec 24567 24438 24573
subst 24521 24546 24524 24564 24574
subst 24521 24524 24432 24544 24575
+ 24430 22978
+ 24519 23686
= 24578 24565
= 23686 1
= 23686 59
subst 24581 6 6636 21792 24382
subst 24580 24445 24438 24495 24582
refl 24577
law 24584
subst 24579 22978 24438 24583 24585
= 24404 24391
= 24403 1
= 24403 4059
subst 24589 6 6636 21792 24421
subst 24588 24446 24430 24480 24590
refl 24388
law 24592
subst 24587 24328 24430 24591 24593
subst 24405 24577 24518 24586 24594
subst 24405 24518 24432 24576 24595
subst 24405 24432 24406 24517 24596
subst 24405 24406 24389 24429 24597
mp 24390 24402 24598
mp 24362 24387 24599
mp 2908 2905 24600
intro 24601
gen 24602
mp 116 2905 24603
intro 24604
dne 24605
intro 24606
intro 24607
gen 24608
gen 24609
gen 24610
mp 227 24361 24611
intro 24612
+ 5 193
= 24614 0
= 193 0
imp 24615 24616
imp 217 24617
all 24618
= 6656 0
imp 24620 245
ind 217
mp 24621 24622 24239
= 9 0
nz 8
law 24625
= 2157 1
+ 17 6
= 1 24628
addS 5 1
law 24630
refl 24614
law 24632
subst 24629 24614 9 24631 24633
subst 24627 24614 0 2905 24634
mp 24624 24626 24635
intro 24636
dne 24637
intro 24638
intro 24639
gen 24640
mp 24619 24623 24641
gen 24642
mp 219 24613 24643
intro 24644
spec 16316 1 16317
mp 108 24646 2905
mp 187 24647 2905
mp 186 24242 24648
mp 204 24649 2905
mp 9032 17382 24650
intro 24651
dne 24652
intro 24653
intro 24654
gen 24655
gen 24656
mp 215 24645 24657
intro 24658
spec 1773 1 2905
= 8062 1
= 1 133
refl 135
law 24663
subst 24662 135 17 2905 24664
subst 7983 17 135 24665 7985
= 8062 128
+ 51 6617
+ 112 193
+ 127 6
= 1 24670
= 24670 1
+ 112 470
+ 127 6636
= 24674 1
+ 51 113
+ 51 6610
= 24677 470
refl 24676
law 24679
subst 24678 113 6617 24513 24680
= 6635 6639
spec 19705 51 19706
spec 24682 1 24683
subst 24675 24676 24668 24681 24684
= 24670 128
refl 24669
law 24687
subst 24686 193 470 6672 24688
subst 24672 24673 24668 24685 24689
subst 24671 24669 24668 24690 24688
+ 20046 1
+ 5257 5
= 24693 1
= 6678 6639
spec 6686 112 6687
spec 24695 1 24696
subst 24694 24676 24668 24681 24697
= 8062 13
refl 388
law 24700
subst 24699 387 20046 20252 24701
subst 24661 24692 24668 24698 24702
subst 24661 24668 24669 24691 24703
subst 24667 193 5 22532 24704
subst 24661 135 17 24666 24705
mp 1738 24660 24706
intro 24707
mp 1775 2905 24708
intro 24709
gen 24710
mp 196 6988 24711
intro 24712
dne 24713
mp 1741 2905 24714
intro 24715
= 112 113
= 1 9074
refl 9066
law 24719
subst 24718 9066 17 22160 24720
subst 24717 0 1 6975 24721
subst 7964 25 5 2905 24722
mp 37 2905 24723
intro 24724
dne 24725
mp 1741 2905 24726
intro 24727
mp 192 24716 24728
intro 24729
dne 24730
mp 1741 2905 24731
intro 24732
gen 24733
mp 107 2905 24734
intro 24735
dne 24736
intro 24737
intro 24738
gen 24739
gen 24740
mp 211 24659 24741
intro 24742
imp 1324 7859
all 24744
imp 206 24745
all 24746
imp 97 89
imp 24748 6906
all 24749
ind 206
mp 97 2905 6939
intro 24752
dne 24753
intro 24754
gen 24755
mp 24750 24751 24756
spec 175 1 2905
spec 174 17 24758
spec 24323 1 2905
= 350 6
imp 24761 89
all 24762
imp 24763 89
imp 863 24764
spec 175 17 2905
spec 24765 1 24766
mp 121 24767 2905
subst 7969 193 5 22532 24768
mp 1741 2905 24769
intro 24770
mp 526 24760 24771
mp 518 24759 24772
subst 23673 193 5 22532 24773
mp 6794 2905 24774
intro 24775
gen 24776
mp 196 6988 24777
intro 24778
dne 24779
mp 7859 2905 24780
intro 24781
spec 97 6 2905
subst 7922 0 1 6975 24783
mp 7859 2905 24784
intro 24785
mp 192 24782 24786
intro 24787
dne 24788
intro 24789
gen 24790
intro 24791
gen 24792
mp 24747 24757 24793
mp 207 24743 24794
intro 24795
imp 24616 89
= 6 193
imp 24798 89
all 24799
imp 24800 89
imp 24797 24801
imp 198 24802
all 24803
imp 245 89
= 0 193
imp 24806 89
all 24807
imp 24808 89
imp 24805 24809
ind 198
mp 245 2905 6942
intro 24812
dne 24813
intro 24814
mp 24810 24811 24815
= 193 193
spec 24799 1 2905
refl 193
law 24819
mp 24817 24818 24820
intro 24821
intro 24822
intro 24823
gen 24824
mp 24804 24816 24825
mp 199 24796 24826
intro 24827
spec 110 1 2905
spec 109 5 24829
subst 5394 5 1 2905 6009
mp 5393 24830 24831
mp 204 24243 24832
mp 9032 17382 24833
intro 24834
intro 24835
gen 24836
gen 24837
mp 190 24828 24838
intro 24839
nz 1
law 24841
= 24614 6658
= 6613 6656
= 6 0
imp 24844 24845
+ 1 168
= 24847 13
= 168 5
imp 24848 24849
all 24850
spec 46 193 2905
spec 24851 0 24852
spec 24846 5 24853
= 24628 1
= 1 9066
refl 6658
law 24857
subst 24856 6658 5 9322 24858
subst 21760 5 6658 24859 2905
+ 17 6636
= 24861 1
+ 17 470
= 24863 21770
spec 19548 51 19549
spec 24864 1 24865
subst 24862 6684 21757 21768 24866
= 24628 25
subst 24868 193 470 6672 24633
subst 24855 20706 21757 24867 24869
subst 24855 21757 7 21797 24870
subst 24855 7 6658 24860 24871
mp 24843 24854 24872
mp 24616 24842 24873
mp 89 2905 24874
intro 24875
gen 24876
mp 179 2905 24877
intro 24878
dne 24879
intro 24880
gen 24881
mp 182 24840 24882
intro 24883
spec 23955 1 2905
+ 387 5
= 24886 193
= 1 135
refl 25
law 24889
subst 24888 25 5 2905 24890
subst 5394 5 25 24891 6009
= 24886 1
+ 51 42
s 25
s 135
= 1 24896
= 24896 1
+ 42 51
+ 5 112
+ 24900 51
= 24901 1
+ 1 21761
spec 20707 17 20709
+ 1 21778
+ 5 20235
= 24906 8
refl 24905
law 24908
subst 24907 21778 21761 22155 24909
+ 24900 1
= 24911 19546
spec 22 17 19287
spec 24912 51 24913
subst 24902 24905 24903 24910 24914
subst 24902 24903 24894 24904 24915
s 42
= 1 24901
+ 42 0
s 24919
+ 24900 0
s 24921
= 24922 193
add0 42
law 24924
refl 24920
law 24926
subst 24923 24919 42 24925 24927
addS 42 0
law 24929
subst 24902 24920 24917 24928 24930
refl 24899
law 24932
subst 24918 24899 24917 24931 24933
= 24896 193
spec 17150 1 17151
refl 24895
law 24937
subst 24935 25 42 24936 24938
subst 24898 24917 24899 24934 24939
subst 24898 24899 24894 24916 24940
subst 24897 24895 24894 24941 24938
+ 20046 5
= 24943 1
+ 51 135
= 24945 470
refl 21770
law 24947
subst 24946 25 42 24936 24948
= 24692 24676
spec 6686 17 6687
spec 24950 1 24951
subst 24944 21770 24894 24949 24952
= 24886 13
refl 169
law 24955
subst 24954 168 21761 22170 24956
subst 24893 21769 24894 24953 24957
subst 24893 24894 24895 24942 24958
subst 24887 25 5 24892 24959
mp 170 24885 24960
intro 24961
mp 23957 2905 24962
intro 24963
gen 24964
mp 107 2905 24965
intro 24966
dne 24967
intro 24968
gen 24969
gen 24970
mp 176 24884 24971
intro 24972
spec 130 1 2905
+ 113 5
= 24975 18
= 11709 113
= 6610 112
imp 24977 24978
= 16854 8
= 6625 5
imp 24980 24981
all 24982
spec 40 113 2905
spec 24983 17 24984
spec 24979 5 24985
+ 6610 17
= 24987 1
+ 1 24900
+ 133 5
= 1 24990
= 24990 1
+ 17 127
+ 24993 5
= 24994 1
+ 5 6617
spec 32 112 19564
+ 17 6610
= 24998 25
refl 19546
law 25000
subst 24999 113 6617 24513 25001
+ 24993 1
+ 17 128
= 25003 25004
spec 19246 112 19247
spec 25005 1 25006
subst 24995 19546 24996 25002 25007
subst 24995 24996 24989 24997 25008
= 24990 13
spec 19693 5 19694
refl 159
law 25012
subst 25010 135 24900 25011 25013
subst 24992 24911 24989 25009 25014
subst 24991 159 24989 25015 25013
+ 6617 5
+ 24435 17
= 25018 1
+ 1 135
+ 5 133
= 25021 8
refl 25020
law 25023
subst 25022 135 24900 25011 25024
+ 24435 1
= 25026 19713
spec 22 112 19287
spec 25027 5 25028
subst 25019 25020 24989 25025 25029
= 24987 42
refl 24975
law 25032
subst 25031 113 6617 24513 25033
subst 24988 25017 24989 25030 25034
subst 24988 24989 159 25016 25035
subst 24988 159 18 2905 25036
mp 24976 24986 25037
mp 114 24974 25038
intro 25039
mp 132 2905 25040
intro 25041
gen 25042
mp 162 2905 25043
intro 25044
dne 25045
intro 25046
gen 25047
gen 25048
gen 25049
mp 167 24973 25050
intro 25051
+ 12709 1
= 25053 146
imp 25054 89
all 25055
imp 25056 89
+ 12711 1
= 25058 12709
imp 25059 89
all 25060
imp 25061 89
+ 12207 4059
+ 12709 25063
= 25064 146
spec 25060 25063 2905
+ 12253 64
+ 12711 25067
= 25068 9527
= 1 19144
refl 708
law 25071
subst 25070 708 127 2905 25072
subst 14235 127 708 25073 14369
* 19144 5
+ 12253 25075
+ 12711 25076
* 19144 1
= 25077 25078
= 1 6610
refl 113
law 25081
subst 25080 113 17 2905 25082
subst 7983 17 113 25083 7985
= 25077 1
+ 12207 12209
+ 12748 25086
+ 64 25087
* 708 113
* 19144 6610
= 1 25090
= 25090 1
+ 5 248
* 25093 6617
+ 17 389
* 25095 24435
= 25096 1
+ 64 12207
+ 12748 12209
+ 25098 25099
+ 9493 12253
+ 10209 12226
+ 25101 25102
= 25103 1
+ 12207 25099
+ 64 25105
+ 12253 25102
+ 9493 25107
= 25108 12971
+ 12253 19218
+ 10209 21220
= 25110 25111
spec 22214 12748 22215
spec 25112 12209 25113
refl 25106
law 25115
subst 25109 25105 25087 25114 25116
+ 25101 1
= 25118 24535
spec 13881 12207 13882
spec 25119 25099 25120
subst 25104 25106 25088 25117 25121
* 5 6617
* 248 6617
+ 25123 25124
* 17 24435
* 389 24435
+ 25126 25127
= 25128 1
+ 25098 25124
+ 25101 25127
= 25131 25118
= 25127 1
+ 4352 12709
+ 10217 12711
= 25135 1
+ 12748 12709
+ 10209 12711
= 25138 19218
refl 25137
law 25140
subst 25139 12709 12209 12714 25141
+ 1 12711
= 25135 25143
refl 25134
law 25145
subst 25144 4352 12748 12760 25146
subst 25136 25137 25099 25142 25147
* 389 8
+ 10217 9476
= 25149 25150
spec 12835 1 12836
spec 25151 112 25152
subst 25133 25134 25099 25148 25153
refl 25130
law 25155
subst 25132 25124 25099 25154 25156
+ 1 25127
= 25128 25158
= 25126 1
+ 59 12207
+ 69 12253
= 25162 22034
refl 25161
law 25164
subst 25163 59 64 12985 25165
spec 72 112 13405
subst 25160 25161 25098 25166 25167
refl 25125
law 25169
subst 25159 25123 25098 25168 25170
subst 25129 25130 25100 25157 25171
* 25095 1
+ 70 9476
= 25173 25174
spec 13019 248 13020
spec 25175 6617 25176
subst 25097 25125 25100 25172 25177
subst 25097 25100 25088 25122 25178
* 25093 113
* 25095 6610
= 25181 25173
refl 25180
law 25183
subst 25182 113 6617 24513 25184
* 1 6610
= 25090 25186
spec 11379 5 11380
refl 25089
law 25189
subst 25187 708 25093 25188 25190
subst 25092 25180 25094 25185 25191
subst 25092 25094 25088 25179 25192
subst 25091 25089 25088 25193 25190
+ 12748 12207
+ 64 25195
+ 12209 25196
+ 10209 12253
+ 9493 25198
+ 12226 25199
= 25200 1
+ 12209 25195
+ 64 25202
+ 12226 25198
+ 9493 25204
= 25205 12971
= 25204 1
+ 12209 12207
+ 12748 25208
+ 12226 12253
+ 10209 25210
= 25211 19218
+ 12226 1
+ 1 12226
= 25213 25214
spec 15 12209 2905
spec 25215 12207 25216
refl 25209
law 25218
subst 25212 25208 25086 25217 25219
+ 12226 19218
+ 10209 25213
= 25221 25222
+ 12247 8
+ 12247 1
+ 5 25225
= 25224 25226
all 25227
spec 34 12209 2905
spec 25228 12748 25229
spec 25223 12207 25230
subst 25207 25209 25087 25220 25231
refl 25203
law 25233
subst 25206 25202 25087 25232 25234
+ 12226 12971
+ 9493 25213
= 25236 25237
spec 25228 64 25229
spec 25238 25195 25239
subst 25201 25203 25088 25235 25240
* 708 1
+ 12207 25242
+ 12209 25243
+ 12226 25076
= 25245 25213
= 25076 1
+ 64 12748
+ 12207 25248
+ 9493 10209
+ 12253 25250
= 25251 1
+ 12207 12748
+ 64 25253
+ 12253 10209
+ 9493 25255
= 25256 12971
spec 22035 12748 22036
refl 25254
law 25259
subst 25257 25253 25195 25258 25260
spec 24536 12748 24537
subst 25252 25254 25196 25261 25262
= 25076 21220
= 25075 1
* 25093 1
* 25095 5
= 25267 1
+ 59 4352
+ 69 10217
= 25270 1
+ 64 4352
+ 9493 10217
= 25273 12971
refl 25272
law 25275
subst 25274 4352 12748 12760 25276
= 25270 13419
refl 25269
law 25279
subst 25278 59 64 12985 25280
subst 25271 25272 25248 25277 25281
spec 25175 1 25176
subst 25268 25269 25248 25282 25283
= 25075 64
refl 25242
law 25286
subst 25285 708 25093 25188 25287
subst 25265 25266 25248 25284 25288
refl 25243
law 25290
subst 25264 25242 25248 25289 25291
subst 25247 25249 25196 25263 25292
refl 25244
law 25294
subst 25246 25243 25196 25293 25295
+ 1 25076
= 25077 25297
+ 12709 25243
refl 25299
law 25300
subst 25298 12709 12209 12714 25301
subst 25085 25244 25197 25296 25302
subst 25085 25197 25088 25241 25303
subst 25085 25088 25089 25194 25304
subst 25079 113 17 25084 25305
subst 25069 708 127 25074 25306
mp 25065 25066 25307
intro 25308
mp 25062 2905 25309
intro 25310
gen 25311
mp 116 2905 25312
intro 25313
dne 25314
mp 25057 2905 25315
intro 25316
gen 25317
mp 131 2905 25318
intro 25319
dne 25320
intro 25321
intro 25322
gen 25323
gen 25324
gen 25325
gen 25326
mp 158 25052 25327
intro 25328
+ 1043 1
= 25330 133
imp 25331 89
all 25332
imp 25333 89
+ 7489 1
= 25335 1043
imp 25336 89
all 25337
imp 25338 89
+ 1043 8
= 25340 133
spec 25337 8 2905
+ 7489 18
= 25343 6617
+ 19144 1
= 25343 25345
= 25343 1
+ 112 248
+ 5 25348
+ 1 25349
+ 708 113
+ 19144 6610
= 1 25352
= 25352 1
+ 25093 6617
+ 25095 24435
= 25356 1
+ 1 25348
+ 5 25358
spec 32 25348 19564
+ 248 6617
+ 5 25361
+ 389 24435
+ 17 25363
= 25364 25
= 25363 1
+ 1 1043
+ 5 7489
= 25368 8
spec 11379 112 11380
refl 25367
law 25371
subst 25369 1043 25348 25370 25372
spec 11250 1 11251
spec 5326 112 25374
subst 25366 25367 25358 25373 25375
refl 25362
law 25377
subst 25365 25361 25358 25376 25378
+ 25095 1
+ 17 1114
= 25380 25381
spec 19246 248 19247
spec 25382 6617 25383
subst 25357 25362 25359 25379 25384
subst 25357 25359 25350 25360 25385
+ 25093 113
+ 25095 6610
= 25388 25380
refl 25387
law 25390
subst 25389 113 6617 24513 25391
+ 1 6610
= 25352 25393
refl 25351
law 25395
subst 25394 708 25093 25188 25396
subst 25354 25387 25355 25392 25397
subst 25354 25355 25350 25386 25398
subst 25353 25351 25350 25399 25396
+ 25348 13
+ 127 389
+ 25402 19296
= 25403 1
+ 1 25093
+ 112 25405
+ 5 25095
+ 127 25407
= 25408 1
+ 112 25093
+ 1 25410
+ 127 25095
+ 5 25412
= 25413 8
+ 127 25
= 25415 25004
spec 19705 5 19706
spec 25416 248 25417
refl 25411
law 25419
subst 25414 25410 25349 25418 25420
spec 19714 25093 19715
subst 25409 25411 25350 25421 25422
+ 248 13
+ 112 25424
+ 389 19296
+ 127 25426
= 25427 128
= 25426 1
+ 1 708
+ 5 19144
= 25431 8
refl 25430
law 25433
subst 25432 708 25093 25188 25434
spec 5326 5 25374
subst 25429 25430 25405 25435 25436
refl 25425
law 25438
subst 25428 25424 25405 25437 25439
+ 25402 1
+ 127 1114
= 25441 25442
+ 708 1
= 25444 19702
all 25445
spec 23 112 2905
spec 25446 248 25447
spec 25443 13 25448
subst 25404 25425 25406 25440 25449
subst 25404 25406 25350 25423 25450
+ 25348 8
+ 25402 18
= 25453 25441
refl 25452
law 25455
subst 25454 8 13 19506 25456
+ 1 18
= 25343 25458
refl 25340
law 25460
subst 25459 1043 25348 25370 25461
subst 25347 25452 25401 25457 25462
subst 25347 25401 25350 25451 25463
subst 25347 25350 25351 25400 25464
subst 25346 113 17 25084 25465
subst 25344 708 127 25074 25466
mp 25341 25342 25467
intro 25468
mp 25339 2905 25469
intro 25470
gen 25471
mp 116 2905 25472
intro 25473
dne 25474
mp 25334 2905 25475
intro 25476
gen 25477
mp 131 2905 25478
intro 25479
dne 25480
intro 25481
intro 25482
gen 25483
gen 25484
gen 25485
gen 25486
mp 145 25329 25487
intro 25488
= 11710 17
spec 23870 8 2905
+ 248 18
= 25492 1
= 25492 13
= 1 6625
subst 25495 6610 112 2905 16974
subst 7379 112 6610 25496 7381
+ 1 24435
+ 6625 5
= 1 25499
= 25499 1
+ 17147 5
= 25502 1
+ 5 6630
spec 32 127 19564
+ 17 708
= 25506 25
refl 19713
law 25508
subst 25507 128 6630 6642 25509
+ 17147 1
+ 17 2877
= 25511 25512
spec 19246 127 19247
spec 25513 1 25514
subst 25503 19713 25504 25510 25515
subst 25503 25504 25498 25505 25516
= 25499 13
spec 5287 5 5288
refl 11709
law 25520
subst 25518 6610 24435 25519 25521
subst 25501 25026 25498 25517 25522
subst 25500 11709 25498 25523 25521
+ 127 13
+ 248 19296
= 25526 1
+ 5 6625
= 25528 8
refl 25393
law 25530
subst 25529 6610 24435 25519 25531
spec 5327 1 5328
spec 19704 5 25533
subst 25527 25393 25498 25532 25534
= 25492 2877
refl 11710
law 25537
subst 25536 8 13 19506 25538
subst 25493 25525 25498 25535 25539
subst 25493 25498 11709 25524 25540
subst 25494 6610 112 25497 25541
subst 25493 113 17 25084 25542
mp 25490 25491 25543
intro 25544
mp 23872 2905 25545
intro 25546
gen 25547
mp 116 2905 25548
intro 25549
dne 25550
mp 18837 2905 25551
intro 25552
gen 25553
mp 116 2905 25554
intro 25555
dne 25556
intro 25557
intro 25558
gen 25559
gen 25560
gen 25561
mp 126 25489 25562
intro 25563
spec 106 0 2905
= 9066 1
subst 25566 5 1 2905 9322
mp 24289 25565 25567
intro 25568
intro 25569
gen 25570
gen 25571
mp 111 25564 25572
intro 25573
= 6650 193
spec 100 51 2905
= 1 6
subst 25577 193 470 6672 24820
subst 6655 470 193 25578 6652
mp 25575 25576 25579
intro 25580
gen 25581
mp 103 25574 25582
intro 25583
spec 95 1 2905
spec 3 1 2905
mp 3 25585 25586
intro 25587
gen 25588
mp 98 25584 25589
intro 25590
= 6656 1
spec 90 0 2905
mp 25592 25593 6662
intro 25594
gen 25595
mp 93 25591 25596
intro 25597
* 69 193
* 17 221
= 25599 25600
imp 84 25601
all 25602
* 1 0
* 5 25604
= 418 25605
ind 84
* 69 0
= 25608 1
* 5 0
* 17 0
= 25611 70
= 1 25610
mul0 1
law 25614
refl 25604
law 25616
subst 25613 25604 0 25615 25617
refl 25610
law 25619
subst 25612 0 25604 25618 25620
= 1 25611
mul0 5
law 25623
subst 25622 25610 0 25624 25620
subst 6933 25610 25605 25621 25625
mul0 59
law 25627
subst 25609 0 25605 25626 25628
mp 25606 25607 25629
* 586 6
= 25631 1
+ 82 69
* 586 5
+ 25634 586
= 25635 1
+ 83 69
+ 22455 586
= 25638 1
+ 59 5
* 17 25640
+ 69 17
* 112 25642
= 25643 492
= 1 24409
mulS 5 1
law 25646
refl 221
law 25648
subst 25645 221 25640 25647 25649
refl 25641
law 25651
subst 25644 25640 221 25650 25652
= 1 25643
+ 69 1
* 112 25655
+ 22455 492
= 25656 25657
spec 20105 59 20106
spec 25658 5 25659
subst 25654 25641 25637 25660 25652
subst 25639 25641 25600 25653 25661
= 25635 21566
refl 25633
law 25664
subst 25663 82 83 2905 25665
subst 25636 25637 25600 25662 25666
mulS 69 1
law 25668
subst 25632 25633 25600 25667 25669
intro 25670
gen 25671
mp 25603 25630 25672
gen 25673
gen 25674
mp 87 25598 25675
intro 25676
* 10456 5
= 25678 1
* 1 18
* 5 10456
= 25681 1
+ 12982 64
+ 12207 9493
= 25684 1
+ 70 64
+ 148 9493
+ 148 1
= 25687 25688
spec 66 1 2905
spec 65 5 25690
refl 25686
law 25692
subst 25689 64 59 25691 25693
= 25684 24489
spec 65 17 25690
refl 25683
law 25697
subst 25695 12982 70 25696 25698
subst 25685 25686 77 25694 25699
* 5 113
+ 12207 59
= 25701 25702
spec 73 17 19386
spec 25703 5 25704
subst 25682 25683 77 25700 25705
* 10456 1
* 1 10456
= 25707 25708
spec 66 18 2905
spec 25709 1 25710
subst 25679 25680 77 25706 25711
gen 25712
gen 25713
gen 25714
mp 81 25677 25715
intro 25716
* 17 24614
+ 69 220
= 25718 25719
imp 72 25720
all 25721
* 5 6656
+ 59 25610
= 25723 25724
ind 72
* 17 6658
= 25727 1
= 69 1
+ 59 0
+ 69 0
= 25731 25655
refl 25730
law 25733
subst 25732 0 25610 25625 25734
= 1 25731
add0 59
law 25737
subst 25736 25730 59 25738 25734
subst 25729 25730 25724 25735 25739
= 25727 70
refl 25723
law 25742
subst 25741 6656 1 6662 25743
subst 25728 59 25724 25740 25744
mp 25725 25726 25745
* 112 24628
= 25747 1
* 17 9
* 112 2157
= 25750 1
+ 68 17
* 112 18
+ 25753 112
= 25754 1
+ 71 17
+ 586 148
+ 25757 112
= 25758 1
+ 70 17
+ 69 25760
+ 148 112
+ 586 25762
+ 586 1
= 25763 25764
mulS 17 1
law 25766
subst 24329 220 25760 25767 24331
refl 25761
law 25769
subst 25765 25760 220 25768 25770
+ 25757 1
+ 586 25688
= 25772 25773
+ 14055 5
+ 25775 1
+ 14055 8
= 25776 25777
all 25778
spec 23 69 2905
spec 25779 70 25780
spec 25774 17 25781
subst 25759 25761 25719 25771 25782
= 25754 6617
refl 25752
law 25785
subst 25784 68 71 2905 25786
subst 25755 25756 25719 25783 25787
mulS 17 8
law 25789
subst 25751 25752 25719 25788 25790
= 25747 492
refl 25718
law 25793
subst 25792 24614 9 24631 25794
subst 25748 25749 25719 25791 25795
intro 25796
gen 25797
mp 25722 25746 25798
gen 25799
gen 25800
mp 75 25717 25801
intro 25802
= 221 23314
imp 65 25804
all 25805
= 25604 48
ind 65
= 25610 1
* 0 5
= 1 25810
spec 49 1 2905
refl 48
law 25813
subst 25811 48 0 25812 25814
subst 25809 0 48 25815 25615
mp 25807 25808 25816
= 24409 1
= 25642 1
+ 64 5
= 1 16332
spec 62 1 2905
spec 61 5 25822
refl 23314
law 25824
subst 25821 23314 25820 25823 25825
= 25642 42
refl 25640
law 25828
subst 25827 59 64 2905 25829
subst 25819 25820 23314 25826 25830
subst 25818 25640 23314 25831 25647
intro 25832
gen 25833
mp 25806 25817 25834
gen 25835
mp 67 25803 25836
intro 25837
* 6 193
+ 221 193
= 25839 25840
imp 61 25841
all 25842
+ 25604 0
= 23437 25844
ind 61
= 23441 1
+ 25610 0
= 1 25848
add0 25604
law 25850
refl 25844
law 25852
subst 25849 25844 25604 25851 25853
subst 6933 25604 25844 25854 25618
subst 25847 0 25844 25855 23445
mp 25845 25846 25856
* 168 6
= 25858 1
+ 287 168
= 25860 1
+ 60 6
+ 69 5
+ 25863 168
= 25864 1
+ 60 5
s 25866
+ 25863 17
s 25868
= 25869 1
+ 25640 1
s 25871
+ 25642 5
s 25873
= 25874 1
+ 25640 193
+ 25642 6
= 25877 6613
refl 25876
law 25879
subst 25878 25640 221 25650 25880
= 1 25877
addS 25640 1
law 25883
subst 25882 25876 25872 25884 25880
subst 25875 25876 25840 25881 25885
= 25869 193
+ 25863 1
+ 25655 5
= 25888 25889
+ 678 1
+ 25764 5
= 25891 25892
all 25893
spec 29 59 2905
spec 25894 1 25895
spec 25890 5 25896
refl 25867
law 25898
subst 25887 25866 25871 25897 25899
subst 25870 25872 25840 25886 25900
addS 60 5
law 25902
subst 25865 25867 25840 25901 25903
= 25860 24847
subst 25905 58 60 2905 23561
subst 25861 25862 25840 25904 25906
mulS 6 1
law 25908
subst 25859 23559 25840 25907 25909
intro 25910
gen 25911
mp 25843 25857 25912
gen 25913
mp 63 25838 25914
intro 25915
* 51 193
= 25917 193
imp 56 25918
all 25919
* 51 0
= 25921 0
ind 56
mul0 51
law 25924
mp 25922 25923 25925
* 51 6
= 25927 1
+ 55 51
+ 252 51
= 25930 1
+ 55 0
s 25932
+ 252 0
s 25934
= 25935 1
s 55
= 253 193
refl 25937
law 25939
subst 25938 55 1 2905 25940
= 25935 193
add0 55
law 25943
refl 25933
law 25945
subst 25942 25932 55 25944 25946
subst 25936 25937 193 25941 25947
addS 55 0
law 25949
subst 25931 25933 193 25948 25950
mulS 51 1
law 25952
subst 25928 25929 193 25951 25953
intro 25954
gen 25955
mp 25920 25926 25956
mp 57 25916 25957
intro 25958
= 9327 1
+ 25604 1
+ 25610 5
= 25962 1
= 25962 13
refl 25961
law 25965
subst 25964 25604 0 25615 25966
subst 25963 2 1 25586 25967
mulS 1 0
law 25969
subst 25960 25961 1 25968 25970
gen 25971
mp 54 25959 25972
intro 25973
* 0 193
= 25975 0
imp 49 25976
all 25977
* 0 0
= 25979 0
ind 49
mul0 0
law 25982
mp 25980 25981 25983
* 0 6
= 25985 1
+ 48 0
+ 25810 0
= 25988 1
add0 48
law 25990
subst 25989 48 0 2905 25991
mulS 0 1
law 25993
subst 25986 25987 0 25992 25994
intro 25995
gen 25996
mp 25978 25984 25997
mp 50 25974 25998
intro 25999
= 113 25
imp 26001 2908
= 128 8
imp 26003 24342
all 26004
spec 40 17 2905
spec 26005 5 26006
spec 26002 1 26007
= 135 1
= 24900 1
spec 14 5 6651
subst 26010 13 8 26011 2905
subst 26009 42 8 26012 24936
mp 36 26008 26013
intro 26014
gen 26015
gen 26016
gen 26017
mp 47 26000 26018
intro 26019
+ 17 193
= 26021 24614
imp 26022 37
imp 38 26023
all 26024
= 6658 6656
imp 26026 104
ind 38
subst 25566 6656 1 6662 2905
subst 2359 6658 1 26029 24859
intro 26030
mp 26027 26028 26031
= 24895 9
inj 25 8
law 26034
+ 112 6
= 26036 1
subst 26037 24614 9 24631 2905
= 1 26036
addS 17 1
law 26040
refl 26021
law 26042
subst 26039 26021 24895 26041 26043
subst 24898 26021 9 26038 26044
mp 26033 26035 26045
mp 36 2905 26046
intro 26047
intro 26048
gen 26049
mp 26025 26032 26050
gen 26051
gen 26052
mp 41 26020 26053
intro 26054
+ 112 18
= 26056 1
+ 10456 5
= 26058 1
+ 19296 1
+ 17 112
+ 26061 1
= 26062 19965
spec 19246 17 19247
spec 26063 1 26064
= 26058 13
spec 17150 5 17151
refl 19
law 26068
subst 26066 18 19296 26067 26069
subst 26059 26060 31 26065 26070
= 1 26058
+ 10456 1
= 26073 19964
spec 11712 5 11713
spec 26074 1 26075
subst 26072 19 20 26076 26069
subst 26057 19 31 26071 26077
gen 26078
gen 26079
gen 26080
mp 35 26055 26081
intro 26082
+ 17 13
+ 135 17
= 1 26085
spec 11712 1 11713
spec 19245 5 26087
refl 26
law 26089
subst 26086 26 26084 26088 26090
= 26056 113
refl 20
law 26093
subst 26092 8 13 19506 26094
subst 26057 26084 26 26091 26095
subst 26059 20 26 26096 26076
gen 26097
gen 26098
gen 26099
mp 30 26083 26100
intro 26101
+ 18 193
+ 17 24614
= 26103 26104
imp 21 26105
all 26106
+ 8 0
+ 5 6656
= 26108 26109
ind 21
+ 18 0
= 26112 1
= 18 25
= 1 6658
refl 6656
law 26116
subst 26115 6656 1 6662 26117
subst 26114 1 6656 26118 8871
add0 8
law 26120
subst 26113 8 26109 26119 26121
mp 26110 26111 26122
+ 10456 6
= 26124 1
s 19
s 26058
= 26127 1
s 20
s 26056
= 26130 1
+ 17 9
+ 112 2157
= 26133 113
refl 26132
law 26135
subst 26134 9 24614 24634 26136
= 1 26133
addS 17 8
law 26139
subst 26138 26132 26129 26140 26136
subst 26131 26132 26104 26137 26141
= 26127 193
refl 26126
law 26144
subst 26143 19 20 2905 26145
subst 26128 26129 26104 26142 26146
addS 18 1
law 26148
subst 26125 26126 26104 26147 26149
intro 26150
gen 26151
mp 26107 26123 26152
gen 26153
gen 26154
mp 24 26102 26155
intro 26156
= 24614 21752
imp 14 26158
all 26159
= 6656 2
ind 14
= 1 15310
refl 2
law 26164
subst 26163 2 1 25586 26165
subst 24289 1 2 26166 6662
mp 26161 26162 26167
s 13
= 1 21755
spec 11 1 2905
spec 10 5 26171
subst 26170 21752 26169 26172 21803
= 2157 193
refl 9
law 26175
subst 26174 8 13 2905 26176
subst 24627 26169 21752 26173 26177
subst 24855 9 21752 26178 24631
intro 26179
gen 26180
mp 26160 26168 26181
gen 26182
mp 16 26157 26183
intro 26184
+ 6 193
s 24614
= 26186 26187
imp 10 26188
all 26189
+ 193 0
= 26191 6657
ind 10
+ 6 0
= 26194 1
subst 24798 1 6656 26118 24820
add0 193
law 26197
subst 26195 193 6657 26196 26198
mp 26192 26193 26199
+ 168 6
= 26201 1
s 7
s 21758
= 26204 1
s 9
s 2157
= 26207 193
refl 26206
law 26209
subst 26208 9 24614 24634 26210
= 26204 193
refl 26203
law 26213
subst 26212 7 9 2905 26214
subst 26205 26206 26187 26211 26215
addS 6 1
law 26217
subst 26202 26203 26187 26216 26218
intro 26219
gen 26220
mp 26190 26200 26221
gen 26222
mp 12 26185 26223
intro 26224
+ 0 193
= 26226 193
imp 3 26227
all 26228
+ 0 0
= 26230 0
ind 3
mp 26231 26232 8967
+ 0 6
= 26234 1
s 2
s 15310
= 26237 193
refl 26236
law 26239
subst 26238 2 1 2905 26240
addS 0 1
law 26242
subst 26235 26236 193 26241 26243
intro 26244
gen 26245
mp 26229 26233 26246
mp 4 26225 26247"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 13 result11 bodyOk))))))))))))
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
