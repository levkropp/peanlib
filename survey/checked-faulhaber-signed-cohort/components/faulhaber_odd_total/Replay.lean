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
imp 281 8
= 4 2
imp 282 283
= 4 0
imp 281 285
imp 286 8
imp 284 287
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
all 344"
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
imp 486 89
imp 487 104
= 5 0
imp 486 489
imp 490 89
imp 488 491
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
imp 2154 89
imp 2155 104
imp 2154 489
imp 2157 89
imp 2156 2158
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
= 7 345
imp 2448 89
all 2449
imp 2450 89
imp 2451 2430
all 2452
imp 2453 89
imp 1505 2454
imp 2455 89
imp 2456 89
imp 251 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2447 2468
all 2469
+ 556 1
= 2471 127
imp 2472 89
all 2473
imp 2474 89
imp 2475 191
= 128 414
imp 2477 89
all 2478
imp 2479 89
= 285 1229
= 169 2195
imp 2482 89
all 2483
imp 2484 89
imp 2485 341
all 2486
all 2487
s 1302
* 2489 5
s 2490
= 346 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 263
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2504 89
imp 2488 2505
imp 2506 89
imp 2507 89
imp 301 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 460
imp 2517 89
imp 2518 89
imp 2481 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2480 2533
imp 2534 89
imp 2476 2535
imp 2536 89
imp 2537 494
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 518
imp 2543 89
imp 2544 89
imp 272 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 255 2553
all 2554
imp 2555 89
imp 1478 2556
imp 2557 89
imp 2558 89
imp 251 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
ind 2447
hyp
spec 2568 0 2572
spec 543 1 2572
mp 543 2573 2574
intro 2575
mp 2570 2571 2576
= 422 2305
imp 2578 89
all 2579
imp 2580 89
+ 2310 112
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 2589 2325
imp 2590 89
imp 2591 89
imp 251 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2301 89
all 2604
+ 424 1
= 2606 112
imp 2607 89
all 2608
imp 2609 89
imp 2610 191
= 113 423
imp 2612 89
all 2613
imp 2614 89
= 1879 584
= 346 1312
imp 2617 89
all 2618
imp 2619 89
+ 1317 263
= 17 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2620 2626
imp 2627 89
imp 2628 89
imp 1309 2629
imp 2630 89
imp 2631 89
imp 301 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 1956
imp 2641 89
imp 2642 89
imp 2616 2643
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
imp 2654 89
all 2655
imp 2656 89
imp 2615 2657
imp 2658 89
imp 2611 2659
imp 2660 89
imp 2661 2161
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
spec 2170 17 2572
spec 2669 5 2670
s 424
* 2672 5
s 2673
= 422 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 112
= 17 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
= 7 274
imp 2688 89
all 2689
imp 2690 89
+ 1623 1
= 2692 127
imp 2693 89
all 2694
imp 2695 89
imp 2696 191
= 128 1229
imp 2698 89
all 2699
imp 2700 89
= 285 1302
v n19
= 169 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 341
all 2708
all 2709
s 2358
* 2711 5
s 2712
= 346 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 263
= 17 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
imp 2726 89
imp 2710 2727
imp 2728 89
imp 2729 89
imp 301 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 460
imp 2739 89
imp 2740 89
imp 2702 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2701 2755
imp 2756 89
imp 2697 2757
imp 2758 89
imp 2759 494
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 518
imp 2765 89
imp 2766 89
imp 272 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2691 2775
all 2776
imp 2777 89
imp 2687 2778
imp 2779 89
imp 2780 89
imp 251 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
spec 2790 8 2572
= 346 426
imp 2794 89
all 2795
imp 2796 89
+ 431 263
= 17 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
= 7 273
imp 2806 89
all 2807
imp 2808 89
imp 2809 2775
all 2810
imp 2811 89
imp 2805 2812
imp 2813 89
imp 2814 89
imp 251 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 2606 263
imp 2824 89
all 2825
imp 2826 89
imp 2827 191
+ 263 1
= 2829 423
imp 2830 89
all 2831
imp 2832 89
+ 414 112
= 2834 584
= 385 1625
imp 2836 89
all 2837
imp 2838 89
+ 1630 127
= 17 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2839 2845
imp 2846 89
imp 2847 89
imp 1622 2848
imp 2849 89
imp 2850 89
imp 301 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 457
imp 2860 89
imp 2861 89
imp 2640 2862
imp 2863 89
imp 2864 89
imp 2835 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2833 2879
imp 2880 89
imp 2828 2881
imp 2882 89
= 263 482
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2888 104
imp 2887 489
imp 2890 89
imp 2889 2891
imp 2892 89
imp 2893 89
imp 2883 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
s 1227
+ 2900 1
= 2901 2674
imp 2902 89
all 2903
imp 2904 89
+ 2679 1227
= 17 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2905 2911
imp 2912 89
imp 2913 2778
imp 2914 89
imp 2915 89
imp 251 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2899 2924
imp 2823 2925
= 7 414
imp 2927 89
all 2928
imp 2929 89
+ 1310 1
= 2931 127
imp 2932 89
all 2933
imp 2934 89
imp 2935 191
= 128 376
imp 2937 89
all 2938
imp 2939 89
= 285 302
v n20
= 169 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 341
all 2947
all 2948
s 2187
* 2950 5
s 2951
= 346 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 263
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
imp 2965 89
imp 2949 2966
imp 2967 89
imp 2968 89
imp 301 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 460
imp 2978 89
imp 2979 89
imp 2941 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2940 2994
imp 2995 89
imp 2936 2996
imp 2997 89
imp 2998 494
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 518
imp 3004 89
imp 3005 89
imp 272 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 2930 3014
all 3015
imp 3016 89
imp 606 3017
imp 3018 89
imp 3019 89
imp 251 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 1292 191
imp 1337 457
imp 3030 89
imp 3031 89
imp 375 3032
imp 3033 89
imp 3034 89
imp 1301 3035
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
imp 3046 89
all 3047
imp 3048 89
imp 1299 3049
imp 3050 89
imp 3029 3051
imp 3052 89
= 423 482
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3058 104
imp 3057 489
imp 3060 89
imp 3059 3061
imp 3062 89
imp 3063 89
imp 3053 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
s 274
* 3070 5
s 3071
= 2303 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 547
= 17 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
= 7 556
imp 3086 89
all 3087
imp 3088 89
imp 3089 3014
all 3090
imp 3091 89
imp 3085 3092
imp 3093 89
imp 3094 89
imp 251 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3069 3103
imp 3028 3104
all 3105
+ 348 1
= 3107 127
imp 3108 89
all 3109
imp 3110 89
imp 3111 191
= 128 347
imp 3113 89
all 3114
imp 3115 89
= 285 2195
v n21
= 169 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 341
all 3123
all 3124
s 2703
* 3126 5
s 3127
= 346 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 263
= 17 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
imp 3141 89
imp 3125 3142
imp 3143 89
imp 3144 89
imp 301 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 460
imp 3154 89
imp 3155 89
imp 3117 3156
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
imp 3167 89
all 3168
imp 3169 89
imp 3116 3170
imp 3171 89
imp 3112 3172
imp 3173 89
imp 3174 494
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 518
imp 3180 89
imp 3181 89
imp 272 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 2175 3190
all 3191
imp 3192 89
imp 1574 3193
imp 3194 89
imp 3195 89
imp 251 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 2322 3190
all 3205
imp 3206 89
imp 2318 3207
imp 3208 89
imp 3209 89
imp 251 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 2542 3218
imp 3204 3219
all 3220
all 3221
spec 2341 112 2572
spec 3222 17 3223
spec 3106 5 3224
spec 2926 1 3225
mp 2274 3226 2572
mp 2301 3227 2572
mp 2336 2793 3228
intro 3229
mp 2792 2572 3230
intro 3231
gen 3232
mp 2605 2671 3233
intro 3234
dne 3235
mp 2603 2572 3236
intro 3237
gen 3238
mp 2446 2572 3239
intro 3240
dne 3241
intro 3242
gen 3243
mp 2470 2577 3244
gen 3245
intro 3246
s 1794
+ 3248 1
= 3249 2674
imp 3250 89
all 3251
imp 3252 89
+ 2679 1794
= 17 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3253 3259
imp 3260 89
imp 3261 2778
imp 3262 89
imp 3263 89
imp 251 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
+ 423 263
s 3273
+ 3274 1
= 3275 3072
imp 3276 89
all 3277
imp 3278 89
+ 3077 3273
= 17 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3279 3285
imp 3286 89
imp 3287 3092
imp 3288 89
imp 3289 89
imp 251 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
= 169 1237
imp 3299 89
all 3300
imp 3301 89
= 7 813
imp 3303 89
all 3304
imp 3305 89
* 1 813
+ 3307 5
= 423 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
imp 3315 321
imp 3302 3316
all 3317
all 3318
imp 3319 89
imp 3287 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
s 556
* 3328 5
s 3329
= 422 3330
imp 3331 89
all 3332
imp 3333 89
* 1 3330
+ 3335 112
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3334 3341
imp 3342 89
= 169 386
imp 3344 89
all 3345
imp 3346 89
imp 943 321
imp 3347 3348
all 3349
all 3350
imp 3351 89
imp 3343 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
+ 112 17
= 584 1102
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 1100 3366
imp 3367 89
imp 3368 321
imp 1094 3369
all 3370
all 3371
imp 3372 89
imp 1090 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
all 3381
all 3382
spec 1125 5 2572
spec 3383 1 3384
spec 1123 384 3385
spec 3360 3361 3386
+ 273 423
s 3388
+ 3389 1
= 3390 3330
imp 3391 89
all 3392
imp 3393 89
+ 3335 3388
= 17 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3394 3400
imp 3401 89
= 7 1237
imp 3403 89
all 3404
imp 3405 89
imp 3406 3190
all 3407
imp 3408 89
imp 3402 3409
imp 3410 89
imp 3411 89
imp 251 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
+ 414 273
s 3421
+ 3422 1
= 3423 2031
imp 3424 89
all 3425
imp 3426 89
+ 2036 3421
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
= 7 386
imp 3436 89
all 3437
imp 3438 89
+ 2489 1
= 3440 127
imp 3441 89
all 3442
imp 3443 89
imp 3444 191
= 128 1302
imp 3446 89
all 3447
imp 3448 89
= 285 2358
v n22
= 169 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 341
all 3456
all 3457
s 2942
* 3459 5
s 3460
= 346 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 263
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
imp 3474 89
imp 3458 3475
imp 3476 89
imp 3477 89
imp 301 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 460
imp 3487 89
imp 3488 89
imp 3450 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3449 3503
imp 3504 89
imp 3445 3505
imp 3506 89
imp 3507 494
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 518
imp 3513 89
imp 3514 89
imp 272 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3439 3523
all 3524
imp 3525 89
imp 3435 3526
imp 3527 89
imp 3528 89
imp 251 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
= 112 244
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 242 3542
imp 3543 89
= 112 3395
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3394 3549
imp 3550 89
= 423 265
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 262 3556
imp 3557 89
= 423 510
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 508 3563
imp 3564 89
imp 3565 89
imp 3179 3566
imp 3567 89
imp 3568 89
imp 3558 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3406 3577
all 3578
imp 3579 89
imp 3551 3580
imp 3581 89
imp 3582 89
imp 3544 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
spec 3535 5 2572
spec 3586 1 2572
* 51 112
s 3591
= 231 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 0
= 127 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
= 231 274
imp 3606 89
all 3607
imp 3608 89
= 231 556
imp 3610 89
all 3611
imp 3612 89
* 51 127
s 3614
= 7 3615
imp 3616 89
all 3617
imp 3618 89
* 1 3615
+ 3620 5
= 263 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
* 51 17
s 3629
= 7 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 5
= 112 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
imp 3628 3643
imp 3613 3644
spec 3318 0 2572
spec 3645 0 3646
spec 235 423 2572
mp 3609 3647 3648
mp 3605 3649 2572
mp 251 2572 3650
mp 3287 2572 2572
= 1 273
imp 3653 89
* 256 423
s 3655
= 169 3656
imp 3657 89
all 3658
imp 3659 89
* 1 3656
+ 3661 17
= 273 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3660 3667
imp 3668 89
* 502 423
s 3670
= 501 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 18
= 273 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
imp 3684 89
imp 3003 3685
imp 3686 89
imp 3687 89
imp 3669 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
= 7 584
imp 3696 89
all 3697
imp 3698 89
* 256 273
s 3700
= 169 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 17
= 414 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
* 502 273
s 3715
= 501 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 18
= 414 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
imp 3729 89
imp 3179 3730
imp 3731 89
imp 3732 89
imp 3714 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3699 3741
spec 3742 1 2572
mp 2930 3743 2572
* 384 263
s 3745
= 169 3746
imp 3747 89
all 3748
imp 3749 89
* 1 3746
+ 3751 17
= 423 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3750 3757
imp 3758 89
= 3107 263
imp 3760 89
all 3761
imp 3762 89
imp 3763 191
= 2829 347
imp 3765 89
all 3766
imp 3767 89
= 2834 2195
imp 3153 2862
imp 3770 89
imp 3771 89
imp 3769 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3768 3786
imp 3787 89
imp 3764 3788
imp 3789 89
imp 3790 2894
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
* 1192 263
s 3796
= 501 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 18
= 423 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
imp 3810 89
imp 3795 3811
imp 3812 89
imp 3813 89
imp 3759 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
* 345 423
s 3823
= 169 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 17
= 273 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
= 3440 423
imp 3838 89
all 3839
imp 3840 89
imp 3841 191
= 1295 1302
imp 3843 89
all 3844
imp 3845 89
= 1300 2358
imp 3486 3032
imp 3848 89
imp 3849 89
imp 3847 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3846 3864
imp 3865 89
imp 3842 3866
imp 3867 89
imp 3868 3064
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
* 1751 423
s 3874
= 501 3875
imp 3876 89
all 3877
imp 3878 89
* 1 3875
+ 3880 18
= 273 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
imp 3888 89
imp 3873 3889
imp 3890 89
imp 3891 89
imp 3837 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
= 422 3746
imp 3901 89
all 3902
imp 3903 89
+ 3751 112
= 423 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3904 3910
imp 3911 89
s 135
+ 3913 1
= 3914 3797
imp 3915 89
all 3916
imp 3917 89
+ 3802 135
= 423 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
imp 3795 3927
imp 3928 89
imp 3929 89
imp 3912 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
spec 3898 5 2572
spec 3933 1 2572
= 422 386
imp 3938 89
all 3939
imp 3940 89
= 385 1623
imp 3942 89
all 3943
imp 3944 89
* 384 273
s 3946
= 7 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 5
= 414 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
= 7 3746
imp 3961 89
all 3962
imp 3963 89
+ 3751 5
= 423 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 3964 3970
imp 3971 89
imp 3960 3972
imp 3945 3973
imp 1695 1142
all 3975
spec 3976 17 2572
spec 3974 5 3977
mp 3941 3978 2572
mp 3669 3979 2572
mp 272 2572 3980
mp 3003 2572 2572
+ 502 1
= 3983 386
imp 3984 89
all 3985
imp 3986 89
= 2081 1623
imp 3988 89
all 3989
imp 3990 89
* 1192 273
s 3992
= 7 3993
imp 3994 89
all 3995
imp 3996 89
* 1 3993
+ 3998 5
= 414 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3997 4004
imp 4005 89
= 7 3797
imp 4007 89
all 4008
imp 4009 89
+ 3802 5
= 423 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
imp 4006 4018
imp 3991 4019
spec 3976 168 2572
spec 4020 8 4021
= 422 286
imp 4023 89
all 4024
imp 4025 89
= 385 5
imp 4027 89
all 4028
imp 4029 89
= 2081 6
imp 4031 89
all 4032
imp 4033 89
imp 4030 4034
spec 175 168 2572
spec 4035 584 4036
mp 4026 4037 2572
mp 3987 4022 4038
mp 3684 4039 2572
mp 517 3982 4040
intro 4041
mp 3005 3981 4042
intro 4043
mp 3008 3937 4044
intro 4045
mp 3935 3936 4046
intro 4047
intro 4048
mp 3684 2572 2572
intro 4050
intro 4051
mp 3686 2572 4052
intro 4053
dne 4054
mp 3684 4049 4055
intro 4056
intro 3982
intro 4058
mp 3686 2572 4059
intro 4060
dne 4061
mp 3003 4057 4062
intro 4063
mp 3687 2572 2572
intro 4065
intro 4066
mp 3689 2572 4067
intro 4068
dne 4069
mp 3687 4064 4070
intro 4071
mp 3669 2572 2572
intro 4073
intro 4074
mp 3689 2572 4075
intro 4076
dne 4077
mp 3669 4072 4078
intro 4079
mp 3690 4080 2572
mp 3900 2572 4081
intro 4082
gen 4083
mp 3692 2572 4084
intro 4085
dne 4086
mp 3822 2572 4087
intro 4088
gen 4089
mp 3695 3744 4090
intro 4091
dne 4092
intro 4093
= 8 414
imp 4095 89
all 4096
imp 4097 89
spec 210 1 2572
spec 209 273 4099
spec 701 1 2572
spec 700 273 4101
mp 3089 4102 2572
mp 4098 4100 4103
mp 3654 4104 2572
mp 2930 4094 4105
mp 3014 2572 4106
intro 4107
= 169 816
imp 4109 89
all 4110
imp 4111 89
* 1 816
+ 4113 17
= 423 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4112 4119
imp 4120 89
* 502 263
s 4122
= 501 4123
imp 4124 89
all 4125
imp 4126 89
* 1 4123
+ 4128 18
= 423 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4127 4134
imp 4135 89
imp 4136 89
imp 3179 4137
imp 4138 89
imp 4139 89
imp 4121 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
= 1 5
refl 1
law 4150
subst 4149 1 273 2572 4151
* 1237 112
s 4153
= 2471 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 414
= 127 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
= 2692 286
imp 4168 89
all 4169
imp 4170 89
imp 4171 191
+ 286 1
= 4173 1229
imp 4174 89
all 4175
imp 4176 89
+ 347 112
= 4178 1302
= 385 2198
imp 4180 89
all 4181
imp 4182 89
+ 2203 127
= 17 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4183 4189
imp 4190 89
imp 4191 89
imp 2194 4192
imp 4193 89
imp 4194 89
imp 301 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 457
imp 4204 89
imp 4205 89
imp 2738 4206
imp 4207 89
imp 4208 89
imp 4179 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4177 4223
imp 4224 89
imp 4172 4225
imp 4226 89
= 286 482
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4232 104
imp 4231 489
imp 4234 89
imp 4233 4235
imp 4236 89
imp 4237 89
imp 4227 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
+ 414 5
s 4244
+ 4245 1
* 2029 112
s 4247
= 4246 4248
imp 4249 89
all 4250
imp 4251 89
* 1 4248
+ 4253 4244
= 127 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4252 4259
imp 4260 89
imp 4261 89
imp 4243 4262
imp 4263 89
imp 4264 89
imp 4167 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
* 386 127
s 4271
= 169 4272
imp 4273 89
all 4274
imp 4275 89
* 1 4272
+ 4277 17
= 263 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4276 4283
imp 4284 89
= 2931 1229
imp 4286 89
all 4287
imp 4288 89
imp 4289 191
+ 1229 1
= 4291 376
imp 4292 89
all 4293
imp 4294 89
+ 1302 112
= 4296 302
= 385 2713
imp 4298 89
all 4299
imp 4300 89
+ 2718 127
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
imp 4309 89
imp 2710 4310
imp 4311 89
imp 4312 89
imp 301 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 457
imp 4322 89
imp 4323 89
imp 2977 4324
imp 4325 89
imp 4326 89
imp 4297 4327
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
imp 4295 4341
imp 4342 89
imp 4290 4343
imp 4344 89
= 1229 482
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4350 104
imp 4349 489
imp 4352 89
imp 4351 4353
imp 4354 89
imp 4355 89
imp 4345 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
* 1699 127
s 4362
= 501 4363
imp 4364 89
all 4365
imp 4366 89
* 1 4363
+ 4368 18
= 263 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4367 4374
imp 4375 89
imp 4376 89
imp 4361 4377
imp 4378 89
imp 4379 89
imp 4285 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
spec 4386 423 2572
* 556 17
s 4388
= 275 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 273
= 112 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
= 2176 584
imp 4403 89
all 4404
imp 4405 89
imp 4406 191
+ 584 1
= 4408 286
imp 4409 89
all 4410
imp 4411 89
+ 376 112
= 4413 347
= 385 2368
imp 4415 89
all 4416
imp 4417 89
+ 2373 127
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4426 89
imp 2365 4427
imp 4428 89
imp 4429 89
imp 301 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 457
imp 4439 89
imp 4440 89
imp 2223 4441
imp 4442 89
imp 4443 89
imp 4414 4444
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
imp 4455 89
all 4456
imp 4457 89
imp 4412 4458
imp 4459 89
imp 4407 4460
imp 4461 89
= 584 482
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
= 423 1
imp 4467 4468
= 423 0
imp 4466 4470
imp 4471 89
imp 4469 4472
imp 4473 89
imp 4474 89
imp 4462 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
* 3328 17
s 4481
= 3390 4482
imp 4483 89
all 4484
imp 4485 89
* 1 4482
+ 4487 3388
= 112 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4486 4493
imp 4494 89
imp 4495 89
imp 4480 4496
imp 4497 89
imp 4498 89
imp 4402 4499
imp 4500 89
spec 4268 263 2572
* 556 127
s 4503
= 275 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 273
= 263 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
= 2471 556
imp 4518 89
all 4519
imp 4520 89
= 2347 1237
imp 4522 89
all 4523
imp 4524 89
* 1237 263
s 4526
= 7 4527
imp 4528 89
all 4529
imp 4530 89
* 1 4527
+ 4532 5
= 423 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4531 4538
imp 4539 89
= 7 4154
imp 4541 89
all 4542
imp 4543 89
+ 4159 5
= 127 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4544 4550
imp 4551 89
imp 4540 4552
imp 4525 4553
imp 943 1156
imp 3347 4555
all 4556
spec 4557 273 2572
spec 4554 423 4558
spec 92 274 2572
mp 4521 4559 4560
mp 4517 4561 2572
mp 4402 2572 4562
mp 4480 2572 2572
mp 4495 4564 2572
intro 4565
mp 4498 4563 4566
intro 4567
mp 4501 4502 4568
intro 4569
mp 4270 4387 4570
intro 4571
subst 4148 273 1 4152 4572
mp 3014 2572 4573
intro 4574
mp 3654 4108 4575
intro 4576
dne 4577
intro 4578
gen 4579
mp 3091 3652 4580
intro 4581
mp 3289 3651 4582
intro 4583
mp 3292 3590 4584
intro 4585
mp 3588 3589 4586
intro 4587
intro 4588
mp 3319 2572 2572
intro 4590
intro 4591
mp 3321 2572 4592
intro 4593
dne 4594
mp 3319 4589 4595
intro 4596
intro 3652
intro 4598
mp 3321 2572 4599
intro 4600
dne 4601
mp 3287 4597 4602
intro 4603
mp 3322 4604 2572
mp 3537 2572 4605
intro 4606
gen 4607
mp 3324 2572 4608
intro 4609
dne 4610
mp 3420 2572 4611
intro 4612
gen 4613
mp 3327 3387 4614
intro 4615
dne 4616
intro 4617
mp 2262 2572 2572
intro 4619
intro 4620
mp 2264 2572 4621
intro 4622
dne 4623
mp 2262 4618 4624
intro 4625
mp 1574 2572 2572
intro 4627
intro 4628
mp 2264 2572 4629
intro 4630
dne 4631
mp 1574 4626 4632
intro 4633
mp 2265 2572 2572
intro 4635
intro 4636
mp 2267 2572 4637
intro 4638
dne 4639
mp 2265 4634 4640
intro 4641
mp 251 2572 2572
intro 4643
intro 4644
mp 2267 2572 4645
intro 4646
dne 4647
mp 251 4642 4648
intro 4649
mp 2268 4650 2572
mp 3298 2572 4651
intro 4652
gen 4653
mp 2270 2572 4654
intro 4655
dne 4656
mp 3272 2572 4657
intro 4658
gen 4659
mp 2273 2572 4660
intro 4661
dne 4662
intro 4663
intro 4664
gen 4665
gen 4666
gen 4667
gen 4668
mp 2342 3247 4669
intro 4670
= 385 17
imp 4672 89
all 4673
imp 4674 89
imp 4675 191
= 25 127
imp 4677 89
all 4678
imp 4679 89
= 1227 273
imp 1904 1843
imp 4682 89
imp 4683 89
imp 4681 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4680 4698
imp 4699 89
imp 4676 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
spec 2149 5 2572
spec 4705 1 4706
imp 2605 89
= 17 482
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
spec 2604 1 2572
= 1 1
imp 4713 4715
imp 4712 191
imp 4717 89
imp 4716 4718
imp 4719 89
imp 4720 89
imp 1864 4721
imp 4722 89
spec 2164 1 2572
mp 1864 2572 2572
intro 4151
mp 4716 2572 4726
mp 4712 2572 2572
intro 4728
dne 4729
intro 4730
mp 4717 4727 4731
intro 4732
mp 4720 4725 4733
intro 4734
mp 4723 4724 4735
intro 4736
mp 2166 4714 4737
intro 4738
mp 4708 2572 4739
intro 4740
= 0 1
imp 2155 4742
imp 2154 545
imp 4744 89
imp 4743 4745
imp 4746 89
imp 4747 89
imp 1977 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
spec 2604 0 2572
imp 4713 4742
imp 4712 545
imp 4756 89
imp 4755 4757
imp 4758 89
imp 4759 89
imp 1864 4760
imp 4761 89
spec 4751 1 2572
mp 4755 2572 4731
refl 0
law 4765
intro 4766
mp 4756 4764 4767
intro 4768
mp 4759 4725 4769
intro 4770
mp 4762 4763 4771
intro 4772
mp 4753 4754 4773
intro 4774
mp 4708 2572 4775
intro 4776
mp 4713 4741 4777
intro 4778
dne 4779
mp 4708 2572 4780
intro 4781
gen 4782
mp 2147 4707 4783
intro 4784
dne 4785
gen 4786
gen 4787
mp 2171 4671 4788
intro 4789
= 3983 17
imp 4791 89
all 4792
imp 4793 89
imp 4794 191
= 25 256
imp 4796 89
all 4797
imp 4798 89
= 1227 424
= 346 2031
imp 4801 89
all 4802
imp 4803 89
+ 2036 263
= 17 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
imp 4812 89
imp 2028 4813
imp 4814 89
imp 4815 89
imp 301 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 1843
imp 4825 89
imp 4826 89
imp 4800 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4799 4841
imp 4842 89
imp 4795 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
all 4848
imp 2149 4849
all 4850
imp 674 191
= 25 0
imp 4853 89
all 4854
imp 4855 89
= 1227 0
= 346 238
imp 4858 89
all 4859
imp 4860 89
+ 243 263
= 17 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4861 4867
imp 4868 89
imp 4869 89
imp 658 4870
imp 4871 89
imp 4872 89
imp 301 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 1843
imp 4882 89
imp 4883 89
imp 4857 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4856 4898
imp 4899 89
imp 4852 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
all 4905
ind 2149
imp 678 545
imp 216 89
all 4909
imp 4910 89
= 547 0
imp 4881 627
imp 4913 89
imp 4914 89
imp 4912 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4911 4929
imp 4930 89
imp 4908 4931
imp 4932 89
spec 4903 0 2572
imp 678 4933
spec 650 0 2572
spec 4935 1 4936
imp 4742 89
imp 4938 678
imp 97 4939
spec 210 0 2572
spec 4940 1 4941
spec 97 1 2572
mp 97 4942 4943
subst 191 0 1 2572 4766
mp 191 2572 4945
intro 4946
mp 4938 4944 4947
mp 678 4937 4948
mp 4933 4934 4949
intro 4950
mp 4905 2572 4951
intro 4952
imp 678 1380
imp 4881 1988
imp 4955 89
imp 4956 89
imp 4912 4957
imp 4958 89
imp 4959 89
all 4960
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
imp 4911 4971
imp 4972 89
imp 4954 4973
imp 4974 89
spec 4903 51 2572
subst 4149 1 0 2572 4151
spec 1461 0 2572
subst 4975 0 1 4977 4978
mp 4975 4976 4979
intro 4980
mp 4905 2572 4981
intro 4982
mp 192 4953 4983
intro 4984
dne 4985
gen 4986
mp 4906 4907 4987
spec 198 1 2572
mp 192 4989 2572
= 2081 112
imp 4991 89
all 4992
imp 4993 89
imp 4994 191
= 113 384
imp 4996 89
all 4997
imp 4998 89
= 1879 274
imp 2115 1956
imp 5001 89
imp 5002 89
imp 5000 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 4999 5017
imp 5018 89
imp 4995 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
= 346 17
imp 5025 89
all 5026
imp 5027 89
imp 5028 191
= 25 263
imp 5030 89
all 5031
imp 5032 89
= 1227 414
imp 1650 1843
imp 5035 89
imp 5036 89
imp 5034 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5033 5051
imp 5052 89
imp 5029 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
spec 5058 1 2572
= 1752 127
imp 5060 89
all 5061
imp 5062 89
imp 5063 191
= 128 345
imp 5065 89
all 5066
imp 5067 89
= 285 556
imp 1793 460
imp 5070 89
imp 5071 89
imp 5069 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5068 5086
imp 5087 89
imp 5064 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
= 346 256
imp 5094 89
all 5095
imp 5096 89
imp 5097 191
= 422 263
imp 5099 89
all 5100
imp 5101 89
= 2020 414
imp 1650 2059
imp 5104 89
imp 5105 89
imp 5103 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5102 5120
imp 5121 89
imp 5098 5122
imp 5123 89
imp 5124 89
all 5125
= 2606 17
imp 5127 89
all 5128
imp 5129 89
imp 5130 191
= 25 423
imp 5132 89
all 5133
imp 5134 89
= 1227 584
imp 2640 1843
imp 5137 89
imp 5138 89
imp 5136 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5135 5153
imp 5154 89
imp 5131 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
spec 5160 6 2572
+ 2672 1
= 5162 263
imp 5163 89
all 5164
imp 5165 89
imp 5166 191
= 2829 424
imp 5168 89
all 5169
imp 5170 89
= 2834 1237
= 169 2489
imp 5173 89
all 5174
imp 5175 89
imp 5176 341
all 5177
all 5178
s 1310
* 5180 5
s 5181
= 346 5182
imp 5183 89
all 5184
imp 5185 89
* 1 5182
+ 5187 263
= 17 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
imp 5195 89
imp 5179 5196
imp 5197 89
imp 5198 89
imp 301 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 2862
imp 5208 89
imp 5209 89
imp 5172 5210
imp 5211 89
imp 5212 89
all 5213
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
imp 5171 5224
imp 5225 89
imp 5167 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5063 216
imp 413 1800
imp 5233 89
imp 5234 89
imp 1793 5235
imp 5236 89
imp 5237 89
imp 5069 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5068 5252
imp 5253 89
imp 5232 5254
imp 5255 89
spec 5229 8 2572
= 5162 5
imp 5258 89
all 5259
imp 5260 89
= 18 0
imp 5261 5262
= 8 424
imp 5264 89
all 5265
imp 5266 89
= 547 1237
* 59 3273
= 5269 17
imp 5270 89
imp 451 5271
imp 5272 89
imp 5273 89
imp 618 5274
imp 5275 89
imp 5276 89
imp 5207 5277
imp 5278 89
imp 5279 89
imp 5268 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5267 5294
imp 5295 89
imp 5263 5296
imp 5297 89
= 1 127
refl 112
law 5300
subst 5299 112 168 2572 5301
= 346 112
imp 5303 89
all 5304
imp 5305 89
imp 5306 489
= 113 263
imp 5308 89
all 5309
imp 5310 89
= 1879 414
imp 1650 1931
imp 5313 89
imp 5314 89
imp 5312 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5311 5329
imp 5330 89
imp 5307 5331
imp 5332 89
= 2606 127
imp 5334 89
all 5335
imp 5336 89
= 17 0
imp 5337 5338
= 128 423
imp 5340 89
all 5341
imp 5342 89
= 285 584
* 59 423
= 5345 17
imp 5346 89
imp 451 5347
imp 5348 89
imp 5349 89
imp 413 5350
imp 5351 89
imp 5352 89
imp 2640 5353
imp 5354 89
imp 5355 89
imp 5344 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5343 5370
imp 5371 89
imp 5339 5372
imp 5373 89
= 2606 384
imp 5375 89
all 5376
imp 5377 89
imp 5378 191
= 385 423
imp 5380 89
all 5381
imp 5382 89
= 1690 584
imp 2640 1729
imp 5385 89
imp 5386 89
imp 5384 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5383 5401
imp 5402 89
imp 5379 5403
imp 5404 89
= 5162 384
imp 5406 89
all 5407
imp 5408 89
imp 5409 4853
= 385 424
imp 5411 89
all 5412
imp 5413 89
= 1690 1237
+ 423 127
* 59 5416
= 5417 17
imp 5418 89
imp 451 5419
imp 5420 89
imp 5421 89
imp 1726 5422
imp 5423 89
imp 5424 89
imp 5207 5425
imp 5426 89
imp 5427 89
imp 5415 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5414 5442
imp 5443 89
imp 5410 5444
imp 5445 89
imp 5405 5446
imp 5374 5447
= 275 263
imp 5449 89
all 5450
imp 5451 89
imp 5452 489
= 2829 273
imp 5454 89
all 5455
imp 5456 89
= 2834 286
imp 2859 1656
imp 5459 89
imp 5460 89
imp 375 5461
imp 5462 89
imp 5463 89
imp 5458 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5457 5478
imp 5479 89
imp 5453 5480
imp 5481 89
= 275 345
imp 5483 89
all 5484
imp 5485 89
imp 5486 191
= 346 273
imp 5488 89
all 5489
imp 5490 89
+ 556 112
= 5492 286
= 385 1768
imp 5494 89
all 5495
imp 5496 89
+ 1773 127
= 17 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5497 5503
imp 5504 89
imp 5505 89
imp 1765 5506
imp 5507 89
imp 5508 89
imp 301 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 457
imp 5518 89
imp 5519 89
imp 375 5520
imp 5521 89
imp 5522 89
imp 5493 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5491 5537
imp 5538 89
imp 5487 5539
imp 5540 89
+ 3070 1
= 5542 345
imp 5543 89
all 5544
imp 5545 89
imp 5546 216
= 346 274
imp 5548 89
all 5549
imp 5550 89
= 5492 386
= 169 2366
imp 5553 89
all 5554
imp 5555 89
imp 5556 341
all 5557
all 5558
s 348
* 5560 5
s 5561
= 346 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 263
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
imp 5575 89
imp 5559 5576
imp 5577 89
imp 5578 89
imp 301 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5517 1800
imp 5588 89
imp 5589 89
imp 5587 5590
imp 5591 89
imp 5592 89
imp 5552 5593
imp 5594 89
imp 5595 89
all 5596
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
imp 5551 5607
imp 5608 89
imp 5547 5609
imp 5610 89
imp 5541 5611
imp 5482 5612
all 5613
= 2471 112
imp 5615 89
all 5616
imp 5617 89
imp 5618 489
= 113 414
imp 5620 89
all 5621
imp 5622 89
= 1879 1229
imp 2516 1931
imp 5625 89
imp 5626 89
imp 5624 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5623 5641
imp 5642 89
imp 5619 5643
imp 5644 89
= 2471 256
imp 5646 89
all 5647
imp 5648 89
imp 5649 191
= 422 414
imp 5651 89
all 5652
imp 5653 89
= 2020 1229
imp 2516 2059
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
+ 3328 1
= 5677 256
imp 5678 89
all 5679
imp 5680 89
imp 5681 216
= 422 556
imp 5683 89
all 5684
imp 5685 89
= 2020 1623
= 169 2196
imp 5688 89
all 5689
imp 5690 89
imp 5691 341
all 5692
all 5693
s 2489
* 5695 5
s 5696
= 346 5697
imp 5698 89
all 5699
imp 5700 89
* 1 5697
+ 5702 263
= 17 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
imp 5710 89
imp 5694 5711
imp 5712 89
imp 5713 89
imp 301 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 2118
imp 5723 89
imp 5724 89
imp 5687 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5686 5739
imp 5740 89
imp 5682 5741
imp 5742 89
imp 5676 5743
imp 5645 5744
all 5745
all 5746
spec 2144 127 2572
spec 5747 17 5748
spec 5614 5 5749
spec 5448 1 5750
mp 5333 5751 2572
mp 5124 5752 2572
subst 5298 168 112 5302 5753
mp 5256 5257 5754
intro 5755
mp 5231 2572 5756
intro 5757
gen 5758
mp 5126 5161 5759
intro 5760
dne 5761
mp 5093 2572 5762
intro 5763
gen 5764
mp 4704 5059 5765
intro 5766
dne 5767
mp 5024 2572 5768
intro 5769
gen 5770
mp 196 4990 5771
intro 5772
dne 5773
mp 4848 2572 5774
intro 5775
+ 325 1
= 5777 5
imp 5778 89
all 5779
imp 5780 89
imp 5781 1380
= 8 168
imp 5783 89
all 5784
imp 5785 89
= 547 345
imp 3347 341
all 5788
all 5789
= 346 3330
imp 5791 89
all 5792
imp 5793 89
+ 3335 263
= 17 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5794 5800
imp 5801 89
imp 5802 89
imp 5790 5803
imp 5804 89
imp 5805 89
imp 301 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 1988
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
imp 5786 5831
imp 5832 89
imp 5782 5833
imp 5834 89
spec 4846 51 2572
= 3983 5
imp 5837 89
all 5838
imp 5839 89
imp 5840 1380
= 8 256
imp 5842 89
all 5843
imp 5844 89
= 547 424
imp 4824 1988
imp 5847 89
imp 5848 89
imp 5846 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5845 5863
imp 5864 89
imp 5841 5865
imp 5866 89
spec 1461 6 2572
subst 5867 0 1 4977 5868
mp 5835 5836 5869
intro 5870
mp 4848 2572 5871
intro 5872
mp 192 5776 5873
intro 5874
dne 5875
gen 5876
intro 5877
gen 5878
mp 4851 4988 5879
mp 2150 4790 5880
intro 5881
imp 1873 89
= 112 17
imp 5884 89
= 17 112
imp 5886 89
= 112 1
imp 5888 89
imp 5889 4030
imp 1047 5890
spec 210 17 2572
spec 5891 112 5892
= 346 5
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
= 8 263
imp 5899 89
all 5900
imp 5901 89
imp 5898 5902
spec 1465 112 2572
spec 5903 17 5904
mp 5883 5905 2572
mp 1878 5893 5906
= 1 112
refl 17
law 5909
subst 5908 17 112 2572 5910
mp 5884 2572 5911
intro 5912
mp 5887 5907 5913
imp 1756 5262
imp 1726 5274
imp 5916 89
imp 5917 89
imp 1793 5918
imp 5919 89
imp 5920 89
imp 1758 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 979 5935
imp 5936 89
imp 5915 5937
imp 5938 89
imp 1684 489
imp 1726 1656
imp 5941 89
imp 5942 89
imp 1650 5943
imp 5944 89
imp 5945 89
imp 1691 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 1689 5960
imp 5961 89
imp 5940 5962
imp 5963 89
imp 1609 5338
imp 1650 5353
imp 5966 89
imp 5967 89
imp 1615 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 1614 5982
imp 5983 89
imp 5965 5984
imp 5985 89
+ 384 5
= 5987 263
= 112 0
imp 2827 5989
* 59 273
= 5991 17
imp 5992 89
imp 451 5993
imp 5994 89
imp 5995 89
imp 2859 5996
imp 5997 89
imp 5998 89
imp 2640 5999
imp 6000 89
imp 6001 89
imp 2835 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 2833 6016
imp 6017 89
imp 5990 6018
imp 6019 89
= 2606 345
imp 6021 89
all 6022
imp 6023 89
imp 6024 191
= 346 423
imp 6026 89
all 6027
imp 6028 89
= 5492 584
imp 2640 5520
imp 6031 89
imp 6032 89
imp 6030 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6029 6047
imp 6048 89
imp 6025 6049
imp 6050 89
= 5162 345
imp 6052 89
all 6053
imp 6054 89
= 113 0
imp 6055 6056
= 346 424
imp 6058 89
all 6059
imp 6060 89
= 5492 1237
+ 273 127
* 59 6063
= 6064 17
imp 6065 89
imp 451 6066
imp 6067 89
imp 6068 89
imp 5517 6069
imp 6070 89
imp 6071 89
imp 5207 6072
imp 6073 89
imp 6074 89
imp 6062 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6061 6089
imp 6090 89
imp 6057 6091
imp 6092 89
imp 6051 6093
imp 6020 6094
imp 5988 6095
+ 345 17
= 6097 423
imp 1292 489
imp 1337 1656
imp 6100 89
imp 6101 89
imp 375 6102
imp 6103 89
imp 6104 89
imp 1301 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 1299 6119
imp 6120 89
imp 6099 6121
imp 6122 89
= 275 424
imp 6124 89
all 6125
imp 6126 89
imp 6127 191
= 2606 273
imp 6129 89
all 6130
imp 6131 89
+ 1237 112
= 6133 286
= 385 5182
imp 6135 89
all 6136
imp 6137 89
+ 5187 127
= 17 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6138 6144
imp 6145 89
imp 6146 89
imp 5179 6147
imp 6148 89
imp 6149 89
imp 301 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 457
imp 6159 89
imp 6160 89
imp 375 6161
imp 6162 89
imp 6163 89
imp 6134 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6132 6178
imp 6179 89
imp 6128 6180
imp 6181 89
= 5542 424
imp 6183 89
all 6184
imp 6185 89
imp 6186 216
= 2606 274
imp 6188 89
all 6189
imp 6190 89
= 6133 386
imp 6158 1800
imp 6193 89
imp 6194 89
imp 5587 6195
imp 6196 89
imp 6197 89
imp 6192 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6191 6212
imp 6213 89
imp 6187 6214
imp 6215 89
imp 6182 6216
imp 6123 6217
imp 6098 6218
all 6219
+ 424 17
= 6221 273
= 2471 273
imp 6223 89
all 6224
imp 6225 89
imp 6226 489
+ 273 1
= 6228 414
imp 6229 89
all 6230
imp 6231 89
+ 286 112
= 6233 1229
= 385 350
imp 6235 89
all 6236
imp 6237 89
+ 355 127
= 17 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
imp 6246 89
imp 344 6247
imp 6248 89
imp 6249 89
imp 301 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 1656
imp 6259 89
imp 6260 89
imp 2516 6261
imp 6262 89
imp 6263 89
imp 6234 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6232 6278
imp 6279 89
imp 6227 6280
imp 6281 89
= 2471 274
imp 6283 89
all 6284
imp 6285 89
imp 6286 191
= 275 414
imp 6288 89
all 6289
imp 6290 89
+ 386 112
= 6292 1229
= 385 5562
imp 6294 89
all 6295
imp 6296 89
+ 5567 127
= 17 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
imp 6305 89
imp 5559 6306
imp 6307 89
imp 6308 89
imp 301 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 457
imp 6318 89
imp 6319 89
imp 2516 6320
imp 6321 89
imp 6322 89
imp 6293 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6291 6337
imp 6338 89
imp 6287 6339
imp 6340 89
= 5677 274
imp 6342 89
all 6343
imp 6344 89
imp 6345 216
= 275 556
imp 6347 89
all 6348
imp 6349 89
= 6292 1623
imp 6317 1800
imp 6352 89
imp 6353 89
imp 5722 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6350 6371
imp 6372 89
imp 6346 6373
imp 6374 89
imp 6341 6375
imp 6282 6376
imp 6222 6377
all 6378
all 6379
= 1604 414
imp 2351 489
imp 2393 1659
imp 6383 89
imp 6384 89
imp 2357 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 2356 6399
imp 6400 89
imp 6382 6401
imp 6402 89
= 2347 384
imp 6404 89
all 6405
imp 6406 89
imp 6407 191
= 385 584
imp 6409 89
all 6410
imp 6411 89
= 1690 376
imp 2393 1729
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
+ 2029 1
= 6435 384
imp 6436 89
all 6437
imp 6438 89
imp 6439 216
= 385 1237
imp 6441 89
all 6442
imp 6443 89
= 1690 1310
= 169 2711
imp 6446 89
all 6447
imp 6448 89
imp 6449 341
all 6450
all 6451
s 2366
* 6453 5
s 6454
= 346 6455
imp 6456 89
all 6457
imp 6458 89
* 1 6455
+ 6460 263
= 17 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6459 6466
imp 6467 89
imp 6468 89
imp 6452 6469
imp 6470 89
imp 6471 89
imp 301 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 1803
imp 6481 89
imp 6482 89
imp 6445 6483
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
imp 6494 89
all 6495
imp 6496 89
imp 6444 6497
imp 6498 89
imp 6440 6499
imp 6500 89
imp 6434 6501
imp 6403 6502
imp 6381 6503
all 6504
all 6505
all 6506
spec 1831 127 2572
spec 6507 112 6508
spec 6380 1 6509
spec 6220 17 6510
spec 6096 5 6511
mp 2016 6512 2572
mp 5986 6513 2572
mp 5964 6514 2572
mp 5939 2572 6515
intro 6516
gen 6517
mp 2018 5914 6518
intro 6519
dne 6520
mp 2139 2572 6521
intro 6522
imp 1756 191
imp 1793 1729
imp 6525 89
imp 6526 89
imp 1758 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 979 6541
imp 6542 89
imp 6524 6543
imp 6544 89
= 1 18
= 13 51
= 1 17
= 422 112
imp 6549 89
all 6550
imp 6551 89
imp 6552 1380
= 113 112
imp 6554 89
all 6555
imp 6556 89
= 1879 423
imp 1928 1437
imp 6559 89
imp 6560 89
imp 1264 6561
imp 6562 89
imp 6563 89
imp 6558 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6557 6578
imp 6579 89
imp 6553 6580
imp 6581 89
imp 6552 489
imp 1264 1931
imp 6584 89
imp 6585 89
imp 6558 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6557 6600
imp 6601 89
imp 6583 6602
imp 6603 89
= 385 127
imp 6605 89
all 6606
imp 6607 89
imp 6608 5338
= 128 127
imp 6610 89
all 6611
imp 6612 89
= 285 273
imp 1904 5353
imp 6615 89
imp 6616 89
imp 6614 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6613 6631
imp 6632 89
imp 6609 6633
imp 6634 89
imp 6608 191
imp 1904 460
imp 6637 89
imp 6638 89
imp 6614 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6613 6653
imp 6654 89
imp 6636 6655
imp 6656 89
= 17 1
imp 6657 6658
imp 6635 6659
= 346 263
imp 6661 89
all 6662
imp 6663 89
imp 6664 489
= 2829 263
imp 6666 89
all 6667
imp 6668 89
= 2834 414
imp 1650 5461
imp 6671 89
imp 6672 89
imp 6670 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6669 6687
imp 6688 89
imp 6665 6689
imp 6690 89
imp 6664 191
imp 1650 2862
imp 6693 89
imp 6694 89
imp 6670 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6669 6709
imp 6710 89
imp 6692 6711
imp 6712 89
imp 6713 104
imp 6691 6714
all 6715
imp 2610 489
imp 2640 1931
imp 6718 89
imp 6719 89
imp 2616 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 2615 6734
imp 6735 89
imp 6717 6736
imp 6737 89
imp 2661 104
imp 6738 6739
all 6740
all 6741
spec 1982 17 2572
spec 6742 17 6743
spec 6716 5 6744
spec 6660 51 6745
= 7 127
imp 6747 89
all 6748
imp 6749 89
imp 6750 5338
= 285 127
imp 1407 5353
imp 6753 89
imp 6754 89
imp 6752 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 1047 6769
imp 6770 89
imp 6751 6771
imp 6772 89
subst 6773 112 17 2572 2572
mp 6604 6746 6774
spec 2009 17 2572
mp 6582 6775 6776
refl 5
law 6778
subst 6548 5 51 6777 6779
= 231 51
imp 1750 191
imp 1684 6782
imp 5157 191
imp 5130 6784
all 6785
spec 1868 112 2572
spec 6786 168 6787
spec 6783 1 6788
= 7 384
imp 6790 89
all 6791
imp 6792 89
subst 5299 112 17 2572 5301
spec 92 168 2572
subst 6793 17 112 6794 6795
mp 2014 6789 6796
mp 2080 6797 2572
subst 4149 1 0 6798 4151
add0 51
law 6800
subst 6781 0 1 6799 6801
subst 6547 51 5 6780 6802
refl 8
law 6804
subst 6546 8 51 6803 6805
imp 6793 1380
= 1690 127
imp 1726 1437
imp 6809 89
imp 6810 89
imp 1407 6811
imp 6812 89
imp 6813 89
imp 6808 6814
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
imp 4030 6828
imp 6829 89
imp 6807 6830
imp 6831 89
= 256 193
refl 168
law 6834
subst 6833 17 112 6794 6835
spec 2009 168 2572
subst 6832 168 256 6836 6837
subst 6545 51 8 6806 6838
mp 2139 2572 6839
intro 6840
mp 5885 6523 6841
intro 6842
dne 6843
mp 2139 2572 6844
intro 6845
= 13 0
imp 2296 191
imp 1609 6848
spec 6786 17 6787
spec 6849 5 6850
mp 1873 6851 2572
mp 1952 6852 2572
subst 6548 5 0 6853 6779
= 2 0
= 113 256
imp 6856 89
all 6857
imp 6858 89
imp 1047 5897
imp 1609 6860
= 2606 5
imp 6862 89
all 6863
imp 6864 89
imp 108 6865
imp 5130 6866
all 6867
spec 125 256 2572
spec 6868 17 6869
spec 6861 168 6870
mp 1873 6871 2572
spec 102 17 2572
mp 6859 6872 6873
mp 2014 6789 6874
mp 2080 6875 2572
subst 4149 1 0 6876 4151
add0 0
law 6878
subst 6855 0 1 6877 6879
subst 6847 0 5 6854 6880
subst 6546 8 0 6881 6805
= 1752 5
imp 6883 89
all 6884
imp 6885 89
imp 6886 545
= 8 345
imp 6888 89
all 6889
imp 6890 89
= 547 556
imp 1793 627
imp 6893 89
imp 6894 89
imp 6892 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6891 6909
imp 6910 89
imp 6887 6911
imp 6912 89
imp 6886 6913
spec 650 256 2572
spec 6914 168 6915
= 1752 6
imp 6917 89
all 6918
imp 6919 89
imp 5897 6920
spec 175 256 2572
spec 6921 17 6922
mp 1873 6923 2572
mp 2085 6916 6924
subst 6545 0 8 6882 6925
mp 2139 2572 6926
intro 6927
mp 5883 6846 6928
intro 6929
dne 6930
intro 6931
intro 6932
gen 6933
gen 6934
gen 6935
gen 6936
mp 2145 5882 6937
intro 6938
spec 1225 1 2572
= 169 17
imp 6941 89
all 6942
imp 6943 89
imp 6944 1380
= 25 17
imp 6946 89
all 6947
imp 6948 89
= 1227 263
imp 1288 1437
imp 6951 89
imp 6952 89
imp 583 6953
imp 6954 89
imp 6955 89
imp 6950 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6949 6970
imp 6971 89
imp 6945 6972
imp 6973 89
* 52 51
= 6975 1
+ 5 0
= 6977 5
+ 17 0
= 6979 17
= 1432 5
imp 6981 6582
imp 1490 6982
imp 1586 6983
imp 1586 6984
imp 6980 6985
+ 112 0
= 6987 112
imp 2805 89
imp 421 6989
imp 6990 89
imp 6991 89
imp 301 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
= 385 426
imp 7001 89
all 7002
imp 7003 89
+ 431 127
= 17 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7004 7010
imp 7011 89
imp 7012 89
imp 421 7013
imp 7014 89
imp 7015 89
imp 301 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 6608 1380
imp 413 1437
imp 7026 89
imp 7027 89
imp 1904 7028
imp 7029 89
imp 7030 89
imp 6614 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 6613 7045
imp 7046 89
imp 7025 7047
imp 7048 89
imp 1433 7049
imp 1490 7050
imp 7024 7051
imp 7000 7052
imp 6988 7053
all 7054
+ 127 0
= 7056 127
imp 6664 1380
imp 2859 1437
imp 7059 89
imp 7060 89
imp 1650 7061
imp 7062 89
imp 7063 89
imp 6670 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 6669 7078
imp 7079 89
imp 7058 7080
imp 7081 89
imp 1433 7082
imp 1490 7083
imp 618 7084
imp 1407 7085
imp 7057 7086
all 7087
all 7088
= 2606 423
imp 7090 89
all 7091
imp 7092 89
imp 7093 1380
= 1295 423
imp 7095 89
all 7096
imp 7097 89
= 1300 584
imp 1337 1437
imp 7100 89
imp 7101 89
imp 2640 7102
imp 7103 89
imp 7104 89
imp 7099 7105
imp 7106 89
imp 7107 89
all 7108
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
imp 7098 7119
imp 7120 89
imp 7094 7121
imp 7122 89
imp 1433 7123
imp 451 7124
imp 1288 7125
imp 583 7126
imp 6950 7127
all 7128
all 7129
all 7130
= 275 273
imp 7132 89
all 7133
imp 7134 89
imp 7135 1293
= 6228 273
imp 7137 89
all 7138
imp 7139 89
= 6233 286
imp 6258 1343
imp 7142 89
imp 7143 89
imp 375 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7140 7161
imp 7162 89
imp 7136 7163
imp 7164 89
imp 453 7165
imp 451 7166
imp 1928 7167
imp 1264 7168
imp 6558 7169
all 7170
all 7171
all 7172
all 7173
= 2471 423
imp 7175 89
all 7176
imp 7177 89
imp 7178 1293
= 1295 414
imp 7180 89
all 7181
imp 7182 89
= 1300 1229
imp 2516 1346
imp 7185 89
imp 7186 89
imp 7184 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7183 7201
imp 7202 89
imp 7179 7203
imp 7204 89
imp 453 7205
imp 451 7206
imp 1288 7207
imp 1904 7208
imp 4681 7209
all 7210
all 7211
all 7212
all 7213
all 7214
spec 1378 5 2572
spec 7215 5 7216
spec 7174 51 7217
spec 7131 0 7218
spec 7089 1 7219
spec 7055 1 7220
spec 6986 51 7221
add0 5
law 7223
mp 6978 7222 7224
mp 1181 7225 2572
mp 1181 7226 2572
mp 670 7227 2572
* 5 51
* 7229 51
= 7230 1
spec 53 1 2572
= 7230 52
refl 6975
law 7234
subst 7233 52 1 7232 7235
subst 7231 52 1 7232 7236
mp 6976 7228 7237
mp 6974 2572 7238
intro 7239
gen 7240
mp 1224 6940 7241
intro 7242
dne 7243
gen 7244
mp 2010 6939 7245
intro 7246
= 422 558
imp 7248 89
all 7249
imp 7250 89
+ 563 112
= 17 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7251 7257
imp 7258 89
imp 7259 89
imp 555 7260
imp 7261 89
imp 7262 89
imp 301 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
spec 1225 127 2572
= 127 112
imp 451 89
all 7276
spec 1225 17 2572
= 263 127
= 69 193
imp 7280 89
all 7281
= 59 0
imp 7283 89
spec 198 59 2572
= 0 59
imp 678 4938
spec 189 0 2572
spec 7287 59 7288
= 231 148
imp 7290 89
all 7291
imp 7292 89
imp 678 7293
imp 910 7294
spec 685 5 2572
spec 7295 1 7296
= 422 388
imp 7298 89
all 7299
imp 7300 89
+ 393 112
= 17 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7301 7307
imp 7308 89
imp 7309 89
imp 383 7310
imp 7311 89
imp 7312 89
imp 301 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 678
spec 1834 423 2572
spec 7322 5 7323
mp 1928 7324 2572
mp 674 7297 7325
= 422 593
imp 7327 89
all 7328
imp 7329 89
+ 598 112
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7330 7336
imp 7337 89
imp 7338 89
imp 591 7339
imp 7340 89
imp 7341 89
imp 301 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 678
spec 1834 112 2572
spec 7351 1 7352
mp 451 7353 2572
mp 678 7326 7354
mp 682 7289 7355
= 1 69
refl 59
law 7358
subst 7357 59 0 2572 7359
mp 7286 7356 7360
intro 7361
mp 7284 7285 7362
= 423 263
* 423 193
* 263 193
= 7365 7366
* 273 193
= 7368 7365
= 273 423
imp 7369 7370
* 414 193
= 7372 221
= 414 5
imp 7373 7374
all 7375
spec 229 423 2572
spec 7376 263 7377
spec 7371 1 7378
* 273 1
* 423 1
= 7380 7381
* 273 781
= 7383 1
* 69 423
* 263 69
* 781 273
= 7387 1
= 127 1
* 69 263
* 781 423
= 7391 1
* 17 263
* 5 7393
* 423 781
= 1 7395
= 7395 1
* 5 17
* 263 7398
* 17 112
* 423 7400
= 7401 1
* 263 17
* 5 7403
* 423 112
* 17 7405
= 7406 70
* 1 423
= 7381 7408
spec 66 263 2572
spec 7409 17 7410
refl 7404
law 7412
subst 7407 7403 7393 7411 7413
* 5 263
* 7415 17
* 17 423
* 7417 1
* 17 7381
= 7418 7419
* 148 1
* 112 59
= 7421 7422
all 7423
spec 86 5 2572
spec 7424 263 7425
spec 7420 17 7426
* 263 5
* 7428 17
* 423 17
* 7430 112
* 1 112
= 7431 7432
spec 7409 5 7410
refl 7429
law 7435
subst 7433 7428 7415 7434 7436
= 1 7431
* 7430 1
* 423 70
= 7439 7440
* 273 5
* 7442 1
* 273 59
= 7443 7444
all 7445
spec 86 263 2572
spec 7446 5 7447
spec 7441 17 7448
subst 7438 7429 7399 7449 7436
subst 7402 7429 7416 7437 7450
subst 7402 7416 7404 7427 7451
subst 7402 7404 7394 7414 7452
= 7395 7381
= 687 7432
spec 66 17 2572
spec 7455 5 7456
refl 7386
law 7458
subst 7454 69 7398 7457 7459
subst 7397 7399 7394 7453 7460
subst 7396 7386 7394 7461 7459
* 7398 263
* 7400 1
* 17 687
= 7464 7465
spec 7424 17 7425
spec 7466 263 7467
= 7391 7408
refl 7390
law 7470
subst 7469 69 7398 7457 7471
subst 7392 7463 7394 7468 7472
subst 7392 7394 7386 7462 7473
= 1 7391
= 2606 1625
imp 7476 89
all 7477
imp 7478 89
+ 1630 423
= 17 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7479 7485
imp 7486 89
imp 7487 89
imp 1622 7488
imp 7489 89
imp 7490 89
imp 301 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
= 6063 414
= 2347 414
imp 7501 89
all 7502
imp 7503 89
= 263 0
imp 7504 7505
+ 414 1
= 7507 584
imp 7508 89
all 7509
imp 7510 89
+ 1229 112
= 7512 376
= 385 2491
imp 7514 89
all 7515
imp 7516 89
+ 2496 127
= 17 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 7525 89
imp 2488 7526
imp 7527 89
imp 7528 89
imp 301 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
* 59 584
= 7538 17
imp 7539 89
imp 451 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
imp 7545 89
imp 2393 7546
imp 7547 89
imp 7548 89
imp 7513 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7511 7563
imp 7564 89
imp 7506 7565
imp 7566 89
imp 4406 4470
* 59 286
= 7569 17
imp 7570 89
imp 451 7571
imp 7572 89
imp 7573 89
imp 4438 7574
imp 7575 89
imp 7576 89
imp 2223 7577
imp 7578 89
imp 7579 89
imp 4414 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 4412 7594
imp 7595 89
imp 7568 7596
imp 7597 89
+ 414 263
= 7599 584
= 275 1312
imp 7601 89
all 7602
imp 7603 89
+ 1317 273
= 17 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7604 7610
imp 7611 89
imp 7612 89
imp 1309 7613
imp 7614 89
imp 7615 89
imp 301 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
* 687 423
= 7625 127
imp 7271 7626
imp 7499 7627
imp 7624 7628
imp 7600 7629
imp 7598 7630
= 273 0
imp 4171 7632
* 59 1229
= 7634 17
imp 7635 89
imp 451 7636
imp 7637 89
imp 7638 89
imp 4203 7639
imp 7640 89
imp 7641 89
imp 2738 7642
imp 7643 89
imp 7644 89
imp 4179 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 4177 7659
imp 7660 89
imp 7633 7661
imp 7662 89
+ 584 423
= 7664 286
= 2471 350
imp 7666 89
all 7667
imp 7668 89
+ 355 414
= 17 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7669 7675
imp 7676 89
imp 7677 89
imp 344 7678
imp 7679 89
imp 7680 89
imp 301 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
= 422 1239
imp 7690 89
all 7691
imp 7692 89
+ 1244 112
= 17 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7693 7699
imp 7700 89
imp 7701 89
imp 1236 7702
imp 7703 89
imp 7704 89
imp 301 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
= 5991 263
imp 7713 7714
imp 1337 7715
imp 7689 7716
imp 7665 7717
imp 7663 7718
all 7719
= 414 0
imp 4289 7721
* 59 376
= 7723 17
imp 7724 89
imp 451 7725
imp 7726 89
imp 7727 89
imp 4321 7728
imp 7729 89
imp 7730 89
imp 2977 7731
imp 7732 89
imp 7733 89
imp 4297 7734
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
imp 7745 89
all 7746
imp 7747 89
imp 4295 7748
imp 7749 89
imp 7722 7750
imp 7751 89
+ 286 273
= 7753 1229
imp 7321 1339
imp 6258 7755
imp 2516 7756
imp 7754 7757
imp 7752 7758
all 7759
all 7760
= 3107 376
imp 7762 89
all 7763
imp 7764 89
= 584 0
imp 7765 7766
+ 376 1
= 7768 347
imp 7769 89
all 7770
imp 7771 89
+ 302 112
= 7773 2195
= 385 2952
imp 7775 89
all 7776
imp 7777 89
+ 2957 127
= 17 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7778 7784
imp 7785 89
imp 7786 89
imp 2949 7787
imp 7788 89
imp 7789 89
imp 301 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
* 59 347
= 7799 17
imp 7800 89
imp 451 7801
imp 7802 89
imp 7803 89
imp 7798 7804
imp 7805 89
imp 7806 89
imp 3153 7807
imp 7808 89
imp 7809 89
imp 7774 7810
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
imp 7772 7824
imp 7825 89
imp 7767 7826
imp 7827 89
imp 451 7539
imp 7537 7829
imp 2393 7830
imp 7513 7831
imp 7828 7832
all 7833
all 7834
all 7835
= 3440 347
imp 7837 89
all 7838
imp 7839 89
imp 7840 1293
+ 347 1
= 7842 1302
imp 7843 89
all 7844
imp 7845 89
+ 2195 112
= 7847 2358
= 385 3128
imp 7849 89
all 7850
imp 7851 89
+ 3133 127
= 17 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7852 7858
imp 7859 89
imp 7860 89
imp 3125 7861
imp 7862 89
imp 7863 89
imp 301 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 1343
imp 7873 89
imp 7874 89
imp 3486 7875
imp 7876 89
imp 7877 89
imp 7848 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7846 7892
imp 7893 89
imp 7841 7894
imp 7895 89
imp 4438 1592
imp 2223 7897
imp 4414 7898
imp 7896 7899
all 7900
all 7901
all 7902
all 7903
+ 2366 1
= 7905 423
imp 7906 89
all 7907
imp 7908 89
imp 7909 1293
= 1295 302
imp 7911 89
all 7912
imp 7913 89
= 1300 2187
v n23
= 169 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 341
all 7921
all 7922
s 3118
* 7924 5
s 7925
= 346 7926
imp 7927 89
all 7928
imp 7929 89
* 1 7926
+ 7931 263
= 17 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7930 7937
imp 7938 89
imp 7939 89
imp 7923 7940
imp 7941 89
imp 7942 89
imp 301 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 1346
imp 7952 89
imp 7953 89
imp 7915 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7914 7968
imp 7969 89
imp 7910 7970
imp 7971 89
= 1227 1302
imp 2738 1593
imp 7973 7974
imp 7972 7975
all 7976
all 7977
all 7978
all 7979
all 7980
spec 1602 414 2572
spec 7981 273 7982
spec 7904 263 7983
spec 7836 127 7984
spec 7761 112 7985
spec 7720 17 7986
spec 7631 5 7987
mp 7567 7988 2572
mp 7500 7989 2572
mp 7499 7990 2572
mp 1904 7991 2572
mp 618 7992 2572
subst 7475 7390 112 7993 7471
subst 7389 7390 7386 7474 7994
imp 7504 4470
imp 7537 7574
imp 7997 89
imp 7998 89
imp 2393 7999
imp 8000 89
imp 8001 89
imp 7513 8002
imp 8003 89
imp 8004 89
all 8005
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
imp 7511 8016
imp 8017 89
imp 7996 8018
imp 8019 89
imp 4406 7632
imp 4438 7639
imp 8022 89
imp 8023 89
imp 2223 8024
imp 8025 89
imp 8026 89
imp 4414 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 4412 8041
imp 8042 89
imp 8021 8043
imp 8044 89
* 687 273
= 8046 127
imp 7271 8047
imp 7499 8048
imp 7624 8049
imp 7600 8050
imp 8045 8051
imp 4171 7721
imp 4203 7728
imp 8054 89
imp 8055 89
imp 2738 8056
imp 8057 89
imp 8058 89
imp 4179 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 4177 8073
imp 8074 89
imp 8053 8075
imp 8076 89
= 1338 263
imp 7713 8078
imp 1337 8079
imp 7689 8080
imp 7665 8081
imp 8077 8082
all 8083
imp 4289 7766
imp 4321 7804
imp 8086 89
imp 8087 89
imp 2977 8088
imp 8089 89
imp 8090 89
imp 4297 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 4295 8105
imp 8106 89
imp 8085 8107
imp 8108 89
imp 7321 7539
imp 6258 8110
imp 2516 8111
imp 7754 8112
imp 8109 8113
all 8114
all 8115
= 286 0
imp 7765 8117
* 59 1302
= 8119 17
imp 8120 89
imp 451 8121
imp 8122 89
imp 8123 89
imp 7798 8124
imp 8125 89
imp 8126 89
imp 3153 8127
imp 8128 89
imp 8129 89
imp 7774 8130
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
imp 8141 89
all 8142
imp 8143 89
imp 7772 8144
imp 8145 89
imp 8118 8146
imp 8147 89
imp 451 7570
imp 7537 8149
imp 2393 8150
imp 7513 8151
imp 8148 8152
all 8153
all 8154
all 8155
spec 7904 423 7983
spec 8156 127 8157
spec 8116 112 8158
spec 8084 17 8159
spec 8052 5 8160
mp 8020 8161 2572
mp 7500 8162 2572
mp 7499 8163 2572
mp 1904 8164 2572
mp 618 8165 2572
subst 7388 112 7386 7995 8166
* 5 7417
= 1 7387
* 7398 423
spec 7466 423 7467
* 1 273
= 7387 8172
refl 7385
law 8174
subst 8173 69 7398 7457 8175
subst 7388 8170 8168 8171 8176
subst 8169 7385 8168 8177 8175
* 423 7398
* 273 7400
= 8180 1
* 5 7430
* 273 112
* 17 8183
= 8184 70
= 7380 8172
spec 66 423 2572
spec 8186 17 8187
refl 8182
law 8189
subst 8185 7430 7417 8188 8190
* 5 423
* 8192 17
* 17 273
* 8194 1
* 17 7380
= 8195 8196
spec 7424 423 7425
spec 8197 17 8198
* 423 5
* 8200 17
* 273 17
* 8202 112
= 8203 7432
spec 8186 5 8187
refl 8201
law 8206
subst 8204 8200 8192 8205 8207
= 1 8203
* 8202 1
* 273 70
= 8210 8211
* 414 5
* 8213 1
* 414 59
= 8214 8215
all 8216
spec 86 423 2572
spec 8217 5 8218
spec 8212 17 8219
subst 8209 8201 8179 8220 8207
subst 8181 8201 8193 8208 8221
subst 8181 8193 8182 8199 8222
subst 8181 8182 8168 8191 8223
= 7383 7380
* 423 69
refl 8226
law 8227
subst 8225 69 7398 7457 8228
subst 7384 8179 8168 8224 8229
subst 7384 8168 7385 8178 8230
subst 7384 7385 7386 8167 8231
subst 7382 69 193 2572 8232
mp 7367 7379 8233
mp 7364 2572 8234
intro 8235
gen 8236
mp 7282 7363 8237
intro 8238
dne 8239
mp 7279 2572 8240
intro 8241
gen 8242
mp 7277 7278 8243
intro 8244
dne 8245
mp 7275 2572 8246
intro 8247
gen 8248
mp 7273 7274 8249
intro 8250
dne 8251
mp 5884 2572 8252
intro 8253
gen 8254
mp 7273 7274 8255
intro 8256
dne 8257
mp 37 2572 8258
intro 8259
gen 8260
mp 1877 5906 8261
intro 8262
dne 8263
mp 104 2572 8264
intro 8265
spec 6849 1 6850
mp 1873 8267 2572
mp 1977 8268 2572
subst 4149 1 0 8269 4151
subst 6658 0 1 8270 6853
mp 104 2572 8271
intro 8272
mp 5883 8266 8273
intro 8274
dne 8275
intro 8276
intro 8277
gen 8278
gen 8279
gen 8280
gen 8281
mp 1983 7247 8282
intro 8283
mp 1840 2572 2572
intro 8285
intro 8286
mp 1863 2572 8287
intro 8288
dne 8289
mp 1839 8290 2572
intro 8291
intro 8292
gen 8293
gen 8294
gen 8295
mp 1869 8284 8296
intro 8297
imp 1517 678
all 8299
imp 1834 8300
all 8301
imp 1490 678
all 8303
ind 1834
spec 1492 1 2572
mp 1490 8306 2572
subst 4149 1 51 8307 4151
spec 235 0 2572
subst 678 51 1 8308 8309
intro 8310
gen 8311
mp 8304 8305 8312
= 169 274
imp 8314 89
all 8315
imp 8316 89
imp 8317 341
all 8318
all 8319
imp 2589 89
imp 8320 8321
imp 8322 89
imp 8323 89
imp 301 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
= 5 736
imp 8333 89
imp 451 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8332 8339
spec 1561 5 2572
spec 8340 1 8341
mp 1517 8342 2572
subst 6548 5 1552 2572 6779
= 231 256
imp 8345 89
all 8346
imp 8347 89
= 231 384
imp 8349 89
all 8350
imp 8351 89
= 231 980
imp 8353 89
all 8354
imp 8355 89
imp 678 8356
imp 8352 8357
spec 685 168 2572
spec 8358 1 8359
spec 235 17 2572
mp 8348 8360 8361
imp 451 678
spec 8363 1 2572
mp 1551 8364 2572
mp 678 8362 8365
subst 678 1552 5 8344 8366
intro 8367
mp 1553 2572 2572
intro 8369
intro 8370
mp 1555 2572 8371
intro 8372
dne 8373
mp 1553 8368 8374
intro 8375
mp 1551 2572 2572
intro 8377
intro 8378
mp 1555 2572 8379
intro 8380
dne 8381
mp 1551 8376 8382
intro 8383
mp 1556 8384 2572
mp 674 2572 8385
intro 8386
gen 8387
mp 1558 8343 8388
intro 8389
dne 8390
intro 8391
gen 8392
intro 8393
gen 8394
mp 8302 8313 8395
mp 1835 8298 8396
intro 8397
imp 6055 5262
imp 5517 5274
imp 8400 89
imp 8401 89
imp 5207 8402
imp 8403 89
imp 8404 89
imp 6062 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 6061 8419
imp 8420 89
imp 8399 8421
imp 8422 89
= 3361 0
imp 6186 8424
* 59 3388
= 8426 17
imp 8427 89
imp 451 8428
imp 8429 89
imp 8430 89
imp 6158 8431
imp 8432 89
imp 8433 89
imp 5587 8434
imp 8435 89
imp 8436 89
imp 6192 8437
imp 8438 89
imp 8439 89
all 8440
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
imp 6191 8451
imp 8452 89
imp 8425 8453
imp 8454 89
imp 6345 4912
* 59 3421
= 8457 17
imp 8458 89
imp 451 8459
imp 8460 89
imp 8461 89
imp 6317 8462
imp 8463 89
imp 8464 89
imp 5722 8465
imp 8466 89
imp 8467 89
imp 6351 8468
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
imp 6350 8482
imp 8483 89
imp 8456 8484
imp 8485 89
* 345 1
* 425 8487
* 8488 547
* 274 17
= 8489 8490
* 556 112
s 8492
+ 8493 1
= 8494 3330
imp 8495 89
all 8496
imp 8497 89
+ 3335 8492
= 17 8499
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 8498 8504
imp 8505 89
imp 8506 89
imp 5790 8507
imp 8508 89
imp 8509 89
imp 301 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
* 1237 127
s 8519
+ 8520 1
= 8521 2031
imp 8522 89
all 8523
imp 8524 89
+ 2036 8519
= 17 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8525 8531
imp 8532 89
imp 8533 89
imp 2028 8534
imp 8535 89
imp 8536 89
imp 301 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
* 386 263
s 8546
+ 8547 1
= 8548 1701
imp 8549 89
all 8550
imp 8551 89
+ 1706 8546
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8552 8558
imp 8559 89
imp 8560 89
imp 1698 8561
imp 8562 89
imp 8563 89
imp 301 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
+ 424 345
= 8573 274
+ 274 424
= 8575 556
* 1623 423
s 8577
+ 8578 1
= 8579 1768
imp 8580 89
all 8581
imp 8582 89
+ 1773 8577
= 17 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8583 8589
imp 8590 89
imp 8591 89
imp 1765 8592
imp 8593 89
imp 8594 89
imp 301 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
= 422 2031
imp 8604 89
all 8605
imp 8606 89
+ 2036 112
= 17 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 8607 8613
imp 8614 89
imp 8615 89
imp 2028 8616
imp 8617 89
imp 8618 89
imp 301 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
* 8490 1
* 8628 1794
= 8629 8492
= 6435 556
imp 8631 89
all 8632
imp 8633 89
= 1794 0
imp 8634 8635
= 2471 1237
imp 8637 89
all 8638
imp 8639 89
+ 1623 112
= 8641 1310
= 385 5697
imp 8643 89
all 8644
imp 8645 89
+ 5702 127
= 17 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8646 8652
imp 8653 89
imp 8654 89
imp 5694 8655
imp 8656 89
imp 8657 89
imp 301 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
+ 584 414
* 59 8667
= 8668 17
imp 8669 89
imp 451 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
imp 8675 89
imp 6480 8676
imp 8677 89
imp 8678 89
imp 8642 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8640 8693
imp 8694 89
imp 8636 8695
imp 8696 89
imp 8630 8697
imp 8627 8698
imp 8572 8699
imp 8603 8700
imp 8576 8701
+ 556 274
= 8703 1237
* 1310 273
s 8705
+ 8706 1
= 8707 5182
imp 8708 89
all 8709
imp 8710 89
+ 5187 8705
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 89
imp 5179 8720
imp 8721 89
imp 8722 89
imp 301 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
= 422 1701
imp 8732 89
all 8733
imp 8734 89
+ 1706 112
= 17 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8735 8741
imp 8742 89
imp 8743 89
imp 1698 8744
imp 8745 89
imp 8746 89
imp 301 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
= 5269 8519
+ 1699 1
= 8757 1237
imp 8758 89
all 8759
imp 8760 89
= 3273 0
imp 8761 8762
= 2347 386
imp 8764 89
all 8765
imp 8766 89
+ 1310 112
= 8768 348
= 169 2950
imp 8770 89
all 8771
imp 8772 89
imp 8773 341
all 8774
all 8775
s 2196
* 8777 5
s 8778
= 346 8779
imp 8780 89
all 8781
imp 8782 89
* 1 8779
+ 8784 263
= 17 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 8783 8790
imp 8791 89
imp 8792 89
imp 8776 8793
imp 8794 89
imp 8795 89
imp 301 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
= 385 6455
imp 8805 89
all 8806
imp 8807 89
+ 6460 127
= 17 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 8808 8814
imp 8815 89
imp 8816 89
imp 6452 8817
imp 8818 89
imp 8819 89
imp 301 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
+ 286 584
* 59 8829
= 8830 17
imp 8831 89
imp 451 8832
imp 8833 89
imp 8834 89
imp 8828 8835
imp 8836 89
imp 8837 89
imp 8804 8838
imp 8839 89
imp 8840 89
imp 8769 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8767 8855
imp 8856 89
imp 8763 8857
imp 8858 89
imp 8756 8859
imp 8755 8860
imp 5517 8861
imp 8731 8862
imp 8704 8863
all 8864
+ 1237 556
= 8866 386
= 422 1768
imp 8868 89
all 8869
imp 8870 89
+ 1773 112
= 17 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8871 8877
imp 8878 89
imp 8879 89
imp 1765 8880
imp 8881 89
imp 8882 89
imp 301 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
+ 1766 1
= 8892 386
imp 8893 89
all 8894
imp 8895 89
= 3388 0
imp 8896 8897
= 2176 1623
imp 8899 89
all 8900
imp 8901 89
+ 348 112
= 8903 2489
= 169 3126
imp 8905 89
all 8906
imp 8907 89
imp 8908 341
all 8909
all 8910
s 2711
* 8912 5
s 8913
= 346 8914
imp 8915 89
all 8916
imp 8917 89
* 1 8914
+ 8919 263
= 17 8920
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
imp 8918 8925
imp 8926 89
imp 8927 89
imp 8911 8928
imp 8929 89
imp 8930 89
imp 301 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
= 385 8779
imp 8940 89
all 8941
imp 8942 89
+ 8784 127
= 17 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8943 8949
imp 8950 89
imp 8951 89
imp 8776 8952
imp 8953 89
imp 8954 89
imp 301 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
+ 1229 286
* 59 8964
= 8965 17
imp 8966 89
imp 451 8967
imp 8968 89
imp 8969 89
imp 8963 8970
imp 8971 89
imp 8972 89
imp 8939 8973
imp 8974 89
imp 8975 89
imp 8904 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8902 8990
imp 8991 89
imp 8898 8992
imp 8993 89
imp 8427 8994
imp 8891 8995
imp 6158 8996
imp 5587 8997
imp 8867 8998
all 8999
all 9000
+ 5180 1
= 9002 1623
imp 9003 89
all 9004
imp 9005 89
= 3421 0
imp 9006 9007
= 2692 1310
imp 9009 89
all 9010
imp 9011 89
+ 2489 112
= 9013 2366
= 169 3459
imp 9015 89
all 9016
imp 9017 89
imp 9018 341
all 9019
all 9020
s 2950
* 9022 5
s 9023
= 346 9024
imp 9025 89
all 9026
imp 9027 89
* 1 9024
+ 9029 263
= 17 9030
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 9028 9035
imp 9036 89
imp 9037 89
imp 9021 9038
imp 9039 89
imp 9040 89
imp 301 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
= 385 8914
imp 9050 89
all 9051
imp 9052 89
+ 8919 127
= 17 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9053 9059
imp 9060 89
imp 9061 89
imp 8911 9062
imp 9063 89
imp 9064 89
imp 301 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
+ 376 1229
* 59 9074
= 9075 17
imp 9076 89
imp 451 9077
imp 9078 89
imp 9079 89
imp 9073 9080
imp 9081 89
imp 9082 89
imp 9049 9083
imp 9084 89
imp 9085 89
imp 9014 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9012 9100
imp 9101 89
imp 9008 9102
imp 9103 89
imp 8458 9104
imp 451 9105
imp 6317 9106
imp 5722 9107
imp 6351 9108
all 9109
all 9110
all 9111
+ 5560 1
= 9113 1310
imp 9114 89
all 9115
imp 9116 89
imp 9117 1293
= 2931 348
imp 9119 89
all 9120
imp 9121 89
+ 2366 112
= 9123 2196
= 169 7924
imp 9125 89
all 9126
imp 9127 89
imp 9128 341
all 9129
all 9130
s 3126
* 9132 5
s 9133
= 346 9134
imp 9135 89
all 9136
imp 9137 89
* 1 9134
+ 9139 263
= 17 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9138 9145
imp 9146 89
imp 9147 89
imp 9131 9148
imp 9149 89
imp 9150 89
imp 301 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
= 385 9024
imp 9160 89
all 9161
imp 9162 89
+ 9029 127
= 17 9164
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 9163 9169
imp 9170 89
imp 9171 89
imp 9021 9172
imp 9173 89
imp 9174 89
imp 301 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 1343
imp 9184 89
imp 9185 89
imp 9159 9186
imp 9187 89
imp 9188 89
imp 9124 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9122 9203
imp 9204 89
imp 9118 9205
imp 9206 89
imp 453 9207
imp 451 9208
imp 8666 9209
imp 6480 9210
imp 8642 9211
all 9212
all 9213
all 9214
all 9215
= 1227 348
+ 5695 1
= 9218 423
imp 9219 89
all 9220
imp 9221 89
imp 9222 1293
= 1295 2489
imp 9224 89
all 9225
imp 9226 89
= 1300 2711
s 3451
= 169 9229
imp 9230 89
all 9231
imp 9232 89
imp 9233 341
all 9234
all 9235
s 3459
* 9237 5
s 9238
= 346 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 263
= 17 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
imp 9252 89
imp 9236 9253
imp 9254 89
imp 9255 89
imp 301 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 1346
imp 9265 89
imp 9266 89
imp 9228 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9227 9281
imp 9282 89
imp 9223 9283
imp 9284 89
imp 453 9285
imp 451 9286
imp 1288 9287
imp 8804 9288
imp 9217 9289
all 9290
all 9291
all 9292
all 9293
all 9294
spec 1378 274 2572
spec 9295 424 9296
spec 9216 547 9297
spec 9112 345 9298
spec 9001 8490 9299
spec 8865 425 9300
spec 8702 8487 9301
= 8575 1
+ 424 263
s 9304
+ 274 423
s 9306
= 9307 193
refl 9305
law 9309
subst 9308 9304 273 2572 9310
+ 263 423
+ 51 9312
+ 51 9313
= 1 9307
= 9307 1
+ 9313 51
+ 423 273
+ 51 9318
+ 9319 51
= 9320 1
+ 9312 51
+ 51 9322
+ 9318 51
+ 51 9324
= 9325 231
= 9324 1
+ 51 423
+ 263 9328
+ 423 231
+ 51 1295
= 9330 9331
+ 273 8
+ 5 6228
= 9333 9334
all 9335
spec 34 263 2572
spec 9336 51 9337
spec 9332 423 9338
+ 423 51
+ 263 9340
+ 273 51
+ 423 9342
= 9343 1295
+ 1 273
= 6228 9345
spec 15 423 2572
spec 9346 51 9347
refl 9341
law 9349
subst 9344 9340 9328 9348 9350
+ 9318 1
+ 423 6228
= 9352 9353
+ 273 5
+ 9355 1
= 9356 9333
all 9357
spec 23 263 2572
spec 9358 423 9359
spec 9354 51 9360
subst 9327 9341 9329 9351 9361
subst 9327 9329 9313 9339 9362
refl 9323
law 9364
subst 9326 9322 9313 9363 9365
+ 9319 1
+ 51 9352
= 9367 9368
+ 51 5
+ 9370 1
+ 51 8
= 9371 9372
all 9373
spec 23 51 2572
spec 9374 9312 9375
spec 9369 51 9376
subst 9321 9323 9314 9366 9377
s 9313
= 1 9320
+ 9313 0
s 9381
+ 9319 0
s 9383
= 9384 193
add0 9313
law 9386
refl 9382
law 9388
subst 9385 9381 9313 9387 9389
addS 9313 0
law 9391
subst 9321 9382 9379 9390 9392
refl 9317
law 9394
subst 9380 9317 9379 9393 9395
= 9306 1
+ 9328 263
+ 51 273
+ 9399 423
= 9400 1
+ 51 3273
+ 51 3388
= 9403 231
spec 9346 263 9347
refl 9402
law 9406
subst 9404 3273 9312 9405 9407
+ 9399 1
+ 51 6228
= 9409 9410
spec 9374 423 9375
spec 9411 263 9412
subst 9401 9402 9313 9408 9413
+ 1 423
= 9306 9415
= 274 1
= 1 9342
= 9342 1
+ 423 0
s 9420
+ 273 0
s 9422
= 9423 193
add0 423
law 9425
refl 9421
law 9427
subst 9424 9420 423 9426 9428
addS 423 0
law 9430
subst 9419 9421 424 9429 9431
refl 9340
law 9433
subst 9418 9340 424 9432 9434
subst 9417 9340 9328 9348 9435
refl 9304
law 9437
subst 9416 424 9328 9436 9438
subst 9397 9398 9313 9414 9439
subst 9308 9304 9313 9440 9310
subst 9316 9379 9317 9396 9441
subst 9316 9317 9314 9378 9442
subst 9315 9305 9314 9443 9310
+ 51 263
+ 9328 9445
+ 9399 9328
= 9447 1
+ 423 9445
+ 51 9449
+ 273 9328
+ 51 9451
= 9452 231
= 9451 1
+ 273 231
= 9455 9410
+ 414 8
+ 5 7507
= 9457 9458
all 9459
spec 34 423 2572
spec 9460 51 9461
spec 9456 263 9462
subst 9454 9402 9313 9408 9463
refl 9450
law 9465
subst 9453 9449 9313 9464 9466
spec 9411 9445 9412
subst 9448 9450 9314 9467 9468
+ 9328 345
+ 9399 424
= 9471 9409
= 424 1
+ 263 51
= 1295 9415
spec 15 263 2572
spec 9475 51 9476
= 1 9340
= 9340 1
+ 263 0
s 9480
= 9421 193
add0 263
law 9483
refl 9481
law 9485
subst 9482 9480 263 9484 9486
addS 263 0
law 9488
subst 9479 9481 345 9487 9489
refl 9474
law 9491
subst 9478 9474 345 9490 9492
subst 9473 9474 9445 9477 9493
refl 9470
law 9495
subst 9472 345 9445 9494 9496
+ 1 424
= 8575 9498
refl 8573
law 9500
subst 9499 424 9328 9436 9501
subst 9303 9470 9446 9497 9502
subst 9303 9446 9314 9469 9503
subst 9303 9314 9305 9444 9504
subst 9303 9305 274 9311 9505
mp 8574 9302 9506
= 422 1625
imp 9508 89
all 9509
imp 9510 89
+ 1630 112
= 17 9512
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 9511 9517
imp 9518 89
imp 9519 89
imp 1622 9520
imp 9521 89
imp 9522 89
imp 301 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
* 1623 112
s 9532
+ 9533 1
= 9534 1768
imp 9535 89
all 9536
imp 9537 89
+ 1773 9532
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 1765 9547
imp 9548 89
imp 9549 89
imp 301 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9531 9558
spec 1221 273 2572
spec 9559 17 9560
mp 1904 9561 2572
mp 8572 9507 9562
* 386 112
s 9564
+ 9565 1
= 9566 1701
imp 9567 89
all 9568
imp 9569 89
+ 1706 9564
= 17 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9570 9576
imp 9577 89
imp 9578 89
imp 1698 9579
imp 9580 89
imp 9581 89
imp 301 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 7321 9590
spec 1221 423 2572
spec 9591 5 9592
mp 1928 9593 2572
mp 8545 9563 9594
+ 4154 1
= 9596 2031
imp 9597 89
all 9598
imp 9599 89
+ 2036 4153
= 17 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
imp 9608 89
imp 2028 9609
imp 9610 89
imp 9611 89
imp 301 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 7713 9620
spec 1221 263 2572
spec 9621 1 9622
mp 7271 9623 2572
mp 8518 9595 9624
* 8490 425
* 9626 1794
= 9627 1
* 5 8487
* 9629 127
* 424 9630
* 425 1
* 9632 112
* 345 9633
+ 9631 9634
* 17 425
* 9636 263
* 274 9637
* 8490 5
* 9639 127
* 424 9640
+ 9638 9641
= 9642 1
* 424 17
* 345 17
+ 9644 9645
* 274 112
* 424 112
+ 9647 9648
* 193 112
= 9649 9650
= 1 414
= 1 9306
subst 9653 9304 273 2572 9438
refl 273
law 9655
subst 9652 273 9304 9654 9656
= 9649 1
+ 7393 7417
+ 17 9659
+ 17 9660
* 9305 17
* 9307 112
= 1 9663
= 9663 1
* 9314 17
+ 51 9319
* 9667 112
= 9668 1
* 9313 17
+ 3629 9670
* 9319 112
+ 3591 9672
= 9673 1
+ 17 9670
+ 112 9672
= 9676 113
= 9672 1
* 9312 17
+ 3629 9679
* 9318 112
+ 3591 9681
= 9682 1
+ 17 9679
+ 112 9681
= 9685 113
= 9681 1
+ 7403 7430
+ 7405 8183
= 9689 1
+ 7393 7430
* 112 423
+ 9692 8183
+ 9692 1
= 9693 9694
refl 9691
law 9696
subst 9695 7430 7417 8188 9697
+ 1 8183
= 9689 9699
refl 9688
law 9701
subst 9700 7403 7393 7411 9702
subst 9690 9691 9659 9698 9703
* 9318 1
+ 7381 7380
= 9705 9706
* 9355 1
+ 7380 59
= 9708 9709
all 9710
spec 80 263 2572
spec 9711 423 9712
spec 9707 17 9713
subst 9687 9688 9659 9704 9714
refl 9684
law 9716
subst 9686 9679 9659 9715 9717
+ 1 9681
= 9682 9719
spec 56 17 2572
refl 9680
law 9722
subst 9720 3629 17 9721 9723
subst 9683 9684 9660 9718 9724
* 9319 1
+ 55 9705
= 9726 9727
* 9370 1
+ 55 59
= 9729 9730
all 9731
spec 80 51 2572
spec 9732 9312 9733
spec 9728 17 9734
subst 9678 9680 9660 9725 9735
refl 9675
law 9737
subst 9677 9670 9660 9736 9738
+ 1 9672
= 9673 9740
refl 9671
law 9742
subst 9741 3629 17 9721 9743
subst 9674 9675 9661 9739 9744
* 9667 1
+ 55 9726
= 9746 9747
spec 9732 9313 9733
spec 9748 17 9749
subst 9669 9671 9661 9745 9750
= 9663 7432
refl 9662
law 9753
subst 9752 9305 9314 9443 9754
subst 9665 9666 9661 9751 9755
subst 9664 9662 9661 9756 9754
+ 17 7417
+ 17 7393
+ 9758 9759
* 112 273
+ 112 9761
+ 112 9692
+ 9762 9763
= 9764 1
+ 7417 9759
+ 17 9766
+ 9761 9763
+ 112 9768
= 9769 113
= 9768 1
+ 7417 7393
+ 17 9772
+ 9761 9692
+ 112 9774
= 9775 113
+ 9761 1
+ 1 9761
= 9777 9778
spec 15 7417 2572
spec 9779 7393 9780
refl 9773
law 9782
subst 9776 9772 9659 9781 9783
+ 9761 113
+ 112 9777
= 9785 9786
* 127 414
+ 9788 8
+ 9788 1
+ 5 9790
= 9789 9791
all 9792
spec 34 7417 2572
spec 9793 17 9794
spec 9787 7393 9795
subst 9771 9773 9660 9784 9796
refl 9767
law 9798
subst 9770 9766 9660 9797 9799
+ 9762 1
= 9801 9786
+ 127 5
+ 9803 1
+ 127 8
= 9804 9805
all 9806
spec 23 17 2572
spec 9807 7417 9808
spec 9802 9759 9809
subst 9765 9767 9661 9800 9810
+ 9758 9645
+ 9762 9648
= 9813 9801
= 9648 1
* 9445 17
* 9328 112
= 9817 1
+ 3629 7403
+ 3591 7405
= 9820 1
+ 17 7403
+ 112 7405
= 9823 113
refl 9822
law 9825
subst 9824 7403 7393 7411 9826
+ 1 7405
= 9820 9828
refl 9819
law 9830
subst 9829 3629 17 9721 9831
subst 9821 9822 9759 9827 9832
* 9328 1
+ 55 7381
= 9834 9835
spec 9732 263 9733
spec 9836 17 9837
subst 9818 9819 9759 9833 9838
= 9648 7432
refl 9645
law 9841
subst 9840 345 9445 9494 9842
subst 9815 9816 9759 9839 9843
refl 9812
law 9845
subst 9814 9645 9759 9844 9846
+ 1 9648
= 9649 9848
= 9647 1
* 9328 17
* 9399 112
= 9852 1
+ 3629 7430
+ 3591 8183
= 9855 1
+ 17 7430
+ 112 8183
= 9858 113
refl 9857
law 9860
subst 9859 7430 7417 8188 9861
= 9855 9699
refl 9854
law 9864
subst 9863 3629 17 9721 9865
subst 9856 9857 9758 9862 9866
* 9399 1
+ 55 7380
= 9868 9869
spec 9732 423 9733
spec 9870 17 9871
subst 9853 9854 9758 9867 9872
= 9647 7432
refl 9644
law 9875
subst 9874 424 9328 9436 9876
subst 9850 9851 9758 9873 9877
refl 9646
law 9879
subst 9849 9644 9758 9878 9880
subst 9658 9812 9760 9847 9881
subst 9658 9760 9661 9811 9882
subst 9658 9661 9662 9757 9883
subst 9651 9304 273 9657 9884
* 274 1
+ 9886 9641
= 9887 9649
= 1 9637
+ 423 345
= 9890 273
imp 6226 1293
imp 2516 7144
imp 9893 89
imp 9894 89
imp 6234 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 6232 9909
imp 9910 89
imp 9892 9911
imp 9912 89
+ 273 424
= 9914 414
* 70 263
= 9916 112
imp 8627 9917
imp 1904 9918
imp 7499 9919
imp 9915 9920
imp 7567 9921
+ 414 274
= 9923 584
= 5345 127
imp 8755 9925
imp 2859 9926
imp 7624 9927
imp 9924 9928
imp 7598 9929
all 9930
+ 584 556
= 9932 286
imp 8891 5992
imp 1337 9934
imp 375 9935
imp 9933 9936
imp 7663 9937
all 9938
all 9939
imp 451 1339
imp 6258 9941
imp 2516 9942
imp 6234 9943
imp 7752 9944
all 9945
all 9946
all 9947
imp 7765 1293
imp 7798 1343
imp 9950 89
imp 9951 89
imp 3153 9952
imp 9953 89
imp 9954 89
imp 7774 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 7772 9969
imp 9970 89
imp 9949 9971
imp 9972 89
imp 7537 1592
imp 2393 9974
imp 7513 9975
imp 9973 9976
all 9977
all 9978
all 9979
all 9980
imp 3841 1293
imp 3486 1346
imp 9983 89
imp 9984 89
imp 3847 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 3846 9999
imp 10000 89
imp 9982 10001
imp 10002 89
= 1227 347
imp 2223 1593
imp 10004 10005
imp 10003 10006
all 10007
all 10008
all 10009
all 10010
all 10011
spec 1602 273 2572
spec 10012 423 10013
spec 9981 127 10014
spec 9948 345 10015
spec 9940 17 10016
spec 9931 5 10017
spec 9922 8487 10018
mp 9913 10019 2572
= 9914 1
subst 9653 9304 9313 9440 9438
= 9914 6228
refl 9890
law 10024
subst 10023 345 9445 9494 10025
subst 10021 9449 9313 9464 10026
subst 10021 9313 9304 10022 10027
subst 10021 9304 273 2572 10028
mp 9891 10020 10029
mp 1904 10030 2572
mp 1928 10031 2572
mp 8518 10032 9624
refl 9630
law 10034
subst 9889 9630 17 10033 10035
* 424 1
+ 9647 10037
= 10038 9649
= 1 9640
= 9304 273
imp 6286 5989
imp 6317 5996
imp 10043 89
imp 10044 89
imp 2516 10045
imp 10046 89
imp 10047 89
imp 6293 10048
imp 10049 89
imp 10050 89
all 10051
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
imp 6291 10062
imp 10063 89
imp 10042 10064
imp 10065 89
= 2347 556
imp 10067 89
all 10068
imp 10069 89
imp 10070 1293
= 2471 584
imp 10072 89
all 10073
imp 10074 89
= 8641 376
imp 8666 1343
imp 10077 89
imp 10078 89
imp 2393 10079
imp 10080 89
imp 10081 89
imp 10076 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10075 10096
imp 10097 89
imp 10071 10098
imp 10099 89
= 9306 414
* 8628 127
= 10102 112
imp 7713 10103
imp 8572 10104
imp 7499 10105
imp 10101 10106
imp 10100 10107
= 2176 1237
imp 10109 89
all 10110
imp 10111 89
imp 10112 7505
= 2347 286
imp 10114 89
all 10115
imp 10116 89
= 8768 347
imp 8828 7543
imp 10119 89
imp 10120 89
imp 2223 10121
imp 10122 89
imp 10123 89
imp 10118 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10117 10138
imp 10139 89
imp 10113 10140
imp 10141 89
+ 556 273
= 10143 584
= 1651 127
imp 7321 10145
imp 5517 10146
imp 7624 10147
imp 10144 10148
imp 10142 10149
all 10150
= 2692 386
imp 10152 89
all 10153
imp 10154 89
imp 10155 4470
= 2176 1229
imp 10157 89
all 10158
imp 10159 89
= 8903 1302
imp 8963 7574
imp 10162 89
imp 10163 89
imp 2738 10164
imp 10165 89
imp 10166 89
imp 10161 10167
imp 10168 89
imp 10169 89
all 10170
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
imp 10160 10181
imp 10182 89
imp 10156 10183
imp 10184 89
+ 1237 414
= 10186 286
imp 9531 5346
imp 6158 10188
imp 375 10189
imp 10187 10190
imp 10185 10191
all 10192
all 10193
= 2931 1623
imp 10195 89
all 10196
imp 10197 89
imp 10198 7632
= 2692 376
imp 10200 89
all 10201
imp 10202 89
= 9013 302
imp 9073 7639
imp 10205 89
imp 10206 89
imp 2977 10207
imp 10208 89
imp 10209 89
imp 10204 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10203 10224
imp 10225 89
imp 10199 10226
imp 10227 89
imp 451 5992
imp 6317 10229
imp 2516 10230
imp 6293 10231
imp 10228 10232
all 10233
all 10234
all 10235
= 3107 1310
imp 10237 89
all 10238
imp 10239 89
imp 10240 1293
= 2931 347
imp 10242 89
all 10243
imp 10244 89
= 9123 2195
imp 3153 9186
imp 10247 89
imp 10248 89
imp 10246 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10245 10263
imp 10264 89
imp 10241 10265
imp 10266 89
imp 8666 1592
imp 2393 10268
imp 10076 10269
imp 10267 10270
all 10271
all 10272
all 10273
all 10274
spec 10012 424 10013
spec 10275 112 10276
spec 10236 263 10277
spec 10194 17 10278
spec 10151 425 10279
spec 10108 1 10280
mp 10066 10281 2572
mp 10041 10282 2572
mp 1904 10283 2572
mp 8545 10284 9594
mp 7271 10285 2572
refl 9633
law 10287
subst 10040 9633 17 10286 10288
subst 10039 17 9633 10289 9880
subst 9888 17 9630 10036 10290
subst 9643 9646 8490 9885 10291
* 5 112
* 1 10293
* 112 263
* 5 10295
* 1 10296
* 263 423
* 112 10298
* 5 10299
* 1 10300
* 5 9692
* 1 10302
* 5 127
* 1 10304
* 127 263
* 5 10306
* 1 10307
* 127 10298
* 5 10309
* 1 10310
* 127 423
* 5 10312
* 1 10313
+ 10311 10314
+ 10308 10315
+ 10305 10316
+ 10303 10317
+ 10301 10318
+ 10297 10319
+ 10294 10320
= 1 9642
+ 10301 10303
+ 10297 10323
+ 10294 10324
+ 10317 10325
* 17 10298
* 5 10327
* 423 273
* 263 10329
* 17 10330
* 5 10331
* 263 273
* 17 10333
* 5 10334
+ 10332 10335
+ 10328 10336
+ 7394 10337
* 17 127
* 5 10339
* 17 10312
* 5 10341
* 127 10329
* 17 10343
* 5 10344
* 127 273
* 17 10346
* 5 10347
+ 10345 10348
+ 10342 10349
+ 10340 10350
+ 10338 10351
= 10352 1
+ 10303 10316
+ 10301 10354
+ 10297 10355
+ 10294 10356
+ 10305 10357
+ 10348 10337
+ 10345 10359
+ 10342 10360
+ 10340 10361
+ 7394 10362
= 10363 1
+ 10305 10356
+ 10294 10365
+ 7394 10361
+ 10340 10367
+ 10340 1
= 10368 10369
= 10367 1
+ 10305 10355
+ 10297 10372
+ 7394 10360
+ 10342 10374
+ 10342 1
= 10375 10376
= 10374 1
+ 10305 10354
+ 10301 10379
+ 7394 10359
+ 10345 10381
+ 10345 1
= 10382 10383
+ 10348 1
+ 7394 10385
+ 7394 1
+ 10348 10387
= 10386 10388
* 17 9692
+ 10390 8
+ 10390 1
+ 5 10392
= 10391 10393
all 10394
spec 34 10305 2572
spec 10395 10303 10396
spec 10389 10316 10397
refl 10380
law 10399
subst 10384 10379 10318 10398 10400
+ 7394 10383
+ 10345 10387
= 10402 10403
spec 10395 10301 10396
spec 10404 10354 10405
subst 10378 10380 10319 10401 10406
refl 10373
law 10408
subst 10377 10372 10319 10407 10409
+ 7394 10376
+ 10342 10387
= 10411 10412
spec 10395 10297 10396
spec 10413 10355 10414
subst 10371 10373 10320 10410 10415
refl 10366
law 10417
subst 10370 10365 10320 10416 10418
+ 7394 10369
+ 10340 10387
= 10420 10421
spec 10395 10294 10396
spec 10422 10356 10423
subst 10364 10366 10321 10419 10424
+ 10316 10325
+ 10305 10426
+ 10337 10351
+ 7394 10428
= 10429 10387
= 10428 1
+ 10303 10315
+ 10301 10432
+ 10297 10433
+ 10294 10434
+ 10308 10435
+ 10348 10336
+ 10345 10437
+ 10342 10438
+ 10340 10439
+ 10328 10440
= 10441 1
+ 10308 10434
+ 10294 10443
+ 10328 10439
+ 10340 10445
= 10446 10369
= 10445 1
+ 10308 10433
+ 10297 10449
+ 10328 10438
+ 10342 10451
= 10452 10376
= 10451 1
+ 10308 10432
+ 10301 10455
+ 10328 10437
+ 10345 10457
= 10458 10383
+ 10328 10385
+ 10328 1
+ 10348 10461
= 10460 10462
* 112 10329
* 17 10464
+ 10465 8
+ 10465 1
+ 5 10467
= 10466 10468
all 10469
spec 34 10308 2572
spec 10470 10303 10471
spec 10463 10315 10472
refl 10456
law 10474
subst 10459 10455 10354 10473 10475
+ 10328 10383
+ 10345 10461
= 10477 10478
spec 10470 10301 10471
spec 10479 10432 10480
subst 10454 10456 10355 10476 10481
refl 10450
law 10483
subst 10453 10449 10355 10482 10484
+ 10328 10376
+ 10342 10461
= 10486 10487
spec 10470 10297 10471
spec 10488 10433 10489
subst 10448 10450 10356 10485 10490
refl 10444
law 10492
subst 10447 10443 10356 10491 10493
+ 10328 10369
+ 10340 10461
= 10495 10496
spec 10470 10294 10471
spec 10497 10434 10498
subst 10442 10444 10357 10494 10499
+ 10315 10325
+ 10308 10501
+ 10336 10351
+ 10328 10503
= 10504 10461
= 10503 1
+ 10303 10314
+ 10301 10507
+ 10297 10508
+ 10294 10509
+ 10311 10510
+ 10348 10335
+ 10345 10512
+ 10342 10513
+ 10340 10514
+ 10332 10515
= 10516 1
+ 10311 10509
+ 10294 10518
+ 10332 10514
+ 10340 10520
= 10521 10369
= 10520 1
+ 10311 10508
+ 10297 10524
+ 10332 10513
+ 10342 10526
= 10527 10376
= 10526 1
+ 10311 10507
+ 10301 10530
+ 10332 10512
+ 10345 10532
= 10533 10383
+ 10332 10385
+ 10332 1
+ 10348 10536
= 10535 10537
* 273 414
* 423 10539
* 112 10540
* 17 10541
+ 10542 8
+ 10542 1
+ 5 10544
= 10543 10545
all 10546
spec 34 10311 2572
spec 10547 10303 10548
spec 10538 10314 10549
refl 10531
law 10551
subst 10534 10530 10432 10550 10552
+ 10332 10383
+ 10345 10536
= 10554 10555
spec 10547 10301 10548
spec 10556 10507 10557
subst 10529 10531 10433 10553 10558
refl 10525
law 10560
subst 10528 10524 10433 10559 10561
+ 10332 10376
+ 10342 10536
= 10563 10564
spec 10547 10297 10548
spec 10565 10508 10566
subst 10523 10525 10434 10562 10567
refl 10519
law 10569
subst 10522 10518 10434 10568 10570
+ 10332 10369
+ 10340 10536
= 10572 10573
spec 10547 10294 10548
spec 10574 10509 10575
subst 10517 10519 10435 10571 10576
+ 10314 10325
+ 10311 10578
+ 10335 10351
+ 10332 10580
= 10581 10536
= 10580 1
+ 10314 10324
+ 10294 10584
+ 10335 10350
+ 10340 10586
= 10587 10369
= 10586 1
+ 10314 10323
+ 10297 10590
+ 10335 10349
+ 10342 10592
= 10593 10376
= 10592 1
+ 10314 10303
+ 10301 10596
+ 10335 10348
+ 10345 10598
= 10599 10383
+ 10335 1
+ 1 10335
= 10601 10602
spec 15 10314 2572
spec 10603 10303 10604
refl 10597
law 10606
subst 10600 10596 10507 10605 10607
+ 10335 10383
+ 10345 10601
= 10609 10610
* 423 414
* 112 10612
* 17 10613
+ 10614 8
+ 10614 1
+ 5 10616
= 10615 10617
all 10618
spec 34 10314 2572
spec 10619 10301 10620
spec 10611 10303 10621
subst 10595 10597 10508 10608 10622
refl 10591
law 10624
subst 10594 10590 10508 10623 10625
+ 10335 10376
+ 10342 10601
= 10627 10628
spec 10619 10297 10620
spec 10629 10323 10630
subst 10589 10591 10509 10626 10631
refl 10585
law 10633
subst 10588 10584 10509 10632 10634
+ 10335 10369
+ 10340 10601
= 10636 10637
spec 10619 10294 10620
spec 10638 10324 10639
subst 10583 10585 10510 10635 10640
refl 10579
law 10642
subst 10582 10578 10510 10641 10643
+ 10336 1
+ 10332 10601
= 10645 10646
+ 10542 5
+ 10648 1
= 10649 10543
all 10650
spec 23 10311 2572
spec 10651 10314 10652
spec 10647 10325 10653
subst 10506 10579 10511 10644 10654
subst 10506 10511 10435 10577 10655
refl 10502
law 10657
subst 10505 10501 10435 10656 10658
+ 10337 1
+ 10328 10645
= 10660 10661
+ 10465 5
+ 10663 1
= 10664 10466
all 10665
spec 23 10308 2572
spec 10666 10315 10667
spec 10662 10325 10668
subst 10431 10502 10436 10659 10669
subst 10431 10436 10357 10500 10670
refl 10427
law 10672
subst 10430 10426 10357 10671 10673
+ 10338 1
+ 7394 10660
= 10675 10676
+ 10390 5
+ 10678 1
= 10679 10391
all 10680
spec 23 10305 2572
spec 10681 10316 10682
spec 10677 10325 10683
subst 10353 10427 10358 10674 10684
subst 10353 10358 10321 10425 10685
+ 10317 9634
+ 10338 9641
= 10688 10675
= 9641 1
+ 10294 10303
* 9445 10691
+ 10340 10348
* 9328 10693
= 10694 1
+ 10297 10301
+ 10691 10696
+ 10342 10345
+ 10693 10698
= 10699 1
+ 10303 10696
+ 10294 10701
+ 10348 10698
+ 10340 10703
= 10704 10369
= 10703 1
+ 10303 10301
+ 10297 10707
+ 10348 10345
+ 10342 10709
= 10710 10376
+ 1 10348
= 10385 10712
spec 15 10303 2572
spec 10713 10301 10714
refl 10708
law 10716
subst 10711 10707 10323 10715 10717
+ 10348 10376
+ 10342 10385
= 10719 10720
* 263 414
* 112 10722
* 17 10723
+ 10724 8
+ 10724 1
+ 5 10726
= 10725 10727
all 10728
spec 34 10303 2572
spec 10729 10297 10730
spec 10721 10301 10731
subst 10706 10708 10324 10718 10732
refl 10702
law 10734
subst 10705 10701 10324 10733 10735
+ 10693 1
+ 10340 10385
= 10737 10738
* 17 10295
+ 10740 5
+ 10741 1
+ 10740 8
= 10742 10743
all 10744
spec 23 10294 2572
spec 10745 10303 10746
spec 10739 10696 10747
subst 10700 10702 10325 10736 10748
* 51 10691
* 263 10691
+ 10750 10751
* 51 10693
* 423 10693
+ 10753 10754
= 10755 1
+ 10691 10751
+ 10693 10754
= 10758 10737
= 10754 1
* 263 10294
* 263 10303
+ 10761 10762
* 423 10340
* 423 10348
+ 10764 10765
= 10766 1
+ 10297 10762
+ 10342 10765
= 10769 10376
= 10765 1
* 263 10302
* 1 10772
* 423 10347
* 5 10774
= 10775 59
= 10774 1
* 263 9692
* 5 10778
* 423 10346
* 17 10780
= 10781 70
= 10780 1
* 10295 423
* 10312 1
* 127 7381
= 10785 10786
* 7428 1
* 263 59
= 10788 10789
all 10790
spec 86 112 2572
spec 10791 263 10792
spec 10787 423 10793
* 263 112
* 10795 423
* 423 127
* 10797 273
= 10798 8172
spec 7409 112 7410
refl 10796
law 10801
subst 10799 10795 10295 10800 10802
= 1 10798
* 10797 1
* 127 1
* 423 10806
= 10805 10807
spec 7446 112 7447
spec 10808 423 10809
subst 10804 10796 10778 10810 10802
subst 10783 10796 10784 10803 10811
subst 10783 10784 10299 10794 10812
refl 10779
law 10814
subst 10782 10778 10299 10813 10815
* 7415 9692
spec 7420 9692 7426
* 7428 9692
* 7430 10346
* 1 10346
= 10820 10821
refl 10819
law 10823
subst 10822 7428 7415 7434 10824
= 1 10820
spec 7441 9692 7448
subst 10826 10819 10772 10827 10824
subst 10777 10819 10817 10825 10828
subst 10777 10817 10779 10818 10829
subst 10777 10779 10300 10816 10830
refl 10773
law 10832
subst 10776 10772 10300 10831 10833
* 1 263
* 10835 10302
* 8192 1
* 5 7381
= 10837 10838
spec 86 1 2572
spec 85 263 10840
spec 10839 10302 10841
* 263 1
* 10843 10302
* 8200 10347
* 1 10347
= 10845 10846
spec 7409 1 7410
refl 10844
law 10849
subst 10847 10843 10835 10848 10850
= 1 10845
* 8200 1
* 423 59
= 10853 10854
spec 7446 1 7447
spec 10855 10302 10856
subst 10852 10844 10762 10857 10850
subst 10771 10844 10836 10851 10858
subst 10771 10836 10773 10842 10859
subst 10771 10773 10301 10834 10860
refl 10768
law 10862
subst 10770 10762 10301 10861 10863
+ 1 10765
= 10766 10865
= 10764 1
* 263 10293
* 1 10868
* 423 10339
* 5 10870
= 10871 59
= 10870 1
* 5 10795
* 17 10797
= 10875 70
refl 10874
law 10877
subst 10876 10795 10295 10800 10878
* 7415 112
spec 7420 112 7426
* 7428 112
* 7430 127
* 1 127
= 10883 10884
refl 10882
law 10886
subst 10885 7428 7415 7434 10887
= 1 10883
spec 7441 112 7448
subst 10889 10882 10868 10890 10887
subst 10873 10882 10880 10888 10891
subst 10873 10880 10874 10881 10892
subst 10873 10874 10296 10879 10893
refl 10869
law 10895
subst 10872 10868 10296 10894 10896
* 10835 10293
spec 10839 10293 10841
* 10843 10293
* 8200 10339
* 1 10339
= 10901 10902
refl 10900
law 10904
subst 10903 10843 10835 10848 10905
= 1 10901
spec 10855 10293 10856
subst 10907 10900 10761 10908 10905
subst 10867 10900 10898 10906 10909
subst 10867 10898 10869 10899 10910
subst 10867 10869 10297 10897 10911
refl 10763
law 10913
subst 10866 10761 10297 10912 10914
subst 10767 10768 10696 10864 10915
* 423 10369
+ 10764 7381
= 10917 10918
* 273 8
+ 7442 7380
= 10920 10921
all 10922
spec 74 263 2572
spec 10923 10294 10924
spec 10919 10303 10925
subst 10760 10763 10696 10916 10926
refl 10757
law 10928
subst 10759 10751 10696 10927 10929
+ 1 10754
= 10755 10931
= 10753 1
* 51 10294
* 51 10303
+ 10934 10935
* 51 10340
* 51 10348
+ 10937 10938
= 10939 1
+ 10294 10935
+ 10340 10938
= 10942 10369
spec 56 10303 2572
refl 10941
law 10945
subst 10943 10935 10303 10944 10946
+ 1 10938
= 10939 10948
spec 56 10294 2572
refl 10936
law 10951
subst 10949 10934 10294 10950 10952
subst 10940 10941 10691 10947 10953
* 51 10369
+ 10937 55
= 10955 10956
* 51 8
+ 237 55
= 10958 10959
all 10960
spec 74 51 2572
spec 10961 10294 10962
spec 10957 10303 10963
subst 10933 10936 10691 10954 10964
refl 10752
law 10966
subst 10932 10750 10691 10965 10967
subst 10756 10757 10697 10930 10968
spec 9836 10691 9837
subst 10695 10752 10697 10969 10970
subst 10695 10697 10325 10749 10971
* 9445 9633
* 9328 9640
= 10974 9834
= 9640 1
* 1 8192
+ 64 10977
* 10978 112
* 5 8194
+ 7398 10980
* 10981 127
= 10982 1
* 64 112
* 10977 112
+ 10984 10985
* 7398 127
* 10980 127
+ 10987 10988
= 10989 1
+ 10294 10985
+ 10340 10988
= 10992 10369
= 10988 1
* 8192 112
* 1 10995
* 8194 127
* 5 10997
= 10998 59
= 10997 1
* 5 7405
* 273 127
* 17 11002
= 11003 70
spec 8186 112 8187
refl 11001
law 11006
subst 11004 7405 9692 11005 11007
spec 8197 112 8198
subst 11000 11001 10302 11008 11009
refl 10996
law 11011
subst 10999 10995 10302 11010 11012
* 10980 1
* 5 8195
= 11014 11015
spec 85 8192 10840
spec 11016 112 11017
subst 10994 10996 10303 11013 11018
refl 10991
law 11020
subst 10993 10985 10303 11019 11021
+ 1 10988
= 10989 11023
* 7398 1
* 5 70
= 11025 11026
spec 85 5 10840
spec 11027 112 11028
refl 10986
law 11030
subst 11024 10984 10294 11029 11031
subst 10990 10991 10691 11022 11032
* 10981 1
+ 11025 11014
= 11034 11035
+ 7400 5
* 11037 1
+ 7464 59
= 11038 11039
all 11040
spec 80 64 2572
spec 11041 10977 11042
spec 11036 112 11043
subst 10983 10986 10691 11033 11044
= 9640 10884
= 9639 1
+ 5 8192
* 11048 1
+ 17 8194
* 11050 5
= 11051 1
+ 59 10837
* 8194 5
+ 69 11054
= 11055 1
+ 64 10837
+ 7398 11054
+ 7398 1
= 11058 11059
= 11054 1
* 5 7408
* 5 273
* 17 11063
= 11064 1
* 64 423
spec 11027 423 11028
* 69 273
= 11068 8172
* 1 17
= 70 11070
spec 66 5 2572
spec 11071 1 11072
refl 5345
law 11074
subst 11069 59 64 11073 11075
= 1 11068
spec 7424 1 7425
spec 84 423 11078
subst 11077 5345 11062 11079 11075
subst 11065 5345 11066 11076 11080
subst 11065 11066 10977 11067 11081
* 17 7442
= 11083 70
spec 8186 1 8187
refl 10838
law 11086
subst 11084 7381 7408 11085 11087
spec 8197 1 8198
subst 11061 10838 11062 11088 11089
subst 11061 11062 10977 11082 11090
refl 11057
law 11092
subst 11060 10837 10977 11091 11093
+ 1 11054
= 11055 11095
refl 11053
law 11097
subst 11096 59 64 11073 11098
subst 11056 11057 10978 11094 11099
* 11050 1
+ 70 8195
= 11101 11102
* 135 1
+ 687 59
= 11104 11105
all 11106
spec 80 5 2572
spec 11107 8192 11108
spec 11103 1 11109
subst 11052 11053 10978 11100 11110
= 9639 64
= 8490 1
* 9328 5
* 9399 17
= 11115 1
+ 237 8200
+ 3629 8202
= 11118 1
+ 5 8200
+ 17 8202
= 11121 25
refl 11120
law 11123
subst 11122 8200 8192 8205 11124
+ 1 8202
= 11118 11126
spec 56 5 2572
refl 11117
law 11129
subst 11127 237 5 11128 11130
subst 11119 11120 11048 11125 11131
spec 9870 5 9871
subst 11116 11117 11048 11132 11133
= 8490 11070
refl 425
law 11136
subst 11135 424 9328 9436 11137
subst 11113 11114 11048 11134 11138
refl 9632
law 11140
subst 11112 425 11048 11139 11141
subst 11047 11049 10978 11111 11142
subst 11046 9632 10978 11143 10288
subst 10976 10979 10691 11045 11144
refl 10973
law 11146
subst 10975 9633 10691 11145 11147
* 1 9640
= 9641 11149
refl 9634
law 11151
subst 11150 345 9445 9494 11152
subst 10690 10973 10692 11148 11153
subst 10690 10692 10325 10972 11154
refl 10687
law 11156
subst 10689 9634 10325 11155 11157
+ 1 9641
= 9642 11159
= 9638 1
+ 10305 10308
* 9328 11162
+ 7394 10328
* 9399 11164
= 11165 1
+ 11162 10315
+ 11164 1
+ 7394 10461
= 11168 11169
spec 10681 10308 10682
spec 11170 10315 11171
* 51 11162
* 423 11162
+ 11173 11174
* 51 11164
* 273 11164
+ 11176 11177
= 11178 1
+ 11162 11174
+ 11164 11177
= 11181 11168
= 11177 1
+ 10314 10311
spec 10603 10311 10604
* 423 10305
* 423 10308
+ 11186 11187
* 273 7394
* 273 10328
+ 11189 11190
= 11191 1
+ 10314 11187
+ 10335 11190
= 11194 10601
= 11190 1
* 423 10307
* 1 11197
* 273 10327
* 5 11199
= 11200 59
= 11199 1
* 423 10306
* 5 11203
* 273 10298
* 17 11205
= 11206 70
= 11205 1
* 423 263
* 127 11209
* 273 423
* 263 11211
= 11212 10843
spec 8186 263 8187
refl 11210
law 11215
subst 11213 11209 10298 11214 11216
* 10312 263
* 10333 1
* 263 7380
= 11219 11220
all 10855
spec 86 127 2572
spec 11222 423 11223
spec 11221 263 11224
* 10797 263
* 273 263
* 11227 423
= 11228 7408
spec 8186 127 8187
refl 11226
law 11231
subst 11229 10797 10312 11230 11232
= 1 11228
* 11227 1
* 273 10843
= 11235 11236
spec 8217 127 8218
spec 11237 263 11238
subst 11234 11226 11203 11239 11232
subst 11208 11226 11218 11233 11240
subst 11208 11218 11210 11225 11241
subst 11208 11210 10309 11217 11242
refl 11204
law 11244
subst 11207 11203 10309 11243 11245
* 8192 10306
spec 8197 10306 8198
* 8200 10306
* 8202 10298
* 1 10298
= 11250 11251
refl 11249
law 11253
subst 11252 8200 8192 8205 11254
= 1 11250
spec 8212 10306 8219
subst 11256 11249 11197 11257 11254
subst 11202 11249 11247 11255 11258
subst 11202 11247 11204 11248 11259
subst 11202 11204 10310 11246 11260
refl 11198
law 11262
subst 11201 11197 10310 11261 11263
* 7408 10307
* 11063 1
* 5 7380
= 11266 11267
spec 85 423 10840
spec 11268 10307 11269
* 7381 10307
* 7442 10327
* 1 10327
= 11272 11273
refl 11271
law 11275
subst 11274 7381 7408 11085 11276
= 1 11272
spec 8217 1 8218
spec 7445 10307 11279
subst 11278 11271 11187 11280 11276
subst 11196 11271 11265 11277 11281
subst 11196 11265 11198 11270 11282
subst 11196 11198 10311 11264 11283
refl 11193
law 11285
subst 11195 11187 10311 11284 11286
+ 1 11190
= 11191 11288
= 11189 1
* 423 10304
* 1 11291
* 273 7393
* 5 11293
= 11294 59
= 11293 1
* 5 10797
* 17 11227
= 11298 70
refl 11297
law 11300
subst 11299 10797 10312 11230 11301
* 8192 127
spec 8197 127 8198
* 8200 127
* 8202 263
= 11306 10835
refl 11305
law 11308
subst 11307 8200 8192 8205 11309
= 1 11306
spec 8212 127 8219
subst 11311 11305 11291 11312 11309
subst 11296 11305 11303 11310 11313
subst 11296 11303 11297 11304 11314
subst 11296 11297 10313 11302 11315
refl 11292
law 11317
subst 11295 11291 10313 11316 11318
* 7408 10304
spec 11268 10304 11269
* 7381 10304
* 7442 7393
* 1 7393
= 11323 11324
refl 11322
law 11326
subst 11325 7381 7408 11085 11327
= 1 11323
spec 7445 10304 11279
subst 11329 11322 11186 11330 11327
subst 11290 11322 11320 11328 11331
subst 11290 11320 11292 11321 11332
subst 11290 11292 10314 11319 11333
refl 11188
law 11335
subst 11289 11186 10314 11334 11336
subst 11192 11193 11184 11287 11337
* 273 10387
+ 11189 7380
= 11339 11340
* 414 8
* 414 1
+ 8213 11343
= 11342 11344
all 11345
spec 74 423 2572
spec 11346 10305 11347
spec 11341 10308 11348
subst 11183 11188 11184 11338 11349
subst 11183 11184 10315 11185 11350
refl 11180
law 11352
subst 11182 11174 10315 11351 11353
+ 1 11177
= 11178 11355
= 11176 1
* 51 10305
* 51 10308
+ 11358 11359
* 51 7394
* 51 10328
+ 11361 11362
= 11363 1
+ 10305 11359
+ 7394 11362
= 11366 10387
spec 56 10308 2572
refl 11365
law 11369
subst 11367 11359 10308 11368 11370
+ 1 11362
= 11363 11372
spec 56 10305 2572
refl 11360
law 11375
subst 11373 11358 10305 11374 11376
subst 11364 11365 11162 11371 11377
* 51 10387
+ 11361 55
= 11379 11380
spec 10961 10305 10962
spec 11381 10308 11382
subst 11357 11360 11162 11378 11383
refl 11175
law 11385
subst 11356 11173 11162 11384 11386
subst 11179 11180 11167 11354 11387
spec 9870 11162 9871
subst 11166 11175 11167 11388 11389
subst 11166 11167 10317 11172 11390
* 9328 9630
* 9399 9637
= 11393 9868
= 9637 1
* 1 7415
+ 64 11396
* 11397 127
+ 7398 8168
* 11399 263
= 11400 1
* 64 127
* 11396 127
+ 11402 11403
* 8168 263
+ 7463 11405
= 11406 1
+ 10305 11403
+ 7394 11405
= 11409 10387
= 11405 1
* 7415 127
* 1 11412
* 7417 263
* 5 11414
= 11415 59
= 11414 1
* 263 127
* 5 11418
* 17 11209
= 11420 70
spec 7409 127 7410
refl 11419
law 11423
subst 11421 11418 10306 11422 11424
spec 7420 127 7426
subst 11417 11419 10307 11425 11426
refl 11413
law 11428
subst 11416 11412 10307 11427 11429
* 8168 1
* 5 7418
= 11431 11432
spec 85 7415 10840
spec 11433 127 11434
subst 11411 11413 10308 11430 11435
refl 11408
law 11437
subst 11410 11403 10308 11436 11438
+ 1 11405
= 11406 11440
spec 11027 127 11028
refl 11404
law 11443
subst 11441 11402 10305 11442 11444
subst 11407 11408 11162 11439 11445
* 11399 1
+ 11025 11431
= 11447 11448
spec 11041 11396 11042
spec 11449 127 11450
subst 11401 11404 11162 11446 11451
= 9637 10835
= 9636 1
+ 1 10835
* 5 11455
* 17 11048
= 11457 1
* 5 10835
+ 59 11459
* 17 8192
+ 69 11461
= 11462 1
+ 64 11459
+ 7398 11461
= 11465 11059
= 11461 1
* 64 263
spec 11027 263 11028
= 7385 7408
refl 1651
law 11471
subst 11470 59 64 11073 11472
= 1 7385
spec 84 263 11078
subst 11474 1651 11459 11475 11472
subst 11467 1651 11468 11473 11476
subst 11467 11468 11396 11469 11477
refl 11464
law 11479
subst 11466 11459 11396 11478 11480
+ 1 11461
= 11462 11482
refl 11460
law 11484
subst 11483 59 64 11073 11485
subst 11463 11464 11397 11481 11486
* 112 8
+ 148 687
= 11488 11489
all 11490
spec 74 5 2572
spec 11491 1 11492
spec 72 10835 11493
subst 11458 11460 11397 11487 11494
= 9636 70
= 425 1
* 9445 1
= 11114 1
+ 55 10843
= 11117 1
+ 1 10843
= 11120 8
refl 11502
law 11504
subst 11503 10843 10835 10848 11505
+ 1 8200
= 11117 11507
spec 56 1 2572
refl 11500
law 11510
subst 11508 55 1 11509 11511
subst 11501 11502 11455 11506 11512
spec 9836 1 9837
subst 11499 11500 11455 11513 11514
= 425 64
refl 8487
law 11517
subst 11516 345 9445 9494 11518
subst 11497 11498 11455 11515 11519
refl 9629
law 11521
subst 11496 8487 11455 11520 11522
subst 11454 11456 11397 11495 11523
subst 11453 9629 11397 11524 10035
subst 11395 11398 11162 11452 11525
refl 11392
law 11527
subst 11394 9630 11162 11526 11528
* 1 9637
= 9638 11530
refl 9631
law 11532
subst 11531 424 9328 9436 11533
subst 11161 11392 11163 11529 11534
subst 11161 11163 10317 11391 11535
refl 9635
law 11537
subst 11160 9631 10317 11536 11538
subst 9643 10687 10326 11158 11539
subst 9643 10326 10321 10686 11540
subst 10322 9635 10321 11541 11538
* 5 10298
* 1 11543
+ 11544 10977
+ 11396 11545
+ 64 11546
+ 112 127
* 11547 11548
* 17 10329
* 5 11550
+ 11551 10980
+ 8168 11552
+ 7398 11553
+ 127 263
* 11554 11555
= 11556 1
+ 10294 10305
+ 11558 10356
+ 10340 7394
+ 11560 10361
= 11561 1
+ 11560 1
= 11563 10421
spec 10745 10305 10746
spec 11564 10356 11565
subst 11562 10366 10321 10419 11566
* 64 11548
* 11546 11548
+ 11568 11569
* 7398 11555
* 11553 11555
+ 11571 11572
= 11573 1
+ 11558 11569
+ 11560 11572
= 11576 11563
= 11572 1
+ 10297 10308
+ 11579 10433
+ 10342 10328
+ 11581 10438
= 11582 1
+ 11581 1
= 11584 10487
* 112 10333
* 17 11586
+ 11587 5
+ 11588 1
+ 11587 8
= 11589 11590
all 11591
spec 23 10297 2572
spec 11592 10308 11593
spec 11585 10433 11594
subst 11583 10450 10356 10485 11595
* 11396 11548
* 11545 11548
+ 11597 11598
* 8168 11555
* 11552 11555
+ 11600 11601
= 11602 1
+ 11579 11598
+ 11581 11601
= 11605 11584
= 11601 1
+ 10301 10311
+ 11608 10507
+ 10345 10332
+ 11610 10512
= 11611 1
+ 11610 1
= 11613 10555
* 263 10539
* 112 11615
* 17 11616
+ 11617 5
+ 11618 1
+ 11617 8
= 11619 11620
all 11621
spec 23 10301 2572
spec 11622 10311 11623
spec 11614 10507 11624
subst 11612 10531 10433 10553 11625
* 11544 11548
* 10977 11548
+ 11627 11628
* 11551 11555
* 10980 11555
+ 11630 11631
= 11632 1
+ 11608 11628
+ 11610 11631
= 11635 11613
= 11631 1
* 10977 127
+ 10985 11638
* 10980 263
+ 10988 11640
= 11641 1
+ 10303 11638
+ 10348 11640
= 11644 10385
= 11640 1
* 1 11303
* 8194 263
* 5 11648
= 11649 59
= 11648 1
subst 11651 11297 10313 11302 11304
refl 11647
law 11653
subst 11650 11303 10313 11652 11654
spec 11016 127 11017
subst 11646 11647 10314 11655 11656
refl 11643
law 11658
subst 11645 11638 10314 11657 11659
+ 1 11640
= 11641 11661
refl 11639
law 11663
subst 11662 10985 10303 11019 11664
subst 11642 11643 10507 11660 11665
* 10980 128
+ 10988 11014
= 11667 11668
* 112 414
* 17 11670
* 11671 8
* 11671 5
* 11671 1
+ 11673 11674
= 11672 11675
all 11676
spec 74 10977 2572
spec 11677 112 11678
spec 11669 127 11679
subst 11637 11639 10507 11666 11680
refl 11634
law 11682
subst 11636 11628 10507 11681 11683
+ 1 11631
= 11632 11685
= 11630 1
* 11544 112
* 11544 127
+ 11688 11689
* 11551 127
* 11551 263
+ 11691 11692
= 11693 1
+ 10301 11689
+ 10345 11692
= 11696 10383
= 11692 1
* 11543 127
* 1 11699
* 11550 263
* 5 11701
= 11702 59
= 11701 1
* 10298 127
* 5 11705
* 10329 263
* 17 11707
= 11708 70
= 11707 1
* 263 10312
* 423 10333
= 11712 1
* 10306 423
* 10298 1
* 263 7381
= 11715 11716
spec 11222 263 11223
spec 11717 423 11718
* 11418 423
* 11209 273
= 11721 8172
refl 11720
law 11723
subst 11722 11418 10306 11422 11724
= 1 11721
* 11209 1
* 423 10843
= 11727 11728
spec 7446 127 7447
spec 11729 423 11730
subst 11726 11720 11711 11731 11724
subst 11713 11720 11714 11725 11732
subst 11713 11714 10309 11719 11733
* 263 10797
* 423 11227
= 11736 7381
refl 11735
law 11738
subst 11737 10797 10312 11230 11739
* 10329 1
* 423 7380
= 11741 11742
spec 7446 423 7447
spec 11743 127 11744
subst 11710 11735 11711 11740 11745
subst 11710 11711 10309 11734 11746
refl 11706
law 11748
subst 11709 11705 10309 11747 11749
* 11550 1
* 17 11741
= 11751 11752
spec 7424 10298 7425
spec 11753 127 11754
subst 11704 11706 10310 11750 11755
refl 11700
law 11757
subst 11703 11699 10310 11756 11758
* 11551 1
* 5 11751
= 11760 11761
spec 85 11543 10840
spec 11762 127 11763
subst 11698 11700 10311 11759 11764
refl 11695
law 11766
subst 11697 11689 10311 11765 11767
+ 1 11692
= 11693 11769
= 11691 1
* 11543 112
* 1 11772
* 11550 127
* 5 11774
= 11775 59
= 11774 1
* 10298 112
* 5 11778
* 10329 127
* 17 11780
= 11781 70
= 11780 1
* 263 7405
* 423 11002
= 11785 7381
refl 11784
law 11787
subst 11786 7405 9692 11005 11788
spec 11743 112 11744
subst 11783 11784 10778 11789 11790
subst 11783 10778 10299 10813 11791
refl 11779
law 11793
subst 11782 11778 10299 11792 11794
spec 11753 112 11754
subst 11777 11779 10300 11795 11796
refl 11773
law 11798
subst 11776 11772 10300 11797 11799
spec 11762 112 11763
subst 11771 11773 10301 11800 11801
refl 11690
law 11803
subst 11770 11688 10301 11802 11804
subst 11694 11695 11608 11768 11805
* 11551 128
+ 11691 11760
= 11807 11808
* 112 10539
* 17 11810
* 11811 8
* 11811 5
* 11811 1
+ 11813 11814
= 11812 11815
all 11816
spec 74 11544 2572
spec 11817 112 11818
spec 11809 127 11819
subst 11687 11690 11608 11806 11820
refl 11629
law 11822
subst 11686 11627 11608 11821 11823
subst 11633 11634 11609 11684 11824
* 11552 1
+ 11760 11014
= 11826 11827
+ 11811 5
* 11829 1
+ 11814 59
= 11830 11831
all 11832
spec 80 11544 2572
spec 11833 10977 11834
spec 11828 11548 11835
subst 11607 11629 11609 11825 11836
subst 11607 11609 10433 11626 11837
refl 11604
law 11839
subst 11606 11598 10433 11838 11840
+ 1 11601
= 11602 11842
= 11600 1
* 11396 112
+ 11845 11403
* 8168 127
+ 11847 11405
= 11848 1
+ 10297 11403
+ 10342 11405
= 11851 10376
refl 11850
law 11853
subst 11852 11403 10308 11436 11854
= 11848 11440
= 11847 1
* 1 10880
* 7417 127
* 5 11859
= 11860 59
= 11859 1
subst 11862 10874 10296 10879 10881
refl 11858
law 11864
subst 11861 10880 10296 11863 11865
spec 11433 112 11434
subst 11857 11858 10297 11866 11867
refl 11846
law 11869
subst 11856 11845 10297 11868 11870
subst 11849 11850 11579 11855 11871
* 8168 128
+ 11847 11431
= 11873 11874
* 17 9761
* 11876 8
* 11876 5
* 11876 1
+ 11878 11879
= 11877 11880
all 11881
spec 74 11396 2572
spec 11882 112 11883
spec 11875 127 11884
subst 11844 11846 11579 11872 11885
refl 11599
law 11887
subst 11843 11597 11579 11886 11888
subst 11603 11604 11580 11841 11889
* 11553 1
+ 11431 11826
= 11891 11892
+ 11876 5
* 11894 1
+ 11879 59
= 11895 11896
all 11897
spec 80 11396 2572
spec 11898 11545 11899
spec 11893 11548 11900
subst 11578 11599 11580 11890 11901
subst 11578 11580 10356 11596 11902
refl 11575
law 11904
subst 11577 11569 10356 11903 11905
+ 1 11572
= 11573 11907
= 11571 1
+ 10984 11402
+ 10987 7463
= 11911 1
+ 10294 11402
+ 10340 7463
= 11914 10369
refl 11913
law 11916
subst 11915 11402 10305 11442 11917
+ 1 7463
= 11911 11919
refl 11910
law 11921
subst 11920 10984 10294 11029 11922
subst 11912 11913 11558 11918 11923
* 7398 128
+ 10987 11025
= 11925 11926
* 7400 8
* 7400 5
+ 11929 7464
= 11928 11930
all 11931
spec 74 64 2572
spec 11932 112 11933
spec 11927 127 11934
subst 11909 11910 11558 11924 11935
refl 11570
law 11937
subst 11908 11568 11558 11936 11938
subst 11574 11575 11559 11906 11939
* 11554 1
+ 11025 11891
= 11941 11942
spec 11041 11546 11042
spec 11943 11548 11944
subst 11557 11570 11559 11940 11945
subst 11557 11559 10321 11567 11946
* 11547 547
* 11554 1794
= 11949 11941
+ 1 263
= 2829 11951
spec 15 127 2572
spec 11952 112 11953
refl 11948
law 11955
subst 11950 547 11548 11954 11956
* 1 1794
= 9627 11958
= 9626 1
* 11048 11455
* 11050 11048
= 11962 1
+ 11397 11545
+ 11399 1
+ 8168 1
+ 7398 11966
= 11965 11967
+ 11037 1
+ 7400 8
= 11969 11970
all 11971
spec 23 64 2572
spec 11972 11396 11973
spec 11968 11545 11974
* 8192 11455
+ 11456 11976
* 8194 11048
+ 11457 11978
= 11979 1
+ 11397 11976
+ 11399 11978
= 11982 11965
= 11978 1
+ 10977 11544
+ 10980 1
+ 1 10980
= 11986 11987
spec 15 10977 2572
spec 11988 11544 11989
* 8192 10835
+ 10837 11991
* 8194 8192
+ 11054 11993
= 11994 1
+ 10977 11991
+ 10980 11993
= 11997 11986
= 11993 1
* 5 11251
* 5 10329
* 17 12001
= 12002 1
* 64 10298
spec 11027 10298 11028
* 59 10298
* 69 10329
* 1 10329
= 12007 12008
refl 12006
law 12010
subst 12009 59 64 11073 12011
= 1 12007
spec 84 10298 11078
subst 12013 12006 12000 12014 12011
subst 12003 12006 12004 12012 12015
subst 12003 12004 11544 12005 12016
* 423 10835
* 5 12018
* 273 8192
* 17 12020
= 12021 70
= 12020 1
* 1 11209
* 5 11211
= 12025 59
refl 12024
law 12027
subst 12026 11209 10298 11214 12028
* 7408 263
spec 11268 263 11269
* 7381 263
* 7442 423
= 12033 7408
refl 12032
law 12035
subst 12034 7381 7408 11085 12036
= 1 12033
spec 7445 263 11279
subst 12038 12032 12018 12039 12036
subst 12023 12032 12030 12037 12040
subst 12023 12030 12024 12031 12041
subst 12023 12024 11251 12029 12042
refl 12019
law 12044
subst 12022 12018 11251 12043 12045
spec 8197 10835 8198
subst 11999 12019 12000 12046 12047
subst 11999 12000 11544 12017 12048
refl 11996
law 12050
subst 11998 11991 11544 12049 12051
+ 1 11993
= 11994 12053
refl 11992
law 12055
subst 12054 10837 10977 11091 12056
subst 11995 11996 11985 12052 12057
* 8194 8
+ 11054 8195
= 12059 12060
* 11670 8
* 11670 5
* 11670 1
+ 12063 12064
= 12062 12065
all 12066
spec 74 8192 2572
spec 12067 1 12068
spec 12061 10835 12069
subst 11984 11992 11985 12058 12070
subst 11984 11985 11545 11990 12071
refl 11981
law 12073
subst 11983 11976 11545 12072 12074
+ 1 11978
= 11979 12076
refl 11977
law 12078
subst 12077 11456 11397 11495 12079
subst 11980 11981 11964 12075 12080
spec 11103 11455 11109
subst 11963 11977 11964 12081 12082
subst 11963 11964 11547 11975 12083
* 11048 8487
* 11050 425
= 12086 11101
refl 12085
law 12088
subst 12087 8487 11455 11520 12089
* 1 425
= 9626 12091
refl 8488
law 12093
subst 12092 425 11048 11139 12094
subst 11960 12085 11961 12090 12095
subst 11960 11961 11547 12084 12096
refl 8489
law 12098
subst 11959 8488 11547 12097 12099
subst 9628 11948 11549 11957 12100
subst 9628 11549 10321 11947 12101
subst 9628 10321 9635 11542 12102
subst 9628 9635 8490 10292 12103
mp 8491 9625 12104
mp 8486 2572 12105
intro 12106
gen 12107
mp 7273 7274 12108
intro 12109
dne 12110
mp 8455 2572 12111
intro 12112
gen 12113
mp 7273 7274 12114
intro 12115
dne 12116
mp 8423 2572 12117
intro 12118
gen 12119
mp 7273 7274 12120
intro 12121
dne 12122
intro 12123
intro 12124
intro 12125
gen 12126
gen 12127
gen 12128
gen 12129
gen 12130
mp 1832 8398 12131
intro 12132
mp 1364 2572 2572
intro 12134
intro 12135
mp 1366 2572 12136
intro 12137
dne 12138
spec 1297 112 2572
mp 1228 12140 2572
intro 12141
mp 1299 12139 12142
= 7390 112
= 7391 127
* 127 112
* 12146 273
= 12147 263
* 11418 414
= 12149 423
* 11209 584
= 12151 1
= 2347 350
imp 12153 89
all 12154
imp 12155 89
+ 355 584
= 17 12157
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 12156 12162
imp 12163 89
imp 12164 89
imp 344 12165
imp 12166 89
imp 12167 89
imp 301 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
= 2176 2491
imp 12177 89
all 12178
imp 12179 89
+ 2496 286
= 17 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12180 12186
imp 12187 89
imp 12188 89
imp 2488 12189
imp 12190 89
imp 12191 89
imp 301 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
= 422 2491
imp 12201 89
all 12202
imp 12203 89
+ 2496 112
= 17 12205
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 12204 12210
imp 12211 89
imp 12212 89
imp 2488 12213
imp 12214 89
imp 12215 89
imp 301 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
= 273 1
imp 12224 12225
imp 12200 12226
= 422 2368
imp 12228 89
all 12229
imp 12230 89
+ 2373 112
= 17 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 12231 12237
imp 12238 89
imp 12239 89
imp 2365 12240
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
imp 12251 104
imp 4438 12252
all 12253
spec 1590 286 2572
spec 12254 423 12255
spec 12227 17 12256
mp 12176 12257 2572
mp 375 12258 2572
refl 423
law 12260
subst 3653 423 17 12259 12261
* 10835 584
= 12263 112
= 1 423
= 2471 1312
imp 12266 89
all 12267
imp 12268 89
+ 1317 414
= 17 12270
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 12269 12275
imp 12276 89
imp 12277 89
imp 1309 12278
imp 12279 89
imp 12280 89
imp 301 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
= 422 350
imp 12290 89
all 12291
imp 12292 89
+ 355 112
= 17 12294
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 12293 12299
imp 12300 89
imp 12301 89
imp 344 12302
imp 12303 89
imp 12304 89
imp 301 12305
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 12313 4468
imp 12176 12314
imp 12224 104
imp 7537 12316
all 12317
spec 1590 584 2572
spec 12318 263 12319
spec 12315 5 12320
mp 12289 12321 2572
mp 1337 12322 2572
refl 263
law 12324
subst 12265 263 5 12323 12325
* 70 584
= 12327 112
= 1 263
= 275 388
imp 12330 89
all 12331
imp 12332 89
+ 393 273
= 17 12334
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 12333 12339
imp 12340 89
imp 12341 89
imp 383 12342
imp 12343 89
imp 12344 89
imp 301 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
= 2471 1625
imp 12354 89
all 12355
imp 12356 89
+ 1630 414
= 17 12358
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
imp 12357 12363
imp 12364 89
imp 12365 89
imp 1622 12366
imp 12367 89
imp 12368 89
imp 301 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
= 263 1
imp 9531 12378
imp 12377 12379
= 422 1312
imp 12381 89
all 12382
imp 12383 89
+ 1317 112
= 17 12385
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
imp 12384 12390
imp 12391 89
imp 12392 89
imp 1309 12393
imp 12394 89
imp 12395 89
imp 301 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 104
imp 1337 12405
all 12406
spec 1590 273 2572
spec 12407 127 12408
spec 12380 1 12409
mp 12353 12410 2572
imp 928 341
all 12412
all 12413
* 256 5
s 12415
= 385 12416
imp 12417 89
all 12418
imp 12419 89
* 1 12416
+ 12421 127
= 17 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 12420 12427
imp 12428 89
imp 12429 89
imp 12414 12430
imp 12431 89
imp 12432 89
imp 301 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
+ 584 273
= 1300 12442
+ 1 127
+ 1 414
= 12444 12445
= 127 414
imp 12446 12447
= 11951 13
= 263 5
imp 12449 12450
all 12451
spec 46 112 2572
spec 12452 273 12453
spec 12448 584 12454
+ 286 127
= 12456 1
+ 286 414
= 1 12458
refl 12442
law 12460
subst 12459 12442 286 2572 12461
subst 12457 286 12442 12462 2572
mp 12443 12455 12463
subst 12441 112 273 12464 2572
mp 7321 12411 12465
refl 127
law 12467
subst 12329 127 1 12466 12468
subst 12328 1 127 12469 2572
subst 12264 5 263 12326 12470
subst 12152 17 423 12262 12471
intro 12472
mp 1339 2572 2572
intro 12474
intro 12475
mp 1341 2572 12476
intro 12477
dne 12478
mp 1339 12473 12479
intro 12480
mp 451 2572 2572
intro 12482
intro 12483
mp 1341 2572 12484
intro 12485
dne 12486
mp 451 12481 12487
intro 12488
mp 1342 2572 2572
intro 12490
intro 12491
mp 1344 2572 12492
intro 12493
dne 12494
mp 1342 12489 12495
intro 12496
mp 1337 2572 2572
intro 12498
intro 12499
mp 1344 2572 12500
intro 12501
dne 12502
mp 1337 12497 12503
intro 12504
mp 1345 2572 2572
intro 12506
intro 12507
mp 1347 2572 12508
intro 12509
dne 12510
mp 1345 12505 12511
intro 12512
mp 375 2572 2572
intro 12514
intro 12515
mp 1347 2572 12516
intro 12517
dne 12518
mp 375 12513 12519
intro 12520
mp 1348 2572 2572
intro 12522
intro 12523
mp 1350 2572 12524
intro 12525
dne 12526
mp 1348 12521 12527
intro 12528
mp 1301 2572 2572
intro 12530
intro 12531
mp 1350 2572 12532
intro 12533
dne 12534
mp 1301 12529 12535
intro 12536
mp 1351 12537 2572
mp 12150 2572 12538
intro 12539
gen 12540
mp 1353 2572 12541
intro 12542
dne 12543
mp 12148 2572 12544
intro 12545
gen 12546
mp 1356 2572 12547
intro 12548
dne 12549
mp 12145 2572 12550
intro 12551
gen 12552
mp 1359 2572 12553
intro 12554
dne 12555
mp 12144 2572 12556
intro 12557
gen 12558
mp 1362 12143 12559
intro 12560
dne 12561
intro 12562
intro 12563
intro 12564
intro 12565
intro 12566
gen 12567
gen 12568
gen 12569
gen 12570
gen 12571
gen 12572
gen 12573
mp 1603 12133 12574
intro 12575
= 385 2305
imp 12577 89
all 12578
imp 12579 89
+ 2310 127
= 17 12581
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 12580 12586
imp 12587 89
imp 12588 89
imp 8320 12589
imp 12590 89
imp 12591 89
imp 301 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 8332 104
imp 12600 12601
all 12602
all 12603
imp 1590 12604
all 12605
imp 1490 104
imp 1431 12607
all 12608
all 12609
ind 1590
spec 1492 5 2572
mp 1431 12612 2572
subst 6658 51 1 8308 12613
intro 12614
intro 12615
gen 12616
gen 12617
mp 12610 12611 12618
= 17 736
imp 12620 89
imp 451 12621
imp 12622 89
imp 12623 89
all 12624
= 169 556
imp 12626 89
all 12627
imp 12628 89
imp 12629 341
all 12630
all 12631
imp 2687 89
imp 12632 12633
imp 12634 89
imp 12635 89
imp 301 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
= 5 983
imp 12645 89
imp 7350 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12644 12651
spec 1561 17 2572
spec 12652 5 12653
mp 12600 12654 2572
= 17 983
imp 12656 89
imp 7350 12657
imp 12658 89
imp 12659 89
all 12660
= 385 2674
imp 12662 89
all 12663
imp 12664 89
+ 2679 127
= 17 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 12665 12671
imp 12672 89
imp 12673 89
imp 12632 12674
imp 12675 89
imp 12676 89
imp 301 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 3302 341
all 12686
all 12687
= 422 3072
imp 12689 89
all 12690
imp 12691 89
+ 3077 112
= 17 12693
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
imp 12692 12698
imp 12699 89
imp 12700 89
imp 12688 12701
imp 12702 89
imp 12703 89
imp 301 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
= 5 8487
imp 12713 89
imp 7271 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12712 12719
spec 1561 112 2572
spec 12720 5 12721
mp 12685 12722 2572
= 9645 1
mp 12656 2572 2572
intro 12725
intro 12726
mp 12658 2572 12727
intro 12728
dne 12729
subst 5908 17 983 12730 5910
= 9645 8487
imp 7271 6658
imp 583 12733
imp 7713 104
imp 1928 12735
all 12736
spec 12737 5 2572
spec 12734 1 12738
= 112 980
imp 12740 89
imp 618 12741
mp 618 2572 2572
intro 12743
intro 12744
mp 12742 2572 12745
intro 12746
dne 12747
mp 618 12739 12748
mp 7350 2572 2572
intro 12750
intro 12751
mp 12658 2572 12752
intro 12753
dne 12754
mp 7350 12749 12755
refl 980
law 12757
subst 12732 5 1 12756 12758
subst 12724 983 17 12731 12759
mp 12740 2572 2572
intro 12761
intro 12762
mp 12742 2572 12763
intro 12764
dne 12765
subst 7389 980 17 12760 12766
mp 5884 2572 12767
intro 12768
gen 12769
mp 12661 12723 12770
intro 12771
dne 12772
mp 37 2572 12773
intro 12774
gen 12775
mp 12625 12655 12776
intro 12777
dne 12778
intro 12779
intro 12780
gen 12781
gen 12782
intro 12783
gen 12784
mp 12606 12619 12785
mp 1591 12576 12786
intro 12787
imp 12625 89
= 112 983
imp 12790 89
imp 7350 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
s 9645
= 7 12797
imp 12798 89
all 12799
imp 12800 89
* 1 12797
+ 12802 5
= 112 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 12801 12808
imp 12809 89
imp 12810 89
all 12811
= 263 314
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 312 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
all 12822
spec 768 5 2572
spec 12823 1 12824
spec 766 112 12825
= 127 8487
imp 12827 89
imp 7271 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
spec 12831 1 2572
= 127 294
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
imp 293 12839
imp 12840 89
= 423 314
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
imp 312 12846
imp 12847 89
= 423 333
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
imp 331 12853
imp 12854 89
imp 12848 12855
imp 418 12856
all 12857
all 12858
= 169 426
imp 12860 89
all 12861
imp 12862 89
+ 431 17
= 127 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
imp 12871 89
imp 12859 12872
imp 12873 89
imp 12874 89
imp 12841 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
spec 7348 17 2572
= 289 3630
imp 12882 89
all 12883
imp 12884 89
+ 3635 51
= 112 12886
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
imp 12885 12891
imp 12892 89
* 325 127
s 12894
= 324 12895
imp 12896 89
all 12897
imp 12898 89
* 1 12895
+ 12900 322
= 263 12901
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
imp 12899 12906
imp 12907 89
imp 1156 12908
imp 1521 12909
all 12910
all 12911
imp 12912 12811
imp 12913 89
imp 12914 89
imp 12893 12915
imp 12916 89
spec 12878 5 2572
mp 12893 2572 2572
= 7 816
imp 12920 89
all 12921
imp 12922 89
+ 4113 5
= 423 12924
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 12923 12929
imp 12930 89
+ 12416 1
= 12932 4123
imp 12933 89
all 12934
imp 12935 89
+ 4128 12415
= 423 12937
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
imp 12936 12942
imp 12943 89
imp 12931 12944
imp 5686 12945
* 325 423
s 12947
= 324 12948
imp 12949 89
all 12950
imp 12951 89
* 1 12948
+ 12953 322
= 273 12954
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
imp 12952 12959
imp 12960 89
imp 943 12961
imp 3302 12962
all 12963
spec 12964 5 2572
spec 12946 1 12965
= 6228 274
imp 12967 89
all 12968
imp 12969 89
= 7507 5
imp 12971 89
all 12972
imp 12973 89
= 422 5
imp 12975 89
all 12976
imp 12977 89
imp 12974 12978
imp 5654 12979
imp 108 4030
imp 4675 12981
all 12982
spec 125 6 2572
spec 12983 423 12984
spec 12980 424 12985
mp 1521 12986 2572
spec 102 423 2572
mp 12970 12987 12988
mp 8317 12966 12989
mp 1156 12990 2572
intro 12991
intro 12992
gen 12993
gen 12994
mp 12912 2572 12995
mp 12810 12996 2572
intro 12997
mp 12914 12919 12998
intro 12999
mp 12917 12918 13000
intro 13001
mp 12880 12881 13002
intro 13003
mp 7350 2572 13004
+ 1526 1
* 1751 17
s 13007
= 13006 13008
imp 13009 89
all 13010
imp 13011 89
* 1 13008
+ 13013 1525
= 112 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 13012 13019
imp 13020 89
= 385 13008
imp 13022 89
all 13023
imp 13024 89
+ 13013 127
= 112 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13025 13031
imp 13032 89
* 2672 112
s 13034
= 346 13035
imp 13036 89
all 13037
imp 13038 89
* 1 13035
+ 13040 263
= 127 13041
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
imp 13039 13046
imp 13047 89
= 7 13035
imp 13049 89
all 13050
imp 13051 89
+ 13040 5
= 127 13053
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 13052 13058
imp 13059 89
imp 13060 7389
imp 13048 13061
* 3070 127
s 13063
= 169 13064
imp 13065 89
all 13066
imp 13067 89
* 1 13064
+ 13069 17
= 263 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13068 13075
imp 13076 89
= 7 13064
imp 13078 89
all 13079
imp 13080 89
+ 13069 5
= 263 13082
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13081 13087
imp 13088 89
imp 13089 104
imp 13077 13090
all 13091
imp 12931 104
imp 4121 13093
all 13094
all 13095
= 273 265
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 262 13101
imp 13102 89
= 273 1029
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 1028 13108
imp 13109 89
imp 13110 104
imp 13103 13111
all 13112
all 13113
all 13114
spec 1042 17 2572
spec 13115 5 13116
spec 13096 384 13117
spec 13092 112 13118
spec 13062 983 13119
mp 13033 13120 2572
= 346 345
imp 13122 89
all 13123
imp 13124 89
= 2606 424
imp 13126 89
all 13127
imp 13128 89
s 9648
= 7 13130
imp 13131 89
all 13132
imp 13133 89
* 1 13130
+ 13135 5
= 127 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13134 13141
imp 13142 89
+ 426 1
= 13144 13035
imp 13145 89
all 13146
imp 13147 89
+ 13040 425
= 127 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13148 13154
imp 13155 89
imp 13143 13156
imp 13129 13157
imp 8317 12909
all 13159
spec 13160 127 2572
spec 13158 1 13161
spec 92 384 2572
mp 13125 13162 13163
mp 12810 13164 2572
mp 13021 13121 13165
mp 12790 13005 13166
intro 13167
mp 12793 12834 13168
intro 13169
mp 12833 2572 13170
intro 13171
gen 13172
mp 12812 12826 13173
intro 13174
dne 13175
intro 13176
mp 1505 2572 2572
intro 13178
intro 13179
mp 1507 2572 13180
intro 13181
dne 13182
mp 1505 13177 13183
intro 13184
mp 1188 2572 2572
intro 13186
intro 13187
mp 1507 2572 13188
intro 13189
dne 13190
mp 1188 13185 13191
intro 13192
mp 1508 2572 2572
intro 13194
intro 13195
mp 1510 2572 13196
intro 13197
dne 13198
mp 1508 13193 13199
intro 13200
mp 301 2572 2572
intro 13202
intro 13203
mp 1510 2572 13204
intro 13205
dne 13206
mp 301 13201 13207
intro 13208
mp 1511 13209 2572
mp 12796 2572 13210
intro 13211
gen 13212
mp 1513 2572 13213
intro 13214
dne 13215
mp 12789 2572 13216
intro 13217
gen 13218
mp 1516 2572 13219
intro 13220
dne 13221
intro 13222
gen 13223
gen 13224
mp 1562 12788 13225
intro 13226
= 5 51
= 17 51
= 385 3630
imp 13230 89
all 13231
imp 13232 89
+ 3635 127
= 112 13234
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 13233 13239
imp 13240 89
imp 3643 5888
imp 13241 13242
= 169 3592
imp 13244 89
all 13245
imp 13246 89
+ 3597 17
= 127 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
= 7 3592
imp 13256 89
all 13257
imp 13258 89
+ 3597 5
= 127 13260
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 13259 13265
imp 13266 89
imp 13267 104
imp 13255 13268
all 13269
= 423 1029
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 1028 13275
imp 13276 89
imp 13277 104
imp 3558 13278
all 13279
all 13280
all 13281
spec 1042 5 2572
spec 13282 1 13283
spec 1040 0 13284
spec 13270 17 13285
spec 13243 51 13286
mp 1478 13287 2572
mp 301 13288 2572
intro 13289
mp 1478 2572 2572
intro 13291
intro 13292
mp 1480 2572 13293
intro 13294
dne 13295
mp 1478 13290 13296
intro 13297
mp 658 2572 2572
intro 13299
intro 13300
mp 1480 2572 13301
intro 13302
dne 13303
mp 658 13298 13304
intro 13305
mp 1481 2572 2572
intro 13307
intro 13308
mp 1483 2572 13309
intro 13310
dne 13311
mp 1481 13306 13312
intro 13313
mp 1483 2572 13204
intro 13315
dne 13316
mp 301 13314 13317
intro 13318
mp 1484 13319 2572
mp 13229 2572 13320
intro 13321
gen 13322
mp 1486 2572 13323
intro 13324
dne 13325
mp 13228 2572 13326
intro 13327
gen 13328
mp 1489 2572 13329
intro 13330
dne 13331
intro 13332
gen 13333
mp 1493 13227 13334
intro 13335
imp 204 89
spec 974 1 2572
spec 973 5 13338
mp 13337 13339 2572
mp 186 2572 13340
intro 13341
dne 13342
intro 13343
gen 13344
gen 13345
mp 1466 13336 13346
intro 13347
imp 655 1380
= 2 17
imp 13350 89
all 13351
imp 13352 89
= 1382 263
imp 583 1440
imp 13355 89
imp 13356 89
imp 13354 13357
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
imp 13368 89
all 13369
imp 13370 89
imp 13353 13371
imp 13372 89
imp 13349 13373
imp 13374 89
* 55 51
= 13376 1
+ 0 5
= 13378 5
+ 0 17
= 13380 17
= 13376 5
= 422 0
imp 13383 89
all 13384
imp 13385 89
imp 13386 1380
= 2 112
imp 13388 89
all 13389
imp 13390 89
= 1382 423
imp 1264 1440
imp 13393 89
imp 13394 89
imp 13392 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13391 13409
imp 13410 89
imp 13387 13411
imp 13412 89
imp 13382 13413
imp 1551 13414
imp 670 13415
imp 1586 13416
imp 13381 13417
= 1382 112
= 385 0
imp 13420 89
all 13421
imp 13422 89
imp 13423 1380
= 2 127
imp 13425 89
all 13426
imp 13427 89
= 1382 273
imp 1904 1440
imp 13430 89
imp 13431 89
imp 13429 13432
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
imp 13428 13446
imp 13447 89
imp 13424 13448
imp 13449 89
imp 1433 13450
imp 451 13451
imp 1431 13452
imp 7000 13453
imp 13419 13454
all 13455
+ 0 127
= 13457 127
= 346 0
imp 13459 89
all 13460
imp 13461 89
imp 13462 1380
= 2 263
imp 13464 89
all 13465
imp 13466 89
= 1382 414
imp 1650 1440
imp 13469 89
imp 13470 89
imp 13468 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13467 13485
imp 13486 89
imp 13463 13487
imp 13488 89
imp 1433 13489
imp 7350 13490
imp 1431 13491
imp 1407 13492
imp 13458 13493
all 13494
all 13495
= 2606 0
imp 13497 89
all 13498
imp 13499 89
imp 13500 1380
= 2 423
imp 13502 89
all 13503
imp 13504 89
= 1382 584
imp 2640 1440
imp 13507 89
imp 13508 89
imp 13506 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
imp 13505 13523
imp 13524 89
imp 13501 13525
imp 13526 89
imp 1433 13527
imp 451 13528
imp 1431 13529
imp 583 13530
imp 13354 13531
all 13532
all 13533
all 13534
= 275 0
imp 13536 89
all 13537
imp 13538 89
imp 13539 1293
= 2 273
imp 13541 89
all 13542
imp 13543 89
= 1382 286
imp 1431 1343
imp 13546 89
imp 13547 89
imp 375 13548
imp 13549 89
imp 13550 89
imp 13545 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 13544 13565
imp 13566 89
imp 13540 13567
imp 13568 89
imp 453 13569
imp 451 13570
imp 1431 13571
imp 1264 13572
imp 13392 13573
all 13574
all 13575
all 13576
all 13577
spec 7215 0 7216
spec 13578 51 13579
spec 13535 5 13580
spec 13496 1 13581
spec 13456 51 13582
spec 13418 1 13583
spec 3 5 2572
mp 13379 13584 13585
mp 1181 13586 2572
mp 670 13587 2572
mp 1181 13588 2572
* 237 51
= 13590 1
= 13590 52
refl 13376
law 13593
subst 13592 55 1 11509 13594
subst 13591 52 1 7232 13595
mp 13377 13589 13596
mp 13375 2572 13597
intro 13598
gen 13599
mp 1224 6940 13600
intro 13601
dne 13602
gen 13603
mp 1462 13348 13604
intro 13605
spec 181 423 2572
= 6228 5
imp 13608 89
all 13609
imp 13610 89
= 2471 5
imp 13612 89
all 13613
imp 13614 89
imp 13611 13615
imp 6226 13616
= 2347 17
imp 13618 89
all 13619
imp 13620 89
= 2347 5
imp 13622 89
all 13623
imp 13624 89
imp 108 13625
imp 13621 13626
all 13627
spec 125 424 2572
spec 13628 263 13629
spec 13617 423 13630
mp 1292 13631 2572
mp 1299 13632 12142
mp 7135 13607 13633
intro 13634
dne 13635
intro 13636
mp 1294 2572 13637
+ 414 423
= 13639 584
imp 7713 5993
imp 13641 89
imp 13642 89
imp 2859 13643
imp 13644 89
imp 13645 89
imp 2640 13646
imp 13647 89
imp 13648 89
imp 13640 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
spec 1361 112 2572
+ 273 263
= 13662 414
= 275 1625
imp 13664 89
all 13665
imp 13666 89
+ 1630 273
= 17 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 13667 13673
imp 13674 89
imp 13675 89
imp 1622 13676
imp 13677 89
imp 13678 89
imp 301 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 9925 89
imp 7271 13688
imp 13689 89
imp 13690 89
imp 413 13691
imp 13692 89
imp 13693 89
imp 13687 13694
imp 13695 89
imp 13696 89
imp 13663 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
spec 13658 17 2572
= 5416 273
= 2606 388
imp 13708 89
all 13709
imp 13710 89
+ 393 423
= 17 13712
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13711 13717
imp 13718 89
imp 13719 89
imp 383 13720
imp 13721 89
imp 13722 89
imp 301 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 9917 89
imp 7350 13732
imp 13733 89
imp 13734 89
imp 1264 13735
imp 13736 89
imp 13737 89
imp 13731 13738
imp 13739 89
imp 13740 89
imp 13707 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
spec 13703 5 2572
spec 13744 1 2572
mp 1228 2572 2572
mp 1264 2572 2572
mp 1288 2572 2572
mp 453 12482 2572
intro 13752
mp 456 13751 13753
intro 13754
mp 1842 13750 13755
intro 13756
mp 1845 13749 13757
intro 13758
mp 1848 13748 13759
intro 13760
mp 13746 13747 13761
intro 13762
mp 13705 13706 13763
intro 13764
mp 13660 13661 13765
intro 13766
intro 13767
mp 1364 13638 13768
intro 13769
intro 13770
intro 13771
intro 13772
intro 13773
intro 13774
gen 13775
gen 13776
gen 13777
gen 13778
gen 13779
gen 13780
gen 13781
mp 1379 13606 13782
intro 13783
imp 1517 89
all 13785
imp 13786 89
imp 1225 13787
all 13788
imp 1490 89
all 13790
imp 13791 89
ind 1225
spec 13790 51 2572
mp 670 13794 2572
intro 13795
mp 13792 13793 13796
imp 8332 89
all 13798
imp 13799 89
spec 13798 58 2572
* 345 112
s 13802
+ 13803 1
= 13804 2305
imp 13805 89
all 13806
imp 13807 89
+ 2310 13802
= 17 13809
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
imp 13808 13814
imp 13815 89
imp 13816 89
imp 8320 13817
imp 13818 89
imp 13819 89
imp 301 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 1551 13828
spec 1221 5 2572
spec 13829 1 13830
mp 1181 13831 2572
mp 1219 13801 13832
intro 13833
mp 13800 2572 13834
intro 13835
gen 13836
mp 1224 2572 13837
intro 13838
dne 13839
intro 13840
gen 13841
mp 13789 13797 13842
mp 1226 13784 13843
intro 13844
* 345 127
s 13846
+ 13847 1
= 13848 2305
imp 13849 89
all 13850
imp 13851 89
+ 2310 13846
= 17 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13852 13858
imp 13859 89
imp 13860 89
imp 8320 13861
imp 13862 89
imp 13863 89
imp 301 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
* 424 263
s 13873
+ 13874 1
= 13875 2674
imp 13876 89
all 13877
imp 13878 89
+ 2679 13873
= 17 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13879 13885
imp 13886 89
imp 13887 89
imp 12632 13888
imp 13889 89
imp 13890 89
imp 301 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 12629 3316
all 13900
all 13901
imp 13902 89
imp 13887 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 3302 3348
all 13911
all 13912
imp 13913 89
imp 12700 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
* 256 17
spec 1123 256 3385
spec 13922 13923 13924
* 274 423
s 13926
+ 13927 1
= 13928 3072
imp 13929 89
all 13930
imp 13931 89
+ 3077 13926
= 17 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
imp 13940 89
imp 12688 13941
imp 13942 89
imp 13943 89
imp 301 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
* 556 273
s 13953
+ 13954 1
= 13955 3330
imp 13956 89
all 13957
imp 13958 89
+ 3335 13953
= 17 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 13959 13965
imp 13966 89
imp 13967 89
imp 5790 13968
imp 13969 89
imp 13970 89
imp 301 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
= 112 294
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 293 13984
imp 13985 89
= 263 333
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 331 13991
imp 13992 89
imp 12819 13993
imp 3302 13994
all 13995
all 13996
= 112 13933
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
imp 13932 14002
imp 14003 89
imp 14004 89
imp 13997 14005
imp 14006 89
imp 14007 89
imp 13986 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
spec 13977 5 2572
spec 14011 1 2572
= 289 3592
imp 14016 89
all 14017
imp 14018 89
+ 3597 51
= 127 14020
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 14019 14025
imp 14026 89
= 231 424
imp 14028 89
all 14029
imp 14030 89
imp 3609 3644
spec 13901 0 2572
spec 14032 51 14033
spec 235 263 2572
mp 14031 14034 14035
mp 14027 14036 2572
mp 301 2572 14037
= 5 273
imp 14039 89
* 325 263
s 14041
= 324 14042
imp 14043 89
all 14044
imp 14045 89
* 1 14042
+ 14047 322
= 423 14048
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 14046 14053
imp 14054 89
= 5777 556
imp 14056 89
all 14057
imp 14058 89
= 3983 1237
imp 14060 89
all 14061
imp 14062 89
= 7 3671
imp 14064 89
all 14065
imp 14066 89
+ 3676 5
= 273 14068
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14067 14073
imp 14074 89
= 7 504
imp 14076 89
all 14077
imp 14078 89
+ 509 5
= 263 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14079 14085
imp 14086 89
imp 14075 14087
imp 14063 14088
imp 1109 3315
imp 3347 14090
all 14091
spec 14092 6 2572
spec 14089 58 14093
= 3983 6
imp 14095 89
all 14096
imp 14097 89
imp 12978 14098
spec 175 6 2572
spec 14099 273 14100
mp 418 14101 2572
mp 14059 14094 14102
= 422 584
imp 14104 89
all 14105
imp 14106 89
= 7 3656
imp 14108 89
all 14109
imp 14110 89
+ 3661 5
= 273 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 14111 14117
imp 14118 89
= 12932 3671
imp 14120 89
all 14121
imp 14122 89
+ 3676 12415
= 273 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 14123 14129
imp 14130 89
imp 14119 14131
imp 14107 14132
* 325 273
s 14134
= 324 14135
imp 14136 89
all 14137
imp 14138 89
* 1 14135
+ 14140 322
= 414 14141
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
imp 14139 14146
imp 14147 89
imp 1109 14148
imp 552 14149
all 14150
spec 14151 5 2572
spec 14133 1 14152
mp 418 14153 2572
all 14092
imp 2025 1142
all 14156
all 14157
= 422 1237
imp 14159 89
all 14160
imp 14161 89
imp 1036 14119
imp 14162 14163
imp 14158 14164
* 168 584
s 14166
= 7 14167
imp 14168 89
all 14169
imp 14170 89
* 1 14167
+ 14172 5
= 286 14173
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 14171 14178
imp 14179 89
imp 14180 1109
imp 1695 14181
all 14182
all 14183
imp 3315 1109
imp 3347 14185
imp 14184 14186
all 14187
* 168 286
s 14189
= 7 14190
imp 14191 89
all 14192
imp 14193 89
* 1 14190
+ 14195 5
= 1229 14196
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
imp 14194 14201
imp 14202 89
imp 14203 1141
imp 928 14204
all 14205
all 14206
imp 943 1141
imp 1149 14208
imp 14207 14209
all 14210
all 14211
* 168 1229
s 14213
= 7 14214
imp 14215 89
all 14216
imp 14217 89
* 1 14214
+ 14219 5
= 376 14220
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
imp 14218 14225
imp 14226 89
= 286 936
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 934 14232
imp 14233 89
imp 14227 14234
imp 928 14235
all 14236
all 14237
= 414 1055
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 1053 14243
imp 14244 89
imp 14245 14180
imp 1149 14246
imp 14238 14247
all 14248
all 14249
all 14250
* 168 376
s 14252
= 7 14253
imp 14254 89
all 14255
imp 14256 89
* 1 14253
+ 14258 5
= 347 14259
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 14257 14264
imp 14265 89
imp 14266 943
imp 928 14267
all 14268
all 14269
imp 1156 14203
imp 1149 14271
imp 14270 14272
all 14273
all 14274
all 14275
all 14276
= 1302 1134
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
imp 1132 14282
imp 14283 89
imp 14284 943
imp 928 14285
all 14286
all 14287
= 376 936
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 934 14293
imp 14294 89
imp 1156 14295
imp 1149 14296
imp 14288 14297
all 14298
all 14299
all 14300
all 14301
all 14302
spec 1165 263 2572
spec 14303 127 14304
spec 14277 112 14305
spec 14251 17 14306
spec 14212 274 14307
spec 14188 5 14308
spec 14165 1 14309
mp 14155 14310 2572
mp 12629 14311 2572
mp 321 14312 2572
mp 3315 14154 14313
mp 14055 14103 14314
intro 14315
= 25 414
imp 14317 89
all 14318
imp 14319 89
imp 6658 89
imp 14321 12978
imp 121 14322
spec 210 5 2572
spec 14323 273 14324
= 422 6
imp 14326 89
all 14327
imp 14328 89
imp 14329 121
spec 701 5 2572
spec 14330 273 14331
mp 12629 14332 2572
mp 14320 14325 14333
mp 14040 14334 2572
mp 418 14316 14335
mp 340 2572 14336
intro 14337
* 6 17
s 14339
+ 14340 1
s 6
* 14342 127
s 14343
= 14341 14344
imp 14345 89
all 14346
imp 14347 89
* 1 14344
+ 14349 14339
= 263 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14348 14355
imp 14356 89
subst 6548 5 273 2572 6779
+ 1239 1
* 2029 127
s 14360
= 14359 14361
imp 14362 89
all 14363
imp 14364 89
* 1 14361
+ 14366 1238
= 263 14367
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
imp 14365 14372
imp 14373 89
= 7 8493
imp 14375 89
all 14376
imp 14377 89
* 1 8493
+ 14379 5
= 127 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14378 14385
imp 14386 89
= 275 8493
imp 14388 89
all 14389
imp 14390 89
+ 14379 273
= 127 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14391 14397
imp 14398 89
= 2471 8520
imp 14400 89
all 14401
imp 14402 89
* 1 8520
+ 14404 414
= 263 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14403 14410
imp 14411 89
= 7 8520
imp 14413 89
all 14414
imp 14415 89
+ 14404 5
= 263 14417
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 14416 14422
imp 14423 89
imp 14424 12225
imp 14412 14425
= 169 8547
imp 14427 89
all 14428
imp 14429 89
* 1 8547
+ 14431 17
= 423 14432
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 14430 14437
imp 14438 89
= 7 8547
imp 14440 89
all 14441
imp 14442 89
+ 14431 5
= 423 14444
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 14443 14449
imp 14450 89
imp 14451 104
imp 14439 14452
all 14453
imp 14119 104
imp 3669 14455
all 14456
all 14457
= 414 265
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 262 14463
imp 14464 89
= 414 1029
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 1028 14470
imp 14471 89
imp 14472 104
imp 14465 14473
all 14474
all 14475
all 14476
spec 1042 112 2572
spec 14477 17 14478
spec 14458 273 14479
spec 14454 423 14480
spec 14426 1 14481
* 556 263
s 14483
= 275 14484
imp 14485 89
all 14486
imp 14487 89
* 1 14484
+ 14489 273
= 423 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14488 14495
imp 14496 89
* 1237 423
s 14498
= 7 14499
imp 14500 89
all 14501
imp 14502 89
* 1 14499
+ 14504 5
= 273 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14503 14510
imp 14511 89
imp 14512 14424
imp 4525 14513
spec 14092 273 2572
spec 14514 423 14515
mp 4521 14516 4560
mp 14497 14517 2572
mp 14399 14482 14518
= 169 857
imp 14520 89
all 14521
imp 14522 89
* 1 857
+ 14524 17
= 263 14525
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 14523 14530
imp 14531 89
subst 14532 5 273 2572 2572
mp 14387 14519 14533
subst 14374 423 1 14534 2572
subst 14357 273 5 14358 14535
mp 340 2572 14536
intro 14537
mp 14040 14338 14538
intro 14539
dne 14540
intro 14541
intro 14542
gen 14543
gen 14544
mp 12632 2572 14545
mp 13887 14546 2572
intro 14547
mp 13890 14038 14548
intro 14549
mp 13893 14015 14550
intro 14551
mp 14013 14014 14552
intro 14553
intro 14554
mp 13902 2572 2572
intro 14556
intro 14557
mp 13904 2572 14558
intro 14559
dne 14560
mp 13902 14555 14561
intro 14562
mp 13887 2572 2572
intro 14564
intro 14565
mp 13904 2572 14566
intro 14567
dne 14568
mp 13887 14563 14569
intro 14570
mp 13905 14571 2572
mp 13979 2572 14572
intro 14573
gen 14574
mp 13907 2572 14575
intro 14576
dne 14577
mp 13952 2572 14578
intro 14579
gen 14580
mp 13910 13925 14581
intro 14582
dne 14583
intro 14584
mp 1090 2572 2572
intro 14586
intro 14587
mp 1171 2572 14588
intro 14589
dne 14590
mp 1090 14585 14591
intro 14592
mp 1169 2572 2572
intro 14594
intro 14595
mp 1171 2572 14596
intro 14597
dne 14598
mp 1169 14593 14599
intro 14600
mp 1172 2572 2572
intro 14602
intro 14603
mp 1174 2572 14604
intro 14605
dne 14606
mp 1172 14601 14607
intro 14608
mp 1174 2572 13204
intro 14610
dne 14611
mp 301 14609 14612
intro 14613
mp 1175 14614 2572
mp 13899 2572 14615
intro 14616
gen 14617
mp 1177 2572 14618
intro 14619
dne 14620
mp 13872 2572 14621
intro 14622
gen 14623
mp 1180 2572 14624
intro 14625
dne 14626
intro 14627
gen 14628
gen 14629
mp 1222 13845 14630
intro 14631
= 7 3701
imp 14633 89
all 14634
imp 14635 89
+ 3706 5
= 414 14637
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 14636 14642
imp 14643 89
imp 14644 89
all 14645
imp 1141 89
all 14647
imp 14648 89
= 286 314
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 312 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
all 14659
spec 768 423 2572
spec 14660 263 14661
spec 14649 5 14662
* 384 414
s 14664
= 7 14665
imp 14666 89
all 14667
imp 14668 89
* 1 14665
+ 14670 5
= 584 14671
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 14669 14676
imp 14677 89
* 384 423
s 14679
= 169 14680
imp 14681 89
all 14682
imp 14683 89
* 1 14680
+ 14685 17
= 273 14686
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
imp 14684 14691
imp 14692 89
= 7 14680
imp 14694 89
all 14695
imp 14696 89
+ 14685 5
= 273 14698
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 14697 14703
imp 14704 89
imp 14705 104
imp 14693 14706
* 345 273
s 14708
= 169 14709
imp 14710 89
all 14711
imp 14712 89
* 1 14709
+ 14714 17
= 414 14715
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 14713 14720
imp 14721 89
= 7 14709
imp 14723 89
all 14724
imp 14725 89
+ 14714 5
= 414 14727
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 14726 14732
imp 14733 89
imp 14734 104
imp 14722 14735
all 14736
* 256 414
s 14738
= 169 14739
imp 14740 89
all 14741
imp 14742 89
* 1 14739
+ 14744 17
= 584 14745
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 14743 14750
imp 14751 89
= 7 14739
imp 14753 89
all 14754
imp 14755 89
+ 14744 5
= 584 14757
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 14756 14762
imp 14763 89
imp 14764 104
imp 14752 14765
all 14766
all 14767
= 286 265
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
imp 262 14773
imp 14774 89
= 286 1029
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 1028 14780
imp 14781 89
imp 14782 104
imp 14775 14783
all 14784
all 14785
all 14786
spec 1042 263 2572
spec 14787 127 14788
spec 14768 17 14789
spec 14737 1 14790
spec 14707 5 14791
imp 14678 14705
imp 1689 14793
imp 1094 14181
all 14795
spec 14796 17 2572
spec 14794 1 14797
mp 2019 14798 2572
mp 14644 14799 2572
mp 12931 14792 14800
mp 4121 14801 2572
subst 14678 1 5 14802 2572
mp 3714 2572 14803
intro 14804
gen 14805
mp 14646 14663 14806
intro 14807
dne 14808
intro 14809
intro 14810
intro 14811
gen 14812
gen 14813
gen 14814
gen 14815
gen 14816
gen 14817
gen 14818
mp 1166 14632 14819
intro 14820
imp 796 717
imp 678 14822
all 14823
+ 263 17
+ 14825 1
= 14826 5
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14824 14831
imp 14832 89
imp 14833 89
imp 678 14834
imp 14835 89
imp 14836 89
all 14837
+ 1879 1
= 14839 5
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 720 14844
imp 14845 89
imp 14846 89
imp 678 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
spec 730 113 2572
spec 14852 5 14853
imp 1141 321
imp 1521 14855
all 14856
all 14857
imp 14858 89
imp 1574 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 1109 1062
imp 1094 14868
all 14869
all 14870
imp 14871 89
all 14872
= 2829 5
imp 14874 89
all 14875
imp 14876 89
imp 5902 717
imp 678 14878
all 14879
= 1295 5
imp 14881 89
all 14882
imp 14883 89
imp 1141 1062
imp 1521 14885
all 14886
all 14887
imp 14888 89
all 14889
imp 14890 89
imp 14884 14891
imp 14880 14892
imp 678 14893
imp 14180 1062
imp 928 14895
all 14896
all 14897
imp 14898 89
all 14899
imp 14900 89
imp 13611 14901
imp 720 14902
imp 678 14903
all 14904
= 1229 936
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
imp 934 14910
imp 14911 89
imp 14912 1062
imp 928 14913
all 14914
all 14915
imp 14916 89
all 14917
imp 14918 89
imp 12974 14919
imp 720 14920
imp 678 14921
all 14922
all 14923
spec 1075 127 2572
spec 14924 112 14925
spec 14905 17 14926
spec 14894 1 14927
mp 678 14928 2572
mp 14824 14929 2572
= 2829 14825
imp 14931 89
all 14932
imp 14933 89
= 1295 1879
imp 14935 89
all 14936
imp 14937 89
imp 14843 14884
imp 14938 14939
= 6228 17
imp 14941 89
all 14942
imp 14943 89
imp 108 13611
imp 14944 14945
all 14946
spec 125 127 2572
spec 14947 9803 14948
spec 14940 1 14949
= 9803 9803
spec 14932 5 2572
refl 9803
law 14953
mp 14951 14952 14954
intro 14955
mp 14934 14950 14956
mp 14830 14957 2572
mp 14877 14930 14958
imp 14180 321
imp 418 14960
all 14961
all 14962
imp 14963 89
imp 2805 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
= 385 13803
imp 14973 89
all 14974
imp 14975 89
* 1 13803
+ 14977 127
= 5 14978
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 14976 14983
imp 14984 89
= 127 3308
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 3306 14990
imp 14991 89
= 112 3308
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 3306 14997
imp 14998 89
imp 14992 14999
imp 1521 15000
all 15001
all 15002
imp 15003 89
imp 14985 15004
imp 15005 89
imp 15006 89
all 15007
imp 5902 848
imp 678 15009
all 15010
= 8 423
imp 15012 89
all 15013
imp 15014 89
imp 15015 914
imp 678 15016
all 15017
* 424 127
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
= 263 936
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 934 15038
imp 15039 89
imp 15040 950
imp 418 15041
all 15042
all 15043
imp 15044 89
imp 15033 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 713 15050
imp 15018 15051
imp 910 15052
imp 713 800
imp 678 15054
all 15055
= 5 4114
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
imp 4112 15061
imp 15062 89
= 423 1102
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 1100 15068
imp 15069 89
= 112 1102
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 1100 15075
imp 15076 89
imp 15070 15077
imp 928 15078
all 15079
all 15080
imp 15081 89
imp 15063 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 796 15087
imp 15056 15088
imp 792 15089
all 15090
spec 966 1 2572
spec 965 5 15092
spec 15091 112 15093
spec 15053 17 15094
mp 674 15095 2572
mp 15011 15096 2572
= 14839 17
imp 15098 89
all 15099
imp 15100 89
= 113 1879
imp 15102 89
all 15103
imp 15104 89
= 128 6063
imp 15106 89
all 15107
imp 15108 89
+ 6063 1
= 15110 5
imp 15111 89
all 15112
imp 15113 89
imp 15114 1047
imp 15109 15115
= 2829 17
imp 15117 89
all 15118
imp 15119 89
imp 108 14877
imp 15120 15121
all 15122
spec 125 17 2572
spec 15123 14825 15124
spec 15116 5 15125
+ 17 263
= 15127 14825
spec 15103 263 2572
+ 1 112
= 113 15130
spec 15 17 2572
spec 15131 263 15132
mp 15128 15129 15133
intro 15134
mp 15105 15126 15135
mp 15101 15136 2572
mp 117 15097 15137
= 2606 593
imp 15139 89
all 15140
imp 15141 89
+ 598 423
= 17 15143
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 15142 15148
imp 15149 89
imp 14203 321
imp 588 15151
all 15152
all 15153
imp 15154 89
imp 15150 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
spec 15161 1 2572
imp 1141 14999
imp 1521 15165
all 15166
all 15167
imp 15168 89
imp 14985 15169
imp 15170 89
spec 14967 17 2572
mp 14985 2572 2572
= 263 14112
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 14111 15178
imp 15179 89
= 127 14112
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 14111 15185
imp 15186 89
imp 15180 15187
imp 5654 15188
= 263 1102
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
imp 1100 15194
imp 15195 89
imp 15070 15196
imp 588 15197
all 15198
spec 15199 5 2572
spec 15189 1 15200
mp 1521 15201 2572
* 256 584
s 15203
= 7 15204
imp 15205 89
all 15206
imp 15207 89
* 1 15204
+ 15209 5
= 286 15210
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
imp 15208 15215
imp 15216 89
imp 15217 15180
imp 5654 15218
imp 14203 15070
imp 588 15220
all 15221
spec 15222 5 2572
spec 15219 1 15223
mp 1521 15224 2572
mp 1141 15225 2572
mp 14992 15202 15226
intro 15227
intro 15228
gen 15229
gen 15230
mp 15168 15173 15231
intro 15232
mp 15171 15172 15233
intro 15234
mp 14969 15164 15235
intro 15236
intro 15237
mp 15003 2572 2572
intro 15239
intro 15240
mp 15005 2572 15241
intro 15242
dne 15243
mp 15003 15238 15244
intro 15245
intro 15173
intro 15247
mp 15005 2572 15248
intro 15249
dne 15250
mp 14985 15246 15251
intro 15252
mp 15006 15253 2572
mp 15163 2572 15254
intro 15255
gen 15256
mp 15008 15138 15257
intro 15258
dne 15259
mp 14972 2572 15260
intro 15261
gen 15262
mp 14873 14959 15263
intro 15264
dne 15265
intro 15266
mp 14830 2572 2572
intro 15268
intro 15269
mp 14832 2572 15270
intro 15271
dne 15272
mp 14830 15267 15273
intro 15274
mp 14824 2572 2572
intro 15276
intro 15277
mp 14832 2572 15278
intro 15279
dne 15280
mp 14824 15275 15281
intro 15282
mp 14833 2572 2572
intro 15284
intro 15285
mp 14835 2572 15286
intro 15287
dne 15288
mp 14833 15283 15289
intro 15290
mp 678 2572 2572
intro 15292
intro 15293
mp 14835 2572 15294
intro 15295
dne 15296
mp 678 15291 15297
intro 15298
mp 14836 15299 2572
mp 14867 2572 15300
intro 15301
gen 15302
mp 14838 14854 15303
intro 15304
dne 15305
gen 15306
gen 15307
gen 15308
gen 15309
mp 1126 14821 15310
intro 15311
= 169 127
imp 15313 89
all 15314
imp 15315 89
imp 1109 14999
imp 15316 15317
all 15318
all 15319
imp 15320 89
all 15321
imp 15322 89
imp 713 15323
all 15324
spec 15324 5 2572
spec 92 5 2572
mp 6949 15326 15327
intro 15328
= 169 384
imp 15330 89
all 15331
imp 15332 89
imp 15333 15317
all 15334
all 15335
imp 15336 89
all 15337
imp 15338 89
imp 855 15339
imp 15324 15340
all 15341
imp 655 1063
all 15343
all 15344
imp 15345 89
all 15346
imp 15347 89
imp 13353 15348
ind 15324
= 0 314
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 312 15355
imp 15356 89
imp 3315 15357
imp 655 15358
all 15359
all 15360
spec 15346 0 2572
spec 181 5 2572
imp 97 12978
imp 13386 15364
spec 12983 0 12984
spec 15365 5 15366
mp 655 15367 2572
spec 97 5 2572
mp 13353 15368 15369
mp 6944 15363 15370
intro 15371
dne 15372
intro 15373
intro 15374
gen 15375
gen 15376
mp 15361 15362 15377
intro 15378
intro 15379
mp 15349 15350 15380
mp 713 2572 2572
= 169 345
imp 15383 89
all 15384
imp 15385 89
imp 1141 950
imp 15386 15387
all 15388
all 15389
imp 15390 89
all 15391
imp 15392 89
imp 14119 89
all 15394
imp 1109 89
all 15396
imp 15397 89
= 584 314
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
imp 312 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
all 15408
spec 768 263 2572
spec 15409 127 15410
spec 15398 5 15411
imp 14180 15077
imp 1185 15413
all 15414
all 15415
imp 15416 89
all 15417
imp 15418 89
= 5 3752
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
imp 3750 15424
imp 15425 89
imp 15196 15077
imp 1094 15427
all 15428
all 15429
imp 15430 89
imp 15426 15431
imp 15432 89
imp 15433 89
all 15434
= 231 263
imp 15436 89
all 15437
imp 15438 89
= 59 423
imp 15440 89
all 15441
imp 15442 89
imp 5902 15443
imp 678 15444
all 15445
= 5 3830
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 3828 15451
imp 15452 89
= 423 1134
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 1132 15458
imp 15459 89
= 112 1134
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 1132 15465
imp 15466 89
imp 15460 15467
imp 1521 15468
all 15469
all 15470
imp 15471 89
imp 15453 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
imp 5902 15477
imp 15446 15478
imp 15439 15479
= 231 423
imp 15481 89
all 15482
imp 15483 89
= 59 273
imp 15485 89
all 15486
imp 15487 89
imp 713 15488
imp 678 15489
all 15490
= 5 3707
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
imp 3705 15496
imp 15497 89
= 273 14173
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 14171 15503
imp 15504 89
= 112 14173
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 14171 15510
imp 15511 89
imp 15505 15512
imp 928 15513
all 15514
all 15515
imp 15516 89
imp 15498 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15015 15522
imp 15491 15523
imp 15484 15524
all 15525
= 414 936
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 934 15531
imp 15532 89
imp 15533 950
imp 928 15534
all 15535
all 15536
imp 15537 89
imp 924 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 713 15543
imp 917 15544
imp 910 15545
all 15546
all 15547
spec 966 5 2572
spec 15548 112 15549
spec 15526 17 15550
spec 15480 1 15551
mp 792 15552 2572
= 8 273
imp 15554 89
all 15555
imp 15556 89
imp 15557 15443
imp 678 15558
spec 15559 1 2572
mp 678 15560 2572
imp 14877 108
imp 5033 15562
spec 125 1 2572
spec 124 112 15564
spec 15563 263 15565
mp 796 15566 2572
mp 5343 15567 2572
mp 15015 15561 15568
intro 15569
intro 15570
gen 15571
mp 803 15553 15572
= 6228 127
imp 15574 89
all 15575
imp 15576 89
imp 12974 108
imp 14320 15578
spec 124 423 15564
spec 15579 112 15580
imp 3960 4098
= 8 584
imp 15583 89
all 15584
imp 15585 89
imp 1141 15586
all 15587
= 8 286
imp 15589 89
all 15590
imp 15591 89
imp 14656 15592
all 15593
all 15594
spec 971 423 2572
spec 15595 263 15596
spec 15588 17 15597
spec 15582 1 15598
mp 14119 15599 2572
mp 15557 15581 15600
mp 15577 15601 2572
mp 796 15573 15602
imp 14203 15467
imp 8317 15604
all 15605
all 15606
imp 15607 89
all 15608
imp 15609 89
spec 15608 1 2572
= 5 263
imp 15612 89
= 422 273
imp 15614 89
all 15615
imp 15616 89
= 423 14757
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
imp 14756 15622
imp 15623 89
= 127 14757
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
imp 14756 15629
imp 15630 89
imp 15624 15631
imp 15617 15632
= 263 14173
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 14171 15638
imp 15639 89
imp 15505 15640
imp 418 15641
all 15642
spec 15643 5 2572
spec 15633 1 15644
mp 1094 15645 2572
* 256 286
s 15647
= 7 15648
imp 15649 89
all 15650
imp 15651 89
* 1 15648
+ 15653 5
= 1229 15654
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 15652 15659
imp 15660 89
imp 15661 15624
imp 15617 15662
imp 14227 15505
imp 418 15664
all 15665
spec 15666 5 2572
spec 15663 1 15667
mp 1094 15668 2572
mp 14180 15669 2572
mp 15196 15646 15670
intro 15671
spec 14323 263 14324
spec 14330 263 14331
mp 1185 15674 2572
mp 5135 15673 15675
mp 15613 15676 2572
mp 1094 15672 15677
mp 15077 2572 15678
intro 15679
* 6 414
s 15681
= 169 15682
imp 15683 89
all 15684
imp 15685 89
* 1 15682
+ 15687 17
= 127 15688
imp 15689 89
all 15690
imp 15691 89
imp 15692 89
imp 15686 15693
imp 15694 89
subst 6548 5 263 2572 6779
* 424 584
s 15697
= 7 15698
imp 15699 89
all 15700
imp 15701 89
* 1 15698
+ 15703 5
= 286 15704
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 15702 15709
imp 15710 89
* 274 414
s 15712
= 7 15713
imp 15714 89
all 15715
imp 15716 89
* 1 15713
+ 15718 5
= 127 15719
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 15717 15724
imp 15725 89
= 385 15698
imp 15727 89
all 15728
imp 15729 89
+ 15703 127
= 286 15731
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 15730 15736
imp 15737 89
* 274 286
s 15739
= 346 15740
imp 15741 89
all 15742
imp 15743 89
* 1 15740
+ 15745 263
= 1229 15746
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
imp 15744 15751
imp 15752 89
= 7 15740
imp 15754 89
all 15755
imp 15756 89
+ 15745 5
= 1229 15758
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
imp 15757 15763
imp 15764 89
imp 15765 7389
imp 15753 15766
* 556 1229
s 15768
= 169 15769
imp 15770 89
all 15771
imp 15772 89
* 1 15769
+ 15774 17
= 376 15775
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 15773 15780
imp 15781 89
= 7 15769
imp 15783 89
all 15784
imp 15785 89
+ 15774 5
= 376 15787
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
imp 15786 15792
imp 15793 89
imp 15794 104
imp 15782 15795
all 15796
* 256 376
s 15798
= 169 15799
imp 15800 89
all 15801
imp 15802 89
* 1 15799
+ 15804 17
= 347 15805
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 15803 15810
imp 15811 89
= 7 15799
imp 15813 89
all 15814
imp 15815 89
+ 15804 5
= 347 15817
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
imp 15816 15822
imp 15823 89
imp 15824 104
imp 15812 15825
all 15826
all 15827
= 1302 265
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 262 15833
imp 15834 89
= 1302 1029
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
imp 1028 15840
imp 15841 89
imp 15842 104
imp 15835 15843
all 15844
all 15845
all 15846
spec 1042 584 2572
spec 15847 414 15848
spec 15828 263 15849
spec 15797 112 15850
spec 15767 1 15851
mp 15738 15852 2572
mp 15711 15853 2572
subst 15726 112 1 15854 2572
intro 15855
* 6 286
s 15857
= 169 15858
imp 15859 89
all 15860
imp 15861 89
* 1 15858
+ 15863 17
= 1229 15864
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15862 15869
imp 15870 89
subst 12265 263 5 15696 12325
subst 15871 5 263 15872 2572
mp 15711 15856 15873
subst 15695 263 5 15696 15874
mp 15077 2572 15875
intro 15876
mp 15613 15680 15877
intro 15878
dne 15879
intro 15880
intro 15881
gen 15882
gen 15883
mp 15416 15611 15884
intro 15885
intro 15886
mp 15430 2572 2572
intro 15888
intro 15889
mp 15432 2572 15890
intro 15891
dne 15892
mp 15430 15887 15893
intro 15894
mp 15426 2572 2572
intro 15896
intro 15897
mp 15432 2572 15898
intro 15899
dne 15900
mp 15426 15895 15901
intro 15902
mp 15433 15903 2572
mp 15610 2572 15904
intro 15905
gen 15906
mp 15435 15603 15907
intro 15908
dne 15909
mp 15419 2572 15910
intro 15911
gen 15912
mp 15395 15412 15913
intro 15914
dne 15915
mp 15393 2572 15916
intro 15917
gen 15918
mp 15322 15382 15919
intro 15920
dne 15921
intro 15922
= 25 168
imp 15924 89
all 15925
imp 15926 89
imp 186 108
imp 15927 15928
spec 124 193 15564
spec 15929 17 15930
spec 102 1 2572
mp 102 15931 15932
mp 855 15933 2572
mp 713 15923 15934
intro 15935
intro 15936
gen 15937
mp 15342 15381 15938
mp 15325 15329 15939
intro 15940
intro 15941
intro 15942
gen 15943
gen 15944
gen 15945
gen 15946
mp 1076 15312 15947
intro 15948
+ 887 5
= 15950 263
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 1028 15955
imp 15956 89
+ 887 17
= 15958 263
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 262 15963
imp 15964 89
* 3746 1
+ 15966 112
= 15967 423
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 3904 15972
imp 15973 89
+ 15966 5
= 15975 423
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
imp 3964 15980
imp 15981 89
imp 15982 6658
imp 15974 15983
* 3824 1
+ 15985 17
= 15986 273
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
imp 3828 15991
imp 15992 89
= 7 3824
imp 15994 89
all 15995
imp 15996 89
+ 15985 5
= 15998 273
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 15997 16003
imp 16004 89
imp 16005 104
imp 15993 16006
all 16007
= 999 414
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
imp 998 16013
imp 16014 89
= 737 414
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 735 16020
imp 16021 89
imp 16022 104
imp 16015 16023
all 16024
all 16025
spec 1018 127 2572
spec 16026 307 16027
spec 16008 5 16028
spec 15984 1 16029
imp 3972 15982
* 930 1
+ 16032 5
= 16033 273
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 934 16038
imp 16039 89
imp 943 16040
all 16041
= 414 314
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 312 16047
imp 16048 89
= 751 414
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
imp 312 16054
imp 16055 89
imp 16049 16056
all 16057
all 16058
spec 1023 127 2572
spec 16059 112 16060
spec 16042 17 16061
spec 16031 5 16062
mp 272 16063 2572
mp 15965 16030 16064
spec 16031 1 16062
mp 1036 16066 2572
mp 15957 16065 16067
intro 16068
intro 16069
gen 16070
gen 16071
gen 16072
gen 16073
gen 16074
mp 1043 15949 16075
intro 16076
mp 312 2572 2572
intro 16078
intro 16079
mp 320 2572 16080
intro 16081
dne 16082
mp 312 2572 16083
mp 318 2572 2572
intro 16085
intro 16086
mp 320 2572 16087
intro 16088
dne 16089
spec 15960 1 2572
* 258 5
+ 16092 17
= 16093 1
subst 12329 127 314 2572 12468
= 16093 42
= 887 264
spec 66 308 2572
spec 16097 1 16098
refl 751
law 16100
subst 16096 750 313 16099 16101
subst 16094 314 127 16095 16102
mp 752 16091 16103
intro 16104
mp 15962 2572 16105
intro 16106
gen 16107
mp 317 16090 16108
intro 16109
dne 16110
mp 755 16084 16111
intro 16112
intro 16113
gen 16114
gen 16115
gen 16116
gen 16117
mp 1024 16077 16118
intro 16119
imp 985 89
all 16121
+ 980 17
= 981 16123
= 12444 15130
imp 16125 7275
spec 12452 17 12453
spec 16126 980 16127
+ 9645 127
= 16129 1
+ 8487 112
+ 9645 112
= 16131 16132
imp 713 6658
imp 121 16134
spec 214 5 2572
spec 16135 1 16136
= 422 345
imp 16138 89
all 16139
imp 16140 89
+ 1525 112
= 16142 423
+ 8487 127
= 16144 423
imp 16145 204
imp 16143 16146
imp 5414 16147
+ 425 127
= 16149 273
+ 10037 263
= 16151 273
imp 16152 204
imp 16150 16153
imp 5551 16154
all 16155
= 2606 556
imp 16157 89
all 16158
imp 16159 89
+ 592 263
= 16161 414
+ 9886 17
= 16163 414
imp 16164 204
imp 16162 16165
imp 16160 16166
all 16167
all 16168
+ 557 112
= 16170 584
* 556 1
+ 16172 17
= 16173 584
imp 16174 204
imp 16171 16175
imp 6444 16176
all 16177
all 16178
all 16179
= 981 286
= 984 286
imp 16182 204
imp 16181 16183
imp 979 16184
all 16185
all 16186
all 16187
all 16188
spec 993 263 2572
spec 16189 127 16190
spec 16180 17 16191
spec 16169 112 16192
spec 16156 1 16193
spec 16148 5 16194
mp 16141 16195 2572
mp 985 16196 2572
mp 982 16197 2572
mp 108 16137 16198
= 16129 423
= 16131 423
imp 16201 713
imp 16200 16202
imp 6061 16203
+ 425 263
= 16205 273
+ 10037 127
= 16207 273
imp 16208 204
imp 16206 16209
imp 6191 16210
all 16211
+ 592 423
= 16213 414
imp 16214 16165
imp 6350 16215
all 16216
all 16217
spec 16180 112 16191
spec 16218 17 16219
spec 16212 5 16220
spec 16204 1 16221
mp 979 16222 2572
mp 982 16223 2572
mp 985 16224 2572
mp 204 16199 16225
subst 6548 5 1 16226 6779
subst 4149 1 5 16227 4151
refl 16123
law 16229
subst 16133 5 1 16228 16230
= 1 16142
refl 984
law 16233
subst 16232 984 263 2572 16234
subst 4468 984 16123 16231 16235
subst 16130 263 16123 16236 2572
mp 16124 16128 16237
mp 5884 2572 16238
intro 16239
gen 16240
mp 16122 2572 16241
intro 16242
dne 16243
mp 37 2572 16244
intro 16245
gen 16246
mp 1002 2572 16247
intro 16248
dne 16249
intro 16250
mp 1010 2572 2572
intro 16252
intro 16253
mp 1012 2572 16254
intro 16255
dne 16256
mp 1010 16251 16257
intro 16258
mp 735 2572 2572
intro 16260
intro 16261
mp 1012 2572 16262
intro 16263
dne 16264
mp 735 16259 16265
intro 16266
mp 1013 16267 2572
intro 16268
mp 1003 2572 2572
intro 16270
intro 16271
mp 1005 2572 16272
intro 16273
dne 16274
mp 1003 16269 16275
intro 16276
mp 998 2572 2572
intro 16278
intro 16279
mp 1005 2572 16280
intro 16281
dne 16282
mp 998 16277 16283
intro 16284
mp 1006 16285 2572
intro 16286
intro 16287
gen 16288
gen 16289
gen 16290
gen 16291
mp 1019 16120 16292
intro 16293
s 16129
+ 16295 1
= 16296 16129
imp 16297 89
all 16298
imp 16299 89
spec 181 981 2572
+ 16142 1
= 16302 16129
imp 16303 89
all 16304
imp 16305 89
= 16296 16142
imp 16307 89
all 16308
imp 16309 89
+ 9648 263
s 16311
+ 16312 1
+ 9644 127
= 16313 16314
imp 16315 89
all 16316
imp 16317 89
+ 16314 1
= 16319 5
imp 16320 89
all 16321
imp 16322 89
= 16313 5
imp 16324 89
all 16325
imp 16326 89
imp 16323 16327
imp 16318 16328
* 274 127
+ 16330 423
s 16331
+ 16332 1
= 16333 17
imp 16334 89
all 16335
imp 16336 89
= 16333 5
imp 16338 89
all 16339
imp 16340 89
imp 108 16341
imp 16337 16342
all 16343
s 981
spec 125 16345 2572
spec 16344 984 16346
spec 16329 981 16347
+ 9645 345
+ 16349 1
= 16350 16142
imp 16351 89
all 16352
imp 16353 89
= 16296 16349
imp 16355 89
all 16356
imp 16357 89
+ 9648 424
= 16313 16359
imp 16360 89
all 16361
imp 16362 89
+ 16359 1
= 16364 5
imp 16365 89
all 16366
imp 16367 89
imp 16368 16327
imp 16363 16369
+ 980 384
spec 16344 16371 16346
spec 16370 984 16372
+ 9645 384
+ 16374 1
= 16375 16349
imp 16376 89
all 16377
imp 16378 89
= 16296 16374
imp 16380 89
all 16381
imp 16382 89
+ 9648 345
= 16313 16384
imp 16385 89
all 16386
imp 16387 89
+ 16384 1
= 16389 5
imp 16390 89
all 16391
imp 16392 89
imp 16393 16327
imp 16388 16394
+ 980 256
spec 16344 16396 16346
spec 16395 16371 16397
= 16345 16396
= 16295 1
imp 16400 16327
spec 110 16345 2572
spec 16401 16396 16402
= 1 16374
addS 980 112
law 16405
refl 16396
law 16407
subst 16404 16396 16345 16406 16408
mp 16399 16403 16409
mp 16383 16398 16410
+ 9645 1
= 16412 9645
imp 16413 89
all 16414
imp 16415 89
+ 9648 1
= 16417 9648
imp 16418 89
all 16419
imp 16420 89
+ 9648 5
= 16389 16422
imp 16423 89
all 16424
imp 16425 89
imp 5897 16426
imp 16421 16427
+ 16330 1
= 16429 16330
imp 16430 89
all 16431
imp 16432 89
+ 16330 17
+ 16434 1
+ 16330 5
= 16435 16436
imp 16437 89
all 16438
imp 16439 89
imp 108 16440
imp 16433 16441
all 16442
+ 14483 1
= 16444 112
imp 16445 89
all 16446
imp 16447 89
+ 14483 17
+ 16449 1
= 16450 135
imp 16451 89
all 16452
imp 16453 89
imp 108 16454
imp 16448 16455
all 16456
all 16457
spec 144 980 2572
spec 16458 980 16459
spec 16443 256 16460
spec 16428 384 16461
spec 92 980 2572
mp 16416 16462 16463
mp 979 16464 2572
mp 16379 16411 16465
mp 16358 16373 16466
+ 1525 1
= 16468 16142
imp 16469 89
all 16470
imp 16471 89
= 16350 1525
imp 16473 89
all 16474
imp 16475 89
= 16364 9644
imp 16477 89
all 16478
imp 16479 89
+ 9644 1
= 16481 5
imp 16482 89
all 16483
imp 16484 89
imp 16485 16368
imp 16480 16486
+ 16330 274
+ 16488 1
= 16489 17
imp 16490 89
all 16491
imp 16492 89
= 16489 5
imp 16494 89
all 16495
imp 16496 89
imp 108 16497
imp 16493 16498
all 16499
spec 125 16371 2572
spec 16500 983 16501
spec 16487 984 16502
* 345 168
+ 16504 1
= 16505 1525
imp 16506 89
all 16507
imp 16508 89
= 16350 16504
imp 16510 89
all 16511
imp 16512 89
* 424 256
= 16364 16514
imp 16515 89
all 16516
imp 16517 89
+ 16514 1
= 16519 5
imp 16520 89
all 16521
imp 16522 89
imp 16523 16368
imp 16518 16524
* 384 6
spec 16500 16526 16501
spec 16525 983 16527
= 16371 16526
= 16349 1
imp 16530 16368
spec 110 16371 2572
spec 16531 16526 16532
= 1 16504
mulS 384 5
law 16535
refl 16526
law 16537
subst 16534 16526 16371 16536 16538
mp 16529 16533 16539
mp 16513 16528 16540
= 16519 425
imp 16542 89
all 16543
imp 16544 89
imp 12978 16545
imp 13129 16546
= 275 274
imp 16548 89
all 16549
imp 16550 89
+ 8490 1
= 16552 592
imp 16553 89
all 16554
imp 16555 89
imp 108 16556
imp 16551 16557
all 16558
+ 4388 1
= 16560 148
imp 16561 89
all 16562
imp 16563 89
imp 108 16564
imp 5618 16565
all 16566
all 16567
spec 157 384 2572
spec 16568 384 16569
spec 16559 6 16570
spec 16547 1 16571
mp 13125 16572 13163
mp 186 16573 2572
mp 16509 16541 16574
mp 16476 16503 16575
= 984 984
spec 16470 17 2572
mp 16577 16578 16234
intro 16579
mp 16472 16576 16580
mp 16354 16467 16581
mp 16310 16348 16582
= 984 981
= 16142 1
imp 16585 16323
spec 110 984 2572
spec 16586 981 16587
= 1 16129
refl 981
law 16590
subst 16589 981 263 2572 16591
subst 16585 263 981 16592 2572
mp 16584 16588 16593
mp 16306 16583 16594
mp 16300 16301 16595
intro 16596
mp 186 16597 13340
intro 16598
dne 16599
intro 16600
intro 16601
intro 16602
gen 16603
gen 16604
gen 16605
gen 16606
gen 16607
gen 16608
mp 994 16294 16609
intro 16610
imp 4149 89
spec 209 5 4099
imp 721 713
spec 206 5 2572
spec 16614 1 16615
mp 200 16616 2572
mp 204 16613 16617
imp 6658 121
spec 110 5 2572
spec 16619 1 16620
subst 4149 1 5 2572 4151
mp 104 16621 16622
mp 108 2572 16623
intro 16624
mp 16612 16618 16625
intro 16626
gen 16627
gen 16628
mp 975 16611 16629
intro 16630
+ 5 313
= 16632 127
spec 5031 313 2572
* 5 258
+ 17 16635
= 16636 1
= 25 42
spec 15 5 2572
spec 16638 313 16639
subst 16637 314 127 16095 16640
mp 16633 16634 16641
intro 16642
mp 5033 2572 16643
intro 16644
gen 16645
mp 317 16090 16646
intro 16647
dne 16648
intro 16649
gen 16650
gen 16651
gen 16652
gen 16653
mp 972 16631 16654
intro 16655
* 6 263
s 16657
* 16658 1
* 3746 17
s 16660
= 16659 16661
imp 16662 89
all 16663
imp 16664 89
imp 6750 16665
all 16666
imp 16667 89
all 16668
imp 204 800
imp 678 16670
all 16671
* 6 423
s 16673
* 16674 1
* 3656 17
s 16676
= 16675 16677
imp 16678 89
all 16679
imp 16680 89
imp 855 16681
all 16682
imp 16683 89
all 16684
imp 16685 89
imp 16672 16686
imp 792 16687
spec 872 17 2572
spec 16688 5 16689
mp 910 16690 2572
mp 917 16691 2572
= 5 3905
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 3904 16697
imp 16698 89
imp 1109 15077
imp 1094 16700
all 16701
all 16702
imp 16703 89
imp 16699 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
s 16092
* 257 263
+ 16711 17
* 16710 16712
+ 263 16713
= 16714 265
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 262 16719
imp 16720 89
* 3824 112
s 16722
* 3823 273
+ 16724 127
* 16723 16725
+ 273 16726
= 16727 936
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 934 16732
imp 16733 89
imp 943 16734
imp 928 16735
all 16736
all 16737
imp 16738 89
imp 16721 16739
imp 16740 89
s 750
* 307 127
+ 16743 5
* 16742 16744
+ 127 16745
spec 16707 16746 2572
= 25 257
imp 16748 89
all 16749
imp 16750 89
imp 121 14329
spec 175 5 2572
spec 16752 307 16753
= 128 257
imp 16755 89
all 16756
imp 16757 89
imp 14877 121
imp 5311 16759
= 128 17
imp 16761 89
all 16762
imp 16763 89
imp 108 1047
imp 16764 16765
all 16766
spec 125 5 2572
spec 16767 112 16768
spec 16760 307 16769
mp 4680 16770 2572
+ 3614 1
= 16772 257
imp 16773 89
all 16774
imp 16775 89
= 128 3614
imp 16777 89
all 16778
imp 16779 89
* 51 263
= 2829 16781
imp 16782 89
all 16783
imp 16784 89
+ 16781 1
= 16786 5
imp 16787 89
all 16788
imp 16789 89
imp 16790 14877
imp 16785 16791
= 1295 17
imp 16793 89
all 16794
imp 16795 89
imp 108 14884
imp 16796 16797
all 16798
spec 125 112 2572
spec 16799 3591 16800
spec 16792 307 16801
= 112 3591
imp 7389 14877
spec 110 112 2572
spec 16804 3591 16805
= 1 3614
spec 56 112 2572
refl 3591
law 16809
subst 16807 3591 112 16808 16810
mp 16803 16806 16811
mp 16780 16802 16812
= 16786 980
imp 16814 89
all 16815
imp 16816 89
imp 14877 16817
imp 8352 16818
= 231 345
imp 16820 89
all 16821
imp 16822 89
+ 3629 1
= 16824 1525
imp 16825 89
all 16826
imp 16827 89
imp 108 16828
imp 16823 16829
all 16830
= 16824 148
imp 16832 89
all 16833
imp 16834 89
imp 108 16835
imp 910 16836
all 16837
all 16838
spec 157 51 2572
spec 16839 168 16840
spec 16831 112 16841
spec 16819 112 16842
mp 8348 16843 8361
spec 92 112 2572
mp 6613 16844 16845
mp 16776 16813 16846
mp 16758 16771 16847
mp 16751 16754 16848
mp 262 2572 16849
* 1 16744
+ 16851 127
* 16852 308
+ 16853 5
= 16746 16854
spec 16716 16852 2572
s 887
* 16857 16712
+ 263 16858
* 1 16712
+ 16860 263
* 16861 258
+ 16862 17
= 16859 16863
s 15966
* 3745 423
+ 16866 5
* 16865 16867
+ 423 16868
* 1 16867
+ 16870 423
* 16871 3746
+ 16872 5
= 16869 16873
all 16874
s 15985
* 3823 17
+ 16877 5
* 16876 16878
+ 17 16879
* 1 16878
+ 16881 17
* 16882 3824
+ 16883 5
= 16880 16884
all 16885
all 16886
spec 885 307 2572
spec 16887 127 16888
spec 16875 5 16889
spec 16864 1 16890
mp 16855 16856 16891
intro 16892
mp 16718 16850 16893
intro 16894
mp 16721 2572 16895
= 16032 16726
imp 16897 89
all 16898
imp 16899 89
* 3701 1
= 16901 5
imp 16902 89
all 16903
imp 16904 89
= 4244 3707
imp 16906 89
all 16907
imp 16908 89
imp 16909 89
imp 3705 16910
imp 16911 89
imp 16905 16912
imp 3714 16913
+ 16866 112
* 16661 16915
= 169 14665
imp 16917 89
all 16918
imp 16919 89
+ 14670 17
= 584 16921
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 16920 16926
imp 16927 89
* 14665 1
= 16929 5
imp 16930 89
all 16931
imp 16932 89
+ 584 5
= 16934 16921
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
imp 16920 16939
imp 16940 89
imp 16933 16941
imp 16928 16942
all 16943
= 169 15204
imp 16945 89
all 16946
imp 16947 89
+ 15209 17
= 286 16949
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 16948 16954
imp 16955 89
* 15204 1
= 16957 5
imp 16958 89
all 16959
imp 16960 89
+ 286 5
= 16962 16949
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
imp 16948 16967
imp 16968 89
imp 16961 16969
imp 16956 16970
all 16971
all 16972
= 1229 265
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
imp 262 16978
imp 16979 89
+ 1229 5
= 16981 265
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 262 16986
imp 16987 89
imp 891 16988
imp 16980 16989
all 16990
all 16991
all 16992
spec 905 423 2572
spec 16993 263 16994
spec 16973 5 16995
spec 16944 1 16996
spec 16914 16916 16997
mp 943 16998 2572
= 16032 16723
imp 17000 89
all 17001
imp 17002 89
* 424 273
s 17004
* 17005 127
s 17006
= 16901 17007
imp 17008 89
all 17009
imp 17010 89
* 17007 5
= 16901 17012
imp 17013 89
all 17014
imp 17015 89
imp 17011 17016
= 16929 17
imp 17018 89
all 17019
imp 17020 89
= 16929 69
imp 17022 89
all 17023
imp 17024 89
imp 17021 17025
all 17026
spec 698 16658 2572
spec 17027 16661 17028
spec 17017 16915 17029
* 6 273
s 17031
* 17032 1
= 17033 17007
imp 17034 89
all 17035
imp 17036 89
imp 2175 17037
spec 17038 5 2572
mp 928 17039 2572
mp 17003 17030 17040
mp 16900 16999 17041
intro 17042
intro 17043
gen 17044
gen 17045
mp 16738 16896 17046
intro 17047
mp 16741 16747 17048
intro 17049
mp 16709 2572 17050
intro 17051
gen 17052
mp 16669 16692 17053
intro 17054
dne 17055
intro 17056
intro 17057
intro 17058
gen 17059
gen 17060
gen 17061
gen 17062
mp 967 16656 17063
intro 17064
mp 262 2572 2572
intro 17066
intro 17067
mp 271 2572 17068
intro 17069
dne 17070
mp 262 2572 17071
mp 269 2572 2572
intro 17073
intro 17074
mp 271 2572 17075
intro 17076
dne 17077
+ 423 17
= 17079 3905
imp 17080 89
all 17081
imp 17082 89
= 15966 17
imp 17084 89
all 17085
+ 3829 127
= 285 17087
imp 17088 89
all 17089
imp 17090 89
* 8 3746
+ 17092 112
= 17079 17093
spec 17089 8 2572
* 18 3824
+ 17096 127
= 15130 17097
* 5 3746
+ 17099 112
subst 3653 423 17100 2572 12261
* 17 3824
+ 17102 127
+ 17103 1
= 17104 17097
* 3824 5
= 1 17106
refl 15966
law 17108
subst 17107 15966 17 2572 17109
subst 5908 17 15966 17110 5910
+ 17103 17106
= 17112 1
* 1 10306
+ 7415 112
+ 10307 17115
+ 5 17116
+ 10835 17117
+ 17114 17118
+ 1 17119
= 1 17097
= 17097 1
+ 10307 7415
+ 5 17123
+ 10835 17124
+ 17114 17125
+ 1 17126
+ 17127 112
+ 10327 7417
+ 17 17129
+ 8192 17130
+ 11543 17131
+ 5 17132
+ 17133 127
= 17134 1
+ 17126 112
+ 1 17136
+ 17132 127
+ 5 17138
= 17139 8
= 17138 1
+ 17125 112
+ 17114 17142
+ 17131 127
+ 11543 17144
+ 11543 1
= 17145 17146
= 17144 1
+ 17124 112
+ 10835 17149
+ 17130 127
+ 8192 17151
+ 8192 1
= 17152 17153
= 17151 1
+ 17123 112
+ 5 17156
+ 17129 127
+ 17 17158
= 17159 25
+ 17129 1
+ 7417 1
+ 10327 17162
= 17161 17163
+ 10464 5
+ 17165 1
+ 10464 8
= 17166 17167
all 17168
spec 23 10307 2572
spec 17169 7415 17170
spec 17164 112 17171
refl 17157
law 17173
subst 17160 17156 17116 17172 17174
+ 17130 1
+ 17 17161
= 17176 17177
+ 112 8
= 159 17179
all 17180
spec 23 5 2572
spec 17181 17123 17182
spec 17178 112 17183
subst 17155 17157 17117 17175 17184
refl 17150
law 17186
subst 17154 17149 17117 17185 17187
+ 17131 1
+ 8192 17176
= 17189 17190
+ 8194 5
+ 17192 1
+ 8194 8
= 17193 17194
all 17195
spec 23 10835 2572
spec 17196 17124 17197
spec 17191 112 17198
subst 17148 17150 17118 17188 17199
refl 17143
law 17201
subst 17147 17142 17118 17200 17202
+ 17132 1
+ 11543 17189
= 17204 17205
+ 11550 5
+ 17207 1
+ 11550 8
= 17208 17209
all 17210
spec 23 17114 2572
spec 17211 17125 17212
spec 17206 112 17213
subst 17141 17143 17119 17203 17214
refl 17137
law 17216
subst 17140 17136 17119 17215 17217
+ 17133 1
+ 5 17204
= 17219 17220
spec 23 1 2572
spec 22 17126 17222
spec 17221 112 17223
subst 17135 17137 17120 17218 17224
= 17097 12444
= 17096 1
+ 10306 263
+ 51 17228
* 13 17229
+ 5 17
+ 10298 423
+ 51 17232
* 17231 17233
= 17234 1
+ 17114 10835
+ 1 17236
+ 17237 17124
+ 11543 8192
+ 5 17239
+ 17240 17130
= 17241 1
+ 17236 17124
+ 1 17243
+ 17239 17130
+ 5 17245
= 17246 8
+ 17239 1
+ 11543 17153
= 17248 17249
spec 17211 10835 17212
spec 17250 17124 17251
refl 17244
law 17253
subst 17247 17243 17126 17252 17254
+ 17240 1
+ 5 17248
= 17256 17257
spec 22 17236 17222
spec 17258 17124 17259
subst 17242 17244 17127 17255 17260
* 1 17229
* 5 17229
+ 17262 17263
* 5 17233
* 17 17233
+ 17265 17266
= 17267 1
+ 17237 17263
+ 17240 17266
= 17270 17256
= 17266 1
* 5 17228
+ 7229 17273
* 17 51
* 17 17232
+ 17275 17276
= 17277 1
+ 5 17273
+ 17 17276
= 17280 25
+ 10298 1
* 17 17282
+ 10327 70
= 17283 17284
spec 11491 10306 11492
spec 17285 263 17286
refl 17279
law 17288
subst 17281 17273 17123 17287 17289
+ 1 17276
= 17277 17291
spec 53 5 2572
refl 17274
law 17294
subst 17292 7229 5 17293 17295
subst 17278 17279 17124 17290 17296
* 17 231
+ 17275 70
= 17298 17299
spec 11491 51 11492
spec 17300 17228 17301
subst 17272 17274 17124 17297 17302
refl 17269
law 17304
subst 17271 17263 17124 17303 17305
+ 1 17266
= 17267 17307
= 17265 1
* 1 17228
+ 52 17310
* 5 17232
+ 7229 17312
= 17313 1
+ 1 17310
+ 5 17312
= 17316 8
* 5 17282
+ 11543 59
= 17318 17319
spec 74 1 2572
spec 73 10306 17321
spec 17320 263 17322
refl 17315
law 17324
subst 17317 17310 17236 17323 17325
+ 1 17312
= 17313 17327
refl 17311
law 17329
subst 17328 52 1 7232 17330
subst 17314 17315 17237 17326 17331
* 5 231
+ 7229 59
= 17333 17334
spec 73 51 17321
spec 17335 17228 17336
subst 17309 17311 17237 17332 17337
refl 17264
law 17339
subst 17308 17262 17237 17338 17340
subst 17268 17269 17238 17306 17341
* 17231 1
+ 59 70
= 17343 17344
spec 80 1 2572
spec 79 5 17346
spec 17345 17229 17347
subst 17235 17264 17238 17342 17348
subst 17235 17238 17127 17261 17349
* 13 3746
* 17231 3824
= 17352 17343
= 3824 1
+ 17228 51
+ 17232 51
= 17356 1
+ 10306 9445
+ 10298 231
+ 51 17282
= 17359 17360
+ 10329 8
+ 10329 1
+ 5 17363
= 17362 17364
all 17365
spec 34 10306 2572
spec 17366 51 17367
spec 17361 263 17368
+ 10306 9474
+ 10298 9340
= 17371 17282
refl 17370
law 17373
subst 17372 9474 9445 9477 17374
+ 17232 1
+ 10298 1295
= 17376 17377
+ 10329 5
+ 17379 1
= 17380 17362
all 17381
spec 23 10306 2572
spec 17382 263 17383
spec 17378 51 17384
subst 17357 17370 17358 17375 17385
subst 17357 17358 17229 17369 17386
s 17228
= 1 17356
+ 17228 0
s 17390
+ 17232 0
s 17392
= 17393 193
add0 17228
law 17395
refl 17391
law 17397
subst 17394 17390 17228 17396 17398
addS 17228 0
law 17400
subst 17357 17391 17388 17399 17401
refl 17355
law 17403
subst 17389 17355 17388 17402 17404
= 3824 193
= 3823 1
+ 51 127
* 17408 263
* 9445 423
= 17410 1
+ 263 10306
spec 9475 10306 9476
+ 16781 10306
* 51 423
+ 17415 10298
+ 1 10298
= 17416 17417
spec 56 263 2572
refl 17414
law 17420
subst 17418 16781 263 17419 17421
= 11498 11500
spec 9732 127 9733
spec 17423 263 17424
subst 17411 17414 17412 17422 17425
subst 17411 17412 17228 17413 17426
= 3823 7408
= 345 1
+ 127 51
spec 11952 51 11953
= 1 9474
= 9474 1
s 7056
= 9481 193
add0 127
law 17436
refl 17434
law 17438
subst 17435 7056 127 17437 17439
addS 127 0
law 17441
subst 17433 17434 384 17440 17442
refl 17430
law 17444
subst 17432 17430 384 17443 17445
subst 17429 17430 17408 17431 17446
refl 3745
law 17448
subst 17428 384 17408 17447 17449
subst 17407 17409 17228 17427 17450
refl 3746
law 17452
subst 17406 3745 17228 17451 17453
subst 17354 17388 17355 17405 17454
subst 17354 17355 17229 17387 17455
refl 17351
law 17457
subst 17353 3746 17229 17456 17458
= 17096 3829
spec 16638 1 16639
refl 17092
law 17462
subst 17460 8 13 17461 17463
subst 17227 17351 17230 17459 17464
subst 17227 17230 17127 17350 17465
refl 17093
law 17467
subst 17226 17092 17127 17466 17468
subst 17122 17128 17120 17225 17469
subst 17121 17093 17120 17470 17468
+ 17117 17237
+ 7417 127
+ 10327 17473
+ 17 17474
+ 17475 17240
= 17476 1
+ 10835 17116
+ 17114 17478
+ 1 17479
+ 5 17480
+ 8192 17474
+ 11543 17482
+ 5 17483
+ 17 17484
= 17485 1
+ 5 17479
+ 1 17487
+ 17 17483
+ 5 17489
= 17490 8
= 17489 1
+ 5 17478
+ 17114 17493
+ 17 17482
+ 11543 17495
= 17496 17146
+ 17 17153
+ 8192 25
= 17498 17499
+ 5 113
= 17179 17501
all 17502
spec 34 5 2572
spec 17503 10835 17504
spec 17500 17116 17505
refl 17494
law 17507
subst 17497 17493 17118 17506 17508
+ 17 17146
+ 11543 25
= 17510 17511
spec 17503 17114 17504
spec 17512 17478 17513
subst 17492 17494 17119 17509 17514
refl 17488
law 17516
subst 17491 17487 17119 17515 17517
spec 17503 1 17504
spec 32 17479 17519
subst 17486 17488 17120 17518 17520
+ 17116 17237
+ 5 17522
+ 17474 17240
+ 17 17524
= 17525 25
= 17524 1
+ 10835 17115
+ 17114 17528
+ 1 17529
+ 10307 17530
+ 8192 17473
+ 11543 17532
+ 5 17533
+ 10327 17534
= 17535 1
+ 10307 17529
+ 1 17537
+ 10327 17533
+ 5 17539
= 17540 8
= 17539 1
+ 10307 17528
+ 17114 17543
+ 10327 17532
+ 11543 17545
= 17546 17146
+ 10327 17153
+ 10327 1
+ 8192 17549
= 17548 17550
+ 10464 1
+ 5 17552
= 17167 17553
all 17554
spec 34 10307 2572
spec 17555 10835 17556
spec 17551 17115 17557
refl 17544
law 17559
subst 17547 17543 17478 17558 17560
+ 10327 17146
+ 11543 17549
= 17562 17563
spec 17555 17114 17556
spec 17564 17528 17565
subst 17542 17544 17479 17561 17566
refl 17538
law 17568
subst 17541 17537 17479 17567 17569
+ 10327 8
+ 5 17549
= 17571 17572
spec 17555 1 17556
spec 17573 17529 17574
subst 17536 17538 17480 17570 17575
+ 17115 17237
+ 10307 17577
+ 17473 17240
+ 10327 17579
= 17580 17549
= 17579 1
+ 10835 112
+ 17114 17583
+ 1 17584
+ 7415 17585
+ 8192 127
+ 11543 17587
+ 5 17588
+ 7417 17589
= 17590 1
+ 7415 17584
+ 1 17592
+ 7417 17588
+ 5 17594
= 17595 8
= 17594 1
+ 7415 17583
+ 17114 17598
+ 7417 17587
+ 11543 17600
= 17601 17146
+ 7417 17153
+ 8192 17162
= 17603 17604
+ 9761 8
+ 5 9777
= 17606 17607
all 17608
spec 34 7415 2572
spec 17609 10835 17610
spec 17605 112 17611
refl 17599
law 17613
subst 17602 17598 17528 17612 17614
+ 7417 17146
+ 11543 17162
= 17616 17617
spec 17609 17114 17610
spec 17618 17583 17619
subst 17597 17599 17529 17615 17620
refl 17593
law 17622
subst 17596 17592 17529 17621 17623
+ 7417 8
+ 5 17162
= 17625 17626
spec 17609 1 17610
spec 17627 17584 17628
subst 17591 17593 17530 17624 17629
+ 112 17237
+ 7415 17631
+ 127 17240
+ 7417 17633
= 17634 17162
= 17633 1
+ 112 17236
+ 1 17637
+ 127 17239
+ 5 17639
= 17640 8
= 17639 1
+ 112 10835
+ 17114 17643
+ 127 8192
+ 11543 17645
= 17646 17146
= 128 12444
spec 15 112 2572
spec 17648 10835 17649
refl 17644
law 17651
subst 17647 17643 17583 17650 17652
+ 127 17146
+ 11543 128
= 17654 17655
+ 263 8
+ 5 2829
= 17657 17658
all 17659
spec 34 112 2572
spec 17660 17114 17661
spec 17656 10835 17662
subst 17642 17644 17584 17653 17663
refl 17638
law 17665
subst 17641 17637 17584 17664 17666
+ 5 128
= 9805 17668
spec 17660 1 17661
spec 17669 17236 17670
subst 17636 17638 17585 17667 17671
refl 17632
law 17673
subst 17635 17631 17585 17672 17674
+ 17473 1
+ 7417 128
= 17676 17677
+ 9761 5
+ 17679 1
= 17680 17606
all 17681
spec 23 7415 2572
spec 17682 112 17683
spec 17678 17237 17684
subst 17582 17632 17586 17675 17685
subst 17582 17586 17530 17630 17686
refl 17578
law 17688
subst 17581 17577 17530 17687 17689
+ 17474 1
+ 10327 17676
= 17691 17692
spec 17169 17115 17170
spec 17693 17237 17694
subst 17527 17578 17531 17690 17695
subst 17527 17531 17480 17576 17696
refl 17523
law 17698
subst 17526 17522 17480 17697 17699
+ 17475 1
+ 17 17691
= 17701 17702
spec 17181 17116 17182
spec 17703 17237 17704
subst 17477 17523 17481 17700 17705
subst 17477 17481 17120 17521 17706
+ 17117 15966
+ 17475 17106
= 17709 17701
= 17106 1
* 17229 1
* 17233 5
= 17713 1
* 17228 1
+ 55 17715
* 17232 5
+ 237 17717
= 17718 1
+ 1 17715
+ 5 17717
= 17721 8
= 17717 1
* 10306 1
+ 17724 10843
* 10298 5
+ 17726 8200
= 17727 1
+ 17114 10843
+ 11543 8200
= 17730 17146
refl 17729
law 17732
subst 17731 10843 10835 10848 17733
= 17727 11507
= 17726 1
* 127 10835
* 263 8192
= 17738 1
* 10884 263
* 7415 1
* 5 10843
= 17741 17742
spec 85 127 10840
spec 17743 263 17744
* 10806 263
* 7428 423
= 17747 7408
= 10843 10835
spec 66 127 2572
spec 17749 1 17750
refl 17746
law 17752
subst 17748 10806 10884 17751 17753
= 1 17747
spec 11222 1 11223
spec 10790 263 17756
subst 17755 17746 17737 17757 17753
subst 17739 17746 17740 17754 17758
subst 17739 17740 17114 17745 17759
* 127 10843
* 263 8200
= 17762 10843
refl 17761
law 17764
subst 17763 10843 10835 10848 17765
spec 11717 1 11718
subst 17736 17761 17737 17766 17767
subst 17736 17737 17114 17760 17768
refl 17725
law 17770
subst 17735 17724 17114 17769 17771
subst 17728 17729 17236 17734 17772
* 17232 1
+ 11715 7381
= 17774 17775
* 17379 1
+ 11741 59
= 17777 17778
all 17779
spec 80 10306 2572
spec 17780 263 17781
spec 17776 1 17782
subst 17723 17725 17236 17773 17783
refl 17720
law 17785
subst 17722 17715 17236 17784 17786
+ 1 17717
= 17718 17788
refl 17716
law 17790
subst 17789 55 1 11509 17791
subst 17719 17720 17237 17787 17792
* 17233 1
+ 55 17774
= 17794 17795
spec 9732 17228 9733
spec 17796 1 17797
subst 17714 17716 17237 17793 17798
= 17106 64
subst 17800 3746 17229 17456 17109
subst 17711 17712 17237 17799 17801
refl 17708
law 17803
subst 17710 15966 17237 17802 17804
+ 1 17106
= 17112 17806
= 17103 1
= 17103 12444
= 17102 1
= 17102 70
refl 17099
law 17812
subst 17811 3746 17229 17456 17813
subst 17810 17263 17124 17303 17814
refl 17100
law 17816
subst 17809 17099 17124 17815 17817
subst 17808 17149 17117 17185 17818
+ 17100 15966
refl 17820
law 17821
subst 17807 17100 17117 17819 17822
subst 17113 17708 17472 17805 17823
subst 17113 17472 17120 17707 17824
subst 17113 17120 17093 17471 17825
subst 17105 15966 17 17111 17826
subst 17098 17100 423 17101 17827
mp 17094 17095 17828
intro 17829
mp 17091 2572 17830
intro 17831
gen 17832
mp 17086 2572 17833
intro 17834
dne 17835
mp 17083 2572 17836
intro 17837
gen 17838
mp 268 17078 17839
intro 17840
dne 17841
mp 896 17072 17842
intro 17843
intro 17844
intro 17845
gen 17846
gen 17847
gen 17848
gen 17849
gen 17850
mp 906 17065 17851
intro 17852
+ 12146 17
* 1077 17854
+ 112 17855
= 17856 1
* 1 7400
* 112 112
* 17 17859
* 1 17860
+ 17 7400
+ 5 17862
+ 17861 17863
+ 17858 17864
+ 10294 17865
+ 64 17866
* 5 17854
+ 17868 112
* 17869 384
+ 17870 17
= 1 17871
= 17871 1
+ 17861 17862
+ 17858 17874
+ 10294 17875
+ 64 17876
+ 17877 5
* 112 127
* 5 17879
* 127 127
* 112 17881
* 5 17882
+ 112 17879
+ 17883 17884
+ 17880 17885
+ 10340 17886
+ 7398 17887
+ 17888 17
= 17889 1
+ 17876 5
+ 64 17891
+ 17887 17
+ 7398 17893
= 17894 11059
= 17893 1
+ 17875 5
+ 10294 17897
+ 17886 17
+ 10340 17899
= 17900 10369
= 17899 1
+ 17874 5
+ 17858 17903
+ 17885 17
+ 17880 17905
+ 17880 1
= 17906 17907
= 17905 1
+ 17862 5
+ 17861 17910
+ 17884 17
+ 17883 17912
+ 17883 1
= 17913 17914
= 17912 1
+ 5 7400
+ 17 17917
+ 112 25
+ 17 113
= 17919 17920
all 17669
spec 34 17 2572
spec 17922 5 17923
spec 17921 7400 17924
+ 17 11037
+ 17879 17
+ 112 17927
= 17928 113
+ 17879 1
+ 1 17879
= 17930 17931
spec 15 7400 2572
spec 17932 5 17933
refl 17926
law 17935
subst 17929 11037 17917 17934 17936
+ 17884 1
+ 112 17930
= 17938 17939
spec 9807 7400 9808
spec 17940 5 17941
subst 17916 17926 17918 17937 17942
subst 17916 17918 17863 17925 17943
refl 17911
law 17945
subst 17915 17910 17863 17944 17946
+ 17885 1
+ 17883 17938
= 17948 17949
* 263 263
* 127 17951
* 17 17952
+ 17953 5
+ 17954 1
+ 17953 8
= 17955 17956
all 17957
spec 23 17861 2572
spec 17958 17862 17959
spec 17950 5 17960
subst 17909 17911 17864 17947 17961
refl 17904
law 17963
subst 17908 17903 17864 17962 17964
+ 17886 1
+ 17880 17948
= 17966 17967
* 17 10306
+ 17969 5
+ 17970 1
+ 17969 8
= 17971 17972
all 17973
spec 23 17858 2572
spec 17974 17874 17975
spec 17968 5 17976
subst 17902 17904 17865 17965 17977
refl 17898
law 17979
subst 17901 17897 17865 17978 17980
+ 17887 1
+ 10340 17966
= 17982 17983
spec 10745 17875 10746
spec 17984 5 17985
subst 17896 17898 17866 17981 17986
refl 17892
law 17988
subst 17895 17891 17866 17987 17989
+ 17888 1
+ 7398 17982
= 17991 17992
spec 11972 17876 11973
spec 17993 5 17994
subst 17890 17892 17867 17990 17995
= 17871 42
= 17870 1
+ 17858 17
+ 64 17999
+ 51 112
* 18000 18001
+ 17880 112
+ 7398 18003
* 18004 17408
= 18005 1
+ 64 10294
+ 18007 17875
+ 7398 10340
+ 18009 1
+ 7398 10369
= 18010 18011
spec 11972 10294 11973
spec 18012 17875 18013
* 64 18001
* 17999 18001
+ 18015 18016
* 7398 17408
* 18003 17408
+ 18018 18019
= 18020 1
+ 18007 18016
+ 18009 18019
= 18023 18010
= 18019 1
+ 17858 17861
+ 18026 17862
+ 17880 17883
+ 18028 1
+ 17880 17914
= 18029 18030
spec 17974 17861 17975
spec 18031 17862 18032
* 17858 18001
* 17 18001
+ 18034 18035
* 17880 17408
* 112 17408
+ 18037 18038
= 18039 1
+ 18026 18035
+ 18028 18038
= 18042 18029
= 18038 1
+ 17275 7400
* 112 51
+ 18046 17879
= 18047 17931
spec 53 17 2572
refl 18045
law 18050
subst 18048 17275 17 18049 18051
* 112 231
+ 18046 687
= 18053 18054
* 127 8
* 127 5
+ 18057 10806
= 18056 18058
all 18059
spec 74 17 2572
spec 18060 51 18061
spec 18055 112 18062
subst 18044 18045 17862 18052 18063
refl 18041
law 18065
subst 18043 18035 17862 18064 18066
+ 1 18038
= 18039 18068
= 18037 1
* 17858 51
* 17858 112
+ 18071 18072
* 17880 51
* 17880 127
+ 18074 18075
= 18076 1
+ 17858 18072
+ 17880 18075
= 18079 17907
= 18075 1
* 7400 112
* 1 18082
* 17879 127
* 5 18084
= 18085 59
* 17879 1
* 112 10806
= 18087 18088
* 18057 1
* 127 59
= 18090 18091
all 18092
spec 86 17 2572
spec 18093 112 18094
spec 18089 112 18095
refl 18083
law 18097
subst 18086 18082 17860 18096 18098
* 17880 1
* 5 18087
= 18100 18101
spec 85 7400 10840
spec 18102 112 18103
subst 18081 18083 17861 18099 18104
refl 18078
law 18106
subst 18080 18072 17861 18105 18107
+ 1 18075
= 18076 18109
spec 53 17858 2572
refl 18073
law 18112
subst 18110 18071 17858 18111 18113
subst 18077 18078 18026 18108 18114
* 17880 231
+ 18074 18100
= 18116 18117
* 17969 8
* 17969 5
* 17969 1
+ 18120 18121
= 18119 18122
all 18123
spec 74 17858 2572
spec 18124 51 18125
spec 18118 112 18126
subst 18070 18073 18026 18115 18127
refl 18036
law 18129
subst 18069 18034 18026 18128 18130
subst 18040 18041 18027 18067 18131
* 18003 1
+ 18100 687
= 18133 18134
* 17970 1
+ 18121 59
= 18136 18137
all 18138
spec 80 17858 2572
spec 18139 17 18140
spec 18135 18001 18141
subst 18025 18036 18027 18132 18142
subst 18025 18027 17875 18033 18143
refl 18022
law 18145
subst 18024 18016 17875 18144 18146
+ 1 18019
= 18020 18148
= 18018 1
* 64 51
+ 18151 10984
* 7398 51
+ 18153 10987
= 18154 1
+ 64 10984
+ 7398 10987
= 18157 11059
refl 18156
law 18159
subst 18158 10984 10294 11029 18160
+ 1 10987
= 18154 18162
spec 53 64 2572
refl 18152
law 18165
subst 18163 18151 64 18164 18166
subst 18155 18156 18007 18161 18167
* 7398 231
+ 18153 11025
= 18169 18170
spec 11932 51 11933
spec 18171 112 18172
subst 18150 18152 18007 18168 18173
refl 18017
law 18175
subst 18149 18015 18007 18174 18176
subst 18021 18022 18008 18147 18177
* 18004 1
+ 11025 18133
= 18179 18180
spec 11041 17999 11042
spec 18181 18001 18182
subst 18006 18017 18008 18178 18183
subst 18006 18008 17877 18014 18184
* 18000 256
* 18004 384
= 18187 18179
= 384 1
+ 112 51
spec 17648 51 17649
= 1 17430
= 17430 1
s 6987
= 17434 193
add0 112
law 18196
refl 18194
law 18198
subst 18195 6987 112 18197 18199
addS 112 0
law 18201
subst 18193 18194 256 18200 18202
refl 18190
law 18204
subst 18192 18190 256 18203 18205
subst 18189 18190 18001 18191 18206
refl 18186
law 18208
subst 18188 256 18001 18207 18209
* 1 384
= 17870 18211
= 17869 1
+ 64 17858
+ 18214 17
+ 7398 17880
+ 18216 1
+ 7398 17907
= 18217 18218
spec 11972 17858 11973
spec 18219 17 18220
= 17869 15130
= 17868 1
* 1 17917
* 5 25
+ 7398 59
= 18225 18226
spec 73 5 17321
spec 18227 7400 18228
= 17868 59
= 17854 1
= 17854 42
= 10806 10884
spec 66 112 2572
spec 18233 17 18234
refl 875
law 18236
subst 18232 781 7400 18235 18237
subst 18231 11037 17917 17934 18238
refl 878
law 18240
subst 18230 875 17917 18239 18241
subst 18223 18224 18214 18229 18242
refl 879
law 18244
subst 18222 878 18214 18243 18245
subst 18213 18215 18000 18221 18246
refl 880
law 18248
subst 18212 879 18000 18247 18249
subst 17998 18186 18002 18210 18250
subst 17998 18002 17877 18185 18251
refl 881
law 18253
subst 17997 880 17877 18252 18254
subst 17873 17878 17867 17996 18255
subst 17872 881 17867 18256 18254
+ 17861 17917
+ 17858 18258
+ 10294 18259
+ 64 18260
+ 17 18261
+ 17 17879
+ 17883 18263
+ 17880 18264
+ 10340 18265
+ 7398 18266
+ 112 18267
= 18268 1
+ 17 18260
+ 64 18270
+ 112 18266
+ 7398 18272
= 18273 11059
= 18272 1
+ 17 18259
+ 10294 18276
+ 112 18265
+ 10340 18278
= 18279 10369
= 18278 1
+ 17 18258
+ 17858 18282
+ 112 18264
+ 17880 18284
= 18285 17907
= 18284 1
+ 17861 17918
+ 112 18263
+ 17883 18289
= 18290 17914
refl 18288
law 18292
subst 18291 17918 17863 17925 18293
+ 112 17914
+ 17883 113
= 18295 18296
spec 17922 17861 17923
spec 18297 17917 18298
subst 18287 18288 17864 18294 18299
refl 18283
law 18301
subst 18286 18282 17864 18300 18302
+ 112 17907
+ 17880 113
= 18304 18305
spec 17922 17858 17923
spec 18306 18258 18307
subst 18281 18283 17865 18303 18308
refl 18277
law 18310
subst 18280 18276 17865 18309 18311
+ 112 10369
+ 10340 113
= 18313 18314
spec 17922 10294 17923
spec 18315 18259 18316
subst 18275 18277 17866 18312 18317
refl 18271
law 18319
subst 18274 18270 17866 18318 18320
+ 112 11059
+ 7398 113
= 18322 18323
spec 17922 64 17923
spec 18324 18260 18325
subst 18269 18271 17867 18321 18326
= 17856 113
= 17855 1
+ 1 7432
+ 51 18330
* 18331 17917
+ 5 10304
+ 51 18333
* 18334 18263
= 18335 1
+ 10294 18026
+ 64 18337
+ 17917 18338
+ 10340 18028
+ 7398 18340
+ 18263 18341
= 18342 1
+ 17861 7400
+ 17858 18344
+ 10294 18345
+ 64 18346
+ 5 18347
+ 17883 17879
+ 17880 18349
+ 10340 18350
+ 7398 18351
+ 17 18352
= 18353 1
+ 5 18346
+ 64 18355
+ 17 18351
+ 7398 18357
= 18358 11059
= 18357 1
+ 5 18345
+ 10294 18361
+ 17 18350
+ 10340 18363
= 18364 10369
= 18363 1
+ 5 18344
+ 17858 18367
+ 17 18349
+ 17880 18369
= 18370 17907
+ 17 17914
+ 17883 25
= 18372 18373
spec 17503 17861 17504
spec 18374 7400 18375
refl 18368
law 18377
subst 18371 18367 18258 18376 18378
+ 17 17907
+ 17880 25
= 18380 18381
spec 17503 17858 17504
spec 18382 18344 18383
subst 18366 18368 18259 18379 18384
refl 18362
law 18386
subst 18365 18361 18259 18385 18387
+ 17 10369
+ 10340 25
= 18389 18390
spec 17503 10294 17504
spec 18391 18345 18392
subst 18360 18362 18260 18388 18393
refl 18356
law 18395
subst 18359 18355 18260 18394 18396
+ 17 11059
+ 7398 25
= 18398 18399
spec 17503 64 17504
spec 18400 18346 18401
subst 18354 18356 18261 18397 18402
+ 7400 18338
+ 5 18404
+ 17879 18341
+ 17 18406
= 18407 25
= 18406 1
+ 7400 18337
+ 64 18410
+ 17879 18340
+ 7398 18412
= 18413 11059
= 18412 1
+ 7400 18026
+ 10294 18416
+ 17879 18028
+ 10340 18418
= 18419 10369
= 18418 1
+ 7400 17861
+ 17858 18422
+ 17879 17883
+ 17880 18424
= 18425 17907
spec 17932 17861 17933
refl 18423
law 18428
subst 18426 18422 18344 18427 18429
+ 17879 17907
+ 17880 17930
= 18431 18432
+ 10306 8
+ 10306 1
+ 5 18435
= 18434 18436
all 18437
spec 34 7400 2572
spec 18438 17858 18439
spec 18433 17861 18440
subst 18421 18423 18345 18430 18441
refl 18417
law 18443
subst 18420 18416 18345 18442 18444
+ 17879 10369
+ 10340 17930
= 18446 18447
spec 18438 10294 18439
spec 18448 18026 18449
subst 18415 18417 18346 18445 18450
refl 18411
law 18452
subst 18414 18410 18346 18451 18453
+ 17879 11059
+ 7398 17930
= 18455 18456
spec 18438 64 18439
spec 18457 18337 18458
subst 18409 18411 18347 18454 18459
refl 18405
law 18461
subst 18408 18404 18347 18460 18462
+ 18263 1
+ 17 17930
= 18464 18465
spec 17181 7400 17182
spec 18466 18338 18467
subst 18343 18405 18348 18463 18468
subst 18343 18348 18261 18403 18469
* 51 17917
* 18330 17917
+ 18471 18472
* 51 18263
* 18333 18263
+ 18474 18475
= 18476 1
+ 17917 18472
+ 18263 18475
= 18479 18464
= 18475 1
+ 10294 17861
+ 18214 18482
+ 10340 17883
+ 18216 18484
= 18485 1
+ 17858 18482
+ 64 18487
+ 17880 18484
+ 7398 18489
= 18490 11059
+ 17880 10369
+ 10340 17907
= 18492 18493
+ 17969 1
+ 5 18495
= 17972 18496
all 18497
spec 34 17858 2572
spec 18498 10294 18499
spec 18494 17861 18500
refl 18488
law 18502
subst 18491 18487 18337 18501 18503
spec 18219 18482 18220
subst 18486 18488 18338 18504 18505
* 7432 17917
+ 18224 18507
* 5 18263
* 10304 18263
+ 18509 18510
= 18511 1
+ 18214 18507
+ 18216 18510
= 18514 18217
= 18510 1
* 7432 5
* 7432 7400
+ 18517 18518
* 10304 17
* 10304 17879
+ 18520 18521
= 18522 1
+ 10294 18518
+ 10340 18521
= 18525 10369
= 18521 1
* 112 7400
* 1 18528
* 127 17879
* 5 18530
= 18531 59
= 18530 1
* 781 112
* 12146 127
= 18535 10884
refl 18534
law 18537
subst 18536 781 7400 18235 18538
= 1 18535
* 12146 1
* 127 687
= 18541 18542
spec 10791 17 10792
spec 18543 112 18544
subst 18540 18534 18528 18545 18538
subst 18533 18534 18082 18539 18546
subst 18533 18082 17860 18096 18547
refl 18529
law 18549
subst 18532 18528 17860 18548 18550
* 10304 1
* 5 10806
= 18552 18553
spec 85 112 10840
spec 18554 7400 18555
subst 18527 18529 17861 18551 18556
refl 18524
law 18558
subst 18526 18518 17861 18557 18559
+ 1 18521
= 18522 18561
= 18520 1
* 1 148
* 5 146
= 18565 59
spec 18233 5 18234
refl 18564
law 18568
subst 18566 148 10293 18567 18569
spec 18554 5 18555
subst 18563 18564 10294 18570 18571
refl 18519
law 18573
subst 18562 18517 10294 18572 18574
subst 18523 18524 18482 18560 18575
* 10304 25
+ 18520 18552
= 18577 18578
* 7393 8
* 7393 5
* 7393 1
+ 18581 18582
= 18580 18583
all 18584
spec 74 7432 2572
spec 18585 5 18586
spec 18579 7400 18587
subst 18516 18519 18482 18576 18588
refl 18513
law 18590
subst 18515 18507 18482 18589 18591
+ 1 18510
= 18511 18593
refl 18508
law 18595
subst 18594 18224 18214 18229 18596
subst 18512 18513 18483 18592 18597
* 18333 1
+ 59 18552
= 18599 18600
spec 79 7432 17346
spec 18601 17917 18602
subst 18481 18508 18483 18598 18603
subst 18481 18483 18338 18506 18604
refl 18478
law 18606
subst 18480 18472 18338 18605 18607
+ 1 18475
= 18476 18609
= 18474 1
* 51 7400
+ 237 18612
* 51 17879
+ 3629 18614
= 18615 1
+ 5 18612
+ 17 18614
= 18618 25
spec 56 7400 2572
refl 18617
law 18621
subst 18619 18612 7400 18620 18622
+ 1 18614
= 18615 18624
refl 18613
law 18626
subst 18625 237 5 11128 18627
subst 18616 18617 17917 18623 18628
* 51 25
+ 3629 55
= 18630 18631
spec 10961 5 10962
spec 18632 7400 18633
subst 18611 18613 17917 18629 18634
refl 18473
law 18636
subst 18610 18471 17917 18635 18637
subst 18477 18478 18339 18608 18638
* 18334 1
+ 55 18599
= 18640 18641
spec 9732 18330 9733
spec 18642 17917 18643
subst 18336 18473 18339 18639 18644
subst 18336 18339 18261 18470 18645
* 18331 875
* 18334 17854
= 18648 18640
refl 18647
law 18650
subst 18649 875 17917 18239 18651
* 1 17854
= 17855 18653
= 1077 1
+ 18330 51
+ 18333 51
= 18657 1
+ 51 7432
+ 1 18659
+ 5 231
= 18661 9372
spec 34 1 2572
spec 33 51 18663
spec 18662 7432 18664
+ 7432 51
+ 1 18666
+ 10304 51
+ 5 18668
= 18669 8
+ 10304 1
+ 1 10304
= 18671 18672
spec 15 7432 2572
spec 18673 51 18674
refl 18667
law 18676
subst 18670 18666 18659 18675 18677
+ 18333 1
+ 5 18671
= 18679 18680
spec 22 7432 17222
spec 18681 51 18682
subst 18658 18667 18660 18678 18683
subst 18658 18660 18331 18665 18684
s 18330
= 1 18657
+ 18330 0
s 18688
+ 18333 0
s 18690
= 18691 193
add0 18330
law 18693
refl 18689
law 18695
subst 18692 18688 18330 18694 18696
addS 18330 0
law 18698
subst 18658 18689 18686 18697 18699
refl 18656
law 18701
subst 18687 18656 18686 18700 18702
= 1077 193
= 980 1
* 18001 1
* 17408 5
= 18707 1
+ 55 687
+ 237 18057
= 18710 1
+ 1 687
+ 5 18057
= 18713 8
spec 18233 1 18234
refl 18712
law 18716
subst 18714 687 7432 18715 18717
+ 1 18057
= 18710 18719
refl 18709
law 18721
subst 18720 55 1 11509 18722
subst 18711 18712 18330 18718 18723
* 17408 1
+ 55 10806
= 18725 18726
spec 9732 112 9733
spec 18727 1 18728
subst 18708 18709 18330 18724 18729
= 980 64
refl 736
law 18732
subst 18731 256 18001 18207 18733
subst 18705 18706 18330 18730 18734
refl 874
law 18736
subst 18704 736 18330 18735 18737
subst 18655 18686 18656 18703 18738
subst 18655 18656 18331 18685 18739
refl 876
law 18741
subst 18654 874 18331 18740 18742
subst 18329 18647 18332 18652 18743
subst 18329 18332 18261 18646 18744
refl 877
law 18746
subst 18328 876 18261 18745 18747
subst 17857 18262 17867 18327 18748
subst 17857 17867 881 18257 18749
gen 18750
gen 18751
gen 18752
gen 18753
mp 886 17853 18754
intro 18755
imp 855 16665
all 18757
imp 18758 89
all 18759
imp 18760 89
imp 204 18761
all 18762
spec 18762 1 2572
spec 92 1 2572
mp 92 18764 18765
intro 18766
imp 735 16665
all 18768
imp 18769 89
all 18770
imp 18771 89
imp 811 18772
imp 18762 18773
all 18774
imp 255 864
all 18776
imp 18777 89
all 18778
imp 18779 89
imp 97 18780
ind 18762
* 6 112
s 18783
* 18784 1
* 308 0
s 18786
= 18785 18787
imp 18788 89
all 18789
imp 18790 89
imp 255 18791
all 18792
spec 18778 0 2572
spec 181 1 2572
imp 97 186
imp 655 18796
imp 108 12978
imp 1839 18798
all 18799
spec 125 193 2572
spec 18800 0 18801
spec 18797 1 18802
mp 255 18803 2572
mp 97 18804 4943
mp 180 18795 18805
intro 18806
dne 18807
intro 18808
gen 18809
mp 18793 18794 18810
intro 18811
intro 18812
mp 18781 18782 18813
spec 15929 5 15930
mp 102 18815 15932
mp 811 18816 2572
mp 204 2572 18817
* 3824 17
s 18819
= 16675 18820
imp 18821 89
all 18822
imp 18823 89
imp 6793 18824
all 18825
imp 18826 89
all 18827
imp 18828 89
* 816 5
= 18830 16865
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
all 18835
* 930 5
= 18837 16876
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 6750 18844
imp 6613 18845
imp 15446 18846
imp 15439 18847
imp 15015 15488
imp 678 18849
all 18850
* 1096 5
s 16901
= 18852 18853
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 811 18860
imp 5033 18861
imp 18851 18862
imp 15484 18863
all 18864
= 231 273
imp 18866 89
all 18867
imp 18868 89
= 59 414
imp 18870 89
all 18871
imp 18872 89
imp 796 18873
imp 678 18874
all 18875
* 1128 5
* 14739 1
s 18878
= 18877 18879
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
imp 811 18886
imp 807 18887
imp 18876 18888
imp 18869 18889
all 18890
all 18891
spec 832 112 2572
spec 18892 17 18893
spec 18865 17 18894
spec 18848 5 18895
mp 792 18896 2572
mp 803 18897 2572
spec 92 17 2572
mp 6557 18898 18899
mp 1149 18900 2572
* 17005 17
s 18902
= 17033 18903
imp 18904 89
all 18905
imp 18906 89
imp 2451 18907
all 18908
imp 18909 89
all 18910
imp 18911 89
* 15682 1
* 15713 17
s 18914
= 18913 18915
imp 18916 89
all 18917
imp 18918 89
imp 2322 18919
all 18920
imp 18921 89
all 18922
imp 18923 89
* 127 18903
+ 18925 17
* 17005 18926
s 18927
= 17033 18928
imp 18929 89
all 18930
imp 18931 89
imp 2451 18932
all 18933
* 17 16865
+ 18935 1
spec 18922 18936 2572
* 1128 1
= 18938 5
imp 18939 89
all 18940
imp 18941 89
s 17106
* 16723 18943
* 112 18943
+ 18945 5
* 3824 18946
s 18947
= 1 18928
* 17005 1
s 18950
* 127 18951
+ 18952 1
* 17005 18953
s 18954
* 17007 18951
= 18955 18956
* 15713 1
s 18958
* 5 18959
+ 18960 1
* 15713 18961
s 18962
* 15713 5
s 18964
* 18965 18959
= 18963 18966
all 18967
spec 843 3824 2572
spec 18968 112 18969
spec 18957 5 18970
refl 18948
law 18972
subst 18949 18948 18944 18971 18973
imp 5299 89
* 17007 18903
= 17033 18976
imp 18977 89
all 18978
imp 18979 89
* 15713 263
s 18981
= 18938 18982
imp 18983 89
all 18984
imp 18985 89
* 18982 5
= 18938 18987
imp 18988 89
all 18989
imp 18990 89
imp 18986 18991
= 16957 17
imp 18993 89
all 18994
imp 18995 89
= 16957 69
imp 18997 89
all 18998
imp 18999 89
imp 18996 19000
all 19001
* 193 423
s 19003
spec 698 19004 2572
spec 19002 16723 19005
spec 18992 18943 19006
= 18913 18982
imp 19008 89
all 19009
imp 19010 89
imp 2175 19011
spec 19012 1 2572
spec 209 127 4099
spec 700 127 4101
mp 2451 19015 2572
mp 5902 19014 19016
mp 18975 19017 2572
mp 2346 19013 19018
mp 17037 19007 19019
mp 18980 2572 19020
intro 19021
* 15713 112
s 19023
* 18982 19024
= 18913 19025
imp 19026 89
all 19027
imp 19028 89
subst 4149 1 127 2572 4151
* 424 414
s 19031
* 19032 1
= 19033 5
imp 19034 89
all 19035
imp 19036 89
* 18943 16723
= 1 18976
* 17007 1
* 1 17007
= 19040 19041
spec 66 16723 2572
spec 19042 18943 19043
refl 18944
law 19045
subst 19039 18944 19038 19044 19046
* 14709 1
= 19048 18903
imp 19049 89
all 19050
imp 19051 89
= 19033 19024
imp 19053 89
all 19054
imp 19055 89
* 19024 5
= 19033 19057
imp 19058 89
all 19059
imp 19060 89
imp 19056 19061
* 274 584
s 19063
* 19064 1
= 19065 17
imp 19066 89
all 19067
imp 19068 89
= 19065 69
imp 19070 89
all 19071
imp 19072 89
imp 19069 19073
all 19074
spec 698 14680 2572
spec 19075 18943 19076
spec 19062 16723 19077
* 14680 17
= 19079 18943
spec 19050 17 2572
mp 19080 19081 2572
intro 19082
mp 19052 19078 19083
subst 19037 19038 18944 19047 19084
subst 19029 127 1 19030 19085
mp 18980 2572 19086
intro 19087
mp 18975 19022 19088
intro 19089
dne 19090
subst 18942 18944 18948 18974 19091
intro 19092
gen 19093
mp 18934 18937 19094
intro 19095
mp 18924 2572 19096
intro 19097
gen 19098
mp 18833 2572 19099
intro 19100
dne 19101
mp 18912 2572 19102
intro 19103
gen 19104
mp 18836 18901 19105
intro 19106
dne 19107
mp 18829 2572 19108
intro 19109
gen 19110
mp 18760 18818 19111
intro 19112
dne 19113
intro 19114
intro 19115
gen 19116
mp 18775 18814 19117
mp 18763 18767 19118
intro 19119
intro 19120
gen 19121
gen 19122
mp 873 18756 19123
intro 19124
s 148
* 17 19126
+ 19127 5
* 112 19128
s 19129
= 19130 1
* 17 17
* 5 19132
* 1 19133
+ 11070 7398
+ 19134 19135
+ 51 19136
s 781
* 19138 19126
= 1 19139
= 19139 1
+ 51 7398
+ 51 11070
* 19142 19143
+ 51 7400
+ 51 10293
* 19145 19146
= 19147 1
+ 19134 7398
+ 19143 19149
* 5 17860
+ 19151 7400
+ 19146 19152
= 19153 1
+ 11070 19149
+ 51 19155
+ 10293 19152
+ 51 19157
= 19158 231
+ 19151 1
+ 10293 19160
+ 10293 1
+ 19151 19162
= 19161 19163
+ 10339 8
+ 10339 1
+ 5 19166
= 19165 19167
all 19168
spec 34 11070 2572
spec 19169 19134 19170
spec 19164 7398 19171
refl 19156
law 19173
subst 19159 19155 19136 19172 19174
+ 19146 1
+ 51 19162
= 19176 19177
spec 9374 11070 9375
spec 19178 19149 19179
subst 19154 19156 19137 19175 19180
* 51 19143
* 7398 19143
+ 19182 19183
* 51 19146
* 7400 19146
+ 19185 19186
= 19187 1
+ 19143 19183
+ 19146 19186
= 19190 19176
= 19186 1
+ 7398 19134
+ 7400 1
+ 1 7400
= 19194 19195
spec 15 7398 2572
spec 19196 19134 19197
* 7398 11070
+ 18153 19199
* 7400 51
* 7400 10293
+ 19201 19202
= 19203 1
+ 7398 19199
+ 7400 19202
= 19206 19194
= 19202 1
* 1 19132
* 5 19209
* 5 17859
* 17 19211
= 19212 1
* 64 19132
spec 11027 19132 11028
* 59 19132
* 69 17859
* 1 17859
= 19217 19218
refl 19216
law 19220
subst 19219 59 64 11073 19221
= 1 19217
spec 84 19132 11078
subst 19223 19216 19210 19224 19221
subst 19213 19216 19214 19222 19225
subst 19213 19214 19134 19215 19226
* 17 11070
* 5 19228
* 112 10293
* 17 19230
= 19231 70
= 19230 1
* 11070 17
* 10293 1
* 5 687
= 19235 19236
spec 85 17 10840
spec 19237 17 19238
* 70 17
* 148 112
= 19241 7432
spec 7455 1 7456
refl 19240
law 19244
subst 19242 70 11070 19243 19245
= 1 19241
spec 18093 1 18094
spec 7423 17 19248
subst 19247 19240 19228 19249 19245
subst 19233 19240 19234 19246 19250
subst 19233 19234 19209 19239 19251
refl 19229
law 19253
subst 19232 19228 19209 19252 19254
spec 7466 11070 7467
subst 19208 19229 19210 19255 19256
subst 19208 19210 19134 19227 19257
refl 19205
law 19259
subst 19207 19199 19134 19258 19260
+ 1 19202
= 19203 19262
spec 53 7398 2572
refl 19200
law 19265
subst 19263 18153 7398 19264 19266
subst 19204 19205 19193 19261 19267
* 7400 231
+ 19201 7464
= 19269 19270
* 17879 8
* 17879 5
+ 19273 18087
= 19272 19274
all 19275
spec 74 7398 2572
spec 19276 51 19277
spec 19271 11070 19278
subst 19192 19200 19193 19268 19279
subst 19192 19193 19149 19198 19280
refl 19189
law 19282
subst 19191 19183 19149 19281 19283
+ 1 19186
= 19187 19285
= 19185 1
* 51 51
* 51 11070
+ 19288 19289
* 51 10293
+ 19288 19291
= 19292 1
+ 51 19289
+ 51 19291
= 19295 231
spec 56 11070 2572
refl 19294
law 19298
subst 19296 19289 11070 19297 19299
+ 1 19291
= 19292 19301
spec 56 51 2572
refl 19290
law 19304
subst 19302 19288 51 19303 19305
subst 19293 19294 19143 19300 19306
* 51 231
+ 19288 55
= 19308 19309
spec 10961 51 10962
spec 19310 11070 19311
subst 19287 19290 19143 19307 19312
refl 19184
law 19314
subst 19286 19182 19143 19313 19315
subst 19188 19189 19150 19284 19316
* 19145 1
+ 55 7464
= 19318 19319
spec 9732 7398 9733
spec 19320 19143 19321
subst 19148 19184 19150 19317 19322
subst 19148 19150 19137 19181 19323
* 19142 834
* 19145 19126
= 19326 19318
= 19126 1
+ 11070 51
+ 1 10293
= 19162 19330
spec 15 11070 2572
spec 19331 51 19332
s 11070
+ 10293 51
= 1 19335
= 19335 1
+ 11070 0
s 19338
+ 10293 0
s 19340
= 19341 193
add0 11070
law 19343
refl 19339
law 19345
subst 19342 19338 11070 19344 19346
addS 11070 0
law 19348
subst 19337 19339 19334 19347 19349
refl 19329
law 19351
subst 19336 19329 19334 19350 19352
= 19126 193
refl 834
law 19355
subst 19354 70 11070 19243 19356
subst 19328 19334 19329 19353 19357
subst 19328 19329 19143 19333 19358
refl 19325
law 19360
subst 19327 834 19143 19359 19361
* 1 19126
= 19139 19363
= 19138 1
+ 7398 51
spec 19196 51 19197
s 7398
+ 7400 51
= 1 19369
= 19369 1
+ 7398 0
s 19372
+ 7400 0
s 19374
= 19375 193
add0 7398
law 19377
refl 19373
law 19379
subst 19376 19372 7398 19378 19380
addS 7398 0
law 19382
subst 19371 19373 19368 19381 19383
refl 19366
law 19385
subst 19370 19366 19368 19384 19386
= 19138 193
refl 839
law 19389
subst 19388 69 7398 7457 19390
subst 19365 19368 19366 19387 19391
subst 19365 19366 19142 19367 19392
refl 840
law 19394
subst 19364 839 19142 19393 19395
subst 19141 19325 19144 19362 19396
subst 19141 19144 19137 19324 19397
subst 19140 840 19137 19398 19395
+ 19136 51
+ 10293 7400
+ 19151 19401
+ 19402 51
= 19403 1
+ 51 19135
+ 19134 19405
+ 19151 231
+ 51 19160
= 19407 19408
* 17 17882
+ 19410 8
+ 19410 1
+ 5 19412
= 19411 19413
all 19414
spec 34 19134 2572
spec 19415 51 19416
spec 19409 19135 19417
+ 19135 51
+ 19134 19419
+ 19401 51
+ 19151 19421
= 19422 19160
= 19421 1
+ 11070 19142
+ 10293 231
= 19426 19177
spec 19169 51 19170
spec 19427 7398 19428
+ 11070 19366
+ 10293 19369
= 19431 19162
refl 19430
law 19433
subst 19432 19366 19142 19367 19434
+ 19401 1
+ 10293 19194
= 19436 19437
+ 10339 5
+ 19439 1
= 19440 19165
all 19441
spec 23 11070 2572
spec 19442 7398 19443
spec 19438 51 19444
subst 19424 19430 19425 19435 19445
subst 19424 19425 19405 19429 19446
refl 19420
law 19448
subst 19423 19419 19405 19447 19449
+ 19402 1
+ 19151 19436
= 19451 19452
+ 19410 5
+ 19454 1
= 19455 19411
all 19456
spec 23 19134 2572
spec 19457 19135 19458
spec 19453 51 19459
subst 19404 19420 19406 19450 19460
subst 19404 19406 19137 19418 19461
s 19136
= 1 19403
+ 19136 0
s 19465
+ 19402 0
s 19467
= 19468 193
add0 19136
law 19470
refl 19466
law 19472
subst 19469 19465 19136 19471 19473
addS 19136 0
law 19475
subst 19404 19466 19463 19474 19476
refl 19400
law 19478
subst 19464 19400 19463 19477 19479
= 19130 193
= 19129 1
* 1 7398
+ 19483 5
+ 1 19484
* 17 19485
* 5 7400
+ 19487 17
+ 5 19488
* 112 19489
= 19490 1
* 17 19484
+ 70 19492
* 112 19488
+ 148 19494
= 19495 1
+ 11070 19492
+ 10293 19494
= 19498 19162
= 19494 1
* 17 19483
+ 19501 69
* 112 19487
+ 19503 781
= 19504 1
+ 19134 69
+ 19151 781
= 19507 19160
refl 19506
law 19509
subst 19508 69 7398 7457 19510
+ 1 781
= 19504 19512
= 19503 1
* 17 7398
* 1 19515
* 5 18528
= 19517 59
= 18528 1
* 7398 17
spec 7466 17 7467
* 69 17
= 18534 7432
refl 19522
law 19524
subst 19523 69 7398 7457 19525
= 1 18534
* 781 1
* 112 70
= 19528 19529
spec 18093 5 18094
spec 19530 17 19531
subst 19527 19522 19515 19532 19525
subst 19519 19522 19520 19526 19533
subst 19519 19520 19133 19521 19534
refl 19516
law 19536
subst 19518 19515 19133 19535 19537
* 11070 7398
spec 19237 7398 19238
* 70 7398
* 148 7400
= 19542 17858
refl 19541
law 19544
subst 19543 70 11070 19243 19545
= 1 19542
spec 7423 7398 19248
subst 19547 19541 19501 19548 19545
subst 19514 19541 19539 19546 19549
subst 19514 19539 19516 19540 19550
subst 19514 19516 19134 19538 19551
refl 19502
law 19553
subst 19513 19501 19134 19552 19554
subst 19505 19506 19149 19511 19555
+ 19487 1
* 112 19557
+ 19503 687
= 19558 19559
spec 18060 19483 18061
spec 19560 5 19561
subst 19500 19502 19149 19556 19562
refl 19497
law 19564
subst 19499 19492 19149 19563 19565
+ 1 19494
= 19495 19567
refl 19493
law 19569
subst 19568 70 11070 19243 19570
subst 19496 19497 19155 19566 19571
spec 18060 1 18061
spec 11490 19484 19573
subst 19491 19493 19155 19572 19574
subst 19491 19155 19136 19172 19575
= 19129 687
= 19128 1
+ 19484 1
+ 19488 5
= 19580 1
+ 19483 13
+ 19487 8
+ 5 19557
= 19583 19584
* 17 17879
+ 19586 8
+ 19586 1
+ 5 19588
= 19587 19589
all 19590
spec 34 19483 2572
spec 19591 1 19592
spec 19585 5 19593
+ 19483 8
+ 19487 18
= 19596 19557
refl 19595
law 19598
subst 19597 8 13 17461 19599
+ 19488 1
+ 19487 25
= 19601 19602
+ 19586 5
+ 19604 1
= 19605 19587
all 19606
spec 23 19483 2572
spec 19607 5 19608
spec 19603 1 19609
subst 19581 19595 19582 19600 19610
subst 19581 19582 19485 19594 19611
= 19128 13
= 19127 1
* 5 19143
* 17 19146
= 19616 1
+ 5 19483
spec 16638 19483 16639
* 5 11070
+ 7229 19620
* 17 10293
+ 17275 19622
= 19623 1
+ 5 19620
+ 17 19622
= 19626 25
= 19622 1
* 64 17
spec 11027 17 11028
* 59 17
* 69 112
= 19632 7432
refl 19631
law 19634
subst 19633 59 64 11073 19635
= 1 19632
spec 84 17 11078
subst 19637 19631 19620 19638 19635
subst 19628 19631 19629 19636 19639
subst 19628 19629 19483 19630 19640
refl 19625
law 19642
subst 19627 19620 19483 19641 19643
+ 1 19622
= 19623 19645
refl 19621
law 19647
subst 19646 7229 5 17293 19648
subst 19624 19625 19618 19644 19649
spec 17300 11070 17301
subst 19617 19621 19618 19650 19651
subst 19617 19618 19484 19619 19652
= 19127 70
refl 835
law 19655
subst 19654 834 19143 19359 19656
subst 19614 19615 19484 19653 19657
refl 836
law 19659
subst 19613 835 19484 19658 19660
subst 19578 19579 19485 19612 19661
refl 837
law 19663
subst 19577 836 19485 19662 19664
subst 19482 19486 19136 19576 19665
refl 838
law 19667
subst 19481 837 19136 19666 19668
subst 19131 19463 19400 19480 19669
subst 19131 19400 19137 19462 19670
subst 19131 19137 840 19399 19671
gen 19672
gen 19673
gen 19674
mp 844 19125 19675
intro 19676
* 3656 5
* 14680 1
s 19679
= 19678 19680
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
= 58 263
imp 19688 89
all 19689
spec 15445 193 2572
spec 235 1 2572
mp 235 19691 19692
imp 1047 186
imp 15316 19694
spec 18800 17 18801
spec 19695 112 19696
+ 193 5
= 19698 17
spec 853 5 2572
+ 6 17
= 19701 1
+ 51 13
+ 168 5
= 1 19704
= 19704 1
+ 51 17
+ 19707 5
= 19708 1
+ 51 18
= 19710 231
refl 9372
law 19712
subst 19711 8 13 17461 19713
+ 19707 1
+ 51 25
= 19715 19716
spec 9374 5 9375
spec 19717 1 19718
subst 19709 9372 19703 19714 19719
= 19704 13
= 168 1
+ 5 51
spec 16638 51 16639
+ 17 51
= 1 19725
= 19725 1
s 6977
s 6979
= 19729 193
refl 19728
law 19731
subst 19730 6977 5 7224 19732
addS 5 0
law 19734
subst 19727 19728 6 19733 19735
refl 19723
law 19737
subst 19726 19723 6 19736 19738
subst 19722 19723 9370 19724 19739
refl 7
law 19741
subst 19721 6 9370 19740 19742
subst 19706 9371 19703 19720 19743
subst 19705 7 19703 19744 19742
+ 231 5
spec 9374 1 9375
spec 9373 5 19747
= 19701 42
= 6 1
+ 1 51
spec 15 1 2572
spec 14 51 19752
= 1 19723
= 19723 1
+ 1 0
s 19756
= 19728 193
add0 1
law 19759
refl 19757
law 19761
subst 19758 19756 1 19760 19762
addS 1 0
law 19764
subst 19755 19757 193 19763 19765
refl 19751
law 19767
subst 19754 19751 193 19766 19768
subst 19750 19751 231 19753 19769
refl 19698
law 19771
subst 19749 193 231 19770 19772
subst 19702 19746 19703 19748 19773
subst 19702 19703 7 19745 19774
subst 19702 7 17 2572 19775
mp 19699 19700 19776
intro 19777
mp 855 19697 19778
mp 1878 19779 2572
mp 6750 19693 19780
* 3947 5
s 19048
= 19782 19783
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
* 3656 1
* 3655 3655
* 3655 19792
s 19793
= 19791 19794
imp 19795 89
all 19796
= 231 3655
imp 19798 89
all 19799
imp 19800 89
spec 779 812 2572
spec 8358 263 8359
mp 8348 19803 8361
mp 15484 19804 2572
mp 19801 19802 19805
* 345 414
s 19807
* 19808 5
s 19033
= 19809 19810
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
* 384 17
* 384 3946
* 19818 19819
+ 19820 5
* 3947 19821
= 19822 19783
imp 19823 89
all 19824
imp 19825 89
* 256 3655
* 12415 19827
+ 19828 1
spec 19815 19829 2572
* 3656 19829
* 14680 19828
s 19832
= 19831 19833
spec 19824 19828 2572
= 19822 1
* 3656 19828
+ 19837 19791
* 3947 19820
+ 19839 19782
= 19840 1
+ 19837 19794
* 3946 3946
* 3946 19843
s 19844
+ 19839 19845
= 19846 1
* 929 19828
s 19848
+ 19837 19849
* 3700 19820
s 19851
+ 19839 19852
= 19853 1
+ 3656 929
* 19855 19828
s 19856
+ 3947 3700
* 19858 19820
s 19859
* 1 19820
s 19861
= 19860 19862
= 1 14709
= 14709 1
+ 256 168
* 19866 423
s 19867
+ 384 256
* 19869 273
s 19870
= 19871 1
+ 3655 929
s 19873
= 1 19858
+ 3947 1
+ 3946 1
s 19877
= 19876 19878
spec 11 3655 2572
spec 19879 929 19880
refl 19855
law 19882
subst 19875 19855 19874 19881 19883
= 19871 193
* 19869 1
+ 983 736
= 19886 19887
+ 345 5
* 19889 1
+ 8487 59
= 19890 19891
all 19892
spec 80 256 2572
spec 19893 168 19894
spec 19888 423 19895
refl 19868
law 19897
subst 19885 19867 19873 19896 19898
subst 19872 19874 19855 19884 19899
s 8172
= 14709 19901
s 1604
= 1 19869
addS 256 17
law 19905
refl 19866
law 19907
subst 19904 19866 19903 19906 19908
= 345 193
+ 384 112
= 1 19911
refl 1604
law 19913
subst 19912 1604 127 2572 19914
refl 384
law 19916
subst 19910 127 1604 19915 19917
subst 17429 19903 19866 19909 19918
refl 14680
law 19920
subst 19902 384 19866 19919 19921
subst 19865 19868 19855 19900 19922
subst 19864 14680 19855 19923 19921
refl 19857
law 19925
subst 19863 19855 14680 19924 19926
+ 19837 19848
s 19928
+ 19839 19851
s 19930
= 19931 193
= 1 19859
* 19858 1
* 3947 1
* 3700 1
+ 19935 19936
= 19934 19937
+ 19808 5
* 19939 1
* 19808 1
+ 19941 59
= 19940 19942
all 19943
spec 80 3656 2572
spec 19944 929 19945
spec 19938 19828 19946
refl 19856
law 19948
subst 19933 19856 19928 19947 19949
refl 19929
law 19951
subst 19932 19928 19856 19950 19952
addS 19837 19848
law 19954
subst 19854 19929 19857 19953 19955
subst 19854 19857 19833 19927 19956
+ 19839 193
= 19846 19958
= 1 19851
= 19851 1
* 168 12415
* 423 19827
* 19962 19963
* 273 19819
* 1 19965
= 19966 19844
* 256 19818
= 1 19968
= 19968 1
* 256 322
* 384 13923
= 19972 983
refl 19971
law 19974
subst 19973 322 423 2572 19975
+ 19487 10293
+ 7398 19977
+ 5 19978
= 1 19972
= 19972 1
+ 5 7398
* 18001 19982
* 17408 17862
= 19984 1
+ 19982 19977
+ 17862 1
+ 17 19194
= 19987 19988
spec 17181 7398 17182
spec 19989 19977 19990
* 51 19982
* 112 19982
+ 19992 19993
* 51 17862
* 127 17862
+ 19995 19996
= 19997 1
+ 19982 19993
+ 17862 19996
= 20000 19987
= 19996 1
+ 10293 19487
+ 1 10339
= 19166 20004
spec 15 10293 2572
spec 20005 19487 20006
* 112 7398
+ 148 20008
* 127 7400
+ 146 20010
= 20011 1
+ 10293 20008
+ 10339 20010
= 20014 19166
= 20010 1
* 5 781
* 17 12146
= 20018 70
refl 20017
law 20020
subst 20019 781 7400 18235 20021
* 10293 17
* 10339 1
* 17 10806
= 20024 20025
spec 7424 112 7425
spec 20026 17 20027
* 148 17
* 146 112
= 20030 7432
refl 20029
law 20032
subst 20031 148 10293 18567 20033
= 1 20030
* 146 1
* 127 70
= 20036 20037
spec 10791 5 10792
spec 20038 17 20039
subst 20035 20029 20008 20040 20033
subst 20016 20029 20023 20034 20041
subst 20016 20023 20017 20028 20042
subst 20016 20017 19487 20022 20043
refl 20013
law 20045
subst 20015 20008 19487 20044 20046
+ 1 20010
= 20011 20048
refl 20009
law 20050
subst 20049 148 10293 18567 20051
subst 20012 20013 20003 20047 20052
* 127 25
+ 146 10806
= 20054 20055
* 263 8
+ 7428 10843
= 20057 20058
all 20059
spec 74 112 2572
spec 20060 5 20061
spec 20056 7398 20062
subst 20002 20009 20003 20053 20063
subst 20002 20003 19977 20007 20064
refl 19999
law 20066
subst 20001 19993 19977 20065 20067
+ 1 19996
= 19997 20069
= 19995 1
* 51 7398
+ 237 20072
+ 3629 18612
= 20074 1
+ 5 20072
+ 17 18612
= 20077 25
spec 56 7398 2572
refl 20076
law 20080
subst 20078 20072 7398 20079 20081
+ 1 18612
= 20074 20083
refl 20073
law 20085
subst 20084 237 5 11128 20086
subst 20075 20076 19982 20082 20087
spec 18632 7398 18633
subst 20071 20073 19982 20088 20089
refl 19994
law 20091
subst 20070 19992 19982 20090 20092
subst 19998 19999 19986 20068 20093
spec 18727 19982 18728
subst 19985 19994 19986 20094 20095
subst 19985 19986 19979 19991 20096
* 18001 322
* 17408 13923
= 20099 18725
= 13923 1
* 19707 5
* 18001 17
= 20103 1
+ 237 69
+ 3629 781
= 20106 1
+ 5 69
+ 17 781
= 20109 25
refl 20108
law 20111
subst 20110 69 7398 7457 20112
= 20106 19512
refl 20105
law 20115
subst 20114 237 5 11128 20116
subst 20107 20108 19982 20113 20117
= 18706 18709
spec 9732 17 9733
spec 20119 5 20120
subst 20104 20105 19982 20118 20121
= 13923 11070
= 256 1
spec 15131 51 15132
= 1 18190
= 18190 1
= 18194 193
add0 17
law 20129
refl 19729
law 20131
subst 20128 6979 17 20130 20132
addS 17 0
law 20134
subst 20127 19729 168 20133 20135
refl 19725
law 20137
subst 20126 19725 168 20136 20138
subst 20124 19725 19707 20125 20139
refl 322
law 20141
subst 20123 168 19707 20140 20142
subst 20101 20102 19982 20122 20143
refl 20098
law 20145
subst 20100 322 19982 20144 20146
* 1 13923
= 19972 20148
subst 20149 256 18001 18207 19975
subst 19981 20098 19983 20147 20150
subst 19981 19983 19979 20097 20151
subst 19980 19971 19979 20152 19975
+ 5 10293
* 19707 20154
+ 17 10339
* 18001 20156
= 20157 1
+ 7398 19487
+ 20154 20159
+ 7400 19586
+ 20156 20161
= 20162 1
+ 10293 20159
+ 5 20164
+ 10339 20161
+ 17 20166
= 20167 25
= 20166 1
+ 7398 20003
+ 10339 19586
+ 7400 20171
= 20172 19194
refl 20170
law 20174
subst 20173 20003 19977 20007 20175
+ 10339 19194
+ 7400 19166
= 20177 20178
+ 10295 8
+ 10295 1
+ 5 20181
= 20180 20182
all 20183
spec 34 10293 2572
spec 20184 7398 20185
spec 20179 19487 20186
subst 20169 20170 19978 20176 20187
refl 20165
law 20189
subst 20168 20164 19978 20188 20190
+ 20156 1
+ 17 19166
= 20192 20193
spec 17181 10293 17182
spec 20194 20159 20195
subst 20163 20165 19979 20191 20196
* 51 20154
* 17 20154
+ 20198 20199
* 51 20156
* 112 20156
+ 20201 20202
= 20203 1
+ 20154 20199
+ 20156 20202
= 20206 20192
= 20202 1
+ 69 19622
* 112 10339
+ 781 20210
= 20211 1
+ 7398 19622
+ 7400 20210
= 20214 19194
= 20210 1
* 7398 112
spec 7466 112 7467
* 781 127
= 20219 10884
refl 19632
law 20221
subst 20220 69 7398 7457 20222
= 1 20219
spec 19530 112 19531
subst 20224 19632 19622 20225 20222
subst 20216 19632 20217 20223 20226
subst 20216 20217 19487 20218 20227
refl 20213
law 20229
subst 20215 19622 19487 20228 20230
+ 1 20210
= 20211 20232
refl 20209
law 20234
subst 20233 69 7398 7457 20235
subst 20212 20213 20159 20231 20236
* 112 25
+ 781 687
= 20238 20239
spec 18060 5 18061
spec 20240 10293 20241
subst 20208 20209 20159 20237 20242
refl 20205
law 20244
subst 20207 20199 20159 20243 20245
+ 1 20202
= 20203 20247
= 20201 1
+ 237 19291
* 51 10339
+ 3629 20251
= 20252 1
+ 5 19291
+ 17 20251
= 20255 25
spec 56 10293 2572
refl 20254
law 20258
subst 20256 19291 10293 20257 20259
+ 1 20251
= 20252 20261
refl 20250
law 20263
subst 20262 237 5 11128 20264
subst 20253 20254 20154 20260 20265
spec 18632 10293 18633
subst 20249 20250 20154 20266 20267
refl 20200
law 20269
subst 20248 20198 20154 20268 20270
subst 20204 20205 20160 20246 20271
spec 20119 20154 20120
subst 20158 20200 20160 20272 20273
subst 20158 20160 19979 20197 20274
* 19707 12415
* 18001 19818
= 20277 18706
= 19818 1
* 18001 5
* 17408 17
= 20281 1
+ 237 148
+ 3629 146
= 20284 1
+ 5 148
+ 17 146
= 20287 25
refl 20286
law 20289
subst 20288 148 10293 18567 20290
+ 1 146
= 20284 20292
refl 20283
law 20294
subst 20293 237 5 11128 20295
subst 20285 20286 20154 20291 20296
spec 18727 5 18728
subst 20282 20283 20154 20297 20298
= 19818 11070
refl 12415
law 20301
subst 20300 256 18001 18207 20302
subst 20279 20280 20154 20299 20303
refl 20276
law 20305
subst 20278 12415 20154 20304 20306
* 1 19818
= 19968 20308
refl 19962
law 20310
subst 20309 168 19707 20140 20311
subst 19970 20276 20155 20307 20312
subst 19970 20155 19979 20275 20313
subst 19970 19979 19971 20153 20314
subst 19970 19971 3655 19976 20315
subst 19969 19962 3655 20316 20311
* 3946 1
= 20318 19844
= 1 19965
= 19965 1
* 423 256
* 20322 3655
* 273 384
* 20324 3946
* 1 3946
= 20325 20326
spec 8186 256 8187
refl 20323
law 20329
subst 20327 20322 3655 20328 20330
= 1 20325
* 20324 1
* 273 983
= 20333 20334
spec 8217 256 8218
spec 20335 3655 20336
subst 20332 20323 19963 20337 20330
subst 20321 20323 19792 20331 20338
refl 19963
law 20340
subst 20320 19963 19792 20339 20341
refl 19793
law 20343
subst 20319 19792 19963 20342 20344
subst 19967 3655 19962 20317 20345
* 19818 1
* 3700 20347
* 19968 7380
= 20348 20349
* 14664 59
* 980 11343
= 20351 20352
all 20353
* 9645 59
* 1525 70
= 20355 20356
all 20357
all 20358
spec 787 168 2572
spec 20359 423 20360
spec 20354 12415 20361
spec 20350 19827 20362
subst 19961 19964 19793 20346 20363
refl 19848
law 20365
subst 19960 19848 19793 20364 20366
refl 19842
law 20368
subst 19959 19793 19848 20367 20369
subst 19847 19850 19833 19957 20370
+ 19839 1
= 19840 20372
refl 19838
law 20374
subst 20373 19791 19794 2572 20375
subst 19841 19842 19833 20371 20376
+ 19820 1
* 3947 20378
+ 19839 19935
= 20379 20380
* 19808 8
+ 19809 19941
= 20382 20383
all 20384
spec 74 3656 2572
spec 20385 19828 20386
spec 20381 1 20387
subst 19836 19838 19833 20377 20388
mp 19834 19835 20389
intro 20390
mp 19826 19830 20391
intro 20392
mp 19817 2572 20393
intro 20394
gen 20395
mp 19797 19806 20396
intro 20397
dne 20398
mp 19790 2572 20399
intro 20400
gen 20401
mp 19690 19781 20402
intro 20403
dne 20404
mp 19687 2572 20405
intro 20406
gen 20407
mp 810 2572 20408
intro 20409
dne 20410
intro 20411
intro 20412
intro 20413
intro 20414
gen 20415
gen 20416
gen 20417
gen 20418
mp 833 19677 20419
intro 20420
* 12146 69
= 20422 1
* 112 83
* 112 69
* 127 20425
= 20426 1
* 112 11026
* 146 148
= 1 20429
spec 20038 70 20039
refl 783
law 20432
subst 20430 783 20428 20431 20433
= 20426 10806
= 20425 1
* 17 148
= 1 20437
= 20437 1
= 20437 70
refl 11026
law 20441
subst 20440 70 11070 19243 20442
subst 20439 19620 19483 19641 20443
subst 20438 11026 19483 20444 20442
* 17 64
= 20008 1
* 1 69
= 20017 59
refl 20448
law 20450
subst 20449 69 7398 7457 20451
* 11070 5
spec 19237 5 19238
* 70 5
= 20029 11070
refl 20455
law 20457
subst 20456 70 11070 19243 20458
= 1 20029
spec 7423 5 19248
subst 20460 20455 20446 20461 20458
subst 20447 20455 20453 20459 20462
subst 20447 20453 20448 20454 20463
subst 20447 20448 19483 20452 20464
= 20425 687
refl 83
law 20467
subst 20466 59 64 11073 20468
subst 20436 20446 19483 20465 20469
subst 20436 19483 11026 20445 20470
refl 20424
law 20472
subst 20435 83 11026 20471 20473
subst 20427 20428 783 20434 20474
spec 18543 59 18544
subst 20423 20424 783 20475 20476
gen 20477
gen 20478
gen 20479
gen 20480
mp 788 20421 20481
intro 20482
spec 770 1 2572
mp 678 20484 2572
* 17 19132
s 20486
= 1552 20487
imp 20488 89
all 20489
imp 20490 89
s 59
* 6 20492
= 20493 774
spec 20489 20492 2572
s 64
* 193 20496
* 1 1
* 1 20498
s 20499
= 20497 20500
subst 6548 5 193 2572 6779
* 6 5
s 20503
* 14342 20504
= 20505 1
+ 20498 20499
+ 20498 20507
+ 20498 20508
+ 1 20509
+ 1 20510
+ 1 20511
+ 51 20512
+ 51 20513
* 193 193
* 193 20515
s 20516
* 6 6
* 6 20518
s 20519
= 1 20520
= 20520 1
+ 20513 51
+ 772 773
+ 772 20524
+ 772 20525
+ 5 20526
+ 5 20527
+ 5 20528
+ 51 20529
+ 20530 51
= 20531 1
+ 20512 51
+ 51 20533
+ 20529 51
+ 51 20535
= 20536 231
= 20535 1
+ 51 20511
+ 1 20539
spec 18662 20511 18664
+ 20511 51
+ 1 20542
+ 20528 51
+ 5 20544
= 20545 8
= 20544 1
+ 51 20510
+ 1 20548
spec 18662 20510 18664
+ 20510 51
+ 1 20551
+ 20527 51
+ 5 20553
= 20554 8
= 20553 1
+ 51 20509
+ 1 20557
spec 18662 20509 18664
+ 20509 51
+ 1 20560
+ 20526 51
+ 5 20562
= 20563 8
= 20562 1
+ 51 20508
+ 20498 20566
+ 772 231
+ 772 1
+ 51 20569
= 20568 20570
+ 19132 8
+ 19132 1
+ 5 20573
= 20572 20574
all 20575
spec 34 20498 2572
spec 20576 51 20577
spec 20571 20508 20578
+ 20508 51
+ 20498 20580
+ 20525 51
+ 772 20582
= 20583 20569
= 20582 1
+ 51 20507
+ 20498 20586
spec 20571 20507 20578
+ 20507 51
+ 20498 20589
+ 20524 51
+ 772 20591
= 20592 20569
= 20591 1
+ 51 20499
+ 20498 20595
spec 20571 20499 20578
+ 20499 51
+ 20498 20598
+ 773 51
+ 772 20600
= 20601 20569
+ 773 1
+ 1 773
= 20603 20604
spec 15 20499 2572
spec 20605 51 20606
refl 20599
law 20608
subst 20602 20598 20595 20607 20609
+ 20524 1
+ 772 20603
= 20611 20612
+ 19132 5
+ 20614 1
= 20615 20572
all 20616
spec 23 20498 2572
spec 20617 20499 20618
spec 20613 51 20619
subst 20594 20599 20596 20610 20620
subst 20594 20596 20586 20597 20621
refl 20590
law 20623
subst 20593 20589 20586 20622 20624
+ 20525 1
+ 772 20611
= 20626 20627
spec 20617 20507 20618
spec 20628 51 20629
subst 20585 20590 20587 20625 20630
subst 20585 20587 20566 20588 20631
refl 20581
law 20633
subst 20584 20580 20566 20632 20634
+ 20526 1
+ 772 20626
= 20636 20637
spec 20617 20508 20618
spec 20638 51 20639
subst 20565 20581 20567 20635 20640
subst 20565 20567 20557 20579 20641
refl 20561
law 20643
subst 20564 20560 20557 20642 20644
+ 20527 1
+ 5 20636
= 20646 20647
spec 22 20509 17222
spec 20648 51 20649
subst 20556 20561 20558 20645 20650
subst 20556 20558 20548 20559 20651
refl 20552
law 20653
subst 20555 20551 20548 20652 20654
+ 20528 1
+ 5 20646
= 20656 20657
spec 22 20510 17222
spec 20658 51 20659
subst 20547 20552 20549 20655 20660
subst 20547 20549 20539 20550 20661
refl 20543
law 20663
subst 20546 20542 20539 20662 20664
+ 20529 1
+ 5 20656
= 20666 20667
spec 22 20511 17222
spec 20668 51 20669
subst 20538 20543 20540 20665 20670
subst 20538 20540 20513 20541 20671
refl 20534
law 20673
subst 20537 20533 20513 20672 20674
+ 20530 1
+ 51 20666
= 20676 20677
spec 9374 20512 9375
spec 20678 51 20679
subst 20532 20534 20514 20675 20680
s 20513
= 1 20531
+ 20513 0
s 20684
+ 20530 0
s 20686
= 20687 193
add0 20513
law 20689
refl 20685
law 20691
subst 20688 20684 20513 20690 20692
addS 20513 0
law 20694
subst 20532 20685 20682 20693 20695
refl 20523
law 20697
subst 20683 20523 20682 20696 20698
= 20520 193
= 20519 1
+ 1 20498
+ 1 20702
+ 51 20703
* 231 20704
+ 5 772
+ 5 20706
+ 51 20707
* 9370 20708
= 20709 1
+ 1 20508
+ 20704 20711
+ 5 20525
+ 20708 20713
= 20714 1
+ 20703 20711
+ 51 20716
+ 20707 20713
+ 51 20718
= 20719 231
= 20718 1
+ 20702 20711
+ 1 20722
+ 20706 20713
+ 5 20724
= 20725 8
= 20724 1
+ 20498 20711
+ 1 20728
+ 772 20713
+ 5 20730
= 20731 8
+ 772 8
+ 5 20569
= 20733 20734
spec 20576 1 20577
spec 20735 20508 20736
refl 20729
law 20738
subst 20732 20728 20510 20737 20739
+ 20706 1
= 20741 20734
spec 22 20498 17222
spec 20742 20711 20743
subst 20727 20729 20511 20740 20744
refl 20723
law 20746
subst 20726 20722 20511 20745 20747
+ 20707 1
+ 5 20741
= 20749 20750
spec 22 20702 17222
spec 20751 20711 20752
subst 20721 20723 20512 20748 20753
refl 20717
law 20755
subst 20720 20716 20512 20754 20756
+ 20708 1
+ 51 20749
= 20758 20759
spec 9374 20703 9375
spec 20760 20711 20761
subst 20715 20717 20513 20757 20762
* 51 20704
* 1 20704
+ 20764 20765
* 51 20708
* 5 20708
+ 20767 20768
= 20769 1
+ 20704 20765
+ 20708 20768
= 20772 20758
= 20768 1
* 1 20703
+ 52 20775
* 5 20707
+ 7229 20777
= 20778 1
+ 1 20775
+ 5 20777
= 20781 8
= 20777 1
* 1 20702
+ 20498 20784
* 5 20706
+ 772 20786
= 20787 20569
* 5 8
+ 772 59
= 20789 20790
spec 73 1 17321
spec 20791 20498 20792
refl 20785
law 20794
subst 20788 20784 20507 20793 20795
spec 20791 20702 20792
subst 20783 20785 20508 20796 20797
refl 20780
law 20799
subst 20782 20775 20508 20798 20800
+ 1 20777
= 20778 20802
refl 20776
law 20804
subst 20803 52 1 7232 20805
subst 20779 20780 20711 20801 20806
spec 17335 20703 17336
subst 20774 20776 20711 20807 20808
refl 20771
law 20810
subst 20773 20765 20711 20809 20811
+ 1 20768
= 20769 20813
= 20767 1
* 51 20703
+ 19288 20816
* 51 20707
+ 19288 20818
= 20819 1
+ 51 20816
+ 51 20818
= 20822 231
= 20818 1
* 51 20702
+ 55 20825
* 51 20706
+ 237 20827
= 20828 1
+ 1 20825
+ 5 20827
= 20831 8
= 20827 1
* 51 20498
+ 55 20834
* 51 772
+ 237 20836
= 20837 1
+ 1 20834
+ 5 20836
= 20840 8
spec 56 20498 2572
refl 20839
law 20843
subst 20841 20834 20498 20842 20844
+ 1 20836
= 20837 20846
refl 20835
law 20848
subst 20847 55 1 11509 20849
subst 20838 20839 20702 20845 20850
spec 10961 1 10962
spec 10960 20498 20852
subst 20833 20835 20702 20851 20853
refl 20830
law 20855
subst 20832 20825 20702 20854 20856
+ 1 20827
= 20828 20858
refl 20826
law 20860
subst 20859 55 1 11509 20861
subst 20829 20830 20703 20857 20862
spec 10960 20702 20852
subst 20824 20826 20703 20863 20864
refl 20821
law 20866
subst 20823 20816 20703 20865 20867
+ 1 20818
= 20819 20869
refl 20817
law 20871
subst 20870 19288 51 19303 20872
subst 20820 20821 20704 20868 20873
spec 19310 20703 19311
subst 20815 20817 20704 20874 20875
refl 20766
law 20877
subst 20814 20764 20704 20876 20878
subst 20770 20771 20712 20812 20879
spec 9732 1 9733
spec 9731 20704 20881
subst 20710 20766 20712 20880 20882
subst 20710 20712 20513 20763 20883
* 231 20515
* 9370 20518
= 20886 9729
= 20518 1
* 231 231
* 9370 9370
= 20890 1
+ 231 20702
spec 9373 20702 19747
* 1 231
+ 19308 20894
* 51 9370
* 5 9370
+ 20896 20897
= 20898 1
+ 231 20894
+ 9370 20897
= 20901 9371
= 20897 1
+ 52 20498
+ 7229 772
+ 1 772
= 20905 20906
refl 20904
law 20908
subst 20907 52 1 7232 20909
spec 17335 1 17336
subst 20903 20904 20702 20910 20911
refl 20900
law 20913
subst 20902 20894 20702 20912 20914
+ 1 20897
= 20898 20916
= 20896 1
+ 19288 237
= 20919 1
+ 51 55
+ 51 237
= 20922 231
refl 20921
law 20924
subst 20923 55 1 11509 20925
+ 1 237
= 20919 20927
refl 19309
law 20929
subst 20928 19288 51 19303 20930
subst 20920 20921 231 20926 20931
spec 19310 1 19311
subst 20918 19309 231 20932 20933
refl 20895
law 20935
subst 20917 19308 231 20934 20936
subst 20899 20900 20892 20915 20937
spec 9731 231 20881
subst 20891 20895 20892 20938 20939
subst 20891 20892 20704 20893 20940
* 231 193
* 9370 6
= 20943 9729
refl 20942
law 20945
subst 20944 193 231 19770 20946
* 1 6
= 20518 20948
refl 20515
law 20950
subst 20949 193 231 19770 20951
subst 20888 20942 20889 20947 20952
subst 20888 20889 20704 20941 20953
refl 20885
law 20955
subst 20887 20515 20704 20954 20956
* 1 20518
= 20519 20958
refl 20516
law 20960
subst 20959 193 231 19770 20961
subst 20701 20885 20705 20957 20962
subst 20701 20705 20513 20884 20963
refl 20517
law 20965
subst 20700 20516 20513 20964 20966
subst 20522 20682 20523 20699 20967
subst 20522 20523 20514 20681 20968
subst 20521 20517 20514 20969 20966
+ 51 231
+ 51 20702
* 20971 20972
+ 51 9370
+ 51 20706
* 20974 20975
= 20976 1
+ 1 20711
+ 51 20978
+ 20972 20979
+ 5 20713
+ 51 20981
+ 20975 20982
= 20983 1
+ 20702 20979
+ 51 20985
+ 20706 20982
+ 51 20987
= 20988 231
= 20987 1
+ 20498 20979
+ 1 20991
+ 772 20982
+ 5 20993
= 20994 8
= 20993 1
+ 20498 20978
+ 51 20997
+ 772 20981
+ 51 20999
= 21000 231
= 20999 1
spec 20735 20711 20736
subst 21002 20729 20511 20740 21003
refl 20998
law 21005
subst 21001 20997 20511 21004 21006
spec 20571 20978 20578
subst 20996 20998 20539 21007 21008
refl 20992
law 21010
subst 20995 20991 20539 21009 21011
spec 20742 20979 20743
subst 20990 20992 20540 21012 21013
subst 20990 20540 20513 20541 21014
refl 20986
law 21016
subst 20989 20985 20513 21015 21017
+ 20975 1
+ 51 20741
= 21019 21020
spec 9374 20702 9375
spec 21021 20979 21022
subst 20984 20986 20514 21018 21023
* 51 20972
* 231 20972
+ 21025 21026
* 51 20975
* 9370 20975
+ 21028 21029
= 21030 1
+ 20972 21026
+ 20975 21029
= 21033 21019
= 21029 1
+ 1 20507
+ 20972 21036
+ 5 20524
+ 20975 21038
= 21039 1
+ 20702 21036
+ 51 21041
+ 20706 21038
+ 51 21043
= 21044 231
= 21043 1
+ 20498 21036
+ 1 21047
+ 772 21038
+ 5 21049
= 21050 8
spec 20735 20507 20736
refl 21048
law 21053
subst 21051 21047 20711 21052 21054
spec 20742 21036 20743
subst 21046 21048 20978 21055 21056
refl 21042
law 21058
subst 21045 21041 20978 21057 21059
spec 21021 21036 21022
subst 21040 21042 20979 21060 21061
* 1 20972
+ 21025 21063
* 5 20975
+ 21028 21065
= 21066 1
+ 20972 21063
+ 20975 21065
= 21069 21019
= 21065 1
+ 52 20784
+ 7229 20786
= 21073 1
+ 1 20784
+ 5 20786
= 21076 8
refl 21075
law 21078
subst 21077 20784 20507 20793 21079
+ 1 20786
= 21073 21081
refl 21072
law 21083
subst 21082 52 1 7232 21084
subst 21074 21075 21036 21080 21085
spec 17335 20702 17336
subst 21071 21072 21036 21086 21087
refl 21068
law 21089
subst 21070 21063 21036 21088 21090
+ 1 21065
= 21066 21092
= 21028 1
+ 19288 20825
+ 19288 20827
= 21096 1
+ 51 20825
+ 51 20827
= 21099 231
refl 21098
law 21101
subst 21100 20825 20702 20854 21102
= 21096 20858
refl 21095
law 21105
subst 21104 19288 51 19303 21106
subst 21097 21098 20972 21103 21107
spec 19310 20702 19311
subst 21094 21095 20972 21108 21109
refl 21064
law 21111
subst 21093 21025 20972 21110 21112
subst 21067 21068 21037 21091 21113
spec 9731 20972 20881
subst 21035 21064 21037 21114 21115
subst 21035 21037 20979 21062 21116
refl 21032
law 21118
subst 21034 21026 20979 21117 21119
+ 1 21029
= 21030 21121
refl 21027
law 21123
subst 21122 21025 20972 21110 21124
subst 21031 21032 20980 21120 21125
* 20974 1
+ 55 9729
= 21127 21128
spec 9732 231 9733
spec 21129 20972 21130
subst 20977 21027 20980 21126 21131
subst 20977 20980 20514 21024 21132
* 193 1
s 21134
* 20971 21135
* 20974 20504
= 21137 21127
= 20504 1
+ 20702 51
+ 20706 51
= 21141 1
+ 51 20498
+ 1 21143
spec 18662 20498 18664
+ 20498 51
+ 1 21146
+ 772 51
+ 5 21148
= 21149 8
= 20569 20906
spec 15 20498 2572
spec 21151 51 21152
refl 21147
law 21154
subst 21150 21146 21143 21153 21155
spec 20742 51 20743
subst 21142 21147 21144 21156 21157
subst 21142 21144 20972 21145 21158
s 20702
= 1 21141
+ 20702 0
s 21162
+ 20706 0
s 21164
= 21165 193
add0 20702
law 21167
refl 21163
law 21169
subst 21166 21162 20702 21168 21170
addS 20702 0
law 21172
subst 21142 21163 21160 21171 21173
refl 21140
law 21175
subst 21161 21140 21160 21174 21176
= 20504 193
= 20503 1
* 231 1
* 9370 5
= 21181 1
+ 55 20498
+ 237 772
= 21184 20906
refl 21183
law 21186
subst 21185 55 1 11509 21187
spec 9731 1 20881
subst 21182 21183 20702 21188 21189
= 20503 64
refl 21134
law 21192
subst 21191 193 231 19770 21193
subst 21179 21180 20702 21190 21194
refl 21135
law 21196
subst 21178 21134 20702 21195 21197
subst 21139 21160 21140 21177 21198
subst 21139 21140 20972 21159 21199
refl 21136
law 21201
subst 21138 21135 20972 21200 21202
* 1 20504
= 20505 21204
s 193
= 14342 1
+ 231 51
+ 9370 51
= 21209 1
+ 51 19751
+ 51 19723
= 21212 231
refl 21211
law 21214
subst 21213 19751 231 19753 21215
spec 9373 51 19747
subst 21210 21211 20971 21216 21217
s 231
= 1 21209
+ 231 0
s 21221
+ 9370 0
s 21223
= 21224 193
add0 231
law 21226
refl 21222
law 21228
subst 21225 21221 231 21227 21229
addS 231 0
law 21231
subst 21210 21222 21219 21230 21232
refl 21208
law 21234
subst 21220 21208 21219 21233 21235
= 14342 193
refl 21206
law 21238
subst 21237 193 231 19770 21239
subst 21207 21219 21208 21236 21240
subst 21207 21208 20971 21218 21241
* 21206 21135
refl 21243
law 21244
subst 21205 21206 20971 21242 21245
subst 20506 21136 20973 21203 21246
subst 20506 20973 20514 21133 21247
subst 20506 20514 20517 20970 21248
subst 20501 193 5 20502 21249
mp 20494 20495 21250
intro 21251
mp 20491 2572 21252
intro 21253
gen 21254
mp 196 20485 21255
intro 21256
dne 21257
intro 21258
gen 21259
mp 780 20483 21260
intro 21261
spec 7287 1 7288
mp 678 21263 2572
mp 4742 21264 4977
intro 21265
mp 192 4989 21266
intro 21267
gen 21268
mp 771 21262 21269
intro 21270
imp 758 89
all 21272
= 15950 17
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
imp 1028 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
* 193 5
spec 748 21284 2572
spec 21283 17 21285
imp 1036 89
all 21287
imp 21288 89
spec 21287 1 2572
imp 15957 1036
* 813 1
+ 21292 5
= 21293 423
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 3306 21298
imp 21299 89
imp 21300 3315
all 21301
= 751 273
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
imp 312 21307
imp 21308 89
= 273 314
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
imp 312 21314
imp 21315 89
imp 21309 21316
all 21317
all 21318
spec 762 112 2572
spec 21319 17 21320
spec 21302 5 21321
spec 21291 1 21322
mp 758 21323 2572
mp 321 21290 21324
intro 21325
mp 21289 2572 21326
intro 21327
gen 21328
mp 21273 21286 21329
intro 21330
dne 21331
gen 21332
gen 21333
gen 21334
mp 769 21271 21335
intro 21336
mp 757 2572 16080
intro 21338
dne 21339
mp 312 2572 21340
mp 755 2572 2572
intro 21342
intro 21343
mp 757 2572 21344
intro 21345
dne 21346
spec 267 1 2572
= 1 16093
subst 21349 751 127 2572 16101
subst 12378 751 314 16102 21350
mp 315 21348 21351
intro 21352
mp 269 2572 21353
intro 21354
gen 21355
mp 754 21347 21356
intro 21357
dne 21358
mp 318 21341 21359
intro 21360
intro 21361
gen 21362
gen 21363
gen 21364
gen 21365
mp 763 21337 21366
intro 21367
= 737 168
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 735 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 747 21378
all 21379
= 7 168
imp 21381 89
all 21382
imp 21383 89
+ 1552 5
= 21385 0
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
imp 21384 21390
imp 21391 89
imp 21392 89
all 21393
imp 21394 89
ind 747
+ 58 0
= 21397 0
imp 21398 89
all 21399
imp 21400 89
imp 21401 89
imp 235 21402
imp 21403 89
spec 21393 0 2572
mp 235 2572 19692
* 193 0
+ 21407 0
= 21408 0
spec 21399 0 2572
* 6 0
+ 21411 0
= 21412 1
mul0 193
law 21414
add0 21407
law 21416
subst 21413 21407 0 21415 21417
mp 21409 21410 21418
intro 21419
mp 21401 21406 21420
intro 21421
mp 21404 21405 21422
intro 21423
mp 21395 21396 21424
+ 983 5
= 21426 256
imp 21427 89
all 21428
imp 21429 89
imp 21430 89
imp 6793 21431
imp 21432 89
imp 21433 89
all 21434
imp 21435 89
mp 741 2572 2572
intro 21437
intro 21438
mp 743 2572 21439
intro 21440
dne 21441
+ 8487 5
= 21443 384
imp 21444 89
all 21445
imp 21446 89
imp 21447 89
imp 2451 21448
imp 21449 89
imp 21450 89
all 21451
imp 21452 89
= 6 256
imp 21454 89
= 5777 384
imp 21456 89
all 21457
imp 21458 89
+ 983 168
= 21460 256
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
imp 21459 21465
imp 21466 89
spec 21451 6 2572
imp 19722 89
imp 21469 5840
imp 12978 21470
spec 210 6 2572
spec 21471 256 21472
mp 15333 21473 2572
mp 21455 21474 2572
mp 21459 2572 21475
+ 736 6
= 21477 168
spec 21462 1 2572
+ 980 168
= 21480 1
s 737
s 16123
= 21483 193
refl 21482
law 21485
subst 21484 737 17 2572 21486
addS 736 5
law 21488
subst 21481 21482 168 21487 21489
mp 21478 21479 21490
intro 21491
mp 21464 21476 21492
intro 21493
mp 21467 21468 21494
intro 21495
mp 21453 2572 21496
intro 21497
+ 983 0
= 21499 256
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
imp 8352 21504
imp 21505 89
spec 21451 0 2572
spec 235 112 2572
mp 8352 2572 21508
* 256 193
+ 21510 0
= 21511 168
spec 21501 193 2572
+ 16526 0
= 21514 1
+ 736 256
= 16371 1
+ 64 1
+ 64 168
= 21518 21519
= 1 384
= 1 168
refl 6
law 21523
subst 21522 6 256 2572 21524
refl 256
law 21526
subst 21521 256 6 21525 21527
+ 58 6
refl 21529
law 21530
subst 21520 6 256 21528 21531
subst 21517 21477 168 21490 21532
mulS 256 1
law 21534
add0 21510
law 21536
subst 21515 21510 21516 21535 21537
subst 21515 21516 168 21533 21538
mp 21512 21513 21539
intro 21540
mp 21503 21509 21541
intro 21542
mp 21506 21507 21543
intro 21544
mp 21453 2572 21545
intro 21546
mp 21455 21498 21547
intro 21548
dne 21549
mp 21453 2572 21550
intro 21551
gen 21552
mp 740 21442 21553
intro 21554
dne 21555
intro 21556
mp 743 2572 16262
intro 21558
dne 21559
mp 735 21557 21560
mp 21436 2572 21561
intro 21562
gen 21563
mp 746 2572 21564
intro 21565
dne 21566
intro 21567
gen 21568
mp 21380 21425 21569
gen 21570
mp 749 21368 21571
intro 21572
imp 5845 717
imp 678 21574
all 21575
imp 21576 721
imp 21577 89
imp 21578 89
imp 678 21579
imp 21580 89
imp 21581 89
all 21582
imp 21583 89
imp 729 21584
all 21585
imp 4911 717
imp 678 21587
all 21588
imp 21589 200
imp 21590 89
imp 21591 89
imp 678 21592
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
ind 729
= 59 168
imp 21599 89
all 21600
imp 21601 89
imp 4911 21602
imp 678 21603
all 21604
imp 102 89
imp 21605 21606
imp 21607 89
imp 21608 89
imp 235 21609
imp 21610 89
spec 21595 193 2572
= 231 0
imp 21613 89
all 21614
imp 21615 89
spec 181 0 2572
imp 108 678
imp 674 21618
all 21619
spec 125 51 2572
spec 21620 1 21621
spec 21619 0 21622
mp 678 21623 2572
mp 4911 21624 2572
mp 21616 21617 21625
intro 21626
dne 21627
intro 21628
intro 21629
gen 21630
mp 21605 2572 21631
mp 102 21632 15932
intro 21633
mp 21608 21406 21634
intro 21635
mp 21611 21612 21636
intro 21637
mp 21597 21598 21638
= 8 384
imp 21640 89
all 21641
imp 21642 89
imp 21643 717
imp 678 21644
all 21645
imp 1047 89
imp 21646 21647
imp 21648 89
imp 21649 89
imp 678 21650
imp 21651 89
imp 21652 89
all 21653
imp 21654 89
* 5 168
= 231 21656
imp 21657 89
all 21658
imp 21659 89
* 17 256
= 59 21661
imp 21662 89
all 21663
imp 21664 89
imp 5845 21665
imp 678 21666
all 21667
= 113 21656
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
imp 21668 21673
imp 21674 89
imp 21675 89
imp 21660 21676
imp 21677 89
spec 21653 20948 2572
= 231 168
imp 21680 89
all 21681
imp 21682 89
spec 685 1 2572
spec 684 6 21684
mp 678 21685 2572
spec 235 5 2572
mp 21683 21686 21687
mp 21660 2572 21688
imp 21522 89
= 70 112
imp 21691 89
all 21692
imp 21693 89
= 70 148
imp 21695 89
all 21696
imp 21697 89
imp 21694 21698
spec 698 1 2572
spec 697 5 21700
spec 21699 168 21701
imp 796 848
imp 678 21703
spec 21704 1 2572
mp 678 21705 2572
spec 700 17 4101
spec 209 168 4099
mp 5845 21708 2572
mp 21690 21709 2572
mp 735 21707 21710
mp 713 21706 21711
mp 717 21702 21712
mp 21665 2572 21713
intro 21714
= 64 21656
spec 21663 5 2572
= 11070 21661
subst 4149 1 168 2572 4151
* 1 256
= 736 21720
spec 66 168 2572
spec 21721 5 21722
subst 21718 168 1 21719 21723
mp 21716 21717 21724
intro 21725
mp 21665 2572 21726
intro 21727
mp 21690 21715 21728
intro 21729
dne 21730
intro 21731
intro 21732
gen 21733
mp 21668 2572 21734
= 8 21656
imp 21736 89
all 21737
imp 21738 89
spec 15123 1 15124
spec 16766 20948 21740
mp 121 21741 2572
spec 708 1 2572
spec 707 6 21743
mp 21683 21744 21687
mp 21739 21742 21745
mp 21672 21735 21746
intro 21747
mp 21675 21689 21748
intro 21749
mp 21678 21679 21750
intro 21751
intro 21752
mp 121 2572 2572
intro 21754
intro 21755
mp 722 2572 21756
intro 21757
dne 21758
mp 121 21753 21759
intro 21760
mp 720 2572 2572
intro 21762
intro 21763
mp 722 2572 21764
intro 21765
dne 21766
mp 720 21761 21767
intro 21768
mp 723 2572 2572
intro 21770
intro 21771
mp 725 2572 21772
intro 21773
dne 21774
mp 723 21769 21775
intro 21776
mp 725 2572 15294
intro 21778
dne 21779
mp 678 21777 21780
intro 21781
mp 726 21782 2572
mp 21655 2572 21783
intro 21784
gen 21785
mp 728 2572 21786
intro 21787
dne 21788
intro 21789
gen 21790
mp 21586 21639 21791
gen 21792
mp 731 21573 21793
intro 21794
+ 17275 1
= 21796 69
imp 21797 89
all 21798
imp 21799 89
= 25 17275
imp 21801 89
all 21802
imp 21803 89
= 113 18046
imp 21805 89
all 21806
imp 21807 89
+ 18046 1
= 21809 5
imp 21810 89
all 21811
imp 21812 89
imp 21813 121
imp 21808 21814
spec 16767 7229 16768
spec 21815 59 21816
= 5 7229
spec 16619 7229 16620
= 1 17275
refl 7229
law 21821
subst 21820 7229 5 17293 21822
mp 21818 21819 21823
mp 21804 21817 21824
= 21809 148
imp 21826 89
all 21827
imp 21828 89
imp 678 21829
imp 6557 21830
= 147 18057
imp 21832 89
all 21833
imp 21834 89
imp 108 21835
imp 6613 21836
all 21837
= 2829 112
imp 21839 89
all 21840
imp 21841 89
+ 7403 1
= 21843 148
imp 21844 89
all 21845
imp 21846 89
imp 108 21847
imp 21842 21848
all 21849
all 21850
spec 157 5 2572
spec 21851 5 21852
spec 21838 51 21853
spec 21831 1 21854
mp 6949 21855 15327
mp 678 21856 2572
mp 21800 21825 21857
intro 21858
gen 21859
gen 21860
mp 709 21795 21861
intro 21862
+ 19725 1
= 21864 19723
imp 21865 89
all 21866
imp 21867 89
= 9804 18
imp 21869 89
all 21870
imp 21871 89
imp 21872 16764
all 21873
spec 166 5 2572
spec 21874 1 21875
spec 164 51 21876
= 169 19723
imp 21878 89
all 21879
imp 21880 89
= 21864 168
imp 21882 89
all 21883
imp 21884 89
+ 18190 1
= 21886 256
imp 21887 89
all 21888
imp 21889 89
= 21886 5
imp 21891 89
all 21892
imp 21893 89
imp 12978 21894
imp 21890 21895
+ 17430 1
= 21897 17
imp 21898 89
all 21899
imp 21900 89
= 21897 5
imp 21902 89
all 21903
imp 21904 89
imp 108 21905
imp 21901 21906
all 21907
spec 125 19723 2572
spec 21908 6 21909
spec 21896 19751 21910
= 19723 6
imp 19727 21894
spec 110 19723 2572
spec 21913 6 21914
subst 21522 6 9370 19740 21524
subst 19727 9370 6 21916 19724
mp 21912 21915 21917
mp 21885 21911 21918
= 7 19723
imp 21920 89
all 21921
imp 21922 89
= 422 168
imp 21924 89
all 21925
imp 21926 89
imp 186 12978
imp 21927 21928
spec 12983 193 12984
spec 21929 19751 21930
mp 173 21931 2572
= 193 19751
imp 19750 186
spec 110 193 2572
spec 21934 19751 21935
subst 19754 19751 231 19753 19768
subst 19750 231 19751 21937 19770
mp 21933 21936 21938
mp 21923 21932 21939
mp 21881 21919 21940
mp 21868 21877 21941
intro 21942
gen 21943
gen 21944
mp 702 21863 21945
intro 21946
= 10806 781
imp 21948 89
all 21949
imp 21950 89
* 112 64
= 21952 69
spec 21949 64 2572
* 127 7398
= 21955 1
* 687 5
* 18057 17
= 21958 11070
refl 21957
law 21960
subst 21959 687 17 2572 21961
= 1 21958
spec 10791 1 10792
spec 18092 5 21964
subst 21963 21957 21952 21965 21961
subst 21956 21957 69 21962 21966
mp 21953 21954 21967
intro 21968
mp 21951 2572 21969
intro 21970
gen 21971
mp 690 2572 21972
intro 21973
dne 21974
intro 21975
gen 21976
gen 21977
gen 21978
mp 699 21947 21979
intro 21980
+ 19288 1
= 21982 69
imp 21983 89
all 21984
imp 21985 89
= 231 19288
imp 21987 89
all 21988
imp 21989 89
= 21982 5
imp 21991 89
all 21992
imp 21993 89
imp 21994 678
imp 21990 21995
spec 21620 19288 21621
spec 21996 59 21997
= 51 19288
= 51 1
imp 22000 678
spec 110 51 2572
spec 22001 19288 22002
= 1 19288
refl 19288
law 22005
subst 22004 19288 51 19303 22006
mp 21999 22003 22007
mp 21990 21998 22008
= 21982 148
imp 22010 89
all 22011
imp 22012 89
imp 678 22013
imp 910 22014
= 16824 18057
imp 22016 89
all 22017
imp 22018 89
imp 108 22019
imp 792 22020
all 22021
spec 16839 5 16840
spec 22022 51 22023
spec 22015 1 22024
mp 674 22025 2572
mp 678 22026 2572
mp 21986 22009 22027
intro 22028
intro 22029
gen 22030
gen 22031
mp 686 21981 22032
intro 22033
= 51 294
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
imp 293 22039
imp 22040 89
= 51 314
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
imp 312 22046
imp 22047 89
= 51 333
imp 22049 89
all 22050
imp 22051 89
imp 22052 89
imp 331 22053
imp 22054 89
imp 22048 22055
imp 655 22056
all 22057
all 22058
imp 22041 89
imp 22059 22060
imp 22061 89
imp 22062 89
imp 22041 22063
imp 22064 89
imp 22065 89
all 22066
imp 22067 89
spec 668 51 2572
s 19288
= 289 22070
imp 22071 89
all 22072
imp 22073 89
* 1 22070
+ 22075 51
= 51 22076
imp 22077 89
all 22078
imp 22079 89
imp 22080 89
imp 22074 22081
imp 22082 89
* 168 51
s 22084
= 7 22085
imp 22086 89
all 22087
imp 22088 89
* 1 22085
+ 22090 5
= 51 22091
imp 22092 89
all 22093
imp 22094 89
imp 22095 89
imp 22089 22096
imp 22097 89
* 325 51
s 22099
= 324 22100
imp 22101 89
all 22102
imp 22103 89
* 1 22100
+ 22105 322
= 51 22106
imp 22107 89
all 22108
imp 22109 89
imp 22110 89
imp 22104 22111
imp 22112 89
imp 22098 22113
imp 655 22114
all 22115
all 22116
imp 22083 89
imp 22117 22118
imp 22119 89
imp 22120 89
imp 22083 22121
imp 22122 89
spec 22066 51 2572
+ 288 0
= 22125 22070
spec 22072 0 2572
= 22125 1
+ 51 51
= 1 22070
= 22070 1
= 1 22129
= 22129 1
+ 51 0
s 22134
= 22135 193
refl 22135
law 22137
subst 22136 22134 51 6801 22138
addS 51 0
law 22140
subst 22133 22135 288 22139 22141
refl 22129
law 22143
subst 22132 22129 288 22142 22144
= 22070 193
refl 22070
law 22147
subst 22146 19288 51 19303 22148
subst 22131 288 22129 22145 22149
subst 22130 22070 22129 22150 22148
+ 22129 0
add0 22129
law 22153
= 22125 19756
refl 22125
law 22156
subst 22155 288 22129 22145 22157
subst 22128 22152 22129 22154 22158
subst 22128 22129 22070 22151 22159
mp 22126 22127 22160
intro 22161
mp 22074 2572 22162
* 0 22070
+ 22164 51
= 51 22165
spec 22078 0 2572
= 1 22165
= 22165 1
+ 0 51
spec 3 51 2572
= 22165 19751
= 22164 1
* 0 22129
spec 49 22129 2572
= 22164 48
refl 22164
law 22177
subst 22176 22070 22129 22150 22178
subst 22173 22174 0 22175 22179
refl 22165
law 22181
subst 22172 22164 0 22180 22182
subst 22169 22170 51 22171 22183
subst 22168 22165 51 22184 22182
mp 22166 22167 22185
intro 22186
mp 22080 22163 22187
intro 22188
mp 22083 2572 22189
mp 22117 2572 15377
mp 22083 22191 22189
intro 22192
mp 22120 22190 22193
intro 22194
mp 22123 22124 22195
intro 22196
mp 22068 22069 22197
intro 22198
mp 670 22034 22199
intro 22200
mp 546 2572 4767
spec 12983 1 12984
spec 18799 5 22203
mp 186 22204 2572
mp 204 22205 2572
mp 6944 15363 22206
intro 22207
dne 22208
intro 22209
mp 645 22202 22210
intro 22211
intro 22212
gen 22213
gen 22214
mp 651 22201 22215
intro 22216
= 0 244
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
imp 242 22222
imp 22223 89
= 0 265
imp 22225 89
all 22226
imp 22227 89
imp 22228 89
imp 262 22229
imp 22230 89
imp 5337 191
imp 2640 460
imp 22233 89
imp 22234 89
imp 5344 22235
imp 22236 89
imp 22237 89
all 22238
imp 22239 89
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
all 22244
imp 22245 89
imp 22246 89
all 22247
imp 22248 89
imp 5343 22249
imp 22250 89
imp 22232 22251
imp 22252 89
imp 22253 494
imp 22254 89
imp 22255 89
all 22256
imp 22257 89
= 0 510
imp 22259 89
all 22260
imp 22261 89
imp 22262 89
imp 508 22263
imp 22264 89
imp 22265 89
imp 22258 22266
imp 22267 89
imp 22268 89
imp 22231 22269
imp 22270 89
imp 22271 89
all 22272
imp 22273 89
imp 22274 89
all 22275
imp 22276 89
imp 255 22277
all 22278
imp 22279 89
imp 22224 22280
imp 22281 89
imp 22282 89
imp 22224 22283
imp 22284 89
imp 22285 89
all 22286
imp 22287 89
spec 541 0 2572
* 51 0
s 22290
= 231 22291
imp 22292 89
all 22293
imp 22294 89
* 1 22291
+ 22296 0
= 0 22297
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
imp 22295 22302
imp 22303 89
* 256 0
s 22305
= 169 22306
imp 22307 89
all 22308
imp 22309 89
* 1 22306
+ 22311 17
= 0 22312
imp 22313 89
all 22314
imp 22315 89
imp 22316 89
imp 22310 22317
imp 22318 89
* 502 0
s 22320
= 501 22321
imp 22322 89
all 22323
imp 22324 89
* 1 22321
+ 22326 18
= 0 22327
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
imp 22325 22332
imp 22333 89
imp 22334 89
imp 2301 22335
imp 22336 89
imp 22337 89
imp 22319 22338
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
all 22344
imp 22345 89
imp 255 22346
all 22347
imp 22348 89
imp 22304 22349
imp 22350 89
imp 22351 89
imp 22304 22352
imp 22353 89
spec 22286 0 2572
spec 235 22290 2572
mp 22295 2572 22356
* 0 22291
+ 22358 0
= 0 22359
spec 22299 0 2572
= 1 22359
= 22359 1
+ 0 0
= 22359 19756
= 22358 1
* 0 51
spec 49 51 2572
= 22358 48
= 22291 193
mul0 51
law 22371
refl 22291
law 22373
subst 22370 22290 0 22372 22374
refl 22358
law 22376
subst 22369 22291 51 22375 22377
subst 22366 22367 0 22368 22378
refl 22359
law 22380
subst 22365 22358 0 22379 22381
subst 22363 22364 0 6879 22382
subst 22362 22359 0 22383 22381
mp 22360 22361 22384
intro 22385
mp 22301 22357 22386
intro 22387
mp 22304 2572 22388
mp 22348 22389 18810
intro 22390
mp 22351 22389 22391
intro 22392
mp 22354 22355 22393
intro 22394
mp 22288 22289 22395
intro 22396
gen 22397
mp 544 22217 22398
intro 22399
imp 97 235
spec 175 0 2572
spec 22401 1 22402
mp 97 22403 4943
gen 22404
mp 236 22400 22405
intro 22406
imp 117 89
= 221 220
* 112 193
= 220 22410
imp 22411 5886
imp 1878 22412
= 22410 221
= 112 5
imp 22414 22415
imp 16764 22416
all 22417
spec 226 5 2572
spec 22418 17 22419
spec 22413 1 22420
imp 21647 796
spec 206 17 2572
spec 22422 5 22423
mp 22408 22424 2572
mp 807 22421 22425
* 112 6
= 1 22427
refl 220
law 22429
subst 22428 220 221 2572 22430
mp 22409 22426 22431
subst 6548 5 17 22432 6779
mp 37 2572 22433
intro 22434
= 22410 220
imp 22436 5884
imp 132 22437
* 127 193
= 22439 221
= 127 5
imp 22440 22441
imp 15120 22442
all 22443
spec 226 17 2572
spec 22444 5 22445
spec 22438 1 22446
mp 117 22447 2572
mp 222 22448 2572
mp 37 2572 22449
intro 22450
mp 22408 22435 22451
intro 22452
dne 22453
intro 22454
gen 22455
gen 22456
gen 22457
mp 230 22407 22458
intro 22459
= 20948 0
= 127 128
= 1 7056
refl 6987
law 22464
subst 22463 6987 112 18197 22465
subst 22462 0 1 4977 22466
subst 7389 113 17 2572 22467
intro 22468
= 21518 0
= 11059 0
imp 22471 191
spec 218 64 2572
spec 22472 1 22473
+ 7398 5
= 22475 1
= 1 21656
mulS 1 5
law 22478
refl 20948
law 22480
subst 22477 20948 21518 22479 22481
subst 22476 20948 0 2572 22482
mp 22470 22474 22483
mp 191 22469 22484
intro 22485
+ 22427 20948
+ 22427 0
= 22487 22488
+ 1 21656
= 22490 19756
= 21656 0
imp 22491 22492
+ 1 21661
= 22494 13
= 21661 5
imp 22495 22496
all 22497
spec 46 20948 2572
spec 22498 0 22499
spec 22493 22427 22500
* 127 168
+ 22502 21656
= 22503 1
* 113 6
* 9803 168
= 22506 1
* 17 6
* 112 168
= 22509 1
+ 22502 0
= 1 22511
add0 22427
law 22513
refl 22488
law 22515
subst 22512 22488 22427 22514 22516
= 1 22502
refl 22427
law 22519
subst 22518 22427 22508 2572 22520
subst 22510 22427 22488 22517 22521
* 1 168
= 22506 22523
refl 22505
law 22525
subst 22524 113 17 2572 22526
subst 22507 22508 22488 22522 22527
+ 10293 112
+ 64 22529
+ 1 22530
= 1 22506
* 15130 9370
+ 5 127
* 22534 19707
= 22535 1
+ 1 64
+ 22537 22529
+ 19982 1
+ 5 11059
= 22539 22540
spec 22 64 17222
spec 22541 22529 22542
* 1 9370
* 112 9370
+ 22544 22545
* 5 19707
* 127 19707
+ 22547 22548
= 22549 1
+ 22537 22545
+ 19982 22548
= 22552 22539
= 22548 1
+ 112 10293
spec 17648 10293 17649
+ 18046 148
* 127 51
+ 22558 146
= 22559 1
+ 112 148
+ 127 146
= 22562 128
refl 22561
law 22564
subst 22563 148 10293 18567 22565
= 22559 20292
spec 53 112 2572
refl 22557
law 22569
subst 22567 18046 112 22568 22570
subst 22560 22561 22555 22566 22571
* 127 231
+ 22558 10806
= 22573 22574
spec 20060 51 20061
spec 22575 5 22576
subst 22554 22557 22555 22572 22577
subst 22554 22555 22529 22556 22578
refl 22551
law 22580
subst 22553 22545 22529 22579 22581
+ 1 22548
= 22549 22583
= 22547 1
+ 52 64
+ 7229 7398
+ 1 7398
= 22587 22588
refl 22586
law 22590
subst 22589 52 1 7232 22591
spec 17335 5 17336
subst 22585 22586 22537 22592 22593
refl 22546
law 22595
subst 22584 22544 22537 22594 22596
subst 22550 22551 22538 22582 22597
* 22534 1
+ 59 10806
= 22599 22600
spec 79 112 17346
spec 22601 9370 22602
subst 22536 22546 22538 22598 22603
subst 22536 22538 22531 22543 22604
* 15130 6
* 22534 168
= 22607 22599
refl 22606
law 22609
subst 22608 6 9370 19740 22610
spec 17648 1 17649
subst 22524 113 15130 22612 22526
subst 22507 22606 22533 22611 22613
subst 22507 22533 22531 22605 22614
subst 22532 22505 22531 22615 22526
+ 22529 22537
+ 10339 127
+ 22618 19982
= 22619 1
+ 64 112
+ 1 22621
+ 10293 22622
+ 7398 127
+ 5 22624
+ 10339 22625
= 22626 1
+ 10293 22621
+ 1 22628
+ 10339 22624
+ 5 22630
= 22631 8
+ 10339 11059
+ 7398 19166
= 22633 22634
spec 20184 64 20185
spec 22635 112 22636
refl 22629
law 22638
subst 22632 22628 22530 22637 22639
spec 20184 1 20185
spec 19168 22621 22641
subst 22627 22629 22531 22640 22642
+ 112 22537
+ 10293 22644
+ 127 19982
+ 10339 22646
= 22647 19166
= 22646 1
+ 112 64
+ 1 22650
+ 127 7398
+ 5 22652
= 22653 8
spec 17648 64 17649
refl 22651
law 22656
subst 22654 22650 22621 22655 22657
spec 17669 64 17670
subst 22649 22651 22622 22658 22659
refl 22645
law 22661
subst 22648 22644 22622 22660 22662
+ 22618 1
+ 10339 128
= 22664 22665
+ 10295 5
+ 22667 1
= 22668 20180
all 22669
spec 23 10293 2572
spec 22670 112 22671
spec 22666 22537 22672
subst 22620 22645 22623 22663 22673
subst 22620 22623 22531 22643 22674
+ 22529 20948
+ 22618 21656
= 22677 22664
= 21656 1
= 21656 59
subst 22680 6 9370 19740 22481
subst 22679 22544 22537 22594 22681
refl 22676
law 22683
subst 22678 20948 22537 22682 22684
= 22503 22490
= 22502 1
= 22502 10806
subst 22688 6 9370 19740 22520
subst 22687 22545 22529 22579 22689
refl 22487
law 22691
subst 22686 22427 22529 22690 22692
subst 22504 22676 22617 22685 22693
subst 22504 22617 22531 22675 22694
subst 22504 22531 22505 22616 22695
subst 22504 22505 22488 22528 22696
mp 22489 22501 22697
mp 22461 22486 22698
mp 5884 2572 22699
intro 22700
gen 22701
mp 116 2572 22702
intro 22703
dne 22704
intro 22705
intro 22706
gen 22707
gen 22708
gen 22709
mp 227 22460 22710
intro 22711
+ 5 193
= 22713 0
= 193 0
imp 22714 22715
imp 217 22716
all 22717
= 19756 0
imp 22719 545
ind 217
mp 22720 22721 4767
= 9 0
nz 8
law 22724
= 500 1
+ 17 6
= 1 22727
addS 5 1
law 22729
refl 22713
law 22731
subst 22728 22713 9 22730 22732
subst 22726 22713 0 2572 22733
mp 22723 22725 22734
intro 22735
dne 22736
intro 22737
intro 22738
gen 22739
mp 22718 22722 22740
gen 22741
mp 219 22712 22742
intro 22743
spec 14323 1 14324
mp 108 22745 2572
mp 187 22746 2572
mp 186 22204 22747
mp 204 22748 2572
mp 6944 15363 22749
intro 22750
dne 22751
intro 22752
intro 22753
gen 22754
gen 22755
mp 215 22744 22756
intro 22757
spec 1871 1 2572
= 5987 1
= 1 133
refl 135
law 22762
subst 22761 135 17 2572 22763
subst 5908 17 135 22764 5910
= 5987 128
+ 51 15130
+ 112 193
+ 127 6
= 1 22769
= 22769 1
+ 112 231
+ 127 9370
= 22773 1
+ 51 113
+ 51 9803
= 22776 231
refl 22775
law 22778
subst 22777 113 15130 22612 22779
+ 127 231
+ 51 128
= 22781 22782
spec 17660 51 17661
spec 22783 1 22784
subst 22774 22775 22767 22780 22785
= 22769 128
refl 22768
law 22788
subst 22787 193 231 19770 22789
subst 22771 22772 22767 22786 22790
subst 22770 22768 22767 22791 22789
+ 18001 1
+ 17408 5
= 22794 1
+ 17408 1
= 22796 22782
spec 9374 112 9375
spec 22797 1 22798
subst 22795 22775 22767 22780 22799
= 5987 13
refl 422
law 22802
subst 22801 256 18001 18207 22803
subst 22760 22793 22767 22800 22804
subst 22760 22767 22768 22792 22805
subst 22766 193 5 20502 22806
subst 22760 135 17 22765 22807
mp 1836 22759 22808
intro 22809
mp 1873 2572 22810
intro 22811
gen 22812
mp 196 4990 22813
intro 22814
dne 22815
mp 1839 2572 22816
intro 22817
= 112 113
= 1 6987
refl 6979
law 22821
subst 22820 6979 17 20130 22822
subst 22819 0 1 4977 22823
subst 5888 25 5 2572 22824
mp 37 2572 22825
intro 22826
dne 22827
mp 1839 2572 22828
intro 22829
mp 192 22818 22830
intro 22831
dne 22832
mp 1839 2572 22833
intro 22834
gen 22835
mp 107 2572 22836
intro 22837
dne 22838
intro 22839
intro 22840
gen 22841
gen 22842
mp 211 22758 22843
intro 22844
imp 1463 5786
all 22846
imp 206 22847
all 22848
imp 97 89
imp 22850 4911
all 22851
ind 206
mp 97 2572 4943
intro 22854
dne 22855
intro 22856
gen 22857
mp 22852 22853 22858
spec 175 1 2572
spec 174 17 22860
spec 22422 1 2572
= 385 6
imp 22863 89
all 22864
imp 22865 89
imp 1047 22866
spec 175 17 2572
spec 22867 1 22868
mp 121 22869 2572
subst 4030 193 5 20502 22870
mp 1839 2572 22871
intro 22872
mp 721 22862 22873
mp 713 22861 22874
subst 21643 193 5 20502 22875
mp 4799 2572 22876
intro 22877
gen 22878
mp 196 4990 22879
intro 22880
dne 22881
mp 5786 2572 22882
intro 22883
spec 97 6 2572
subst 5845 0 1 4977 22885
mp 5786 2572 22886
intro 22887
mp 192 22884 22888
intro 22889
dne 22890
intro 22891
gen 22892
intro 22893
gen 22894
mp 22849 22859 22895
mp 207 22845 22896
intro 22897
imp 22715 89
= 6 193
imp 22900 89
all 22901
imp 22902 89
imp 22899 22903
imp 198 22904
all 22905
imp 545 89
= 0 193
imp 22908 89
all 22909
imp 22910 89
imp 22907 22911
ind 198
mp 545 2572 4766
intro 22914
dne 22915
intro 22916
mp 22912 22913 22917
= 193 193
spec 22901 1 2572
refl 193
law 22921
mp 22919 22920 22922
intro 22923
intro 22924
intro 22925
gen 22926
mp 22906 22918 22927
mp 199 22898 22928
intro 22929
spec 110 1 2572
spec 109 5 22931
subst 6548 5 1 2572 6779
mp 4149 22932 22933
mp 204 22205 22934
mp 6944 15363 22935
intro 22936
intro 22937
gen 22938
gen 22939
mp 190 22930 22940
intro 22941
nz 1
law 22943
= 22713 6977
+ 1 6
= 22946 19756
= 6 0
imp 22947 22948
+ 1 168
= 22950 13
= 168 5
imp 22951 22952
all 22953
spec 46 193 2572
spec 22954 0 22955
spec 22949 5 22956
= 22727 1
= 1 6979
refl 6977
law 22960
subst 22959 6977 5 7224 22961
subst 19706 5 6977 22962 2572
+ 17 9370
= 22964 1
+ 17 231
= 22966 19716
spec 17503 51 17504
spec 22967 1 22968
subst 22965 9372 19703 19714 22969
= 22727 25
subst 22971 193 231 19770 22732
subst 22958 18661 19703 22970 22972
subst 22958 19703 7 19745 22973
subst 22958 7 6977 22963 22974
mp 22945 22957 22975
mp 22715 22944 22976
mp 89 2572 22977
intro 22978
gen 22979
mp 179 2572 22980
intro 22981
dne 22982
intro 22983
gen 22984
mp 182 22942 22985
intro 22986
spec 21925 1 2572
+ 256 5
= 22989 193
= 1 135
refl 25
law 22992
subst 22991 25 5 2572 22993
subst 6548 5 25 22994 6779
= 22989 1
+ 51 42
s 25
= 1 3913
= 3913 1
+ 42 51
+ 5 112
+ 23002 51
= 23003 1
+ 1 19707
spec 18662 17 18664
+ 1 19725
+ 5 18190
= 23008 8
refl 23007
law 23010
subst 23009 19725 19707 20125 23011
+ 23002 1
= 23013 17501
spec 22 17 17222
spec 23014 51 23015
subst 23004 23007 23005 23012 23016
subst 23004 23005 22997 23006 23017
s 42
= 1 23003
+ 42 0
s 23021
+ 23002 0
s 23023
= 23024 193
add0 42
law 23026
refl 23022
law 23028
subst 23025 23021 42 23027 23029
addS 42 0
law 23031
subst 23004 23022 23019 23030 23032
refl 23001
law 23034
subst 23020 23001 23019 23033 23035
= 3913 193
spec 15131 1 15132
refl 22998
law 23039
subst 23037 25 42 23038 23040
subst 23000 23019 23001 23036 23041
subst 23000 23001 22997 23018 23042
subst 22999 22998 22997 23043 23040
+ 18001 5
= 23045 1
+ 51 135
= 23047 231
refl 19716
law 23049
subst 23048 25 42 23038 23050
= 22793 22775
spec 9374 17 9375
spec 23052 1 23053
subst 23046 19716 22997 23051 23054
= 22989 13
refl 169
law 23057
subst 23056 168 19707 20140 23058
subst 22996 19715 22997 23055 23059
subst 22996 22997 22998 23044 23060
subst 22990 25 5 22995 23061
mp 170 22988 23062
intro 23063
mp 21927 2572 23064
intro 23065
gen 23066
mp 107 2572 23067
intro 23068
dne 23069
intro 23070
gen 23071
gen 23072
mp 176 22987 23073
intro 23074
spec 130 1 2572
+ 113 5
= 23077 18
= 9804 113
= 9803 112
imp 23079 23080
= 14826 8
= 14825 5
imp 23082 23083
all 23084
spec 40 113 2572
spec 23085 17 23086
spec 23081 5 23087
+ 9803 17
= 23089 1
+ 1 23002
+ 133 5
= 1 23092
= 23092 1
+ 17 127
+ 23095 5
= 23096 1
+ 5 15130
spec 32 112 17519
+ 17 9803
= 23100 25
refl 17501
law 23102
subst 23101 113 15130 22612 23103
+ 23095 1
+ 17 128
= 23105 23106
spec 17181 112 17182
spec 23107 1 23108
subst 23097 17501 23098 23104 23109
subst 23097 23098 23091 23099 23110
= 23092 13
spec 17648 5 17649
refl 159
law 23114
subst 23112 135 23002 23113 23115
subst 23094 23013 23091 23111 23116
subst 23093 159 23091 23117 23115
+ 15130 5
+ 22534 17
= 23120 1
+ 1 135
+ 5 133
= 23123 8
refl 23122
law 23125
subst 23124 135 23002 23113 23126
+ 22534 1
= 23128 17668
spec 22 112 17222
spec 23129 5 23130
subst 23121 23122 23091 23127 23131
= 23089 42
refl 23077
law 23134
subst 23133 113 15130 22612 23135
subst 23090 23119 23091 23132 23136
subst 23090 23091 159 23118 23137
subst 23090 159 18 2572 23138
mp 23078 23088 23139
mp 114 23076 23140
intro 23141
mp 132 2572 23142
intro 23143
gen 23144
mp 162 2572 23145
intro 23146
dne 23147
intro 23148
gen 23149
gen 23150
gen 23151
mp 167 23075 23152
intro 23153
+ 10795 1
= 23155 146
imp 23156 89
all 23157
imp 23158 89
+ 10797 1
= 23160 10795
imp 23161 89
all 23162
imp 23163 89
+ 10293 10806
+ 10795 23165
= 23166 146
spec 23162 23165 2572
+ 10339 64
+ 10797 23169
= 23170 7432
= 1 17079
refl 892
law 23173
subst 23172 892 127 2572 23174
subst 12329 127 892 23175 12468
* 17079 5
+ 10339 23177
+ 10797 23178
* 17079 1
= 23179 23180
= 1 9803
refl 113
law 23183
subst 23182 113 17 2572 23184
subst 5908 17 113 23185 5910
= 23179 1
+ 10293 10295
+ 10835 23188
+ 64 23189
* 892 113
* 17079 9803
= 1 23192
= 23192 1
+ 5 263
* 23195 15130
+ 17 423
* 23197 22534
= 23198 1
+ 64 10293
+ 10835 10295
+ 23200 23201
+ 7398 10339
+ 8192 10312
+ 23203 23204
= 23205 1
+ 10293 23201
+ 64 23207
+ 10339 23204
+ 7398 23209
= 23210 11059
+ 10339 17153
+ 8192 19166
= 23212 23213
spec 20184 10835 20185
spec 23214 10295 23215
refl 23208
law 23217
subst 23211 23207 23189 23216 23218
+ 23203 1
= 23220 22634
spec 11972 10293 11973
spec 23221 23201 23222
subst 23206 23208 23190 23219 23223
* 5 15130
* 263 15130
+ 23225 23226
* 17 22534
* 423 22534
+ 23228 23229
= 23230 1
+ 23200 23226
+ 23203 23229
= 23233 23220
= 23229 1
+ 10843 10795
+ 8200 10797
= 23237 1
+ 10835 10795
+ 8192 10797
= 23240 17153
refl 23239
law 23242
subst 23241 10795 10295 10800 23243
+ 1 10797
= 23237 23245
refl 23236
law 23247
subst 23246 10843 10835 10848 23248
subst 23238 23239 23201 23244 23249
* 423 8
+ 8200 7381
= 23251 23252
spec 10923 1 10924
spec 23253 112 23254
subst 23235 23236 23201 23250 23255
refl 23232
law 23257
subst 23234 23226 23201 23256 23258
+ 1 23229
= 23230 23260
= 23228 1
+ 59 10293
+ 69 10339
= 23264 20004
refl 23263
law 23266
subst 23265 59 64 11073 23267
spec 72 112 11493
subst 23262 23263 23200 23268 23269
refl 23227
law 23271
subst 23261 23225 23200 23270 23272
subst 23231 23232 23202 23259 23273
* 23197 1
+ 70 7381
= 23275 23276
spec 11107 263 11108
spec 23277 15130 23278
subst 23199 23227 23202 23274 23279
subst 23199 23202 23190 23224 23280
* 23195 113
* 23197 9803
= 23283 23275
refl 23282
law 23285
subst 23284 113 15130 22612 23286
* 1 9803
= 23192 23288
spec 9475 5 9476
refl 23191
law 23291
subst 23289 892 23195 23290 23292
subst 23194 23282 23196 23287 23293
subst 23194 23196 23190 23281 23294
subst 23193 23191 23190 23295 23292
+ 10835 10293
+ 64 23297
+ 10295 23298
+ 8192 10339
+ 7398 23300
+ 10312 23301
= 23302 1
+ 10295 23297
+ 64 23304
+ 10312 23300
+ 7398 23306
= 23307 11059
= 23306 1
+ 10295 10293
+ 10835 23310
+ 10312 10339
+ 8192 23312
= 23313 17153
+ 10312 1
+ 1 10312
= 23315 23316
spec 15 10295 2572
spec 23317 10293 23318
refl 23311
law 23320
subst 23314 23310 23188 23319 23321
+ 10312 17153
+ 8192 23315
= 23323 23324
+ 10333 8
+ 10333 1
+ 5 23327
= 23326 23328
all 23329
spec 34 10295 2572
spec 23330 10835 23331
spec 23325 10293 23332
subst 23309 23311 23189 23322 23333
refl 23305
law 23335
subst 23308 23304 23189 23334 23336
+ 10312 11059
+ 7398 23315
= 23338 23339
spec 23330 64 23331
spec 23340 23297 23341
subst 23303 23305 23190 23337 23342
* 892 1
+ 10293 23344
+ 10295 23345
+ 10312 23178
= 23347 23315
= 23178 1
+ 64 10835
+ 10293 23350
+ 7398 8192
+ 10339 23352
= 23353 1
+ 10293 10835
+ 64 23355
+ 10339 8192
+ 7398 23357
= 23358 11059
spec 20005 10835 20006
refl 23356
law 23361
subst 23359 23355 23297 23360 23362
spec 22635 10835 22636
subst 23354 23356 23298 23363 23364
= 23178 19166
= 23177 1
* 23195 1
* 23197 5
= 23369 1
+ 59 10843
+ 69 8200
= 23372 1
+ 64 10843
+ 7398 8200
= 23375 11059
refl 23374
law 23377
subst 23376 10843 10835 10848 23378
= 23372 11507
refl 23371
law 23381
subst 23380 59 64 11073 23382
subst 23373 23374 23350 23379 23383
spec 23277 1 23278
subst 23370 23371 23350 23384 23385
= 23177 64
refl 23344
law 23388
subst 23387 892 23195 23290 23389
subst 23367 23368 23350 23386 23390
refl 23345
law 23392
subst 23366 23344 23350 23391 23393
subst 23349 23351 23298 23365 23394
refl 23346
law 23396
subst 23348 23345 23298 23395 23397
+ 1 23178
= 23179 23399
+ 10795 23345
refl 23401
law 23402
subst 23400 10795 10295 10800 23403
subst 23187 23346 23299 23398 23404
subst 23187 23299 23190 23343 23405
subst 23187 23190 23191 23296 23406
subst 23181 113 17 23186 23407
subst 23171 892 127 23176 23408
mp 23167 23168 23409
intro 23410
mp 23164 2572 23411
intro 23412
gen 23413
mp 116 2572 23414
intro 23415
dne 23416
mp 23159 2572 23417
intro 23418
gen 23419
mp 131 2572 23420
intro 23421
dne 23422
intro 23423
intro 23424
gen 23425
gen 23426
gen 23427
gen 23428
mp 158 23154 23429
intro 23430
+ 1227 1
= 23432 133
imp 23433 89
all 23434
imp 23435 89
+ 5416 1
= 23437 1227
imp 23438 89
all 23439
imp 23440 89
+ 1227 8
= 23442 133
spec 23439 8 2572
+ 5416 18
= 23445 15130
+ 17079 1
= 23445 23447
= 23445 1
+ 112 263
+ 5 23450
+ 1 23451
+ 892 113
+ 17079 9803
= 1 23454
= 23454 1
+ 23195 15130
+ 23197 22534
= 23458 1
+ 1 23450
+ 5 23460
spec 32 23450 17519
+ 263 15130
+ 5 23463
+ 423 22534
+ 17 23465
= 23466 25
= 23465 1
+ 1 1227
+ 5 5416
= 23470 8
spec 9475 112 9476
refl 23469
law 23473
subst 23471 1227 23450 23472 23474
+ 423 8
+ 5 1295
= 23476 23477
spec 9336 1 9337
spec 23478 112 23479
subst 23468 23469 23460 23475 23480
refl 23464
law 23482
subst 23467 23463 23460 23481 23483
+ 23197 1
+ 17 1295
= 23485 23486
spec 17181 263 17182
spec 23487 15130 23488
subst 23459 23464 23461 23484 23489
subst 23459 23461 23452 23462 23490
+ 23195 113
+ 23197 9803
= 23493 23485
refl 23492
law 23495
subst 23494 113 15130 22612 23496
+ 1 9803
= 23454 23498
refl 23453
law 23500
subst 23499 892 23195 23290 23501
subst 23456 23492 23457 23497 23502
subst 23456 23457 23452 23491 23503
subst 23455 23453 23452 23504 23501
+ 23450 13
+ 127 423
+ 23507 17231
= 23508 1
+ 1 23195
+ 112 23510
+ 5 23197
+ 127 23512
= 23513 1
+ 112 23195
+ 1 23515
+ 127 23197
+ 5 23517
= 23518 8
+ 127 25
= 23520 23106
spec 17660 5 17661
spec 23521 263 23522
refl 23516
law 23524
subst 23519 23515 23451 23523 23525
spec 17669 23195 17670
subst 23514 23516 23452 23526 23527
+ 263 13
+ 112 23529
+ 423 17231
+ 127 23531
= 23532 128
= 23531 1
+ 1 892
+ 5 17079
= 23536 8
refl 23535
law 23538
subst 23537 892 23195 23290 23539
spec 23478 5 23479
subst 23534 23535 23510 23540 23541
refl 23530
law 23543
subst 23533 23529 23510 23542 23544
+ 23507 1
+ 127 1295
= 23546 23547
+ 892 1
= 23549 17657
all 23550
spec 23 112 2572
spec 23551 263 23552
spec 23548 13 23553
subst 23509 23530 23511 23545 23554
subst 23509 23511 23452 23528 23555
+ 23450 8
+ 23507 18
= 23558 23546
refl 23557
law 23560
subst 23559 8 13 17461 23561
+ 1 18
= 23445 23563
refl 23442
law 23565
subst 23564 1227 23450 23472 23566
subst 23449 23557 23506 23562 23567
subst 23449 23506 23452 23556 23568
subst 23449 23452 23453 23505 23569
subst 23448 113 17 23186 23570
subst 23446 892 127 23176 23571
mp 23443 23444 23572
intro 23573
mp 23441 2572 23574
intro 23575
gen 23576
mp 116 2572 23577
intro 23578
dne 23579
mp 23436 2572 23580
intro 23581
gen 23582
mp 131 2572 23583
intro 23584
dne 23585
intro 23586
intro 23587
gen 23588
gen 23589
gen 23590
gen 23591
mp 145 23431 23592
intro 23593
= 9805 17
spec 21840 8 2572
+ 263 18
= 23597 1
= 23597 13
= 1 14825
subst 23600 9803 112 2572 14954
subst 5299 112 9803 23601 5301
+ 1 22534
+ 14825 5
= 1 23604
= 23604 1
+ 15127 5
= 23607 1
+ 5 12444
spec 32 127 17519
+ 17 892
= 23611 25
spec 11952 1 11953
refl 17668
law 23614
subst 23612 128 12444 23613 23615
+ 15127 1
+ 17 2829
= 23617 23618
spec 17181 127 17182
spec 23619 1 23620
subst 23608 17668 23609 23616 23621
subst 23608 23609 23603 23610 23622
= 23604 13
spec 11952 5 11953
refl 9804
law 23626
subst 23624 9803 22534 23625 23627
subst 23606 23128 23603 23623 23628
subst 23605 9804 23603 23629 23627
+ 127 13
+ 263 17231
= 23632 1
+ 5 14825
= 23634 8
refl 23498
law 23636
subst 23635 9803 22534 23625 23637
all 23478
spec 34 127 2572
spec 23639 1 23640
spec 17659 5 23641
subst 23633 23498 23603 23638 23642
= 23597 2829
refl 9805
law 23645
subst 23644 8 13 17461 23646
subst 23598 23631 23603 23643 23647
subst 23598 23603 9804 23630 23648
subst 23599 9803 112 23602 23649
subst 23598 113 17 23186 23650
mp 23595 23596 23651
intro 23652
mp 21842 2572 23653
intro 23654
gen 23655
mp 116 2572 23656
intro 23657
dne 23658
mp 16764 2572 23659
intro 23660
gen 23661
mp 116 2572 23662
intro 23663
dne 23664
intro 23665
intro 23666
gen 23667
gen 23668
gen 23669
mp 126 23594 23670
intro 23671
= 6977 1
spec 106 0 2572
= 6979 1
subst 23675 5 1 2572 7224
mp 23673 23674 23676
intro 23677
intro 23678
gen 23679
gen 23680
mp 111 23672 23681
intro 23682
= 19751 193
spec 100 51 2572
= 1 6
subst 23686 193 231 19770 22922
subst 19755 231 193 23687 19753
mp 23684 23685 23688
intro 23689
gen 23690
mp 103 23683 23691
intro 23692
spec 95 1 2572
spec 3 1 2572
mp 3 23694 23695
intro 23696
gen 23697
mp 98 23693 23698
intro 23699
= 19756 1
spec 90 0 2572
mp 23701 23702 19760
intro 23703
gen 23704
mp 93 23700 23705
intro 23706
* 69 193
* 17 221
= 23708 23709
imp 84 23710
all 23711
* 1 0
* 5 23713
= 619 23714
ind 84
* 69 0
= 23717 1
* 5 0
* 17 0
= 23720 70
= 1 23719
mul0 1
law 23723
refl 23713
law 23725
subst 23722 23713 0 23724 23726
refl 23719
law 23728
subst 23721 0 23713 23727 23729
= 1 23720
mul0 5
law 23732
subst 23731 23719 0 23733 23729
subst 4742 23719 23714 23730 23734
mul0 59
law 23736
subst 23718 0 23714 23735 23737
mp 23715 23716 23738
* 781 6
= 23740 1
+ 82 69
* 781 5
+ 23743 781
= 23744 1
+ 83 69
+ 20425 781
= 23747 1
+ 59 5
* 17 23749
+ 69 17
* 112 23751
= 23752 687
= 1 22508
mulS 5 1
law 23755
refl 221
law 23757
subst 23754 221 23749 23756 23758
refl 23750
law 23760
subst 23753 23749 221 23759 23761
= 1 23752
+ 69 1
* 112 23764
+ 20425 687
= 23765 23766
spec 18060 59 18061
spec 23767 5 23768
subst 23763 23750 23746 23769 23761
subst 23748 23750 23709 23762 23770
= 23744 19512
refl 23742
law 23773
subst 23772 82 83 2572 23774
subst 23745 23746 23709 23771 23775
mulS 69 1
law 23777
subst 23741 23742 23709 23776 23778
intro 23779
gen 23780
mp 23712 23739 23781
gen 23782
gen 23783
mp 87 23707 23784
intro 23785
* 3361 5
= 23787 1
* 1 18
* 5 3361
= 23790 1
+ 11070 64
+ 10293 7398
= 23793 1
+ 70 64
+ 148 7398
+ 148 1
= 23796 23797
spec 66 1 2572
spec 65 5 23799
refl 23795
law 23801
subst 23798 64 59 23800 23802
= 23793 22588
spec 65 17 23799
refl 23792
law 23806
subst 23804 11070 70 23805 23807
subst 23794 23795 77 23803 23808
* 5 113
+ 10293 59
= 23810 23811
spec 73 17 17321
spec 23812 5 23813
subst 23791 23792 77 23809 23814
* 3361 1
* 1 3361
= 23816 23817
spec 66 18 2572
spec 23818 1 23819
subst 23788 23789 77 23815 23820
gen 23821
gen 23822
gen 23823
mp 81 23786 23824
intro 23825
* 17 22713
+ 69 220
= 23827 23828
imp 72 23829
all 23830
* 5 19756
+ 59 23719
= 23832 23833
ind 72
* 17 6977
= 23836 1
= 69 1
+ 59 0
+ 69 0
= 23840 23764
refl 23839
law 23842
subst 23841 0 23719 23734 23843
= 1 23840
add0 59
law 23846
subst 23845 23839 59 23847 23843
subst 23838 23839 23833 23844 23848
= 23836 70
refl 23832
law 23851
subst 23850 19756 1 19760 23852
subst 23837 59 23833 23849 23853
mp 23834 23835 23854
* 112 22727
= 23856 1
* 17 9
* 112 500
= 23859 1
+ 68 17
* 112 18
+ 23862 112
= 23863 1
+ 71 17
+ 781 148
+ 23866 112
= 23867 1
+ 70 17
+ 69 23869
+ 148 112
+ 781 23871
+ 781 1
= 23872 23873
mulS 17 1
law 23875
subst 22428 220 23869 23876 22430
refl 23870
law 23878
subst 23874 23869 220 23877 23879
+ 23866 1
+ 781 23797
= 23881 23882
+ 12146 5
+ 23884 1
+ 12146 8
= 23885 23886
all 23887
spec 23 69 2572
spec 23888 70 23889
spec 23883 17 23890
subst 23868 23870 23828 23880 23891
= 23863 15130
refl 23861
law 23894
subst 23893 68 71 2572 23895
subst 23864 23865 23828 23892 23896
mulS 17 8
law 23898
subst 23860 23861 23828 23897 23899
= 23856 687
refl 23827
law 23902
subst 23901 22713 9 22730 23903
subst 23857 23858 23828 23900 23904
intro 23905
gen 23906
mp 23831 23855 23907
gen 23908
gen 23909
mp 75 23826 23910
intro 23911
= 221 21284
imp 65 23913
all 23914
= 23713 48
ind 65
= 23719 1
* 0 5
= 1 23919
spec 49 1 2572
refl 48
law 23922
subst 23920 48 0 23921 23923
subst 23918 0 48 23924 23724
mp 23916 23917 23925
= 22508 1
= 23751 1
+ 64 5
= 1 14339
spec 62 1 2572
spec 61 5 23931
refl 21284
law 23933
subst 23930 21284 23929 23932 23934
= 23751 42
refl 23749
law 23937
subst 23936 59 64 2572 23938
subst 23928 23929 21284 23935 23939
subst 23927 23749 21284 23940 23756
intro 23941
gen 23942
mp 23915 23926 23943
gen 23944
mp 67 23912 23945
intro 23946
* 6 193
+ 221 193
= 23948 23949
imp 61 23950
all 23951
+ 23713 0
= 21407 23953
ind 61
= 21411 1
+ 23719 0
= 1 23957
add0 23713
law 23959
refl 23953
law 23961
subst 23958 23953 23713 23960 23962
subst 4742 23713 23953 23963 23727
subst 23956 0 23953 23964 21415
mp 23954 23955 23965
* 168 6
= 23967 1
+ 322 168
= 23969 1
+ 60 6
+ 69 5
+ 23972 168
= 23973 1
+ 60 5
s 23975
+ 23972 17
s 23977
= 23978 1
+ 23749 1
s 23980
+ 23751 5
s 23982
= 23983 1
+ 23749 193
+ 23751 6
= 23986 22946
refl 23985
law 23988
subst 23987 23749 221 23759 23989
= 1 23986
addS 23749 1
law 23992
subst 23991 23985 23981 23993 23989
subst 23984 23985 23949 23990 23994
= 23978 193
+ 23972 1
+ 23764 5
= 23997 23998
+ 875 1
+ 23873 5
= 24000 24001
all 24002
spec 29 59 2572
spec 24003 1 24004
spec 23999 5 24005
refl 23976
law 24007
subst 23996 23975 23980 24006 24008
subst 23979 23981 23949 23995 24009
addS 60 5
law 24011
subst 23974 23976 23949 24010 24012
= 23969 22950
subst 24014 58 60 2572 21531
subst 23970 23971 23949 24013 24015
mulS 6 1
law 24017
subst 23968 21529 23949 24016 24018
intro 24019
gen 24020
mp 23952 23966 24021
gen 24022
mp 63 23947 24023
intro 24024
* 51 193
= 24026 193
imp 56 24027
all 24028
= 22290 0
ind 56
mp 24030 24031 22372
* 51 6
= 24033 1
+ 55 51
+ 237 51
= 24036 1
+ 55 0
s 24038
+ 237 0
s 24040
= 24041 1
s 55
= 238 193
refl 24043
law 24045
subst 24044 55 1 2572 24046
= 24041 193
add0 55
law 24049
refl 24039
law 24051
subst 24048 24038 55 24050 24052
subst 24042 24043 193 24047 24053
addS 55 0
law 24055
subst 24037 24039 193 24054 24056
mulS 51 1
law 24058
subst 24034 24035 193 24057 24059
intro 24060
gen 24061
mp 24029 24032 24062
mp 57 24025 24063
intro 24064
= 7229 1
+ 23713 1
+ 23719 5
= 24068 1
= 24068 13
refl 24067
law 24071
subst 24070 23713 0 23724 24072
subst 24069 2 1 23695 24073
mulS 1 0
law 24075
subst 24066 24067 1 24074 24076
gen 24077
mp 54 24065 24078
intro 24079
* 0 193
= 24081 0
imp 49 24082
all 24083
* 0 0
= 24085 0
ind 49
mul0 0
law 24088
mp 24086 24087 24089
* 0 6
= 24091 1
+ 48 0
+ 23919 0
= 24094 1
add0 48
law 24096
subst 24095 48 0 2572 24097
mulS 0 1
law 24099
subst 24092 24093 0 24098 24100
intro 24101
gen 24102
mp 24084 24090 24103
mp 50 24080 24104
intro 24105
= 113 25
imp 24107 5884
= 128 8
imp 24109 22441
all 24110
spec 40 17 2572
spec 24111 5 24112
spec 24108 1 24113
= 135 1
= 23002 1
spec 14 5 19752
subst 24116 13 8 24117 2572
subst 24115 42 8 24118 23038
mp 36 24114 24119
intro 24120
gen 24121
gen 24122
gen 24123
mp 47 24106 24124
intro 24125
+ 17 193
= 24127 22713
imp 24128 37
imp 38 24129
all 24130
= 6977 19756
imp 24132 104
ind 38
subst 23675 19756 1 19760 2572
subst 6658 6977 1 24135 22962
intro 24136
mp 24133 24134 24137
= 22998 9
inj 25 8
law 24140
+ 112 6
= 24142 1
subst 24143 22713 9 22730 2572
= 1 24142
addS 17 1
law 24146
refl 24127
law 24148
subst 24145 24127 22998 24147 24149
subst 23000 24127 9 24144 24150
mp 24139 24141 24151
mp 36 2572 24152
intro 24153
intro 24154
gen 24155
mp 24131 24138 24156
gen 24157
gen 24158
mp 41 24126 24159
intro 24160
+ 112 18
= 24162 1
+ 3361 5
= 24164 1
+ 17231 1
+ 17 112
+ 24167 1
= 24168 17920
spec 17181 17 17182
spec 24169 1 24170
= 24164 13
spec 15131 5 15132
refl 19
law 24174
subst 24172 18 17231 24173 24175
subst 24165 24166 31 24171 24176
= 1 24164
+ 3361 1
= 24179 17919
spec 9807 5 9808
spec 24180 1 24181
subst 24178 19 20 24182 24175
subst 24163 19 31 24177 24183
gen 24184
gen 24185
gen 24186
mp 35 24161 24187
intro 24188
+ 17 13
+ 135 17
= 1 24191
spec 9807 1 9808
spec 17180 5 24193
refl 26
law 24195
subst 24192 26 24190 24194 24196
= 24162 113
refl 20
law 24199
subst 24198 8 13 17461 24200
subst 24163 24190 26 24197 24201
subst 24165 20 26 24202 24182
gen 24203
gen 24204
gen 24205
mp 30 24189 24206
intro 24207
+ 18 193
+ 17 22713
= 24209 24210
imp 21 24211
all 24212
+ 8 0
+ 5 19756
= 24214 24215
ind 21
+ 18 0
= 24218 1
= 18 25
= 1 6977
refl 19756
law 24222
subst 24221 19756 1 19760 24223
subst 24220 1 19756 24224 6805
add0 8
law 24226
subst 24219 8 24215 24225 24227
mp 24216 24217 24228
+ 3361 6
= 24230 1
s 19
s 24164
= 24233 1
s 20
s 24162
= 24236 1
+ 17 9
+ 112 500
= 24239 113
refl 24238
law 24241
subst 24240 9 22713 22733 24242
= 1 24239
addS 17 8
law 24245
subst 24244 24238 24235 24246 24242
subst 24237 24238 24210 24243 24247
= 24233 193
refl 24232
law 24250
subst 24249 19 20 2572 24251
subst 24234 24235 24210 24248 24252
addS 18 1
law 24254
subst 24231 24232 24210 24253 24255
intro 24256
gen 24257
mp 24213 24229 24258
gen 24259
gen 24260
mp 24 24208 24261
intro 24262
= 22713 19698
imp 14 24264
all 24265
= 19756 2
ind 14
= 1 13378
refl 2
law 24270
subst 24269 2 1 23695 24271
subst 23673 1 2 24272 19760
mp 24267 24268 24273
s 13
= 1 19701
spec 11 1 2572
spec 10 5 24277
subst 24276 19698 24275 24278 19772
= 500 193
refl 9
law 24281
subst 24280 8 13 2572 24282
subst 22726 24275 19698 24279 24283
subst 22958 9 19698 24284 22730
intro 24285
gen 24286
mp 24266 24274 24287
gen 24288
mp 16 24263 24289
intro 24290
+ 6 193
s 22713
= 24292 24293
imp 10 24294
all 24295
+ 193 0
= 24297 19757
ind 10
+ 6 0
= 24300 1
subst 22900 1 19756 24224 22922
add0 193
law 24303
subst 24301 193 19757 24302 24304
mp 24298 24299 24305
+ 168 6
= 24307 1
s 7
s 19704
= 24310 1
s 9
s 500
= 24313 193
refl 24312
law 24315
subst 24314 9 22713 22733 24316
= 24310 193
refl 24309
law 24319
subst 24318 7 9 2572 24320
subst 24311 24312 24293 24317 24321
addS 6 1
law 24323
subst 24308 24309 24293 24322 24324
intro 24325
gen 24326
mp 24296 24306 24327
gen 24328
mp 12 24291 24329
intro 24330
+ 0 193
= 24332 193
imp 3 24333
all 24334
= 22364 0
ind 3
mp 24336 24337 6879
+ 0 6
= 24339 1
s 2
s 13378
= 24342 193
refl 24341
law 24344
subst 24343 2 1 2572 24345
addS 0 1
law 24347
subst 24340 24341 193 24346 24348
intro 24349
gen 24350
mp 24335 24338 24351
mp 4 24331 24352"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ n0) + n9) = n5) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n5 + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n5 + n9) = n0) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n9 : Nat, ((n5 = (n9 + n9)) → False)) → False) → False) → (n7 = n8)) → ((((∀ n9 : Nat, ((n5 = (n9 + n9)) → False)) → False) → (n7 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ n0) + n9) = n5)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n5 + n9) = n0)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n5 + n9) = n0) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ ((((∃ n9 : Nat, (n5 = (n9 + n9))) → False) → (n7 = n8)) ∧ ((∃ n9 : Nat, (n5 = (n9 + n9))) → (n7 = 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7)))))))))))))))))) :=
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
