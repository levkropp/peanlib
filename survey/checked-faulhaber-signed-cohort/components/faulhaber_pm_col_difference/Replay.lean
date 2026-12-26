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
all 355
+ 22 98
s 357
+ 358 2
= 359 84
imp 360 8
all 361
imp 362 8
+ 98 2
v n15
= 364 365
imp 366 8
all 367
imp 368 8
v n7
+ 370 25
v n14
= 371 372
imp 369 373
+ 365 2
= 375 98
imp 376 8
all 377
imp 378 8
= 25 0
imp 379 380
imp 381 8
imp 374 382
imp 383 8
s 365
+ 385 2
= 386 98
imp 387 8
all 388
imp 389 8
= 22 0
imp 390 391
+ 67 22
= 393 116
v n23
= 50 395
imp 396 8
all 397
imp 398 8
imp 399 155
all 400
all 401
v n21
s 403
* 404 4
s 405
= 159 406
imp 407 8
all 408
imp 409 8
* 2 406
+ 411 44
= 12 412
imp 413 8
all 414
imp 415 8
imp 416 8
imp 410 417
imp 418 8
imp 419 8
imp 402 420
imp 421 8
imp 422 8
imp 115 423
imp 424 8
imp 425 8
all 426
imp 427 8
imp 428 8
all 429
imp 430 8
= 50 160
imp 432 8
all 433
imp 434 8
imp 435 155
all 436
all 437
s 372
* 439 4
s 440
= 196 441
imp 442 8
all 443
imp 444 8
* 2 441
+ 446 25
= 12 447
imp 448 8
all 449
imp 450 8
imp 451 8
imp 445 452
imp 453 8
imp 454 8
imp 438 455
imp 456 8
imp 457 8
imp 115 458
imp 459 8
imp 460 8
all 461
imp 462 8
imp 463 8
all 464
imp 465 8
* 261 370
= 467 12
imp 468 8
imp 260 469
imp 470 8
imp 471 8
imp 466 472
imp 473 8
imp 474 8
imp 431 475
imp 476 8
imp 477 8
imp 394 478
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
imp 369 492
imp 493 8
imp 392 494
imp 495 8
= 159 100
imp 497 8
all 498
imp 499 8
= 12 0
imp 500 501
+ 100 2
= 503 44
imp 504 8
all 505
imp 506 8
+ 160 22
= 508 98
= 159 199
imp 510 8
all 511
imp 512 8
+ 204 44
= 12 514
imp 515 8
all 516
imp 517 8
imp 518 8
imp 513 519
imp 520 8
imp 521 8
imp 195 522
imp 523 8
imp 524 8
imp 115 525
imp 526 8
imp 527 8
all 528
imp 529 8
imp 530 8
all 531
imp 532 8
= 50 403
imp 534 8
all 535
imp 536 8
imp 537 155
all 538
all 539
v n19
s 541
* 542 4
s 543
= 196 544
imp 545 8
all 546
imp 547 8
* 2 544
+ 549 25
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
imp 115 561
imp 562 8
imp 563 8
all 564
imp 565 8
imp 566 8
all 567
imp 568 8
* 261 232
= 570 12
imp 571 8
imp 260 572
imp 573 8
imp 574 8
imp 569 575
imp 576 8
imp 577 8
imp 533 578
imp 579 8
imp 580 8
imp 509 581
imp 582 8
imp 583 8
all 584
imp 585 8
imp 586 8
all 587
imp 588 8
imp 589 8
all 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 507 595
imp 596 8
imp 502 597
imp 598 8
v n17
= 50 600
imp 601 8
all 602
imp 603 8
* 4 116
s 605
+ 606 2
= 607 141
imp 608 8
all 609
imp 610 8
+ 146 605
= 25 612
imp 613 8
all 614
imp 615 8
imp 616 8
imp 611 617
imp 618 8
imp 135 619
imp 604 620
all 621
all 622
* 385 4
s 624
= 196 625
imp 626 8
all 627
imp 628 8
* 2 625
+ 630 25
= 12 631
imp 632 8
all 633
imp 634 8
imp 635 8
imp 629 636
imp 637 8
imp 638 8
imp 623 639
imp 640 8
imp 641 8
imp 115 642
imp 643 8
imp 644 8
all 645
imp 646 8
imp 647 8
all 648
imp 649 8
s 98
* 651 160
s 652
= 43 653
imp 654 8
all 655
imp 656 8
* 2 653
+ 658 4
= 600 659
imp 660 8
all 661
imp 662 8
imp 663 8
imp 657 664
imp 665 8
* 22 12
* 667 4
* 668 2
= 44 669
imp 670 8
imp 666 671
imp 672 8
imp 673 8
imp 650 674
imp 675 8
imp 676 8
imp 599 677
imp 678 8
imp 679 8
imp 496 680
imp 681 8
imp 682 8
imp 384 683
imp 684 8
imp 685 8
all 686
imp 687 8
imp 688 8
all 689
imp 690 8
imp 691 8
all 692
imp 693 8
imp 694 8
all 695
imp 696 8
imp 697 8
all 698
imp 699 8
imp 363 700
imp 363 8
imp 702 91
imp 703 8
imp 701 704
imp 705 8
imp 706 324
imp 707 8
imp 708 8
imp 65 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 714 8
all 715
imp 716 8
imp 48 717
all 718
imp 719 8
imp 41 720
imp 721 8
imp 722 8
imp 21 723
imp 724 8
imp 725 8
all 726
imp 727 8
imp 728 8
all 729
imp 730 8
imp 731 8
all 732
imp 733 8
all 734
all 735
all 736
all 737
all 738
all 739
+ 22 12
= 741 44
* 651 4
s 743
= 196 744
imp 745 8
all 746
imp 747 8
* 2 744
+ 749 25
= 12 750
imp 751 8
all 752
imp 753 8
imp 754 8
imp 748 755
imp 756 8
v n9
= 43 758
imp 759 8
all 760
imp 761 8
+ 22 758
s 763
+ 764 2
= 765 67
imp 766 8
all 767
imp 768 8
= 364 160
imp 770 8
all 771
imp 772 8
= 371 365
imp 773 774
+ 160 2
= 776 98
imp 777 8
all 778
imp 779 8
imp 780 380
imp 781 8
imp 775 782
imp 783 8
+ 161 2
= 785 98
imp 786 8
all 787
imp 788 8
imp 789 391
= 393 541
v n24
= 50 792
imp 793 8
all 794
imp 795 8
imp 796 155
all 797
all 798
v n22
s 800
* 801 4
s 802
= 159 803
imp 804 8
all 805
imp 806 8
* 2 803
+ 808 44
= 12 809
imp 810 8
all 811
imp 812 8
imp 813 8
imp 807 814
imp 815 8
imp 816 8
imp 799 817
imp 818 8
imp 819 8
imp 115 820
imp 821 8
imp 822 8
all 823
imp 824 8
imp 825 8
all 826
imp 827 8
imp 828 475
imp 829 8
imp 830 8
imp 791 831
imp 832 8
imp 833 8
all 834
imp 835 8
imp 836 8
all 837
imp 838 8
imp 839 8
all 840
imp 841 8
imp 842 8
all 843
imp 844 8
imp 773 845
imp 846 8
imp 790 847
imp 848 8
= 159 372
imp 850 8
all 851
imp 852 8
imp 853 501
+ 372 2
= 855 44
imp 856 8
all 857
imp 858 8
+ 600 22
= 860 98
= 50 800
imp 862 8
all 863
imp 864 8
imp 865 155
all 866
all 867
v n20
s 869
* 870 4
s 871
= 196 872
imp 873 8
all 874
imp 875 8
* 2 872
+ 877 25
= 12 878
imp 879 8
all 880
imp 881 8
imp 882 8
imp 876 883
imp 884 8
imp 885 8
imp 868 886
imp 887 8
imp 888 8
imp 115 889
imp 890 8
imp 891 8
all 892
imp 893 8
imp 894 8
all 895
imp 896 8
imp 897 575
imp 898 8
imp 899 8
imp 533 900
imp 901 8
imp 902 8
imp 861 903
imp 904 8
imp 905 8
all 906
imp 907 8
imp 908 8
all 909
imp 910 8
imp 911 8
all 912
imp 913 8
imp 914 8
all 915
imp 916 8
imp 859 917
imp 918 8
imp 854 919
imp 920 8
* 4 541
s 922
+ 923 2
= 924 141
imp 925 8
all 926
imp 927 8
+ 146 922
= 25 929
imp 930 8
all 931
imp 932 8
imp 933 8
imp 928 934
imp 935 8
imp 135 936
imp 120 937
all 938
all 939
= 196 163
imp 941 8
all 942
imp 943 8
+ 168 25
= 12 945
imp 946 8
all 947
imp 948 8
imp 949 8
imp 944 950
imp 951 8
imp 952 8
imp 940 953
imp 954 8
imp 955 8
imp 115 956
imp 957 8
imp 958 8
all 959
imp 960 8
imp 961 8
all 962
imp 963 8
* 651 600
s 965
= 43 966
imp 967 8
all 968
imp 969 8
* 2 966
+ 971 4
= 116 972
imp 973 8
all 974
imp 975 8
imp 976 8
imp 970 977
imp 978 8
imp 979 671
imp 980 8
imp 981 8
imp 964 982
imp 983 8
imp 984 8
imp 921 985
imp 986 8
imp 987 8
imp 849 988
imp 989 8
imp 990 8
imp 784 991
imp 992 8
imp 993 8
all 994
imp 995 8
imp 996 8
all 997
imp 998 8
imp 999 8
all 1000
imp 1001 8
imp 1002 8
all 1003
imp 1004 8
imp 1005 8
all 1006
imp 1007 8
imp 769 1008
imp 769 8
imp 1010 91
imp 1011 8
imp 1009 1012
imp 1013 8
imp 1014 324
imp 1015 8
imp 1016 8
imp 65 1017
imp 1018 8
imp 1019 8
all 1020
imp 1021 8
imp 1022 8
all 1023
imp 1024 8
imp 762 1025
all 1026
imp 1027 8
imp 757 1028
imp 1029 8
imp 1030 8
imp 21 1031
imp 1032 8
imp 1033 8
all 1034
imp 1035 8
imp 1036 8
all 1037
imp 1038 8
* 66 4
s 1040
= 24 1041
imp 1042 8
all 1043
imp 1044 8
* 2 1041
+ 1046 22
= 12 1047
imp 1048 8
all 1049
imp 1050 8
imp 1051 8
imp 1045 1052
imp 1053 8
= 43 232
imp 1055 8
all 1056
imp 1057 8
imp 1058 1025
all 1059
imp 1060 8
imp 1054 1061
imp 1062 8
imp 1063 8
imp 21 1064
imp 1065 8
imp 1066 8
all 1067
imp 1068 8
imp 1069 8
all 1070
imp 1071 8
= 4 2
imp 1072 1073
imp 1039 1074
imp 742 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
+ 44 25
= 1085 370
+ 651 2
= 1087 232
imp 1088 8
all 1089
imp 1090 8
imp 1091 391
+ 232 2
= 1093 98
imp 1094 8
all 1095
imp 1096 8
+ 758 22
= 1098 67
= 159 441
imp 1100 8
all 1101
imp 1102 8
+ 446 44
= 12 1104
imp 1105 8
all 1106
imp 1107 8
imp 1108 8
imp 1103 1109
imp 1110 8
imp 1111 8
imp 438 1112
imp 1113 8
imp 1114 8
imp 115 1115
imp 1116 8
imp 1117 8
all 1118
imp 1119 8
imp 1120 8
all 1121
imp 1122 8
= 50 372
imp 1124 8
all 1125
imp 1126 8
imp 1127 155
all 1128
all 1129
s 74
* 1131 4
s 1132
= 196 1133
imp 1134 8
all 1135
imp 1136 8
* 2 1133
+ 1138 25
= 12 1139
imp 1140 8
all 1141
imp 1142 8
imp 1143 8
imp 1137 1144
imp 1145 8
imp 1146 8
imp 1130 1147
imp 1148 8
imp 1149 8
imp 115 1150
imp 1151 8
imp 1152 8
all 1153
imp 1154 8
imp 1155 8
all 1156
imp 1157 8
imp 1158 472
imp 1159 8
imp 1160 8
imp 1123 1161
imp 1162 8
imp 1163 8
imp 1099 1164
imp 1165 8
imp 1166 8
all 1167
imp 1168 8
imp 1169 8
all 1170
imp 1171 8
imp 1172 8
all 1173
imp 1174 8
imp 1175 8
all 1176
imp 1177 8
imp 1097 1178
imp 1179 8
imp 1092 1180
imp 1181 8
= 50 84
imp 1183 8
all 1184
imp 1185 8
* 4 67
s 1187
+ 1188 2
= 1189 141
imp 1190 8
all 1191
imp 1192 8
+ 146 1187
= 25 1194
imp 1195 8
all 1196
imp 1197 8
imp 1198 8
imp 1193 1199
imp 1200 8
imp 135 1201
imp 1186 1202
all 1203
all 1204
= 159 744
imp 1206 8
all 1207
imp 1208 8
+ 749 44
= 12 1210
imp 1211 8
all 1212
imp 1213 8
imp 1214 8
imp 1209 1215
imp 1216 8
imp 1217 8
imp 1205 1218
imp 1219 8
imp 1220 8
imp 115 1221
imp 1222 8
imp 1223 8
all 1224
imp 1225 8
imp 1226 8
all 1227
imp 1228 8
s 370
* 1230 4
s 1231
= 196 1232
imp 1233 8
all 1234
imp 1235 8
* 2 1232
+ 1237 25
= 12 1238
imp 1239 8
all 1240
imp 1241 8
imp 1242 8
imp 1236 1243
imp 1244 8
= 43 98
imp 1246 8
all 1247
imp 1248 8
+ 22 67
s 1250
+ 1251 2
= 1252 100
imp 1253 8
all 1254
imp 1255 8
= 364 116
imp 1257 8
all 1258
imp 1259 8
= 371 600
imp 1260 1261
+ 116 2
= 1263 98
imp 1264 8
all 1265
imp 1266 8
imp 1267 380
imp 1268 8
imp 1262 1269
imp 1270 8
s 116
+ 1272 2
= 1273 98
imp 1274 8
all 1275
imp 1276 8
imp 1277 391
= 393 403
v n26
= 50 1280
imp 1281 8
all 1282
imp 1283 8
imp 1284 155
all 1285
all 1286
s 792
* 1288 4
s 1289
= 159 1290
imp 1291 8
all 1292
imp 1293 8
* 2 1290
+ 1295 44
= 12 1296
imp 1297 8
all 1298
imp 1299 8
imp 1300 8
imp 1294 1301
imp 1302 8
imp 1303 8
imp 1287 1304
imp 1305 8
imp 1306 8
imp 115 1307
imp 1308 8
imp 1309 8
all 1310
imp 1311 8
imp 1312 8
all 1313
imp 1314 8
imp 1315 475
imp 1316 8
imp 1317 8
imp 1279 1318
imp 1319 8
imp 1320 8
all 1321
imp 1322 8
imp 1323 8
all 1324
imp 1325 8
imp 1326 8
all 1327
imp 1328 8
imp 1329 8
all 1330
imp 1331 8
imp 1260 1332
imp 1333 8
imp 1278 1334
imp 1335 8
= 159 160
imp 1337 8
all 1338
imp 1339 8
imp 1340 501
= 776 44
imp 1342 8
all 1343
imp 1344 8
+ 541 22
= 1346 98
= 196 803
imp 1348 8
all 1349
imp 1350 8
+ 808 25
= 12 1352
imp 1353 8
all 1354
imp 1355 8
imp 1356 8
imp 1351 1357
imp 1358 8
imp 1359 8
imp 799 1360
imp 1361 8
imp 1362 8
imp 115 1363
imp 1364 8
imp 1365 8
all 1366
imp 1367 8
imp 1368 8
all 1369
imp 1370 8
imp 1371 575
imp 1372 8
imp 1373 8
imp 533 1374
imp 1375 8
imp 1376 8
imp 1347 1377
imp 1378 8
imp 1379 8
all 1380
imp 1381 8
imp 1382 8
all 1383
imp 1384 8
imp 1385 8
all 1386
imp 1387 8
imp 1388 8
all 1389
imp 1390 8
imp 1345 1391
imp 1392 8
imp 1341 1393
imp 1394 8
= 50 869
imp 1396 8
all 1397
imp 1398 8
* 4 403
s 1400
+ 1401 2
= 1402 141
imp 1403 8
all 1404
imp 1405 8
+ 146 1400
= 25 1407
imp 1408 8
all 1409
imp 1410 8
imp 1411 8
imp 1406 1412
imp 1413 8
imp 135 1414
imp 1399 1415
all 1416
all 1417
* 1272 4
s 1419
= 196 1420
imp 1421 8
all 1422
imp 1423 8
* 2 1420
+ 1425 25
= 12 1426
imp 1427 8
all 1428
imp 1429 8
imp 1430 8
imp 1424 1431
imp 1432 8
imp 1433 8
imp 1418 1434
imp 1435 8
imp 1436 8
imp 115 1437
imp 1438 8
imp 1439 8
all 1440
imp 1441 8
imp 1442 8
all 1443
imp 1444 8
* 651 541
s 1446
= 43 1447
imp 1448 8
all 1449
imp 1450 8
* 2 1447
+ 1452 4
= 869 1453
imp 1454 8
all 1455
imp 1456 8
imp 1457 8
imp 1451 1458
imp 1459 8
imp 1460 671
imp 1461 8
imp 1462 8
imp 1445 1463
imp 1464 8
imp 1465 8
imp 1395 1466
imp 1467 8
imp 1468 8
imp 1336 1469
imp 1470 8
imp 1471 8
imp 1271 1472
imp 1473 8
imp 1474 8
all 1475
imp 1476 8
imp 1477 8
all 1478
imp 1479 8
imp 1480 8
all 1481
imp 1482 8
imp 1483 8
all 1484
imp 1485 8
imp 1486 8
all 1487
imp 1488 8
imp 1256 1489
imp 1256 8
imp 1491 91
imp 1492 8
imp 1490 1493
imp 1494 8
imp 1495 324
imp 1496 8
imp 1497 8
imp 65 1498
imp 1499 8
imp 1500 8
all 1501
imp 1502 8
imp 1503 8
all 1504
imp 1505 8
imp 1249 1506
all 1507
imp 1508 8
imp 1245 1509
imp 1510 8
imp 1511 8
imp 21 1512
imp 1513 8
imp 1514 8
all 1515
imp 1516 8
imp 1517 8
all 1518
imp 1519 8
= 24 1232
imp 1521 8
all 1522
imp 1523 8
+ 1237 22
= 12 1525
imp 1526 8
all 1527
imp 1528 8
imp 1529 8
imp 1524 1530
imp 1531 8
* 66 160
s 1533
= 50 1534
imp 1535 8
all 1536
imp 1537 8
* 2 1534
+ 1539 12
= 600 1540
imp 1541 8
all 1542
imp 1543 8
imp 1544 8
imp 1538 1545
imp 1546 8
+ 1131 2
= 1548 44
imp 1549 8
all 1550
imp 1551 8
imp 1552 91
= 93 74
imp 1554 8
all 1555
imp 1556 8
= 99 365
imp 1399 155
all 1559
all 1560
= 159 1420
imp 1562 8
all 1563
imp 1564 8
+ 1425 44
= 12 1566
imp 1567 8
all 1568
imp 1569 8
imp 1570 8
imp 1565 1571
imp 1572 8
imp 1573 8
imp 1561 1574
imp 1575 8
imp 1576 8
imp 115 1577
imp 1578 8
imp 1579 8
all 1580
imp 1581 8
imp 1582 8
all 1583
imp 1584 8
imp 1585 270
imp 1586 8
imp 1587 8
imp 1558 1588
imp 1589 8
imp 1590 8
all 1591
imp 1592 8
imp 1593 8
all 1594
imp 1595 8
imp 1596 8
all 1597
imp 1598 8
imp 1599 8
all 1600
imp 1601 8
imp 1557 1602
imp 1603 8
imp 1553 1604
imp 1605 8
imp 1606 293
imp 1607 8
imp 1608 8
imp 1547 1609
imp 1610 8
imp 1611 8
all 1612
imp 1613 8
imp 1614 8
all 1615
imp 1616 8
imp 1617 324
imp 1618 8
imp 1619 8
imp 65 1620
imp 1621 8
imp 1622 8
all 1623
imp 1624 8
imp 1625 8
all 1626
imp 1627 8
imp 1249 1628
all 1629
imp 1630 8
imp 1532 1631
imp 1632 8
imp 1633 8
imp 21 1634
imp 1635 8
imp 1636 8
all 1637
imp 1638 8
imp 1639 8
all 1640
imp 1641 8
* 667 2
= 4 1643
imp 1642 1644
imp 1520 1645
imp 1229 1646
imp 1182 1647
imp 1086 1648
all 1649
all 1650
all 1651
all 1652
all 1653
all 1654
all 1655
all 1656
all 1657
all 1658
+ 233 2
= 1660 651
imp 1661 8
all 1662
imp 1663 8
+ 22 2
= 1665 197
imp 1666 8
all 1667
imp 1668 8
= 196 1041
imp 1670 8
all 1671
imp 1672 8
+ 1046 25
= 12 1674
imp 1675 8
all 1676
imp 1677 8
imp 1678 8
imp 1673 1679
imp 1680 8
* 66 403
s 1682
= 50 1683
imp 1684 8
all 1685
imp 1686 8
* 2 1683
+ 1688 12
= 800 1689
imp 1690 8
all 1691
imp 1692 8
imp 1693 8
imp 1687 1694
imp 1695 8
imp 1696 296
imp 1697 8
imp 1698 8
all 1699
imp 1700 8
imp 1701 8
all 1702
imp 1703 8
imp 1704 324
imp 1705 8
imp 1706 8
imp 65 1707
imp 1708 8
imp 1709 8
all 1710
imp 1711 8
imp 1712 8
all 1713
imp 1714 8
imp 1058 1715
all 1716
imp 1717 8
imp 1681 1718
imp 1719 8
imp 1720 8
imp 21 1721
imp 1722 8
imp 1723 8
all 1724
imp 1725 8
imp 1726 8
all 1727
imp 1728 8
* 66 541
s 1730
= 50 1731
imp 1732 8
all 1733
imp 1734 8
* 2 1731
+ 1736 12
= 869 1737
imp 1738 8
all 1739
imp 1740 8
imp 1741 8
imp 1735 1742
imp 1743 8
imp 1744 296
imp 1745 8
imp 1746 8
all 1747
imp 1748 8
imp 1749 8
all 1750
imp 1751 8
imp 1752 324
imp 1753 8
imp 1754 8
imp 65 1755
imp 1756 8
imp 1757 8
all 1758
imp 1759 8
imp 1760 8
all 1761
imp 1762 8
imp 1058 1763
all 1764
imp 1765 8
imp 1054 1766
imp 1767 8
imp 1768 8
imp 21 1769
imp 1770 8
imp 1771 8
all 1772
imp 1773 8
imp 1774 8
all 1775
imp 1776 8
= 12 1
+ 2 370
= 4 1779
imp 1778 1780
imp 1778 8
imp 1782 1073
imp 1783 8
imp 1781 1784
imp 1785 8
imp 1777 1786
imp 1729 1787
imp 1669 1788
all 1789
all 1790
all 1791
= 50 74
imp 1793 8
all 1794
imp 1795 8
imp 1796 1202
all 1797
all 1798
* 85 4
s 1800
= 1660 1801
imp 1802 8
all 1803
imp 1804 8
* 2 1801
+ 1806 232
= 12 1807
imp 1808 8
all 1809
imp 1810 8
imp 1811 8
imp 1805 1812
imp 1813 8
imp 1814 8
imp 1799 1815
imp 1816 8
imp 1817 8
imp 115 1818
imp 1819 8
imp 1820 8
all 1821
imp 1822 8
imp 1823 8
all 1824
imp 1825 8
= 44 370
* 1230 25
* 1828 22
= 2 1829
imp 1827 1830
imp 1827 8
imp 1832 91
imp 1833 8
imp 1831 1834
imp 1835 8
s 85
* 1837 4
s 1838
= 159 1839
imp 1840 8
all 1841
imp 1842 8
* 2 1839
+ 1844 44
= 12 1845
imp 1846 8
all 1847
imp 1848 8
imp 1849 8
imp 1843 1850
imp 1851 8
= 43 197
imp 1853 8
all 1854
imp 1855 8
s 100
= 1252 1857
imp 1858 8
all 1859
imp 1860 8
= 364 1272
imp 1862 8
all 1863
imp 1864 8
s 600
= 371 1866
imp 1865 1867
imp 1277 380
imp 1869 8
imp 1868 1870
imp 1871 8
s 1272
+ 1873 2
= 1874 98
imp 1875 8
all 1876
imp 1877 8
imp 1878 391
= 393 404
s 1280
= 50 1881
imp 1882 8
all 1883
imp 1884 8
imp 1885 155
all 1886
all 1887
s 1288
* 1889 4
s 1890
= 159 1891
imp 1892 8
all 1893
imp 1894 8
* 2 1891
+ 1896 44
= 12 1897
imp 1898 8
all 1899
imp 1900 8
imp 1901 8
imp 1895 1902
imp 1903 8
imp 1904 8
imp 1888 1905
imp 1906 8
imp 1907 8
imp 115 1908
imp 1909 8
imp 1910 8
all 1911
imp 1912 8
imp 1913 8
all 1914
imp 1915 8
imp 1916 475
imp 1917 8
imp 1918 8
imp 1880 1919
imp 1920 8
imp 1921 8
all 1922
imp 1923 8
imp 1924 8
all 1925
imp 1926 8
imp 1927 8
all 1928
imp 1929 8
imp 1930 8
all 1931
imp 1932 8
imp 1865 1933
imp 1934 8
imp 1879 1935
imp 1936 8
* 651 403
s 1938
= 43 1939
imp 1940 8
all 1941
imp 1942 8
* 2 1939
+ 1944 4
= 800 1945
imp 1946 8
all 1947
imp 1948 8
imp 1949 8
imp 1943 1950
imp 1951 8
imp 1952 671
imp 1953 8
imp 1954 8
imp 1445 1955
imp 1956 8
imp 1957 8
imp 1395 1958
imp 1959 8
imp 1960 8
imp 1937 1961
imp 1962 8
imp 1963 8
imp 1872 1964
imp 1965 8
imp 1966 8
all 1967
imp 1968 8
imp 1969 8
all 1970
imp 1971 8
imp 1972 8
all 1973
imp 1974 8
imp 1975 8
all 1976
imp 1977 8
imp 1978 8
all 1979
imp 1980 8
imp 1861 1981
imp 1861 8
imp 1983 91
imp 1984 8
imp 1982 1985
imp 1986 8
imp 1987 324
imp 1988 8
imp 1989 8
imp 65 1990
imp 1991 8
imp 1992 8
all 1993
imp 1994 8
imp 1995 8
all 1996
imp 1997 8
imp 1856 1998
all 1999
imp 2000 8
imp 1852 2001
imp 2002 8
imp 2003 8
imp 21 2004
imp 2005 8
imp 2006 8
all 2007
imp 2008 8
imp 2009 8
all 2010
imp 2011 8
= 196 1839
imp 2013 8
all 2014
imp 2015 8
+ 1844 25
= 12 2017
imp 2018 8
all 2019
imp 2020 8
imp 2021 8
imp 2016 2022
imp 2023 8
imp 1937 1469
imp 2025 8
imp 2026 8
imp 1872 2027
imp 2028 8
imp 2029 8
all 2030
imp 2031 8
imp 2032 8
all 2033
imp 2034 8
imp 2035 8
all 2036
imp 2037 8
imp 2038 8
all 2039
imp 2040 8
imp 2041 8
all 2042
imp 2043 8
imp 1861 2044
imp 2045 1985
imp 2046 8
imp 2047 324
imp 2048 8
imp 2049 8
imp 65 2050
imp 2051 8
imp 2052 8
all 2053
imp 2054 8
imp 2055 8
all 2056
imp 2057 8
imp 1856 2058
all 2059
imp 2060 8
imp 2024 2061
imp 2062 8
imp 2063 8
imp 21 2064
imp 2065 8
imp 2066 8
all 2067
imp 2068 8
imp 2069 8
all 2070
imp 2071 8
+ 4 2
= 12 2073
imp 2072 2074
imp 2012 2075
imp 1836 2076
imp 1826 2077
imp 1792 2078
imp 1664 2079
all 2080
all 2081
all 2082
all 2083
all 2084
all 2085
all 2086
all 2087
all 2088
all 2089
all 2090
all 2091
imp 1659 2092
imp 1084 2093
imp 740 2094
imp 356 2095"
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
* 5 248
s 2053
+ 2054 1
= 2055 292
imp 2056 89
all 2057
imp 2058 89
+ 297 2053
= 127 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 286 2067
imp 454 2068
all 2069
all 2070
imp 2071 458
imp 2072 89
imp 2073 89
imp 266 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
all 2082
* 5 351
s 2084
+ 2085 1
= 2086 292
imp 2087 89
all 2088
imp 2089 89
+ 297 2084
= 127 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 286 2098
imp 910 2099
all 2100
all 2101
imp 2102 986
imp 2103 89
imp 2104 89
imp 266 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 1001 2099
all 2114
all 2115
* 112 248
s 2117
+ 2118 1
= 2119 1010
imp 2120 89
all 2121
imp 2122 89
+ 1015 2117
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
imp 2131 89
imp 2116 2132
imp 2133 89
imp 2134 89
imp 266 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2113 2143
all 2144
all 2145
all 2146
imp 2113 89
all 2148
imp 2149 89
all 2150
all 2151
= 470 253
imp 2153 89
all 2154
imp 2155 89
+ 258 0
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
= 7 248
imp 2165 89
all 2166
imp 2167 89
* 310 1045
s 2169
= 169 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 17
= 1166 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
+ 1521 1
= 2184 248
imp 2185 89
all 2186
imp 2187 89
imp 2188 191
+ 248 1
= 2190 267
imp 2191 89
all 2192
imp 2193 89
+ 312 112
= 2195 1129
v n18
= 169 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 306
all 2202
all 2203
v n16
s 2205
* 2206 5
s 2207
= 311 2208
imp 2209 89
all 2210
imp 2211 89
* 1 2208
+ 2213 248
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 89
imp 2204 2222
imp 2223 89
imp 2224 89
imp 266 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
= 350 1488
imp 2234 89
all 2235
imp 2236 89
+ 1493 127
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 2245 89
imp 1485 2246
imp 2247 89
imp 2248 89
imp 266 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 1628
imp 2258 89
imp 2259 89
imp 2233 2260
imp 2261 89
imp 2262 89
imp 2196 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2194 2277
imp 2278 89
imp 2189 2279
imp 2280 89
= 17 59
imp 2282 89
imp 2281 2283
imp 2284 89
imp 2285 89
imp 2183 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
s 18
+ 2295 1
s 387
* 2297 127
s 2298
= 2296 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 18
= 248 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
imp 2312 89
imp 2294 2313
imp 2314 89
imp 2315 89
imp 702 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2168 2324
all 2325
imp 2326 89
imp 906 2327
imp 2328 89
imp 2329 89
imp 2164 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
all 2341
all 2342
all 2343
all 2344
imp 2345 2345
+ 112 312
s 2347
+ 2348 1
= 2349 267
imp 2350 89
all 2351
imp 2352 89
+ 312 1
= 2354 1121
imp 2355 89
all 2356
imp 2357 89
+ 351 127
= 2359 1158
imp 2358 2360
+ 1121 1
= 2362 312
imp 2363 89
all 2364
imp 2365 89
imp 2366 1112
imp 2367 89
imp 2361 2368
imp 2369 89
s 1121
+ 2371 1
= 2372 312
imp 2373 89
all 2374
imp 2375 89
= 112 0
imp 2376 2377
+ 1045 112
= 2379 2197
v n23
= 169 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 306
all 2386
all 2387
v n21
s 2389
* 2390 5
s 2391
= 311 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 248
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2405 89
imp 2388 2406
imp 2407 89
imp 2408 89
imp 266 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
= 169 2205
imp 2418 89
all 2419
imp 2420 89
imp 2421 306
all 2422
all 2423
s 1158
* 2425 5
s 2426
= 350 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 127
= 17 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
imp 2440 89
imp 2424 2441
imp 2442 89
imp 2443 89
imp 266 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
* 59 351
= 2453 17
imp 2454 89
imp 417 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 89
imp 2417 2461
imp 2462 89
imp 2463 89
imp 2380 2464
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
imp 2475 89
all 2476
imp 2477 89
imp 2358 2478
imp 2479 89
imp 2378 2480
imp 2481 89
= 311 1129
imp 2483 89
all 2484
imp 2485 89
= 17 0
imp 2486 2487
+ 1129 1
= 2489 248
imp 2490 89
all 2491
imp 2492 89
+ 2205 112
= 2494 312
= 169 2389
imp 2496 89
all 2497
imp 2498 89
imp 2499 306
all 2500
all 2501
v n19
s 2503
* 2504 5
s 2505
= 350 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 127
= 17 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
imp 2519 89
imp 2502 2520
imp 2521 89
imp 2522 89
imp 266 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
* 59 389
= 2532 17
imp 2533 89
imp 417 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 1513 2540
imp 2541 89
imp 2542 89
imp 2495 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2493 2557
imp 2558 89
imp 2488 2559
imp 2560 89
v n17
= 169 2562
imp 2563 89
all 2564
imp 2565 89
* 5 2197
s 2567
+ 2568 1
= 2569 292
imp 2570 89
all 2571
imp 2572 89
+ 297 2567
= 127 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 286 2581
imp 2566 2582
all 2583
all 2584
* 2371 5
s 2586
= 350 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 127
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
imp 2600 89
imp 2585 2601
imp 2602 89
imp 2603 89
imp 266 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
* 313 2205
s 2613
= 7 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 5
= 2562 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
* 586 5
* 2628 1
= 248 2629
imp 2630 89
imp 2627 2631
imp 2632 89
imp 2633 89
imp 2612 2634
imp 2635 89
imp 2636 89
imp 2561 2637
imp 2638 89
imp 2639 89
imp 2482 2640
imp 2641 89
imp 2642 89
imp 2370 2643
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
imp 2657 89
all 2658
imp 2659 89
imp 2353 2660
imp 2353 89
imp 2662 191
imp 2663 89
imp 2661 2664
imp 2665 89
imp 2666 2313
imp 2667 89
imp 2668 89
imp 702 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2168 2677
all 2678
imp 2679 89
imp 906 2680
imp 2681 89
imp 2682 89
imp 2164 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
all 2694
all 2695
all 2696
all 2697
all 2698
all 2699
imp 2700 2700
+ 112 17
= 2702 248
= 7 341
imp 2704 89
all 2705
imp 2706 89
+ 112 341
s 2708
+ 2709 1
= 2710 1045
imp 2711 89
all 2712
imp 2713 89
= 2354 2205
imp 2715 89
all 2716
imp 2717 89
= 2359 1121
imp 2718 2719
+ 2205 1
= 2721 312
imp 2722 89
all 2723
imp 2724 89
imp 2725 1112
imp 2726 89
imp 2720 2727
imp 2728 89
+ 2206 1
= 2730 312
imp 2731 89
all 2732
imp 2733 89
imp 2734 2377
= 2379 2503
v n24
= 169 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 306
all 2742
all 2743
v n22
s 2745
* 2746 5
s 2747
= 311 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 248
= 17 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
imp 2761 89
imp 2744 2762
imp 2763 89
imp 2764 89
imp 266 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 2461
imp 2774 89
imp 2775 89
imp 2736 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2718 2790
imp 2791 89
imp 2735 2792
imp 2793 89
= 311 1158
imp 2795 89
all 2796
imp 2797 89
imp 2798 2487
+ 1158 1
= 2800 248
imp 2801 89
all 2802
imp 2803 89
+ 2562 112
= 2805 312
= 169 2745
imp 2807 89
all 2808
imp 2809 89
imp 2810 306
all 2811
all 2812
v n20
s 2814
* 2815 5
s 2816
= 350 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 127
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2813 2831
imp 2832 89
imp 2833 89
imp 266 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 2537
imp 2843 89
imp 2844 89
imp 1513 2845
imp 2846 89
imp 2847 89
imp 2806 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2804 2862
imp 2863 89
imp 2799 2864
imp 2865 89
* 5 2503
s 2867
+ 2868 1
= 2869 292
imp 2870 89
all 2871
imp 2872 89
+ 297 2867
= 127 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 286 2881
imp 2201 2882
all 2883
all 2884
= 350 2208
imp 2886 89
all 2887
imp 2888 89
+ 2213 127
= 17 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 2897 89
imp 2885 2898
imp 2899 89
imp 2900 89
imp 266 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
* 313 2562
s 2910
= 7 2911
imp 2912 89
all 2913
imp 2914 89
* 1 2911
+ 2916 5
= 2197 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2915 2922
imp 2923 89
imp 2924 2631
imp 2925 89
imp 2926 89
imp 2909 2927
imp 2928 89
imp 2929 89
imp 2866 2930
imp 2931 89
imp 2932 89
imp 2794 2933
imp 2934 89
imp 2935 89
imp 2729 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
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
imp 2714 2953
imp 2714 89
imp 2955 191
imp 2956 89
imp 2954 2957
imp 2958 89
imp 2959 2313
imp 2960 89
imp 2961 89
imp 702 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2707 2970
all 2971
imp 2972 89
imp 1092 2973
imp 2974 89
imp 2975 89
imp 2164 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
= 7 389
imp 2985 89
all 2986
imp 2987 89
imp 2988 2970
all 2989
imp 2990 89
imp 1400 2991
imp 2992 89
imp 2993 89
imp 2164 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 104
imp 2984 3003
imp 2703 3004
all 3005
all 3006
all 3007
all 3008
all 3009
all 3010
all 3011
all 3012
imp 3013 3013
= 1696 351
+ 313 1
= 3016 389
imp 3017 89
all 3018
imp 3019 89
imp 3020 2377
= 1114 312
imp 3022 89
all 3023
imp 3024 89
= 1119 1045
= 311 2427
imp 3027 89
all 3028
imp 3029 89
+ 2432 248
= 17 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3030 3036
imp 3037 89
imp 3038 89
imp 2424 3039
imp 3040 89
imp 3041 89
imp 266 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 1194 2458
imp 3051 89
imp 3052 89
imp 3050 3053
imp 3054 89
imp 3055 89
imp 3026 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3025 3070
imp 3071 89
imp 3021 3072
imp 3073 89
* 5 1045
s 3075
+ 3076 1
= 3077 292
imp 3078 89
all 3079
imp 3080 89
+ 297 3075
= 127 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 286 3089
imp 271 3090
all 3091
all 3092
imp 3093 329
imp 3094 89
imp 3095 89
imp 266 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
= 7 312
imp 3105 89
all 3106
imp 3107 89
+ 112 1045
s 3109
+ 3110 1
= 3111 1129
imp 3112 89
all 3113
imp 3114 89
= 2354 2197
imp 3116 89
all 3117
imp 3118 89
= 2359 2562
imp 3119 3120
+ 2197 1
= 3122 312
imp 3123 89
all 3124
imp 3125 89
imp 3126 1112
imp 3127 89
imp 3121 3128
imp 3129 89
s 2197
+ 3131 1
= 3132 312
imp 3133 89
all 3134
imp 3135 89
imp 3136 2377
= 2379 2389
v n26
= 169 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 306
all 3144
all 3145
s 2737
* 3147 5
s 3148
= 311 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 248
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 89
imp 3146 3163
imp 3164 89
imp 3165 89
imp 266 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 2461
imp 3175 89
imp 3176 89
imp 3138 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3119 3191
imp 3192 89
imp 3137 3193
imp 3194 89
= 311 2205
imp 3196 89
all 3197
imp 3198 89
imp 3199 2487
= 2721 248
imp 3201 89
all 3202
imp 3203 89
+ 2503 112
= 3205 312
= 350 2748
imp 3207 89
all 3208
imp 3209 89
+ 2753 127
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3210 3216
imp 3217 89
imp 3218 89
imp 2744 3219
imp 3220 89
imp 3221 89
imp 266 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 2537
imp 3231 89
imp 3232 89
imp 1513 3233
imp 3234 89
imp 3235 89
imp 3206 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3204 3250
imp 3251 89
imp 3200 3252
imp 3253 89
= 169 2814
imp 3255 89
all 3256
imp 3257 89
* 5 2389
s 3259
+ 3260 1
= 3261 292
imp 3262 89
all 3263
imp 3264 89
+ 297 3259
= 127 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
imp 286 3273
imp 3258 3274
all 3275
all 3276
* 3131 5
s 3278
= 350 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 127
= 17 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 3292 89
imp 3277 3293
imp 3294 89
imp 3295 89
imp 266 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
* 313 2503
s 3305
= 7 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 5
= 2814 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
imp 3319 2631
imp 3320 89
imp 3321 89
imp 3304 3322
imp 3323 89
imp 3324 89
imp 3254 3325
imp 3326 89
imp 3327 89
imp 3195 3328
imp 3329 89
imp 3330 89
imp 3130 3331
imp 3332 89
imp 3333 89
all 3334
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
imp 3115 3348
imp 3115 89
imp 3350 191
imp 3351 89
imp 3349 3352
imp 3353 89
imp 3354 2313
imp 3355 89
imp 3356 89
imp 702 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3108 3365
all 3366
imp 3367 89
imp 367 3368
imp 3369 89
imp 3370 89
imp 2164 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
= 388 354
imp 3380 89
all 3381
imp 3382 89
+ 359 112
= 17 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
* 310 2205
s 3392
= 169 3393
imp 3394 89
all 3395
imp 3396 89
* 1 3393
+ 3398 17
= 2562 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
+ 1167 1
= 3407 248
imp 3408 89
all 3409
imp 3410 89
imp 3411 191
= 2190 1166
imp 3413 89
all 3414
imp 3415 89
= 2195 1121
imp 3258 306
all 3418
all 3419
= 311 3279
imp 3421 89
all 3422
imp 3423 89
+ 3284 248
= 17 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3424 3430
imp 3431 89
imp 3432 89
imp 3420 3433
imp 3434 89
imp 3435 89
imp 266 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 2260
imp 3445 89
imp 3446 89
imp 3417 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3416 3461
imp 3462 89
imp 3412 3463
imp 3464 89
imp 3465 2283
imp 3466 89
imp 3467 89
imp 3406 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 2313
imp 3477 89
imp 3478 89
imp 702 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3108 3487
all 3488
imp 3489 89
imp 3391 3490
imp 3491 89
imp 3492 89
imp 2164 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
* 586 1
= 5 3502
imp 3501 3503
imp 3379 3504
imp 3104 3505
imp 3074 3506
imp 3015 3507
all 3508
all 3509
all 3510
all 3511
all 3512
all 3513
all 3514
all 3515
all 3516
all 3517
imp 3518 3518
= 18 112
= 350 17
imp 3521 89
all 3522
imp 3523 89
imp 3524 191
= 25 127
imp 3526 89
all 3527
imp 3528 89
= 1043 351
imp 1806 1745
imp 3531 89
imp 3532 89
imp 3530 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3529 3547
imp 3548 89
imp 3525 3549
imp 3550 89
imp 1879 3551
imp 3520 3552
all 3553
all 3554
all 3555
all 3556
= 7 51
imp 3558 89
all 3559
imp 3560 89
imp 3561 191
+ 51 112
= 3563 127
= 169 51
imp 3565 89
all 3566
imp 3567 89
imp 3568 306
all 3569
all 3570
* 250 5
s 3572
= 350 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 127
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 3571 3587
imp 3588 89
imp 3589 89
imp 266 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 1628
imp 3599 89
imp 3600 89
imp 1268 3601
imp 3602 89
imp 3603 89
imp 3564 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 483 3618
imp 3619 89
imp 3562 3620
imp 3621 89
all 3622
+ 17 51
s 3624
+ 3625 1
= 3626 17
imp 3627 89
all 3628
imp 3629 89
imp 3630 191
= 25 3624
imp 3632 89
all 3633
imp 3634 89
+ 248 51
= 1043 3636
+ 267 51
= 169 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 306
all 3643
all 3644
+ 312 51
s 3646
* 3647 5
s 3648
= 311 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 248
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
imp 3662 89
imp 3645 3663
imp 3664 89
imp 3665 89
imp 266 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 1745
imp 3675 89
imp 3676 89
imp 3637 3677
imp 3678 89
imp 3679 89
all 3680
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
imp 3635 3691
imp 3692 89
imp 3631 3693
imp 3694 89
+ 5 51
= 1 3696
imp 3695 3697
all 3698
all 3699
* 5 389
s 3701
+ 3702 1
= 3703 292
imp 3704 89
all 3705
imp 3706 89
+ 297 3701
= 127 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
imp 286 3715
imp 454 3716
all 3717
all 3718
imp 3719 1340
imp 3720 89
imp 3721 89
imp 266 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 1352
all 3731
all 3732
imp 2116 1367
imp 3734 89
imp 3735 89
imp 266 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
* 5 312
s 3745
+ 3746 1
= 3747 292
imp 3748 89
all 3749
imp 3750 89
+ 297 3745
= 127 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 286 3759
imp 1382 3760
all 3761
all 3762
imp 3763 1401
imp 3764 89
imp 3765 89
imp 266 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
* 1 112
= 5 3775
imp 3776 89
imp 3774 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3744 3782
all 3783
all 3784
all 3785
imp 3763 1436
imp 3787 89
imp 3788 89
imp 266 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3774 104
imp 3797 3798
all 3799
all 3800
all 3801
all 3802
+ 351 1
= 3804 1053
imp 3805 89
all 3806
imp 3807 89
= 1114 313
imp 3808 3809
+ 1053 1
= 3811 351
imp 3812 89
all 3813
imp 3814 89
imp 3815 191
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3819 89
all 3820
= 25 1521
imp 3822 89
all 3823
imp 3824 89
= 8 1053
imp 3825 3826
= 2184 17
imp 3828 89
all 3829
imp 3830 89
imp 3831 191
imp 3832 89
imp 3827 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
hyp
spec 243 352 3839
spec 3838 248 3840
= 112 18
+ 1597 1
= 3843 312
imp 3844 89
all 3845
imp 3846 89
imp 3847 191
= 2354 1521
imp 3849 89
all 3850
imp 3851 89
= 2379 1130
= 169 3131
imp 3854 89
all 3855
imp 3856 89
imp 3857 306
all 3858
all 3859
s 2206
* 3861 5
s 3862
= 311 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 248
= 17 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
imp 3876 89
imp 3860 3877
imp 3878 89
imp 3879 89
imp 266 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 2452 1628
imp 3889 89
imp 3890 89
imp 3888 3891
imp 3892 89
imp 3893 89
imp 3853 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3852 3908
imp 3909 89
imp 3848 3910
imp 3911 89
imp 3912 89
all 3913
+ 1668 1
= 3915 17
imp 3916 89
all 3917
imp 3918 89
imp 3919 191
= 25 1486
imp 3921 89
all 3922
imp 3923 89
= 1043 2425
= 169 2504
imp 3926 89
all 3927
imp 3928 89
imp 3929 306
all 3930
all 3931
s 2562
s 3933
* 3934 5
s 3935
= 311 3936
imp 3937 89
all 3938
imp 3939 89
* 1 3936
+ 3941 248
= 17 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3940 3947
imp 3948 89
imp 3949 89
imp 3932 3950
imp 3951 89
imp 3952 89
imp 266 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 1745
imp 3962 89
imp 3963 89
imp 3925 3964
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
imp 3975 89
all 3976
imp 3977 89
imp 3924 3978
imp 3979 89
imp 3920 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
spec 2051 313 3839
spec 3985 389 3986
= 127 2702
* 5 1158
s 3989
+ 3990 1
= 3991 292
imp 3992 89
all 3993
imp 3994 89
+ 297 3989
= 127 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
imp 286 4003
imp 1482 4004
all 4005
all 4006
= 388 1488
imp 4008 89
all 4009
imp 4010 89
+ 1493 112
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4011 4017
imp 4018 89
imp 4019 89
imp 4007 4020
imp 4021 89
imp 4022 89
imp 266 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
* 5 1121
s 4034
+ 4035 1
= 4036 292
imp 4037 89
all 4038
imp 4039 89
+ 297 4034
= 127 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
imp 286 4048
imp 910 4049
all 4050
all 4051
imp 4052 986
imp 4053 89
imp 4054 89
imp 266 4055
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
spec 2151 312 3839
spec 4066 351 4067
= 248 247
= 7 351
imp 4070 89
all 4071
imp 4072 89
* 310 2745
s 4074
= 169 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 17
= 2381 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
+ 1486 1
= 4089 248
imp 4090 89
all 4091
imp 4092 89
imp 4093 191
= 2190 1045
imp 4095 89
all 4096
imp 4097 89
= 2195 1158
= 169 2503
imp 4100 89
all 4101
imp 4102 89
imp 4103 306
all 4104
all 4105
* 3933 5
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
imp 4106 4122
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
imp 4133 2260
imp 4134 89
imp 4135 89
imp 4099 4136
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
imp 4098 4150
imp 4151 89
imp 4094 4152
imp 4153 89
imp 4154 2283
imp 4155 89
imp 4156 89
imp 4088 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 2313
imp 4166 89
imp 4167 89
imp 702 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4073 4176
all 4177
imp 4178 89
imp 405 4179
imp 4180 89
imp 4181 89
imp 2164 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
* 310 2381
s 4193
= 169 4194
imp 4195 89
all 4196
imp 4197 89
* 1 4194
+ 4199 17
= 2737 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
imp 4207 3468
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 2313
imp 4216 89
imp 4217 89
imp 702 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 2168 4226
all 4227
imp 4228 89
imp 906 4229
imp 4230 89
imp 4231 89
imp 2164 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
* 310 2737
s 4244
= 169 4245
imp 4246 89
all 4247
imp 4248 89
v n25
* 1 4245
+ 4251 17
= 4250 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4249 4257
imp 4258 89
imp 4259 2286
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 2313
imp 4268 89
imp 4269 89
imp 702 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 2168 4278
all 4279
imp 4280 89
imp 906 4281
imp 4282 89
imp 4283 89
imp 2164 4284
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
all 4295
= 3139 2176
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 2174 4301
imp 4302 89
imp 4303 2286
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 2313
imp 4312 89
imp 4313 89
imp 702 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 2168 4322
all 4323
imp 4324 89
imp 906 4325
imp 4326 89
imp 4327 89
imp 2164 4328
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
all 4339
all 4340
mp 2345 3839 3839
spec 2344 1158 4342
spec 4341 1129 4343
spec 4296 17 4344
spec 4243 17 4345
= 389 1696
* 310 2389
s 4348
= 169 4349
imp 4350 89
all 4351
imp 4352 89
* 1 4349
+ 4354 17
= 2745 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4353 4360
imp 4361 89
imp 4362 3468
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 2313
imp 4371 89
imp 4372 89
imp 702 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 3108 4381
all 4382
imp 4383 89
imp 3391 4384
imp 4385 89
imp 4386 89
imp 2164 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
+ 1130 1
= 4398 248
imp 4399 89
all 4400
imp 4401 89
imp 4402 191
= 2190 1129
imp 4404 89
all 4405
imp 4406 89
= 2195 2205
= 311 2506
imp 4409 89
all 4410
imp 4411 89
+ 2511 248
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
imp 2502 4421
imp 4422 89
imp 4423 89
imp 266 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 2260
imp 4433 89
imp 4434 89
imp 4408 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4407 4449
imp 4450 89
imp 4403 4451
imp 4452 89
imp 4453 2283
imp 4454 89
imp 4455 89
imp 4088 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 2313
imp 4465 89
imp 4466 89
imp 702 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 2168 4475
all 4476
imp 4477 89
imp 906 4478
imp 4479 89
imp 4480 89
imp 2164 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4207 2286
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 2313
imp 4501 89
imp 4502 89
imp 702 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 2168 4511
all 4512
imp 4513 89
imp 906 4514
imp 4515 89
imp 4516 89
imp 2164 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
all 4528
= 4250 2176
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 2174 4534
imp 4535 89
imp 4536 2286
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 2313
imp 4545 89
imp 4546 89
imp 702 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 2168 4555
all 4556
imp 4557 89
imp 906 4558
imp 4559 89
imp 4560 89
imp 2164 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
all 4572
all 4573
spec 2344 1129 4342
spec 4574 1166 4575
spec 4529 112 4576
spec 4492 112 4577
+ 389 248
= 351 4579
= 388 315
imp 4581 89
all 4582
imp 4583 89
+ 320 112
= 17 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
+ 112 2562
s 4593
+ 4594 1
= 4595 2504
imp 4596 89
all 4597
imp 4598 89
= 2354 3147
imp 4600 89
all 4601
imp 4602 89
s 2381
= 2359 4604
imp 4603 4605
+ 3147 1
= 4607 312
imp 4608 89
all 4609
imp 4610 89
imp 4611 1112
imp 4612 89
imp 4606 4613
imp 4614 89
s 3147
+ 4616 1
= 4617 312
imp 4618 89
all 4619
imp 4620 89
imp 4621 2377
v n27
s 4623
= 2379 4624
v n32
s 4626
= 169 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 306
all 4632
all 4633
v n30
s 4635
s 4636
* 4637 5
s 4638
= 311 4639
imp 4640 89
all 4641
imp 4642 89
* 1 4639
+ 4644 248
= 17 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4643 4650
imp 4651 89
imp 4652 89
imp 4634 4653
imp 4654 89
imp 4655 89
imp 266 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 2461
imp 4665 89
imp 4666 89
imp 4625 4667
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
imp 4678 89
all 4679
imp 4680 89
imp 4603 4681
imp 4682 89
imp 4622 4683
imp 4684 89
= 311 2745
imp 4686 89
all 4687
imp 4688 89
imp 4689 2487
+ 2745 1
= 4691 248
imp 4692 89
all 4693
imp 4694 89
+ 4250 112
= 4696 312
= 169 4635
imp 4698 89
all 4699
imp 4700 89
imp 4701 306
all 4702
all 4703
v n28
s 4705
* 4706 5
s 4707
= 350 4708
imp 4709 89
all 4710
imp 4711 89
* 1 4708
+ 4713 127
= 17 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4712 4719
imp 4720 89
imp 4721 89
imp 4704 4722
imp 4723 89
imp 4724 89
imp 266 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 2537
imp 4734 89
imp 4735 89
imp 1513 4736
imp 4737 89
imp 4738 89
imp 4697 4739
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
imp 4695 4753
imp 4754 89
imp 4690 4755
imp 4756 89
* 5 4623
s 4758
+ 4759 1
= 4760 292
imp 4761 89
all 4762
imp 4763 89
+ 297 4758
= 127 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4764 4770
imp 4771 89
imp 286 4772
imp 3143 4773
all 4774
all 4775
= 350 3149
imp 4777 89
all 4778
imp 4779 89
+ 3154 127
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
imp 4776 4789
imp 4790 89
imp 4791 89
imp 266 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
* 313 4623
s 4801
= 7 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 5
= 4705 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
imp 4815 2631
imp 4816 89
imp 4817 89
imp 4800 4818
imp 4819 89
imp 4820 89
imp 4757 4821
imp 4822 89
imp 4823 89
imp 4685 4824
imp 4825 89
imp 4826 89
imp 4615 4827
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
imp 4841 89
all 4842
imp 4843 89
imp 4599 4844
imp 4599 89
imp 4846 191
imp 4847 89
imp 4845 4848
imp 4849 89
imp 4850 2313
imp 4851 89
imp 4852 89
imp 702 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 2707 4861
all 4862
imp 4863 89
imp 4592 4864
imp 4865 89
imp 4866 89
imp 2164 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
+ 112 2197
s 4878
+ 4879 1
= 4880 2815
imp 4881 89
all 4882
imp 4883 89
s 4250
= 2354 4885
imp 4886 89
all 4887
imp 4888 89
= 2359 3147
imp 4889 4890
+ 4885 1
= 4892 312
imp 4893 89
all 4894
imp 4895 89
imp 4896 1112
imp 4897 89
imp 4891 4898
imp 4899 89
s 4885
+ 4901 1
= 4902 312
imp 4903 89
all 4904
imp 4905 89
imp 4906 2377
= 2379 4706
v n33
s 4909
= 169 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 306
all 4915
all 4916
v n31
s 4918
s 4919
* 4920 5
s 4921
= 311 4922
imp 4923 89
all 4924
imp 4925 89
* 1 4922
+ 4927 248
= 17 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 89
imp 4917 4936
imp 4937 89
imp 4938 89
imp 266 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 2461
imp 4948 89
imp 4949 89
imp 4908 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4889 4964
imp 4965 89
imp 4907 4966
imp 4967 89
= 311 2381
imp 4969 89
all 4970
imp 4971 89
imp 4972 2487
+ 2381 1
= 4974 248
imp 4975 89
all 4976
imp 4977 89
+ 3139 112
= 4979 312
= 169 4918
imp 4981 89
all 4982
imp 4983 89
imp 4984 306
all 4985
all 4986
v n29
s 4988
* 4989 5
s 4990
= 350 4991
imp 4992 89
all 4993
imp 4994 89
* 1 4991
+ 4996 127
= 17 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4995 5002
imp 5003 89
imp 5004 89
imp 4987 5005
imp 5006 89
imp 5007 89
imp 266 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 2537
imp 5017 89
imp 5018 89
imp 1513 5019
imp 5020 89
imp 5021 89
imp 4980 5022
imp 5023 89
imp 5024 89
all 5025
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
imp 4978 5036
imp 5037 89
imp 4973 5038
imp 5039 89
= 169 4623
imp 5041 89
all 5042
imp 5043 89
* 5 4705
s 5045
+ 5046 1
= 5047 292
imp 5048 89
all 5049
imp 5050 89
+ 297 5045
= 127 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5051 5057
imp 5058 89
imp 286 5059
imp 5044 5060
all 5061
all 5062
* 4885 5
s 5064
= 350 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 127
= 17 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
imp 5078 89
imp 5063 5079
imp 5080 89
imp 5081 89
imp 266 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
* 313 4705
s 5091
= 7 5092
imp 5093 89
all 5094
imp 5095 89
* 1 5092
+ 5097 5
= 4988 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
imp 5105 2631
imp 5106 89
imp 5107 89
imp 5090 5108
imp 5109 89
imp 5110 89
imp 5040 5111
imp 5112 89
imp 5113 89
imp 4968 5114
imp 5115 89
imp 5116 89
imp 4900 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 4884 5134
imp 4884 89
imp 5136 191
imp 5137 89
imp 5135 5138
imp 5139 89
imp 5140 2313
imp 5141 89
imp 5142 89
imp 702 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 2168 5151
all 5152
imp 5153 89
imp 906 5154
imp 5155 89
imp 5156 89
imp 2164 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
= 2349 2390
imp 5169 89
all 5170
imp 5171 89
s 3139
= 2354 5173
imp 5174 89
all 5175
imp 5176 89
= 2359 4885
imp 5177 5178
+ 5173 1
= 5180 312
imp 5181 89
all 5182
imp 5183 89
imp 5184 1112
imp 5185 89
imp 5179 5186
imp 5187 89
s 5173
+ 5189 1
= 5190 312
imp 5191 89
all 5192
imp 5193 89
imp 5194 2377
= 2379 4989
v n34
s 5197
= 169 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 306
all 5203
all 5204
s 4627
* 5206 5
s 5207
= 311 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 248
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
imp 5221 89
imp 5205 5222
imp 5223 89
imp 5224 89
imp 266 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 2461
imp 5234 89
imp 5235 89
imp 5196 5236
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
imp 5177 5250
imp 5251 89
imp 5195 5252
imp 5253 89
* 5 4988
s 5255
+ 5256 1
= 5257 292
imp 5258 89
all 5259
imp 5260 89
+ 297 5255
= 127 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 5261 5267
imp 5268 89
imp 286 5269
imp 2566 5270
all 5271
all 5272
imp 5273 2601
imp 5274 89
imp 5275 89
imp 266 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
* 313 4988
s 5285
= 7 5286
imp 5287 89
all 5288
imp 5289 89
* 1 5286
+ 5291 5
= 4635 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5290 5297
imp 5298 89
imp 5299 2631
imp 5300 89
imp 5301 89
imp 5284 5302
imp 5303 89
imp 5304 89
imp 2561 5305
imp 5306 89
imp 5307 89
imp 5254 5308
imp 5309 89
imp 5310 89
imp 5188 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5172 5328
imp 5172 89
imp 5330 191
imp 5331 89
imp 5329 5332
imp 5333 89
imp 5334 2313
imp 5335 89
imp 5336 89
imp 702 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 2168 5345
all 5346
imp 5347 89
imp 906 5348
imp 5349 89
imp 5350 89
imp 2164 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
all 5362
= 2349 2746
imp 5364 89
all 5365
imp 5366 89
= 2354 4624
imp 5368 89
all 5369
imp 5370 89
= 2359 5173
imp 5371 5372
+ 4624 1
= 5374 312
imp 5375 89
all 5376
imp 5377 89
imp 5378 1112
imp 5379 89
imp 5373 5380
imp 5381 89
s 4624
+ 5383 1
= 5384 312
imp 5385 89
all 5386
imp 5387 89
imp 5388 2377
= 2379 4636
v n35
s 5391
= 169 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 306
all 5397
all 5398
s 4910
* 5400 5
s 5401
= 311 5402
imp 5403 89
all 5404
imp 5405 89
* 1 5402
+ 5407 248
= 17 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5406 5413
imp 5414 89
imp 5415 89
imp 5399 5416
imp 5417 89
imp 5418 89
imp 266 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 2461
imp 5428 89
imp 5429 89
imp 5390 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5371 5444
imp 5445 89
imp 5389 5446
imp 5447 89
* 313 4635
s 5449
= 7 5450
imp 5451 89
all 5452
imp 5453 89
* 1 5450
+ 5455 5
= 4918 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5454 5461
imp 5462 89
imp 5463 2631
imp 5464 89
imp 5465 89
imp 2612 5466
imp 5467 89
imp 5468 89
imp 2561 5469
imp 5470 89
imp 5471 89
imp 5448 5472
imp 5473 89
imp 5474 89
imp 5382 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5367 5492
imp 5367 89
imp 5494 191
imp 5495 89
imp 5493 5496
imp 5497 89
imp 5498 2313
imp 5499 89
imp 5500 89
imp 702 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 2168 5509
all 5510
imp 5511 89
imp 906 5512
imp 5513 89
imp 5514 89
imp 2164 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
all 5526
all 5527
* 313 4918
s 5529
= 7 5530
imp 5531 89
all 5532
imp 5533 89
* 1 5530
+ 5535 5
= 4626 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5534 5541
imp 5542 89
imp 5543 2631
imp 5544 89
imp 5545 89
imp 2612 5546
imp 5547 89
imp 5548 89
imp 2561 5549
imp 5550 89
imp 5551 89
imp 2482 5552
imp 5553 89
imp 5554 89
imp 2370 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 2353 5572
imp 5573 2664
imp 5574 89
imp 5575 2313
imp 5576 89
imp 5577 89
imp 702 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 2168 5586
all 5587
imp 5588 89
imp 906 5589
imp 5590 89
imp 5591 89
imp 2164 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
all 5603
all 5604
all 5605
= 4909 2620
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 2618 5611
imp 5612 89
imp 5613 2631
imp 5614 89
imp 5615 89
imp 2612 5616
imp 5617 89
imp 5618 89
imp 2561 5619
imp 5620 89
imp 5621 89
imp 2482 5622
imp 5623 89
imp 5624 89
imp 2370 5625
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
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 2353 5642
imp 5643 2664
imp 5644 89
imp 5645 2313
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
imp 2168 5656
all 5657
imp 5658 89
imp 906 5659
imp 5660 89
imp 5661 89
imp 2164 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
all 5673
all 5674
all 5675
all 5676
mp 2700 3839 3839
spec 2699 2205 5678
spec 5677 1121 5679
spec 5606 1167 5680
spec 5528 1045 5681
spec 5363 267 5682
spec 5168 127 5683
+ 351 389
= 312 5685
= 388 1055
imp 5687 89
all 5688
imp 5689 89
+ 1060 112
= 17 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5690 5696
imp 5697 89
= 7 267
imp 5699 89
all 5700
imp 5701 89
* 313 3139
s 5703
= 7 5704
imp 5705 89
all 5706
imp 5707 89
* 1 5704
+ 5709 5
= 4623 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5708 5715
imp 5716 89
imp 5717 2631
imp 5718 89
imp 5719 89
imp 5090 5720
imp 5721 89
imp 5722 89
imp 5040 5723
imp 5724 89
imp 5725 89
imp 4968 5726
imp 5727 89
imp 5728 89
imp 4900 5729
imp 5730 89
imp 5731 89
all 5732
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
imp 4884 5746
imp 5747 5138
imp 5748 89
imp 5749 2313
imp 5750 89
imp 5751 89
imp 702 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5702 5760
all 5761
imp 5762 89
imp 5698 5763
imp 5764 89
imp 5765 89
imp 2164 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
+ 112 2503
s 5777
+ 5778 1
= 5779 2390
imp 5780 89
all 5781
imp 5782 89
= 311 2737
imp 5784 89
all 5785
imp 5786 89
imp 5787 2487
+ 2737 1
= 5789 248
imp 5790 89
all 5791
imp 5792 89
+ 4623 112
= 5794 312
= 169 4626
imp 5796 89
all 5797
imp 5798 89
imp 5799 306
all 5800
all 5801
* 4636 5
s 5803
= 350 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 127
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
imp 5817 89
imp 5802 5818
imp 5819 89
imp 5820 89
imp 266 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 2537
imp 5830 89
imp 5831 89
imp 1513 5832
imp 5833 89
imp 5834 89
imp 5795 5835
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
imp 5793 5849
imp 5850 89
imp 5788 5851
imp 5852 89
= 169 4705
imp 5854 89
all 5855
imp 5856 89
imp 5857 5270
all 5858
all 5859
* 5173 5
s 5861
= 350 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 127
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
imp 5875 89
imp 5860 5876
imp 5877 89
imp 5878 89
imp 266 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 4818
imp 5888 89
imp 5889 89
imp 5853 5890
imp 5891 89
imp 5892 89
imp 5254 5893
imp 5894 89
imp 5895 89
imp 5188 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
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
imp 5783 5913
imp 5783 89
imp 5915 191
imp 5916 89
imp 5914 5917
imp 5918 89
imp 5919 2313
imp 5920 89
imp 5921 89
imp 702 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 2168 5930
all 5931
imp 5932 89
imp 906 5933
imp 5934 89
imp 5935 89
imp 2164 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
* 5 4635
s 5948
+ 5949 1
= 5950 292
imp 5951 89
all 5952
imp 5953 89
+ 297 5948
= 127 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 286 5962
imp 2566 5963
all 5964
all 5965
imp 5966 2601
imp 5967 89
imp 5968 89
imp 266 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 5108
imp 5978 89
imp 5979 89
imp 2561 5980
imp 5981 89
imp 5982 89
imp 5448 5983
imp 5984 89
imp 5985 89
imp 5382 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 5367 6003
imp 6004 5496
imp 6005 89
imp 6006 2313
imp 6007 89
imp 6008 89
imp 702 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 2168 6017
all 6018
imp 6019 89
imp 906 6020
imp 6021 89
imp 6022 89
imp 2164 6023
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
all 6034
= 2349 4604
imp 6036 89
all 6037
imp 6038 89
= 2354 4706
imp 6040 89
all 6041
imp 6042 89
= 2359 4624
imp 6043 6044
+ 4706 1
= 6046 312
imp 6047 89
all 6048
imp 6049 89
imp 6050 1112
imp 6051 89
imp 6045 6052
imp 6053 89
s 4706
+ 6055 1
= 6056 312
imp 6057 89
all 6058
imp 6059 89
imp 6060 2377
= 2379 4919
v n36
s 6063
= 169 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 306
all 6069
all 6070
s 5198
* 6072 5
s 6073
= 311 6074
imp 6075 89
all 6076
imp 6077 89
* 1 6074
+ 6079 248
= 17 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6078 6085
imp 6086 89
imp 6087 89
imp 6071 6088
imp 6089 89
imp 6090 89
imp 266 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 2461
imp 6100 89
imp 6101 89
imp 6062 6102
imp 6103 89
imp 6104 89
all 6105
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
imp 6043 6116
imp 6117 89
imp 6061 6118
imp 6119 89
imp 2612 5302
imp 6121 89
imp 6122 89
imp 2561 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
imp 6128 89
imp 6054 6129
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
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6039 6146
imp 6039 89
imp 6148 191
imp 6149 89
imp 6147 6150
imp 6151 89
imp 6152 2313
imp 6153 89
imp 6154 89
imp 702 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 2168 6163
all 6164
imp 6165 89
imp 906 6166
imp 6167 89
imp 6168 89
imp 2164 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
all 6180
all 6181
imp 2482 5472
imp 6183 89
imp 6184 89
imp 2370 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 2353 6202
imp 6203 2664
imp 6204 89
imp 6205 2313
imp 6206 89
imp 6207 89
imp 702 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 2168 6216
all 6217
imp 6218 89
imp 906 6219
imp 6220 89
imp 6221 89
imp 2164 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
all 6233
all 6234
all 6235
= 4626 2620
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 2618 6241
imp 6242 89
imp 6243 2631
imp 6244 89
imp 6245 89
imp 2612 6246
imp 6247 89
imp 6248 89
imp 2561 6249
imp 6250 89
imp 6251 89
imp 2482 6252
imp 6253 89
imp 6254 89
imp 2370 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 2353 6272
imp 6273 2664
imp 6274 89
imp 6275 2313
imp 6276 89
imp 6277 89
imp 702 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 2168 6286
all 6287
imp 6288 89
imp 906 6289
imp 6290 89
imp 6291 89
imp 2164 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
all 6303
all 6304
all 6305
all 6306
spec 2699 1121 5678
spec 6307 1158 6308
spec 6236 1130 6309
spec 6182 1166 6310
spec 6035 1045 6311
spec 5947 248 6312
+ 312 351
= 341 6314
= 389 51
imp 6316 89
= 267 1
= 17 1
* 248 127
* 6320 112
* 389 248
* 6322 127
= 6323 1
* 6320 17
* 6322 112
= 6326 1
+ 341 1
= 341 6328
= 1 312
= 1166 1158
imp 6331 89
* 2425 1045
* 6333 267
= 351 6334
imp 6331 6335
= 351 0
imp 6332 6337
imp 6338 89
imp 6336 6339
mp 6338 3839 3839
intro 6341
intro 6342
mp 6340 3839 6343
intro 6344
dne 6345
+ 1158 389
+ 1158 51
= 6347 6348
+ 1 351
+ 1 51
= 6350 6351
= 351 51
imp 6352 6353
+ 1 312
= 6355 13
= 312 5
imp 6356 6357
all 6358
spec 46 389 3839
spec 6359 51 6360
spec 6354 1158 6361
+ 1121 351
= 6363 1
+ 1166 389
+ 1129 351
= 6366 1
= 2371 1
+ 51 1158
+ 1121 51
= 1 6370
+ 1 1121
= 2362 6372
spec 15 1158 3839
spec 6373 51 6374
refl 6348
law 6376
subst 6371 6348 6369 6375 6377
= 6370 1
+ 1158 0
s 6380
+ 1121 0
s 6382
= 6383 193
add0 1158
law 6385
refl 6381
law 6387
subst 6384 6380 1158 6386 6388
addS 1158 0
law 6390
subst 6379 6381 2425 6389 6391
subst 6371 6348 2425 6392 6377
subst 6368 6348 6369 6375 6393
subst 6368 6369 6348 6378 6394
subst 6367 2425 6348 6395 3839
= 6363 6350
= 1 1129
refl 1166
law 6399
subst 6398 1166 1158 3839 6400
refl 6347
law 6402
subst 6397 1158 1166 6401 6403
subst 6364 6365 6348 6396 6404
mp 6349 6362 6405
mp 6316 3839 6406
intro 6407
mp 6332 6346 6408
refl 351
law 6410
subst 6330 351 0 6409 6411
+ 341 0
= 1 6413
+ 312 0
add0 312
law 6416
refl 6415
law 6418
subst 6414 6415 312 6417 6419
subst 6329 0 351 6412 6420
= 1 341
= 4089 3936
imp 6423 89
all 6424
imp 6425 89
+ 3941 1045
= 17 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6426 6432
imp 6433 89
= 7 3131
imp 6435 89
all 6436
imp 6437 89
imp 6438 5760
all 6439
imp 6440 89
imp 6434 6441
imp 6442 89
imp 6443 89
imp 2164 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
= 6365 2425
= 6366 2371
s 3131
* 6455 5
s 6456
= 3407 6457
imp 6458 89
all 6459
imp 6460 89
* 1 6457
+ 6462 1166
= 17 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 6461 6468
imp 6469 89
= 7 2504
imp 6471 89
all 6472
imp 6473 89
imp 6474 5930
all 6475
imp 6476 89
imp 6470 6477
imp 6478 89
imp 6479 89
imp 2164 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
= 388 1523
imp 6489 89
all 6490
imp 6491 89
+ 1528 112
= 17 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6492 6498
imp 6499 89
= 7 1045
imp 6501 89
all 6502
imp 6503 89
imp 6504 5930
all 6505
imp 6506 89
imp 6500 6507
imp 6508 89
imp 6509 89
imp 2164 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
= 341 1
imp 6518 6519
imp 6488 6520
imp 6454 6521
+ 1158 312
= 6523 2206
s 2504
* 6525 5
s 6526
= 350 6527
imp 6528 89
all 6529
imp 6530 89
* 1 6527
+ 6532 127
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6531 6538
imp 6539 89
= 7 2815
imp 6541 89
all 6542
imp 6543 89
+ 112 2814
s 6545
+ 6546 1
= 6547 2746
imp 6548 89
all 6549
imp 6550 89
= 311 4250
imp 6552 89
all 6553
imp 6554 89
imp 6555 2487
+ 4250 1
= 6557 248
imp 6558 89
all 6559
imp 6560 89
+ 4705 112
= 6562 312
= 169 4909
imp 6564 89
all 6565
imp 6566 89
imp 6567 306
all 6568
all 6569
* 4919 5
s 6571
= 350 6572
imp 6573 89
all 6574
imp 6575 89
* 1 6572
+ 6577 127
= 17 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6576 6583
imp 6584 89
imp 6585 89
imp 6570 6586
imp 6587 89
imp 6588 89
imp 266 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 2537
imp 6598 89
imp 6599 89
imp 1513 6600
imp 6601 89
imp 6602 89
imp 6563 6603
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
imp 6614 89
all 6615
imp 6616 89
imp 6561 6617
imp 6618 89
imp 6556 6619
imp 6620 89
= 169 4988
imp 6622 89
all 6623
imp 6624 89
imp 6625 5963
all 6626
all 6627
* 4624 5
s 6629
= 350 6630
imp 6631 89
all 6632
imp 6633 89
* 1 6630
+ 6635 127
= 17 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6634 6641
imp 6642 89
imp 6643 89
imp 6628 6644
imp 6645 89
imp 6646 89
imp 266 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 5108
imp 6656 89
imp 6657 89
imp 6621 6658
imp 6659 89
imp 6660 89
imp 5448 6661
imp 6662 89
imp 6663 89
imp 5382 6664
imp 6665 89
imp 6666 89
all 6667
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
imp 6551 6681
imp 6551 89
imp 6683 191
imp 6684 89
imp 6682 6685
imp 6686 89
imp 6687 2313
imp 6688 89
imp 6689 89
imp 702 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6544 6698
all 6699
imp 6700 89
imp 6540 6701
imp 6702 89
imp 6703 89
imp 2164 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
= 7 1166
imp 6713 89
all 6714
imp 6715 89
imp 6716 6698
all 6717
imp 6718 89
imp 4019 6719
imp 6720 89
imp 6721 89
imp 2164 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 104
imp 6712 6731
imp 6524 6732
all 6733
+ 1121 17
= 6735 3933
s 2815
* 6737 5
s 6738
= 350 6739
imp 6740 89
all 6741
imp 6742 89
* 1 6739
+ 6744 127
= 17 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6743 6750
imp 6751 89
= 7 2390
imp 6753 89
all 6754
imp 6755 89
+ 112 2389
s 6757
+ 6758 1
= 6759 4604
imp 6760 89
all 6761
imp 6762 89
= 311 3139
imp 6764 89
all 6765
imp 6766 89
imp 6767 2487
+ 3139 1
= 6769 248
imp 6770 89
all 6771
imp 6772 89
+ 4988 112
= 6774 312
= 169 5197
imp 6776 89
all 6777
imp 6778 89
imp 6779 306
all 6780
all 6781
* 4627 5
s 6783
= 350 6784
imp 6785 89
all 6786
imp 6787 89
* 1 6784
+ 6789 127
= 17 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6788 6795
imp 6796 89
imp 6797 89
imp 6782 6798
imp 6799 89
imp 6800 89
imp 266 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 2537
imp 6810 89
imp 6811 89
imp 1513 6812
imp 6813 89
imp 6814 89
imp 6775 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6773 6829
imp 6830 89
imp 6768 6831
imp 6832 89
* 5 4918
s 6834
+ 6835 1
= 6836 292
imp 6837 89
all 6838
imp 6839 89
+ 297 6834
= 127 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6840 6846
imp 6847 89
imp 286 6848
imp 4701 6849
all 6850
all 6851
imp 6852 4722
imp 6853 89
imp 6854 89
imp 266 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 5302
imp 6864 89
imp 6865 89
imp 6833 6866
imp 6867 89
imp 6868 89
imp 6120 6869
imp 6870 89
imp 6871 89
imp 6054 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6763 6889
imp 6763 89
imp 6891 191
imp 6892 89
imp 6890 6893
imp 6894 89
imp 6895 2313
imp 6896 89
imp 6897 89
imp 702 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6756 6906
all 6907
imp 6908 89
imp 6752 6909
imp 6910 89
imp 6911 89
imp 2164 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 2988 6906
all 6921
imp 6922 89
imp 1400 6923
imp 6924 89
imp 6925 89
imp 2164 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 104
imp 6920 6935
imp 6736 6936
all 6937
all 6938
= 2702 3131
s 2390
* 6941 5
s 6942
= 350 6943
imp 6944 89
all 6945
imp 6946 89
* 1 6943
+ 6948 127
= 17 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6947 6954
imp 6955 89
= 7 2746
imp 6957 89
all 6958
imp 6959 89
= 2710 3147
imp 6961 89
all 6962
imp 6963 89
= 2354 4989
imp 6965 89
all 6966
imp 6967 89
= 2359 4706
imp 6968 6969
+ 4989 1
= 6971 312
imp 6972 89
all 6973
imp 6974 89
imp 6975 1112
imp 6976 89
imp 6970 6977
imp 6978 89
s 4989
+ 6980 1
= 6981 312
imp 6982 89
all 6983
imp 6984 89
imp 6985 2377
= 2379 4627
v n37
s 6988
= 169 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 306
all 6994
all 6995
s 5392
* 6997 5
s 6998
= 311 6999
imp 7000 89
all 7001
imp 7002 89
* 1 6999
+ 7004 248
= 17 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7003 7010
imp 7011 89
imp 7012 89
imp 6996 7013
imp 7014 89
imp 7015 89
imp 266 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 2461
imp 7025 89
imp 7026 89
imp 6987 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 6968 7041
imp 7042 89
imp 6986 7043
imp 7044 89
* 5 4626
s 7046
+ 7047 1
= 7048 292
imp 7049 89
all 7050
imp 7051 89
+ 297 7046
= 127 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7052 7058
imp 7059 89
imp 286 7060
imp 2201 7061
all 7062
all 7063
imp 7064 2898
imp 7065 89
imp 7066 89
imp 266 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 5466
imp 7076 89
imp 7077 89
imp 2866 7078
imp 7079 89
imp 7080 89
imp 7045 7081
imp 7082 89
imp 7083 89
imp 6979 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 6964 7101
imp 6964 89
imp 7103 191
imp 7104 89
imp 7102 7105
imp 7106 89
imp 7107 2313
imp 7108 89
imp 7109 89
imp 702 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 6960 7118
all 7119
imp 7120 89
imp 6956 7121
imp 7122 89
imp 7123 89
imp 2164 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 2988 7118
all 7133
imp 7134 89
imp 1400 7135
imp 7136 89
imp 7137 89
imp 2164 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 104
imp 7132 7147
imp 6940 7148
all 7149
all 7150
all 7151
= 2702 2504
s 2746
* 7154 5
s 7155
= 350 7156
imp 7157 89
all 7158
imp 7159 89
* 1 7156
+ 7161 127
= 17 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7160 7167
imp 7168 89
= 7 4604
imp 7170 89
all 7171
imp 7172 89
= 2710 4885
imp 7174 89
all 7175
imp 7176 89
= 2354 4636
imp 7178 89
all 7179
imp 7180 89
= 2359 4989
imp 7181 7182
+ 4636 1
= 7184 312
imp 7185 89
all 7186
imp 7187 89
imp 7188 1112
imp 7189 89
imp 7183 7190
imp 7191 89
+ 4637 1
= 7193 312
imp 7194 89
all 7195
imp 7196 89
imp 7197 2377
= 2379 4910
v n38
s 7200
= 169 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 306
all 7206
all 7207
s 6064
* 7209 5
s 7210
= 311 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 248
= 17 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
imp 7224 89
imp 7208 7225
imp 7226 89
imp 7227 89
imp 266 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 2461
imp 7237 89
imp 7238 89
imp 7199 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7181 7253
imp 7254 89
imp 7198 7255
imp 7256 89
imp 2909 5546
imp 7258 89
imp 7259 89
imp 2866 7260
imp 7261 89
imp 7262 89
imp 7257 7263
imp 7264 89
imp 7265 89
imp 7192 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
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
imp 7177 7283
imp 7177 89
imp 7285 191
imp 7286 89
imp 7284 7287
imp 7288 89
imp 7289 2313
imp 7290 89
imp 7291 89
imp 702 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7173 7300
all 7301
imp 7302 89
imp 7169 7303
imp 7304 89
imp 7305 89
imp 2164 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 2988 7300
all 7315
imp 7316 89
imp 1400 7317
imp 7318 89
imp 7319 89
imp 2164 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 104
imp 7314 7329
imp 7153 7330
all 7331
all 7332
all 7333
all 7334
* 313 4626
s 7336
= 7 7337
imp 7338 89
all 7339
imp 7340 89
* 1 7337
+ 7342 5
= 4909 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7341 7348
imp 7349 89
imp 7350 2631
imp 7351 89
imp 7352 89
imp 2909 7353
imp 7354 89
imp 7355 89
imp 2866 7356
imp 7357 89
imp 7358 89
imp 2794 7359
imp 7360 89
imp 7361 89
imp 2729 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 2714 7379
imp 7380 2957
imp 7381 89
imp 7382 2313
imp 7383 89
imp 7384 89
imp 702 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 2707 7393
all 7394
imp 7395 89
imp 1092 7396
imp 7397 89
imp 7398 89
imp 2164 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 2988 7393
all 7408
imp 7409 89
imp 1400 7410
imp 7411 89
imp 7412 89
imp 2164 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 104
imp 7407 7422
imp 2703 7423
all 7424
all 7425
all 7426
all 7427
all 7428
= 5197 2917
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 2915 7434
imp 7435 89
imp 7436 2631
imp 7437 89
imp 7438 89
imp 2909 7439
imp 7440 89
imp 7441 89
imp 2866 7442
imp 7443 89
imp 7444 89
imp 2794 7445
imp 7446 89
imp 7447 89
imp 2729 7448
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
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 2714 7465
imp 7466 2957
imp 7467 89
imp 7468 2313
imp 7469 89
imp 7470 89
imp 702 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 2707 7479
all 7480
imp 7481 89
imp 1092 7482
imp 7483 89
imp 7484 89
imp 2164 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 2988 7479
all 7494
imp 7495 89
imp 1400 7496
imp 7497 89
imp 7498 89
imp 2164 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 104
imp 7493 7508
imp 2703 7509
all 7510
all 7511
all 7512
all 7513
all 7514
all 7515
mp 3013 3839 3839
spec 3012 2205 7517
spec 7516 1121 7518
spec 7429 2425 7519
spec 7335 1129 7520
spec 7152 1166 7521
spec 6939 389 7522
spec 6734 312 7523
spec 6522 1 7524
mp 6453 7525 3839
mp 6452 7526 3839
mp 5774 7527 3839
refl 312
law 7529
subst 6422 312 1 7528 7530
subst 104 312 6314 6421 7531
= 1 5
+ 2425 1
= 7534 248
imp 7535 89
all 7536
imp 7537 89
imp 7538 191
= 2190 1158
imp 7540 89
all 7541
imp 7542 89
= 2195 2562
= 311 2817
imp 7545 89
all 7546
imp 7547 89
+ 2822 248
= 17 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7548 7554
imp 7555 89
imp 7556 89
imp 2813 7557
imp 7558 89
imp 7559 89
imp 266 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 2260
imp 7569 89
imp 7570 89
imp 7544 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7543 7585
imp 7586 89
imp 7539 7587
imp 7588 89
imp 7589 2283
imp 7590 89
imp 7591 89
imp 4207 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 2313
imp 7601 89
imp 7602 89
imp 702 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 5702 7611
all 7612
imp 7613 89
imp 1068 7614
imp 7615 89
imp 7616 89
imp 2164 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
= 1107 2587
imp 7626 89
all 7627
imp 7628 89
+ 2592 351
= 17 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7629 7635
imp 7636 89
imp 7637 89
imp 2585 7638
imp 7639 89
imp 7640 89
imp 266 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
s 2371
+ 7650 1
= 7651 1129
imp 7652 89
all 7653
imp 7654 89
= 248 0
imp 7655 7656
= 2489 2371
imp 7658 89
all 7659
imp 7660 89
= 2494 3131
= 169 4604
imp 7663 89
all 7664
imp 7665 89
imp 7666 306
all 7667
all 7668
= 311 6943
imp 7670 89
all 7671
imp 7672 89
+ 6948 248
= 17 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 7681 89
imp 7669 7682
imp 7683 89
imp 7684 89
imp 266 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
* 59 341
= 7694 17
imp 7695 89
imp 417 7696
imp 7697 89
imp 7698 89
imp 2531 7699
imp 7700 89
imp 7701 89
imp 7693 7702
imp 7703 89
imp 7704 89
imp 7662 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7661 7719
imp 7720 89
imp 7657 7721
imp 7722 89
+ 3861 1
= 7724 1158
imp 7725 89
all 7726
imp 7727 89
= 389 0
imp 7728 7729
= 2800 2206
imp 7731 89
all 7732
imp 7733 89
= 2805 2504
= 169 3147
imp 7736 89
all 7737
imp 7738 89
imp 7739 306
all 7740
all 7741
= 311 7156
imp 7743 89
all 7744
imp 7745 89
+ 7161 248
= 17 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7746 7752
imp 7753 89
imp 7754 89
imp 7742 7755
imp 7756 89
imp 7757 89
imp 266 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
* 59 267
= 7767 17
imp 7768 89
imp 417 7769
imp 7770 89
imp 7771 89
imp 2842 7772
imp 7773 89
imp 7774 89
imp 7766 7775
imp 7776 89
imp 7777 89
imp 7735 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7734 7792
imp 7793 89
imp 7730 7794
imp 7795 89
= 3016 2208
imp 7797 89
all 7798
imp 7799 89
+ 2213 312
= 17 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7800 7806
imp 7807 89
imp 7808 89
imp 2885 7809
imp 7810 89
imp 7811 89
imp 266 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 1536 6507
imp 7821 89
imp 7822 89
imp 2164 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
= 2372 248
imp 7832 89
all 7833
imp 7834 89
imp 7835 191
= 2190 1121
imp 7837 89
all 7838
imp 7839 89
= 2195 2197
imp 2417 2260
imp 7842 89
imp 7843 89
imp 7841 7844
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
imp 7840 7858
imp 7859 89
imp 7836 7860
imp 7861 89
imp 7862 2283
imp 7863 89
imp 7864 89
imp 4259 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 2313
imp 7874 89
imp 7875 89
imp 702 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 6504 7884
all 7885
imp 7886 89
imp 6500 7887
imp 7888 89
imp 7889 89
imp 2164 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
* 6322 1
= 5 7899
imp 7898 7900
imp 7831 7901
imp 7820 7902
imp 7796 7903
imp 6454 7904
+ 3934 1
= 7906 1121
imp 7907 89
all 7908
imp 7909 89
imp 7910 6337
= 2362 3933
imp 7912 89
all 7913
imp 7914 89
+ 2197 112
= 7916 2815
= 169 4885
imp 7918 89
all 7919
imp 7920 89
imp 7921 306
all 7922
all 7923
s 4604
* 7925 5
s 7926
= 311 7927
imp 7928 89
all 7929
imp 7930 89
* 1 7927
+ 7932 248
= 17 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 7931 7938
imp 7939 89
imp 7940 89
imp 7924 7941
imp 7942 89
imp 7943 89
imp 266 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
= 350 2392
imp 7953 89
all 7954
imp 7955 89
+ 2397 127
= 17 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7956 7962
imp 7963 89
imp 7964 89
imp 2388 7965
imp 7966 89
imp 7967 89
imp 266 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
* 59 1045
= 7977 17
imp 7978 89
imp 417 7979
imp 7980 89
imp 7981 89
imp 7976 7982
imp 7983 89
imp 7984 89
imp 7952 7985
imp 7986 89
imp 7987 89
imp 7917 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 7915 8002
imp 8003 89
imp 7911 8004
imp 8005 89
* 5 2814
s 8007
+ 8008 1
= 8009 292
imp 8010 89
all 8011
imp 8012 89
+ 297 8007
= 127 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
imp 286 8021
imp 4103 8022
all 8023
all 8024
= 3811 4108
imp 8026 89
all 8027
imp 8028 89
+ 4113 341
= 17 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8029 8035
imp 8036 89
imp 8037 89
imp 8025 8038
imp 8039 89
imp 8040 89
imp 266 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 2245 6719
imp 8050 89
imp 8051 89
imp 2164 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
* 310 4250
s 8061
= 169 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 17
= 3139 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
= 2730 248
imp 8076 89
all 8077
imp 8078 89
imp 8079 191
= 2190 2205
imp 8081 89
all 8082
imp 8083 89
= 2195 2503
imp 2773 2260
imp 8086 89
imp 8087 89
imp 8085 8088
imp 8089 89
imp 8090 89
all 8091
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
imp 8084 8102
imp 8103 89
imp 8080 8104
imp 8105 89
imp 8106 2283
imp 8107 89
imp 8108 89
imp 8075 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 2313
imp 8118 89
imp 8119 89
imp 702 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 6716 8128
all 8129
imp 8130 89
imp 4019 8131
imp 8132 89
imp 8133 89
imp 2164 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
* 351 389
* 8143 1
= 5 8144
imp 8142 8145
imp 8060 8146
imp 8049 8147
imp 8006 8148
imp 6524 8149
all 8150
+ 1121 341
= 8152 3933
+ 6455 1
= 8154 2205
imp 8155 89
all 8156
imp 8157 89
= 312 0
imp 8158 8159
= 2721 3131
imp 8161 89
all 8162
imp 8163 89
= 3205 2390
= 169 5173
imp 8166 89
all 8167
imp 8168 89
imp 8169 306
all 8170
all 8171
* 4616 5
s 8173
= 311 8174
imp 8175 89
all 8176
imp 8177 89
* 1 8174
+ 8179 248
= 17 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8178 8185
imp 8186 89
imp 8187 89
imp 8172 8188
imp 8189 89
imp 8190 89
imp 266 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
* 59 1166
= 8200 17
imp 8201 89
imp 417 8202
imp 8203 89
imp 8204 89
imp 3230 8205
imp 8206 89
imp 8207 89
imp 8199 8208
imp 8209 89
imp 8210 89
imp 8165 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8164 8225
imp 8226 89
imp 8160 8227
imp 8228 89
imp 3277 3433
imp 8230 89
imp 8231 89
imp 266 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
= 7 1129
imp 8241 89
all 8242
imp 8243 89
imp 8244 6906
all 8245
imp 8246 89
imp 1182 8247
imp 8248 89
imp 8249 89
imp 2164 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
= 388 1169
imp 8259 89
all 8260
imp 8261 89
+ 1174 112
= 17 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8262 8268
imp 8269 89
* 310 3139
s 8271
= 169 8272
imp 8273 89
all 8274
imp 8275 89
* 1 8272
+ 8277 17
= 4623 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8276 8283
imp 8284 89
+ 3933 1
= 8286 248
imp 8287 89
all 8288
imp 8289 89
imp 8290 191
= 2190 2562
imp 8292 89
all 8293
imp 8294 89
= 2195 2814
= 169 4250
imp 8297 89
all 8298
imp 8299 89
imp 8300 306
all 8301
all 8302
* 4604 5
s 8304
= 311 8305
imp 8306 89
all 8307
imp 8308 89
* 1 8305
+ 8310 248
= 17 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8309 8316
imp 8317 89
imp 8318 89
imp 8303 8319
imp 8320 89
imp 8321 89
imp 266 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 2260
imp 8331 89
imp 8332 89
imp 8296 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8295 8347
imp 8348 89
imp 8291 8349
imp 8350 89
imp 8351 2283
imp 8352 89
imp 8353 89
imp 8285 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8362 2313
imp 8363 89
imp 8364 89
imp 702 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8244 8373
all 8374
imp 8375 89
imp 8270 8376
imp 8377 89
imp 8378 89
imp 2164 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
* 312 17
* 8388 1
= 5 8389
imp 8387 8390
imp 8258 8391
imp 8240 8392
imp 8229 8393
imp 8153 8394
all 8395
all 8396
+ 2205 267
= 8398 3131
+ 6525 1
= 8400 2562
imp 8401 89
all 8402
imp 8403 89
imp 8404 2377
+ 2562 1
= 8406 2504
imp 8407 89
all 8408
imp 8409 89
+ 2814 112
= 8411 2746
= 169 4624
imp 8413 89
all 8414
imp 8415 89
imp 8416 306
all 8417
all 8418
* 4901 5
s 8420
= 311 8421
imp 8422 89
all 8423
imp 8424 89
* 1 8421
+ 8426 248
= 17 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8425 8432
imp 8433 89
imp 8434 89
imp 8419 8435
imp 8436 89
imp 8437 89
imp 266 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
= 350 8305
imp 8447 89
all 8448
imp 8449 89
+ 8310 127
= 17 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8450 8456
imp 8457 89
imp 8458 89
imp 8303 8459
imp 8460 89
imp 8461 89
imp 266 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 2458
imp 8471 89
imp 8472 89
imp 8446 8473
imp 8474 89
imp 8475 89
imp 8412 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8410 8490
imp 8491 89
imp 8405 8492
imp 8493 89
* 5 2745
s 8495
+ 8496 1
= 8497 292
imp 8498 89
all 8499
imp 8500 89
+ 297 8495
= 127 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8501 8507
imp 8508 89
imp 286 8509
imp 2499 8510
all 8511
all 8512
imp 8513 4421
imp 8514 89
imp 8515 89
imp 266 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
= 350 1132
imp 8525 89
all 8526
imp 8527 89
+ 1137 127
= 17 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 8528 8534
imp 8535 89
= 7 1158
imp 8537 89
all 8538
imp 8539 89
+ 112 2745
s 8541
+ 8542 1
= 8543 3147
imp 8544 89
all 8545
imp 8546 89
= 311 4623
imp 8548 89
all 8549
imp 8550 89
imp 8551 2487
+ 4623 1
= 8553 248
imp 8554 89
all 8555
imp 8556 89
+ 4635 112
= 8558 312
= 169 5391
imp 8560 89
all 8561
imp 8562 89
imp 8563 306
all 8564
all 8565
* 4910 5
s 8567
= 350 8568
imp 8569 89
all 8570
imp 8571 89
* 1 8568
+ 8573 127
= 17 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8572 8579
imp 8580 89
imp 8581 89
imp 8566 8582
imp 8583 89
imp 8584 89
imp 266 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 2537
imp 8594 89
imp 8595 89
imp 1513 8596
imp 8597 89
imp 8598 89
imp 8559 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8557 8613
imp 8614 89
imp 8552 8615
imp 8616 89
imp 4984 7061
all 8618
all 8619
imp 8620 5005
imp 8621 89
imp 8622 89
imp 266 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 5466
imp 8632 89
imp 8633 89
imp 8617 8634
imp 8635 89
imp 8636 89
imp 7045 8637
imp 8638 89
imp 8639 89
imp 6979 8640
imp 8641 89
imp 8642 89
all 8643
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
imp 8547 8657
imp 8547 89
imp 8659 191
imp 8660 89
imp 8658 8661
imp 8662 89
imp 8663 2313
imp 8664 89
imp 8665 89
imp 702 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8540 8674
all 8675
imp 8676 89
imp 8536 8677
imp 8678 89
imp 8679 89
imp 2164 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
= 388 1132
imp 8689 89
all 8690
imp 8691 89
+ 1137 112
= 17 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8692 8698
imp 8699 89
* 310 4623
s 8701
= 169 8702
imp 8703 89
all 8704
imp 8705 89
* 1 8702
+ 8707 17
= 4705 8708
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 8706 8713
imp 8714 89
= 3132 248
imp 8716 89
all 8717
imp 8718 89
imp 8719 191
= 2190 2197
imp 8721 89
all 8722
imp 8723 89
= 2195 2389
imp 3174 2260
imp 8726 89
imp 8727 89
imp 8725 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8724 8742
imp 8743 89
imp 8720 8744
imp 8745 89
imp 8746 2283
imp 8747 89
imp 8748 89
imp 8715 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 8757 2313
imp 8758 89
imp 8759 89
imp 702 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8540 8768
all 8769
imp 8770 89
imp 8700 8771
imp 8772 89
imp 8773 89
imp 2164 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 3503
imp 8688 8783
imp 8524 8784
imp 8494 8785
imp 8399 8786
all 8787
all 8788
all 8789
+ 2562 127
= 8791 2504
+ 6737 1
= 8793 2197
imp 8794 89
all 8795
imp 8796 89
imp 8797 2377
= 3122 2815
imp 8799 89
all 8800
imp 8801 89
+ 2389 112
= 8803 4604
= 169 4706
imp 8805 89
all 8806
imp 8807 89
imp 8808 306
all 8809
all 8810
* 5189 5
s 8812
= 311 8813
imp 8814 89
all 8815
imp 8816 89
* 1 8813
+ 8818 248
= 17 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8817 8824
imp 8825 89
imp 8826 89
imp 8811 8827
imp 8828 89
imp 8829 89
imp 266 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 3146 4789
imp 8839 89
imp 8840 89
imp 266 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 2458
imp 8850 89
imp 8851 89
imp 8838 8852
imp 8853 89
imp 8854 89
imp 8804 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8802 8869
imp 8870 89
imp 8798 8871
imp 8872 89
* 5 2381
s 8874
+ 8875 1
= 8876 292
imp 8877 89
all 8878
imp 8879 89
+ 297 8874
= 127 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8880 8886
imp 8887 89
imp 286 8888
imp 2810 8889
all 8890
all 8891
imp 8892 7557
imp 8893 89
imp 8894 89
imp 266 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
+ 112 2381
s 8904
+ 8905 1
= 8906 4885
imp 8907 89
all 8908
imp 8909 89
= 311 4705
imp 8911 89
all 8912
imp 8913 89
imp 8914 2487
+ 4705 1
= 8916 248
imp 8917 89
all 8918
imp 8919 89
+ 4918 112
= 8921 312
= 169 6063
imp 8923 89
all 8924
imp 8925 89
imp 8926 306
all 8927
all 8928
* 5198 5
s 8930
= 350 8931
imp 8932 89
all 8933
imp 8934 89
* 1 8931
+ 8936 127
= 17 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8935 8942
imp 8943 89
imp 8944 89
imp 8929 8945
imp 8946 89
imp 8947 89
imp 266 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 2537
imp 8957 89
imp 8958 89
imp 1513 8959
imp 8960 89
imp 8961 89
imp 8922 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8920 8976
imp 8977 89
imp 8915 8978
imp 8979 89
* 5 4909
s 8981
+ 8982 1
= 8983 292
imp 8984 89
all 8985
imp 8986 89
+ 297 8981
= 127 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8987 8993
imp 8994 89
imp 286 8995
imp 5799 8996
all 8997
all 8998
imp 8999 5818
imp 9000 89
imp 9001 89
imp 266 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 5546
imp 9011 89
imp 9012 89
imp 8980 9013
imp 9014 89
imp 9015 89
imp 7257 9016
imp 9017 89
imp 9018 89
imp 7192 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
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
imp 8910 9036
imp 8910 89
imp 9038 191
imp 9039 89
imp 9037 9040
imp 9041 89
imp 9042 2313
imp 9043 89
imp 9044 89
imp 702 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 3108 9053
all 9054
imp 9055 89
imp 367 9056
imp 9057 89
imp 9058 89
imp 2164 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
* 310 4705
s 9068
= 169 9069
imp 9070 89
all 9071
imp 9072 89
* 1 9069
+ 9074 17
= 4988 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 9073 9080
imp 9081 89
imp 9082 3468
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 2313
imp 9091 89
imp 9092 89
imp 702 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 3108 9101
all 9102
imp 9103 89
imp 3391 9104
imp 9105 89
imp 9106 89
imp 2164 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 3503
imp 9067 9116
imp 8903 9117
imp 8873 9118
imp 8792 9119
all 9120
all 9121
all 9122
all 9123
= 1696 2815
+ 6941 1
= 9126 389
imp 9127 89
all 9128
imp 9129 89
imp 9130 2377
= 1114 2390
imp 9132 89
all 9133
imp 9134 89
= 1119 3147
= 169 4989
imp 9137 89
all 9138
imp 9139 89
imp 9140 306
all 9141
all 9142
* 5383 5
s 9144
= 311 9145
imp 9146 89
all 9147
imp 9148 89
* 1 9145
+ 9150 248
= 17 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9149 9156
imp 9157 89
imp 9158 89
imp 9143 9159
imp 9160 89
imp 9161 89
imp 266 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 3053
imp 9171 89
imp 9172 89
imp 9136 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9135 9187
imp 9188 89
imp 9131 9189
imp 9190 89
* 5 2737
s 9192
+ 9193 1
= 9194 292
imp 9195 89
all 9196
imp 9197 89
+ 297 9192
= 127 9199
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 9198 9204
imp 9205 89
imp 286 9206
imp 271 9207
all 9208
all 9209
imp 9210 329
imp 9211 89
imp 9212 89
imp 266 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
= 3111 5173
imp 9222 89
all 9223
imp 9224 89
= 2354 4919
imp 9226 89
all 9227
imp 9228 89
= 2359 4636
imp 9229 9230
+ 4919 1
= 9232 312
imp 9233 89
all 9234
imp 9235 89
imp 9236 1112
imp 9237 89
imp 9231 9238
imp 9239 89
+ 4920 1
= 9241 312
imp 9242 89
all 9243
imp 9244 89
imp 9245 2377
= 2379 5198
v n39
s 9248
= 169 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 306
all 9254
all 9255
s 6989
* 9257 5
s 9258
= 311 9259
imp 9260 89
all 9261
imp 9262 89
* 1 9259
+ 9264 248
= 17 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9263 9270
imp 9271 89
imp 9272 89
imp 9256 9273
imp 9274 89
imp 9275 89
imp 266 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 2461
imp 9285 89
imp 9286 89
imp 9247 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9229 9301
imp 9302 89
imp 9246 9303
imp 9304 89
* 5 5197
s 9306
+ 9307 1
= 9308 292
imp 9309 89
all 9310
imp 9311 89
+ 297 9306
= 127 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 9312 9318
imp 9319 89
imp 286 9320
imp 3258 9321
all 9322
all 9323
imp 9324 3293
imp 9325 89
imp 9326 89
imp 266 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 7353
imp 9336 89
imp 9337 89
imp 3254 9338
imp 9339 89
imp 9340 89
imp 9305 9341
imp 9342 89
imp 9343 89
imp 9240 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9225 9361
imp 9225 89
imp 9363 191
imp 9364 89
imp 9362 9365
imp 9366 89
imp 9367 2313
imp 9368 89
imp 9369 89
imp 702 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 3108 9378
all 9379
imp 9380 89
imp 367 9381
imp 9382 89
imp 9383 89
imp 2164 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
* 310 4988
s 9393
= 169 9394
imp 9395 89
all 9396
imp 9397 89
* 1 9394
+ 9399 17
= 4635 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9398 9405
imp 9406 89
imp 9407 3468
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 2313
imp 9416 89
imp 9417 89
imp 702 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 3108 9426
all 9427
imp 9428 89
imp 3391 9429
imp 9430 89
imp 9431 89
imp 2164 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 3503
imp 9392 9441
imp 9221 9442
imp 9191 9443
imp 9125 9444
all 9445
all 9446
all 9447
all 9448
all 9449
= 1696 2390
+ 7154 1
= 9452 389
imp 9453 89
all 9454
imp 9455 89
imp 9456 2377
= 1114 2746
imp 9458 89
all 9459
imp 9460 89
= 1119 4885
= 169 4636
imp 9463 89
all 9464
imp 9465 89
imp 9466 306
all 9467
all 9468
* 6055 5
s 9470
= 311 9471
imp 9472 89
all 9473
imp 9474 89
* 1 9471
+ 9476 248
= 17 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9475 9482
imp 9483 89
imp 9484 89
imp 9469 9485
imp 9486 89
imp 9487 89
imp 266 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 3053
imp 9497 89
imp 9498 89
imp 9462 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9461 9513
imp 9514 89
imp 9457 9515
imp 9516 89
= 3111 4624
imp 9518 89
all 9519
imp 9520 89
= 2354 4627
imp 9522 89
all 9523
imp 9524 89
= 2359 4919
imp 9525 9526
+ 4627 1
= 9528 312
imp 9529 89
all 9530
imp 9531 89
imp 9532 1112
imp 9533 89
imp 9527 9534
imp 9535 89
+ 5206 1
= 9537 312
imp 9538 89
all 9539
imp 9540 89
imp 9541 2377
= 2379 5392
v n40
s 9544
= 169 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 306
all 9550
all 9551
s 7201
* 9553 5
s 9554
= 311 9555
imp 9556 89
all 9557
imp 9558 89
* 1 9555
+ 9560 248
= 17 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9559 9566
imp 9567 89
imp 9568 89
imp 9552 9569
imp 9570 89
imp 9571 89
imp 266 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 2461
imp 9581 89
imp 9582 89
imp 9543 9583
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
imp 9525 9597
imp 9598 89
imp 9542 9599
imp 9600 89
* 313 4909
s 9602
= 7 9603
imp 9604 89
all 9605
imp 9606 89
* 1 9603
+ 9608 5
= 5197 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9607 9614
imp 9615 89
imp 9616 2631
imp 9617 89
imp 9618 89
imp 3304 9619
imp 9620 89
imp 9621 89
imp 3254 9622
imp 9623 89
imp 9624 89
imp 9601 9625
imp 9626 89
imp 9627 89
imp 9536 9628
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
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9521 9645
imp 9521 89
imp 9647 191
imp 9648 89
imp 9646 9649
imp 9650 89
imp 9651 2313
imp 9652 89
imp 9653 89
imp 702 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 3108 9662
all 9663
imp 9664 89
imp 367 9665
imp 9666 89
imp 9667 89
imp 2164 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
* 310 4635
s 9677
= 169 9678
imp 9679 89
all 9680
imp 9681 89
* 1 9678
+ 9683 17
= 4918 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9682 9689
imp 9690 89
imp 9691 3468
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 2313
imp 9700 89
imp 9701 89
imp 702 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 3108 9710
all 9711
imp 9712 89
imp 3391 9713
imp 9714 89
imp 9715 89
imp 2164 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 3503
imp 9676 9725
imp 3104 9726
imp 9517 9727
imp 9451 9728
all 9729
all 9730
all 9731
all 9732
all 9733
all 9734
* 313 5197
s 9736
= 7 9737
imp 9738 89
all 9739
imp 9740 89
* 1 9737
+ 9742 5
= 5391 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9741 9748
imp 9749 89
imp 9750 2631
imp 9751 89
imp 9752 89
imp 3304 9753
imp 9754 89
imp 9755 89
imp 3254 9756
imp 9757 89
imp 9758 89
imp 3195 9759
imp 9760 89
imp 9761 89
imp 3130 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 3115 9779
imp 9780 3352
imp 9781 89
imp 9782 2313
imp 9783 89
imp 9784 89
imp 702 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 3108 9793
all 9794
imp 9795 89
imp 367 9796
imp 9797 89
imp 9798 89
imp 2164 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
* 310 4918
s 9808
= 169 9809
imp 9810 89
all 9811
imp 9812 89
* 1 9809
+ 9814 17
= 4626 9815
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9813 9820
imp 9821 89
imp 9822 3468
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 2313
imp 9831 89
imp 9832 89
imp 702 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 3108 9841
all 9842
imp 9843 89
imp 3391 9844
imp 9845 89
imp 9846 89
imp 2164 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 3503
imp 9807 9856
imp 3104 9857
imp 3074 9858
imp 3015 9859
all 9860
all 9861
all 9862
all 9863
all 9864
all 9865
all 9866
= 6063 3312
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 3310 9872
imp 9873 89
imp 9874 2631
imp 9875 89
imp 9876 89
imp 3304 9877
imp 9878 89
imp 9879 89
imp 3254 9880
imp 9881 89
imp 9882 89
imp 3195 9883
imp 9884 89
imp 9885 89
imp 3130 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 3115 9903
imp 9904 3352
imp 9905 89
imp 9906 2313
imp 9907 89
imp 9908 89
imp 702 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 3108 9917
all 9918
imp 9919 89
imp 367 9920
imp 9921 89
imp 9922 89
imp 2164 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
= 4909 3399
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 3397 9936
imp 9937 89
imp 9938 3468
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 2313
imp 9947 89
imp 9948 89
imp 702 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 3108 9957
all 9958
imp 9959 89
imp 3391 9960
imp 9961 89
imp 9962 89
imp 2164 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 3503
imp 9931 9972
imp 3104 9973
imp 3074 9974
imp 3015 9975
all 9976
all 9977
all 9978
all 9979
all 9980
all 9981
all 9982
all 9983
mp 3518 3839 3839
spec 3517 2205 9985
spec 9984 1121 9986
spec 9867 2425 9987
spec 9735 1129 9988
spec 9450 1166 9989
spec 9124 389 9990
spec 8790 248 9991
spec 8397 127 9992
spec 8151 1 9993
spec 7905 17 9994
mp 6453 9995 3839
mp 7723 9996 3839
mp 7649 9997 3839
mp 5774 9998 3839
mp 7625 9999 3839
refl 1
law 10001
subst 7533 1 6325 10000 10002
subst 6327 1 6314 7532 10003
= 7899 6326
= 1 127
+ 17 1045
= 112 10007
imp 6316 10008
= 112 17
imp 6317 10010
imp 10011 89
imp 10009 10012
+ 390 1
= 10014 1055
imp 10015 89
all 10016
imp 10017 89
+ 1060 389
= 17 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10018 10024
imp 10025 89
imp 8075 7592
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 2313
imp 10035 89
imp 10036 89
imp 702 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 5702 10045
all 10046
imp 10047 89
imp 10026 10048
imp 10049 89
imp 10050 89
imp 2164 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
= 3804 2371
imp 10060 89
all 10061
imp 10062 89
= 2354 2206
imp 10064 89
all 10065
imp 10066 89
= 1107 1523
imp 10068 89
all 10069
imp 10070 89
+ 1528 351
= 17 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10071 10077
imp 10078 89
imp 8285 7865
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 2313
imp 10088 89
imp 10089 89
imp 702 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 6504 10098
all 10099
imp 10100 89
imp 10079 10101
imp 10102 89
imp 10103 89
imp 2164 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
+ 1 1166
= 127 10113
imp 6353 10114
imp 6353 89
= 127 1
imp 10116 10117
imp 10118 89
imp 10115 10119
imp 10120 89
imp 7898 10121
imp 10112 10122
imp 10067 10123
= 6328 3933
imp 10125 89
all 10126
imp 10127 89
imp 8715 8109
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 2313
imp 10137 89
imp 10138 89
imp 702 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 6716 10147
all 10148
imp 10149 89
imp 2245 10150
imp 10151 89
imp 10152 89
imp 2164 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
= 312 51
+ 1 1129
= 5 10163
imp 10162 10164
imp 10162 89
imp 10166 104
imp 10167 89
imp 10165 10168
imp 10169 89
imp 8142 10170
imp 10161 10171
imp 10128 10172
all 10173
= 113 3131
imp 10175 89
all 10176
imp 10177 89
imp 9082 2286
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 2313
imp 10187 89
imp 10188 89
imp 702 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 2988 10197
all 10198
imp 10199 89
imp 1435 10200
imp 10201 89
imp 10202 89
imp 2164 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 8285 2286
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 2313
imp 10220 89
imp 10221 89
imp 702 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 2988 10230
all 10231
imp 10232 89
imp 1400 10233
imp 10234 89
imp 10235 89
imp 2164 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
= 17 51
+ 1 1158
= 5 10246
imp 10245 10247
imp 10245 89
imp 10249 104
imp 10250 89
imp 10248 10251
imp 10252 89
imp 10244 10253
imp 10211 10254
imp 10178 10255
all 10256
all 10257
spec 10258 389 3839
spec 10174 112 10259
spec 10124 17 10260
+ 389 1166
= 10262 2425
spec 10061 1166 3839
+ 351 1129
= 10265 1
= 1 6366
= 2489 10163
spec 15 1166 3839
spec 10268 389 10269
refl 6365
law 10271
subst 10267 6365 10262 10270 10272
subst 10266 6365 2425 3839 10273
mp 10263 10264 10274
intro 10275
mp 10063 10261 10276
mp 10059 10277 3839
mp 7625 10278 3839
mp 10011 3839 3839
intro 10280
intro 10281
mp 10013 10279 10282
intro 10283
dne 10284
mp 6317 10285 3839
refl 112
law 10287
subst 10006 112 17 10286 10288
refl 6325
law 10290
subst 10005 17 112 10289 10291
subst 6324 6325 6314 10004 10292
imp 5702 5151
all 10294
imp 10295 89
imp 1818 10296
imp 10297 89
imp 10298 89
imp 2164 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 5887 5302
imp 10308 89
imp 10309 89
imp 5853 10310
imp 10311 89
imp 10312 89
imp 5254 10313
imp 10314 89
imp 10315 89
imp 5188 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 5783 10333
imp 10334 5917
imp 10335 89
imp 10336 2313
imp 10337 89
imp 10338 89
imp 702 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 6504 10347
all 10348
imp 10349 89
imp 1794 10350
imp 10351 89
imp 10352 89
imp 2164 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 6500 10101
imp 10362 89
imp 10363 89
imp 2164 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
= 17 7899
imp 10372 10373
imp 10361 10374
imp 7820 10375
imp 7796 10376
imp 6454 10377
imp 6655 5466
imp 10379 89
imp 10380 89
imp 6621 10381
imp 10382 89
imp 10383 89
imp 5448 10384
imp 10385 89
imp 10386 89
imp 5382 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 6551 10404
imp 10405 6685
imp 10406 89
imp 10407 2313
imp 10408 89
imp 10409 89
imp 702 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 6716 10418
all 10419
imp 10420 89
imp 2245 10421
imp 10422 89
imp 10423 89
imp 2164 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 4019 10150
imp 10433 89
imp 10434 89
imp 2164 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 8145
imp 10432 10444
imp 8049 10445
imp 8006 10446
imp 6524 10447
all 10448
imp 6863 5546
imp 10450 89
imp 10451 89
imp 6833 10452
imp 10453 89
imp 10454 89
imp 6120 10455
imp 10456 89
imp 10457 89
imp 6054 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 6763 10475
imp 10476 6893
imp 10477 89
imp 10478 2313
imp 10479 89
imp 10480 89
imp 702 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 8244 10489
all 10490
imp 10491 89
imp 1182 10492
imp 10493 89
imp 10494 89
imp 2164 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 9082 8354
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 2313
imp 10512 89
imp 10513 89
imp 702 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 8244 10522
all 10523
imp 10524 89
imp 8270 10525
imp 10526 89
imp 10527 89
imp 2164 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 8390
imp 10503 10537
imp 8240 10538
imp 8229 10539
imp 8153 10540
all 10541
all 10542
imp 8631 7353
imp 10544 89
imp 10545 89
imp 8617 10546
imp 10547 89
imp 10548 89
imp 7045 10549
imp 10550 89
imp 10551 89
imp 6979 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 8547 10569
imp 10570 8661
imp 10571 89
imp 10572 2313
imp 10573 89
imp 10574 89
imp 702 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 8540 10583
all 10584
imp 10585 89
imp 8536 10586
imp 10587 89
imp 10588 89
imp 2164 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 9407 8749
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 2313
imp 10606 89
imp 10607 89
imp 702 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 8540 10616
all 10617
imp 10618 89
imp 8700 10619
imp 10620 89
imp 10621 89
imp 2164 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 3503
imp 10597 10631
imp 8524 10632
imp 8494 10633
imp 8399 10634
all 10635
all 10636
all 10637
imp 9010 9619
imp 10639 89
imp 10640 89
imp 8980 10641
imp 10642 89
imp 10643 89
imp 7257 10644
imp 10645 89
imp 10646 89
imp 7192 10647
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
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 8910 10664
imp 10665 9040
imp 10666 89
imp 10667 2313
imp 10668 89
imp 10669 89
imp 702 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 3108 10678
all 10679
imp 10680 89
imp 367 10681
imp 10682 89
imp 10683 89
imp 2164 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 9725
imp 8903 10693
imp 8873 10694
imp 8792 10695
all 10696
all 10697
all 10698
all 10699
imp 9335 9753
imp 10701 89
imp 10702 89
imp 3254 10703
imp 10704 89
imp 10705 89
imp 9305 10706
imp 10707 89
imp 10708 89
imp 9240 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 9225 10726
imp 10727 9365
imp 10728 89
imp 10729 2313
imp 10730 89
imp 10731 89
imp 702 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 3108 10740
all 10741
imp 10742 89
imp 367 10743
imp 10744 89
imp 10745 89
imp 2164 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 9856
imp 9221 10755
imp 9191 10756
imp 9125 10757
all 10758
all 10759
all 10760
all 10761
all 10762
* 313 5391
s 10764
= 7 10765
imp 10766 89
all 10767
imp 10768 89
* 1 10765
+ 10770 5
= 6063 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10769 10776
imp 10777 89
imp 10778 2631
imp 10779 89
imp 10780 89
imp 3304 10781
imp 10782 89
imp 10783 89
imp 3254 10784
imp 10785 89
imp 10786 89
imp 9601 10787
imp 10788 89
imp 10789 89
imp 9536 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 9521 10807
imp 10808 9649
imp 10809 89
imp 10810 2313
imp 10811 89
imp 10812 89
imp 702 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 3108 10821
all 10822
imp 10823 89
imp 367 10824
imp 10825 89
imp 10826 89
imp 2164 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
* 310 4626
s 10836
= 169 10837
imp 10838 89
all 10839
imp 10840 89
* 1 10837
+ 10842 17
= 4909 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10841 10848
imp 10849 89
imp 10850 3468
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 2313
imp 10859 89
imp 10860 89
imp 702 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 3108 10869
all 10870
imp 10871 89
imp 3391 10872
imp 10873 89
imp 10874 89
imp 2164 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 3503
imp 10835 10884
imp 3104 10885
imp 9517 10886
imp 9451 10887
all 10888
all 10889
all 10890
all 10891
all 10892
all 10893
* 313 6063
s 10895
= 7 10896
imp 10897 89
all 10898
imp 10899 89
* 1 10896
+ 10901 5
= 6988 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10900 10907
imp 10908 89
imp 10909 2631
imp 10910 89
imp 10911 89
imp 3304 10912
imp 10913 89
imp 10914 89
imp 3254 10915
imp 10916 89
imp 10917 89
imp 3195 10918
imp 10919 89
imp 10920 89
imp 3130 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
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
imp 3115 10938
imp 10939 3352
imp 10940 89
imp 10941 2313
imp 10942 89
imp 10943 89
imp 702 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 3108 10952
all 10953
imp 10954 89
imp 367 10955
imp 10956 89
imp 10957 89
imp 2164 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
* 310 4909
s 10967
= 169 10968
imp 10969 89
all 10970
imp 10971 89
* 1 10968
+ 10973 17
= 5197 10974
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 10972 10979
imp 10980 89
imp 10981 3468
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 2313
imp 10990 89
imp 10991 89
imp 702 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 3108 11000
all 11001
imp 11002 89
imp 3391 11003
imp 11004 89
imp 11005 89
imp 2164 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 3503
imp 10966 11015
imp 3104 11016
imp 3074 11017
imp 3015 11018
all 11019
all 11020
all 11021
all 11022
all 11023
all 11024
all 11025
= 7200 3312
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
imp 3310 11031
imp 11032 89
imp 11033 2631
imp 11034 89
imp 11035 89
imp 3304 11036
imp 11037 89
imp 11038 89
imp 3254 11039
imp 11040 89
imp 11041 89
imp 3195 11042
imp 11043 89
imp 11044 89
imp 3130 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 3115 11062
imp 11063 3352
imp 11064 89
imp 11065 2313
imp 11066 89
imp 11067 89
imp 702 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 3108 11076
all 11077
imp 11078 89
imp 367 11079
imp 11080 89
imp 11081 89
imp 2164 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
= 5391 3399
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 3397 11095
imp 11096 89
imp 11097 3468
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 2313
imp 11106 89
imp 11107 89
imp 702 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 3108 11116
all 11117
imp 11118 89
imp 3391 11119
imp 11120 89
imp 11121 89
imp 2164 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 3503
imp 11090 11131
imp 3104 11132
imp 3074 11133
imp 3015 11134
all 11135
all 11136
all 11137
all 11138
all 11139
all 11140
all 11141
all 11142
spec 3517 2197 9985
spec 11143 2562 11144
spec 11026 2425 11145
spec 10894 1129 11146
spec 10763 1166 11147
spec 10700 389 11148
spec 10638 248 11149
spec 10543 127 11150
spec 10449 5 11151
spec 10378 112 11152
mp 6453 11153 3839
mp 7723 11154 3839
mp 7649 11155 3839
mp 10307 11156 3839
mp 10059 11157 3839
subst 6319 6321 6314 10293 11158
= 3407 3936
imp 11160 89
all 11161
imp 11162 89
+ 3941 1166
= 17 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
imp 6438 5151
all 11172
imp 11173 89
imp 11171 11174
imp 11175 89
imp 11176 89
imp 2164 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
= 4398 6457
imp 11186 89
all 11187
imp 11188 89
+ 6462 1129
= 17 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11189 11195
imp 11196 89
imp 6474 10347
all 11198
imp 11199 89
imp 11197 11200
imp 11201 89
imp 11202 89
imp 2164 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 6500 10350
imp 11212 89
imp 11213 89
imp 2164 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 6318
imp 11211 11223
imp 6454 11224
imp 6544 10418
all 11226
imp 11227 89
imp 6540 11228
imp 11229 89
imp 11230 89
imp 2164 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 4019 10421
imp 11240 89
imp 11241 89
imp 2164 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 104
imp 11239 11251
imp 6524 11252
all 11253
imp 6756 10489
all 11255
imp 11256 89
imp 6752 11257
imp 11258 89
imp 11259 89
imp 2164 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 2988 10489
all 11269
imp 11270 89
imp 1400 11271
imp 11272 89
imp 11273 89
imp 2164 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 104
imp 11268 11283
imp 6736 11284
all 11285
all 11286
imp 7075 7353
imp 11288 89
imp 11289 89
imp 2866 11290
imp 11291 89
imp 11292 89
imp 7045 11293
imp 11294 89
imp 11295 89
imp 6979 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 6964 11313
imp 11314 7105
imp 11315 89
imp 11316 2313
imp 11317 89
imp 11318 89
imp 702 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 6960 11327
all 11328
imp 11329 89
imp 6956 11330
imp 11331 89
imp 11332 89
imp 2164 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 2988 11327
all 11342
imp 11343 89
imp 1400 11344
imp 11345 89
imp 11346 89
imp 2164 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 104
imp 11341 11356
imp 6940 11357
all 11358
all 11359
all 11360
imp 2909 9619
imp 11362 89
imp 11363 89
imp 2866 11364
imp 11365 89
imp 11366 89
imp 7257 11367
imp 11368 89
imp 11369 89
imp 7192 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 7177 11387
imp 11388 7287
imp 11389 89
imp 11390 2313
imp 11391 89
imp 11392 89
imp 702 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 7173 11401
all 11402
imp 11403 89
imp 7169 11404
imp 11405 89
imp 11406 89
imp 2164 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 2988 11401
all 11416
imp 11417 89
imp 1400 11418
imp 11419 89
imp 11420 89
imp 2164 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 104
imp 11415 11430
imp 7153 11431
all 11432
all 11433
all 11434
all 11435
imp 2909 9753
imp 11437 89
imp 11438 89
imp 2866 11439
imp 11440 89
imp 11441 89
imp 2794 11442
imp 11443 89
imp 11444 89
imp 2729 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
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
imp 2714 11462
imp 11463 2957
imp 11464 89
imp 11465 2313
imp 11466 89
imp 11467 89
imp 702 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 2707 11476
all 11477
imp 11478 89
imp 1092 11479
imp 11480 89
imp 11481 89
imp 2164 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 2988 11476
all 11491
imp 11492 89
imp 1400 11493
imp 11494 89
imp 11495 89
imp 2164 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 104
imp 11490 11505
imp 2703 11506
all 11507
all 11508
all 11509
all 11510
all 11511
= 6063 2917
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 2915 11517
imp 11518 89
imp 11519 2631
imp 11520 89
imp 11521 89
imp 2909 11522
imp 11523 89
imp 11524 89
imp 2866 11525
imp 11526 89
imp 11527 89
imp 2794 11528
imp 11529 89
imp 11530 89
imp 2729 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 2714 11548
imp 11549 2957
imp 11550 89
imp 11551 2313
imp 11552 89
imp 11553 89
imp 702 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 2707 11562
all 11563
imp 11564 89
imp 1092 11565
imp 11566 89
imp 11567 89
imp 2164 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 2988 11562
all 11577
imp 11578 89
imp 1400 11579
imp 11580 89
imp 11581 89
imp 2164 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 104
imp 11576 11591
imp 2703 11592
all 11593
all 11594
all 11595
all 11596
all 11597
all 11598
spec 3012 2197 7517
spec 11599 2562 11600
spec 11512 2425 11601
spec 11436 1129 11602
spec 11361 1166 11603
spec 11287 389 11604
spec 11254 341 11605
spec 11225 5 11606
mp 6453 11607 3839
mp 11185 11608 3839
mp 10307 11609 3839
subst 6318 5 6314 11159 11610
mp 6315 3839 11611
intro 11612
* 6320 10007
+ 112 1166
* 6322 11615
= 11616 1
* 6320 1045
+ 6325 11618
* 6322 1166
+ 6326 11620
= 11621 1
+ 1 6334
* 2371 1166
* 11624 1045
+ 1 11625
+ 341 312
= 11626 11627
subst 7533 1 312 7531 10002
= 6328 11627
= 1 11625
mp 6336 3839 3839
intro 11632
intro 11633
mp 6340 3839 11634
intro 11635
dne 11636
mp 6331 11637 3839
subst 6330 351 6334 11638 6411
refl 6334
law 11640
subst 11631 6334 351 11639 11641
refl 6314
law 11643
subst 11630 351 6334 11642 11644
subst 11628 312 1 11629 11645
+ 1 11620
+ 5 11625
= 11647 11648
= 1 6326
subst 11650 6325 1 10003 10291
* 1 248
* 11652 1166
+ 5 11653
= 11654 11648
= 1 389
= 389 1
= 1 2371
refl 2425
law 11659
subst 11658 2425 6369 6394 11660
subst 6379 6369 2425 11661 6375
s 6370
+ 11663 1
= 11664 1121
imp 11665 89
all 11666
imp 11667 89
imp 11668 7656
= 2362 6370
imp 11670 89
all 11671
imp 11672 89
+ 2197 51
= 7916 11674
+ 2381 51
= 169 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 306
all 11681
all 11682
+ 2389 51
s 11684
* 11685 5
s 11686
= 311 11687
imp 11688 89
all 11689
imp 11690 89
* 1 11687
+ 11692 248
= 17 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 11691 11698
imp 11699 89
imp 11700 89
imp 11683 11701
imp 11702 89
imp 11703 89
imp 266 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 7976 7699
imp 11713 89
imp 11714 89
imp 11712 11715
imp 11716 89
imp 11717 89
imp 11675 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11673 11732
imp 11733 89
imp 11669 11734
imp 11735 89
+ 2205 51
s 11737
+ 11738 1
= 11739 2205
imp 11740 89
all 11741
imp 11742 89
imp 11743 191
= 2721 11737
imp 11745 89
all 11746
imp 11747 89
+ 2503 51
= 3205 11749
+ 2737 51
= 169 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 306
all 11756
all 11757
+ 2745 51
s 11759
* 11760 5
s 11761
= 311 11762
imp 11763 89
all 11764
imp 11765 89
* 1 11762
+ 11767 248
= 17 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11766 11773
imp 11774 89
imp 11775 89
imp 11758 11776
imp 11777 89
imp 11778 89
imp 266 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 3230 1628
imp 11788 89
imp 11789 89
imp 11787 11790
imp 11791 89
imp 11792 89
imp 11750 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11748 11807
imp 11808 89
imp 11744 11809
imp 11810 89
imp 11811 6371
spec 3699 1158 3839
spec 11812 248 11813
= 7 2205
imp 11815 89
all 11816
imp 11817 89
imp 11818 7729
= 2721 5
imp 11820 89
all 11821
imp 11822 89
= 3205 127
imp 3230 7772
imp 11825 89
imp 11826 89
imp 1268 11827
imp 11828 89
imp 11829 89
imp 11824 11830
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
imp 11841 89
all 11842
imp 11843 89
imp 11823 11844
imp 11845 89
imp 11819 11846
imp 11847 89
= 7724 5
imp 11849 89
all 11850
imp 11851 89
imp 11852 7729
= 8 2206
imp 11854 89
all 11855
imp 11856 89
= 247 2504
imp 379 7772
imp 11859 89
imp 11860 89
imp 7766 11861
imp 11862 89
imp 11863 89
imp 11858 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11857 11878
imp 11879 89
imp 11853 11880
imp 11881 89
subst 11882 1166 1158 3839 3839
subst 11848 2425 6348 6395 11883
mp 11736 11814 11884
subst 11657 6348 2425 11662 11885
refl 248
law 11887
subst 11656 248 2425 11886 11888
* 2371 1
* 11890 1166
+ 5 11891
= 11892 11648
= 1 248
imp 4103 2582
all 11895
all 11896
= 4398 4108
imp 11898 89
all 11899
imp 11900 89
+ 4113 1129
= 17 11902
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
imp 11901 11907
imp 11908 89
imp 11909 89
imp 11897 11910
imp 11911 89
imp 11912 89
imp 266 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
= 1107 4108
imp 11922 89
all 11923
imp 11924 89
+ 4113 351
= 17 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 11925 11931
imp 11932 89
imp 11933 89
imp 11897 11934
imp 11935 89
imp 11936 89
imp 266 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 3258 2882
all 11946
all 11947
= 3016 3279
imp 11949 89
all 11950
imp 11951 89
+ 3284 312
= 17 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11952 11958
imp 11959 89
imp 11960 89
imp 11948 11961
imp 11962 89
imp 11963 89
imp 266 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
= 388 3279
imp 11973 89
all 11974
imp 11975 89
+ 3284 112
= 17 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11976 11982
imp 11983 89
imp 11984 89
imp 11948 11985
imp 11986 89
imp 11987 89
imp 266 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
= 248 1
imp 11996 11997
imp 11972 11998
imp 2499 8022
all 12000
all 12001
imp 12002 2520
imp 12003 89
imp 12004 89
imp 266 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
= 388 2506
imp 12014 89
all 12015
imp 12016 89
+ 2511 112
= 17 12018
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 12017 12023
imp 12024 89
imp 12025 89
imp 12002 12026
imp 12027 89
imp 12028 89
imp 266 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 104
imp 12013 12038
all 12039
imp 1382 3274
all 12041
all 12042
imp 12043 1436
imp 12044 89
imp 12045 89
imp 266 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12043 1401
imp 12055 89
imp 12056 89
imp 266 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 104
imp 12054 12066
all 12067
all 12068
spec 3802 1129 3839
spec 12069 1158 12070
spec 12040 127 12071
spec 11999 267 12072
imp 744 2882
all 12074
all 12075
* 387 5
s 12077
= 3016 12078
imp 12079 89
all 12080
imp 12081 89
* 1 12078
+ 12083 312
= 17 12084
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 12082 12089
imp 12090 89
imp 12091 89
imp 12076 12092
imp 12093 89
imp 12094 89
imp 266 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
subst 12103 1166 1158 3839 3839
mp 11945 12073 12104
mp 11921 12105 3839
refl 127
law 12107
subst 11894 127 267 12106 12108
* 2371 1045
* 12110 1166
+ 5 12111
= 12112 1
* 267 1045
* 1045 1158
* 267 12115
+ 12114 12116
+ 1 12117
= 1 11648
= 11648 8
= 11625 1
+ 1045 12115
* 12122 267
* 1166 1121
+ 1166 12124
* 12125 1045
= 12126 1
* 1045 267
* 12115 267
+ 12128 12129
* 1166 1045
* 12124 1045
+ 12131 12132
= 12133 1
+ 12114 12129
* 1045 1166
+ 12136 12132
+ 12136 1
= 12137 12138
= 12132 1
* 267 1158
* 1045 12141
* 1045 1121
* 1166 12143
= 12144 1
* 12114 1158
* 12136 1
* 1166 1
* 1045 12148
= 12147 12149
* 1166 5
* 12151 1
* 1166 59
= 12152 12153
all 12154
spec 86 267 3839
spec 12155 1045 12156
spec 12150 1158 12157
* 12128 1158
* 12131 1121
* 1 1121
= 12160 12161
* 1 1166
= 12148 12163
spec 66 1045 3839
spec 12164 267 12165
refl 12159
law 12167
subst 12162 12128 12114 12166 12168
= 1 12160
* 12131 1
* 1045 1
* 1166 12172
= 12171 12173
* 1129 5
* 12175 1
* 1129 59
= 12176 12177
all 12178
spec 86 1045 3839
spec 12179 267 12180
spec 12174 1158 12181
subst 12170 12159 12142 12182 12168
subst 12145 12159 12146 12169 12183
subst 12145 12146 12116 12158 12184
* 1158 267
* 1045 12186
* 1121 1045
* 1166 12188
= 12189 12148
* 1121 1
= 12191 12161
spec 66 1158 3839
spec 12192 267 12193
refl 12187
law 12195
subst 12190 12186 12141 12194 12196
* 12124 1
* 1166 12191
= 12198 12199
spec 12179 1158 12180
spec 12200 267 12201
subst 12140 12187 12142 12197 12202
subst 12140 12142 12116 12185 12203
refl 12135
law 12205
subst 12139 12129 12116 12204 12206
+ 1 12132
= 12133 12208
refl 12130
law 12210
subst 12209 12128 12114 12166 12211
subst 12134 12135 12117 12207 12212
* 12125 1
+ 12148 12198
= 12214 12215
+ 1129 5
* 12217 1
* 1129 1
+ 12219 59
= 12218 12220
all 12221
spec 80 1045 3839
spec 12222 12115 12223
spec 12216 267 12224
subst 12127 12130 12117 12213 12225
* 1 1045
= 11625 12227
= 11624 1
* 6369 1045
+ 51 1121
* 12231 1166
= 12232 1
* 51 1045
* 1158 1045
+ 12234 12235
* 51 1166
* 1121 1166
+ 12237 12238
= 12239 1
+ 1045 12235
+ 1166 12238
+ 1166 1
= 12242 12243
spec 12192 1045 12193
refl 12241
law 12246
subst 12244 12235 12115 12245 12247
+ 1 12238
= 12239 12249
spec 56 1045 3839
refl 12236
law 12252
subst 12250 12234 1045 12251 12253
subst 12240 12241 12122 12248 12254
* 12231 1
+ 55 12191
= 12256 12257
+ 51 5
* 12259 1
+ 55 59
= 12260 12261
all 12262
spec 80 51 3839
spec 12263 1158 12264
spec 12258 1045 12265
subst 12233 12236 12122 12255 12266
= 11624 12163
refl 6333
law 12269
subst 12268 2425 6369 6394 12270
subst 12229 12230 12122 12267 12271
subst 12228 6333 12122 12272 11641
subst 12121 12123 12117 12226 12273
refl 11623
law 12275
subst 12120 6334 12117 12274 12276
subst 12119 11623 12118 12277 12276
= 12112 8
* 2425 267
* 12280 1045
= 12111 1
+ 267 12141
* 12283 1045
+ 1045 12143
* 12285 1166
= 12286 1
* 12141 1045
+ 12114 12288
* 12143 1166
+ 12136 12290
= 12291 12138
= 12290 1
* 267 12235
* 1045 12238
= 12295 12172
refl 12294
law 12297
subst 12296 12235 12115 12245 12298
* 12143 1
* 1045 12191
= 12300 12301
spec 12155 1158 12156
spec 12302 1045 12303
subst 12293 12294 12116 12299 12304
refl 12289
law 12306
subst 12292 12288 12116 12305 12307
* 12285 1
+ 12172 12300
= 12309 12310
+ 1166 5
* 12312 1
+ 12148 59
= 12313 12314
all 12315
spec 80 267 3839
spec 12316 12141 12317
spec 12311 1045 12318
subst 12287 12289 12117 12308 12319
= 12111 12163
= 12110 1
* 6369 267
* 12231 1045
= 12324 1
* 51 267
+ 12326 12186
+ 12234 12188
= 12328 1
+ 267 12186
+ 1045 12188
+ 1045 1
= 12331 12332
refl 12330
law 12334
subst 12333 12186 12141 12194 12335
+ 1 12188
= 12328 12337
spec 56 267 3839
refl 12327
law 12340
subst 12338 12326 267 12339 12341
subst 12329 12330 12283 12336 12342
spec 12258 267 12265
subst 12325 12327 12283 12343 12344
= 12110 12227
refl 12280
law 12347
subst 12346 2425 6369 6394 12348
subst 12322 12323 12283 12345 12349
refl 12281
law 12351
subst 12321 12280 12283 12350 12352
subst 12282 12284 12117 12320 12353
+ 1 12281
refl 12355
law 12356
subst 12279 12281 12117 12354 12357
subst 12113 12118 11623 12278 12358
subst 11893 267 127 12109 12359
subst 11655 2425 248 11889 12360
subst 11649 1 6325 11651 12361
subst 11622 11623 6314 11646 12362
* 127 248
* 17 12364
* 248 1045
* 127 12366
+ 12365 12367
= 1 11621
+ 12365 11618
* 248 389
* 112 12371
+ 12372 11620
+ 12372 1
= 12373 12374
= 11620 1
* 12364 1045
* 12371 1
* 389 1
* 248 12379
= 12378 12380
* 389 5
* 12382 1
* 389 59
= 12383 12384
all 12385
spec 86 127 3839
spec 12386 248 12387
spec 12381 1045 12388
= 11620 12163
* 1 389
= 12379 12391
spec 66 248 3839
spec 12392 127 12393
refl 11618
law 12395
subst 12390 6320 12364 12394 12396
subst 12376 12377 12367 12389 12397
refl 12370
law 12399
subst 12375 11618 12367 12398 12400
= 11621 11647
* 12364 17
* 12371 112
= 12404 1
* 17 248
* 127 12406
* 112 389
* 248 12408
= 12409 1
* 17 127
* 12411 248
* 2117 1
* 248 1
* 112 12414
= 12413 12415
* 127 5
* 12417 1
* 127 59
= 12418 12419
all 12420
spec 86 17 3839
spec 12421 127 12422
spec 12416 248 12423
* 146 248
* 248 112
* 12426 389
= 12427 12391
= 12414 11652
spec 66 127 3839
spec 12429 17 12430
refl 12425
law 12432
subst 12428 146 12411 12431 12433
= 1 12427
* 12426 1
* 248 492
= 12436 12437
spec 12386 17 12387
spec 12438 248 12439
subst 12435 12425 12407 12440 12433
subst 12410 12425 12412 12434 12441
subst 12410 12412 12365 12424 12442
* 248 17
* 127 12444
* 389 112
* 248 12446
= 12447 12414
spec 12392 17 12393
refl 12445
law 12450
subst 12448 12444 12406 12449 12451
spec 12381 17 12388
subst 12405 12445 12407 12452 12453
subst 12405 12407 12365 12443 12454
= 6326 3775
subst 12456 6320 12364 12394 10291
subst 6327 12403 12365 12455 12457
refl 11619
law 12459
subst 12402 6325 12365 12458 12460
subst 11622 12370 12368 12401 12461
subst 12369 11619 12368 12462 12460
* 12364 10007
* 12371 11615
= 12465 1
+ 12403 12377
* 12371 1166
+ 12404 12468
= 12469 1
+ 12365 12377
+ 12372 12468
= 12472 12374
refl 12471
law 12474
subst 12473 12377 12367 12389 12475
+ 1 12468
= 12469 12477
refl 12467
law 12479
subst 12478 12403 12365 12455 12480
subst 12470 12471 12368 12476 12481
* 12371 113
+ 12404 12378
= 12483 12484
* 389 351
* 12486 8
* 12486 5
* 12486 1
+ 12488 12489
= 12487 12490
all 12491
spec 74 12364 3839
spec 12492 17 12493
spec 12485 1045 12494
subst 12466 12467 12368 12482 12495
* 1 11615
= 11616 12497
refl 11614
law 12499
subst 12498 6320 12364 12394 12500
subst 11617 12464 12368 12496 12501
subst 11617 12368 11619 12463 12502
subst 11617 11619 6314 12363 12503
= 7899 11616
mp 10009 3839 3839
intro 12506
intro 12507
mp 10013 10279 12508
intro 12509
dne 12510
mp 6316 12511 3839
subst 10006 112 10007 12512 10288
subst 12505 10007 112 12513 12500
subst 6324 11614 6314 12504 12514
subst 6319 6321 6314 12515 11158
subst 6318 5 6314 12516 11610
intro 12517
+ 1166 51
= 12519 6348
= 2489 2362
= 1129 1121
imp 12521 12522
= 2800 8
= 1158 5
imp 12524 12525
all 12526
spec 40 1166 3839
spec 12527 1158 12528
spec 12523 51 12529
+ 1129 51
= 12531 1
= 12531 2489
= 1 351
refl 389
law 12535
subst 12534 389 51 3839 12536
refl 12519
law 12538
subst 12533 51 389 12537 12539
subst 12532 6365 6348 6396 12540
mp 12520 12530 12541
mp 6331 12518 12542
mp 6315 3839 12543
intro 12544
mp 6317 11613 12545
intro 12546
dne 12547
mp 6315 3839 12548
intro 12549
gen 12550
mp 5776 6313 12551
intro 12552
dne 12553
mp 5686 3839 12554
intro 12555
gen 12556
mp 4877 5684 12557
intro 12558
dne 12559
mp 4580 3839 12560
intro 12561
gen 12562
mp 4397 4578 12563
intro 12564
dne 12565
mp 4347 3839 12566
intro 12567
gen 12568
mp 4192 4346 12569
intro 12570
dne 12571
mp 4069 3839 12572
intro 12573
gen 12574
mp 4033 4068 12575
intro 12576
dne 12577
mp 3988 3839 12578
intro 12579
gen 12580
mp 3914 3987 12581
intro 12582
dne 12583
intro 12584
mp 3810 3839 3839
intro 12586
intro 12587
mp 3818 3839 12588
intro 12589
dne 12590
= 1107 1053
imp 12592 89
all 12593
imp 12594 89
= 3804 352
imp 12596 89
all 12597
imp 12598 89
= 2354 313
imp 12600 89
all 12601
imp 12602 89
= 3016 5
imp 12604 89
all 12605
imp 12606 89
= 2354 5
imp 12608 89
all 12609
imp 12610 89
imp 12607 12611
imp 12603 12612
= 6328 17
imp 12614 89
all 12615
imp 12616 89
= 6328 5
imp 12618 89
all 12619
imp 12620 89
imp 108 12621
imp 12617 12622
all 12623
spec 125 389 3839
spec 12624 390 12625
spec 12613 313 12626
spec 102 389 3839
mp 12599 12627 12628
mp 12595 12629 3839
mp 3808 12591 12630
mp 3809 12585 12631
mp 3842 3839 12632
intro 12633
gen 12634
mp 3821 3841 12635
intro 12636
dne 12637
intro 12638
intro 12639
intro 12640
intro 12641
intro 12642
intro 12643
gen 12644
gen 12645
gen 12646
gen 12647
gen 12648
gen 12649
gen 12650
gen 12651
gen 12652
gen 12653
gen 12654
gen 12655
intro 12656
intro 12657
intro 12658
intro 12659
intro 12660
= 169 352
imp 12662 89
all 12663
imp 12664 89
imp 12665 3760
all 12666
all 12667
* 1653 5
s 12669
= 350 12670
imp 12671 89
all 12672
imp 12673 89
* 1 12670
+ 12675 127
= 17 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 12674 12681
imp 12682 89
imp 12683 89
imp 12668 12684
imp 12685 89
imp 12686 89
imp 266 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
= 388 12670
imp 12696 89
all 12697
imp 12698 89
+ 12675 112
= 17 12700
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
imp 12699 12705
imp 12706 89
imp 12707 89
imp 12668 12708
imp 12709 89
imp 12710 89
imp 266 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 104
imp 12695 12720
all 12721
all 12722
imp 3801 12723
all 12724
imp 454 2099
all 12726
all 12727
imp 12728 1281
imp 12729 89
imp 12730 89
imp 266 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12728 1340
imp 12740 89
imp 12741 89
imp 266 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 104
imp 12739 12751
all 12752
all 12753
ind 3801
imp 454 3760
all 12756
all 12757
imp 12758 1340
imp 12759 89
imp 12760 89
imp 266 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 1352
spec 3732 17 3839
spec 12770 1 12771
mp 12750 12772 3839
subst 7533 1 51 12773 10002
spec 12770 5 12771
mp 12739 12775 3839
subst 6319 51 1 12774 12776
intro 12777
intro 12778
gen 12779
gen 12780
mp 12754 12755 12781
* 5 341
s 12783
+ 12784 1
= 12785 292
imp 12786 89
all 12787
imp 12788 89
+ 297 12783
= 127 12790
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
imp 12789 12795
imp 12796 89
imp 286 12797
imp 383 12798
all 12799
all 12800
imp 12801 406
imp 12802 89
imp 12803 89
imp 266 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
* 1 127
= 17 12813
imp 12814 89
imp 12812 12815
imp 12816 89
imp 12817 89
all 12818
= 169 313
imp 12820 89
all 12821
imp 12822 89
imp 12823 12798
all 12824
all 12825
s 390
* 12827 5
s 12828
= 388 12829
imp 12830 89
all 12831
imp 12832 89
* 1 12829
+ 12834 112
= 17 12835
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 12833 12840
imp 12841 89
imp 12842 89
imp 12826 12843
imp 12844 89
imp 12845 89
imp 266 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
* 5 267
s 12855
+ 12856 1
= 12857 292
imp 12858 89
all 12859
imp 12860 89
+ 297 12855
= 127 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12861 12867
imp 12868 89
imp 286 12869
imp 345 12870
all 12871
all 12872
imp 3391 89
imp 12873 12874
imp 12875 89
imp 12876 89
imp 266 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
= 5 11652
imp 12886 89
imp 12885 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12854 12892
imp 1001 12870
all 12894
all 12895
imp 12896 1367
imp 12897 89
imp 12898 89
imp 266 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 1382 3090
all 12908
all 12909
imp 12910 1401
imp 12911 89
imp 12912 89
imp 266 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
= 5 12391
imp 12922 89
imp 12921 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12907 12928
all 12929
spec 3785 112 3839
spec 12930 17 12931
spec 12893 5 12932
mp 12695 12933 3839
= 17 11652
imp 12935 89
imp 12885 12936
imp 12937 89
imp 12938 89
all 12939
= 350 12829
imp 12941 89
all 12942
imp 12943 89
+ 12834 127
= 17 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12944 12950
imp 12951 89
imp 12952 89
imp 12826 12953
imp 12954 89
imp 12955 89
imp 266 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
= 169 1053
imp 12965 89
all 12966
imp 12967 89
imp 12968 12870
all 12969
all 12970
s 352
* 12972 5
s 12973
= 388 12974
imp 12975 89
all 12976
imp 12977 89
* 1 12974
+ 12979 112
= 17 12980
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
imp 12978 12985
imp 12986 89
imp 12987 89
imp 12971 12988
imp 12989 89
imp 12990 89
imp 266 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 4592 89
imp 3093 13000
imp 13001 89
imp 13002 89
imp 266 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 12923
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 12999 13016
imp 1001 3090
all 13018
all 13019
imp 13020 1367
imp 13021 89
imp 13022 89
imp 266 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
* 5 1166
s 13032
+ 13033 1
= 13034 292
imp 13035 89
all 13036
imp 13037 89
+ 297 13032
= 127 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13038 13044
imp 13045 89
imp 286 13046
imp 1382 13047
all 13048
all 13049
imp 13050 1401
imp 13051 89
imp 13052 89
imp 266 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
* 1 351
= 5 13062
imp 13063 89
imp 13061 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13031 13069
all 13070
spec 3785 127 3839
spec 13071 112 13072
spec 13017 5 13073
mp 12964 13074 3839
* 17 389
= 13076 1
= 1 112
mp 12935 3839 3839
intro 13079
intro 13080
mp 12937 3839 13081
intro 13082
dne 13083
refl 17
law 13085
subst 13078 17 11652 13084 13086
= 13076 12391
imp 12873 368
imp 13089 89
imp 13090 89
imp 266 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13011 6319
imp 3104 13100
imp 1049 13047
all 13102
all 13103
imp 13104 1819
imp 13105 89
imp 13106 89
imp 266 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 5698 89
imp 13104 13116
imp 13117 89
imp 13118 89
imp 266 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 104
imp 13115 13128
all 13129
spec 13130 5 3839
spec 13101 1 13131
= 112 2053
imp 13133 89
imp 13099 13134
mp 13099 3839 3839
intro 13136
intro 13137
mp 13135 3839 13138
intro 13139
dne 13140
mp 13099 13132 13141
mp 12885 3839 3839
intro 13143
intro 13144
mp 12937 3839 13145
intro 13146
dne 13147
mp 12885 13142 13148
refl 2053
law 13150
subst 13088 5 1 13149 13151
subst 13077 11652 17 13087 13152
mp 13133 3839 3839
intro 13154
intro 13155
mp 13135 3839 13156
intro 13157
dne 13158
subst 10117 2053 17 13153 13159
mp 10010 3839 13160
intro 13161
gen 13162
mp 12940 13075 13163
intro 13164
dne 13165
mp 37 3839 13166
intro 13167
gen 13168
mp 12819 12934 13169
intro 13170
dne 13171
intro 13172
intro 13173
gen 13174
gen 13175
intro 13176
gen 13177
mp 12725 12782 13178
gen 13179
mp 3803 12661 13180
intro 13181
imp 12819 89
= 112 11652
imp 13184 89
imp 12885 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
* 310 17
s 13191
= 7 13192
imp 13193 89
all 13194
imp 13195 89
* 1 13192
+ 13197 5
= 112 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13196 13203
imp 13204 89
imp 13205 89
all 13206
= 248 279
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 277 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
all 13217
spec 573 5 3839
spec 13218 1 13219
spec 571 112 13220
= 127 12391
imp 13222 89
imp 13011 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
spec 13226 1 3839
= 127 259
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 257 13234
imp 13235 89
= 389 279
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 277 13241
imp 13242 89
= 389 12790
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 12789 13248
imp 13249 89
imp 13243 13250
imp 383 13251
all 13252
all 13253
= 169 392
imp 13255 89
all 13256
imp 13257 89
+ 397 17
= 127 13259
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 13258 13264
imp 13265 89
imp 13266 89
imp 13254 13267
imp 13268 89
imp 13269 89
imp 13236 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
spec 12883 17 3839
* 51 17
s 13277
= 251 13278
imp 13279 89
all 13280
imp 13281 89
* 1 13278
+ 13283 51
= 112 13284
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 13282 13289
imp 13290 89
* 290 127
s 13292
= 3747 13293
imp 13294 89
all 13295
imp 13296 89
* 1 13293
+ 13298 3745
= 248 13299
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 13297 13304
imp 13305 89
imp 972 13306
imp 1382 13307
all 13308
all 13309
imp 13310 13206
imp 13311 89
imp 13312 89
imp 13291 13313
imp 13314 89
spec 13273 5 3839
mp 13291 3839 3839
= 388 313
imp 13318 89
all 13319
imp 13320 89
= 7 617
imp 13322 89
all 13323
imp 13324 89
* 1 617
+ 13326 5
= 389 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13325 13332
imp 13333 89
* 2297 248
s 13335
= 12785 13336
imp 13337 89
all 13338
imp 13339 89
* 1 13336
+ 13341 12783
= 389 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13340 13347
imp 13348 89
imp 13334 13349
imp 13321 13350
* 290 389
s 13352
= 12857 13353
imp 13354 89
all 13355
imp 13356 89
* 1 13353
+ 13358 12855
= 351 13359
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 13357 13364
imp 13365 89
imp 759 13366
imp 12968 13367
all 13368
spec 13369 5 3839
spec 13351 1 13370
= 388 312
imp 13372 89
all 13373
imp 13374 89
= 388 5
imp 13376 89
all 13377
imp 13378 89
imp 12611 13379
imp 13375 13380
= 350 5
imp 13382 89
all 13383
imp 13384 89
imp 108 13385
imp 3524 13386
all 13387
spec 125 6 3839
spec 13388 389 13389
spec 13381 390 13390
mp 1382 13391 3839
mp 12599 13392 12628
mp 12665 13371 13393
mp 972 13394 3839
intro 13395
intro 13396
gen 13397
gen 13398
mp 13310 3839 13399
mp 13205 13400 3839
intro 13401
mp 13312 13317 13402
intro 13403
mp 13315 13316 13404
intro 13405
mp 13275 13276 13406
intro 13407
mp 12885 3839 13408
* 1653 17
s 13410
= 3703 13411
imp 13412 89
all 13413
imp 13414 89
* 1 13411
+ 13416 3701
= 112 13417
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 13415 13422
imp 13423 89
= 350 13411
imp 13425 89
all 13426
imp 13427 89
+ 13416 127
= 112 13429
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 13428 13434
imp 13435 89
* 12827 112
s 13437
= 311 13438
imp 13439 89
all 13440
imp 13441 89
* 1 13438
+ 13443 248
= 127 13444
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 13442 13449
imp 13450 89
= 7 13438
imp 13452 89
all 13453
imp 13454 89
+ 13443 5
= 127 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 13455 13461
imp 13462 89
imp 13463 10117
imp 13451 13464
* 12972 127
s 13466
= 169 13467
imp 13468 89
all 13469
imp 13470 89
* 1 13467
+ 13472 17
= 248 13473
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 13471 13478
imp 13479 89
= 7 13467
imp 13481 89
all 13482
imp 13483 89
+ 13472 5
= 248 13485
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 13484 13490
imp 13491 89
imp 13492 104
imp 13480 13493
all 13494
= 169 617
imp 13496 89
all 13497
imp 13498 89
+ 13326 17
= 389 13500
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 13499 13505
imp 13506 89
imp 13334 104
imp 13507 13508
all 13509
all 13510
= 351 695
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 693 13516
imp 13517 89
= 351 845
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 844 13523
imp 13524 89
imp 13525 104
imp 13518 13526
all 13527
all 13528
all 13529
spec 858 17 3839
spec 13530 5 13531
spec 13511 349 13532
spec 13495 112 13533
spec 13465 11652 13534
mp 13436 13535 3839
= 311 310
imp 13537 89
all 13538
imp 13539 89
= 10014 390
imp 13541 89
all 13542
imp 13543 89
* 390 112
s 13545
= 7 13546
imp 13547 89
all 13548
imp 13549 89
* 1 13546
+ 13551 5
= 127 13552
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 13550 13557
imp 13558 89
= 2086 13438
imp 13560 89
all 13561
imp 13562 89
+ 13443 2084
= 127 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13563 13569
imp 13570 89
imp 13559 13571
imp 13544 13572
imp 12665 13307
all 13574
spec 13575 127 3839
spec 13573 1 13576
spec 92 349 3839
mp 13540 13577 13578
mp 13205 13579 3839
mp 13424 13536 13580
mp 13184 13409 13581
intro 13582
mp 13187 13229 13583
intro 13584
mp 13228 3839 13585
intro 13586
gen 13587
mp 13207 13221 13588
intro 13589
dne 13590
intro 13591
mp 1366 3839 3839
intro 13593
intro 13594
mp 3734 3839 13595
intro 13596
dne 13597
mp 1366 13592 13598
intro 13599
mp 2116 3839 3839
intro 13601
intro 13602
mp 3734 3839 13603
intro 13604
dne 13605
mp 2116 13600 13606
intro 13607
mp 3735 3839 3839
intro 13609
intro 13610
mp 3737 3839 13611
intro 13612
dne 13613
mp 3735 13608 13614
intro 13615
mp 266 3839 3839
intro 13617
intro 13618
mp 3737 3839 13619
intro 13620
dne 13621
mp 266 13616 13622
intro 13623
mp 3738 13624 3839
mp 13190 3839 13625
intro 13626
gen 13627
mp 3740 3839 13628
intro 13629
dne 13630
mp 13183 3839 13631
intro 13632
gen 13633
mp 3743 3839 13634
intro 13635
dne 13636
intro 13637
gen 13638
gen 13639
gen 13640
mp 3786 13182 13641
intro 13642
= 5 51
= 350 13278
imp 13645 89
all 13646
imp 13647 89
+ 13283 127
= 112 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13648 13654
imp 13655 89
= 7 13278
imp 13657 89
all 13658
imp 13659 89
+ 13283 5
= 112 13661
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 13660 13666
imp 13667 89
= 112 1
imp 13668 13669
imp 13656 13670
* 51 112
s 13672
= 169 13673
imp 13674 89
all 13675
imp 13676 89
* 1 13673
+ 13678 17
= 127 13679
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 13677 13684
imp 13685 89
= 7 13673
imp 13687 89
all 13688
imp 13689 89
+ 13678 5
= 127 13691
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 13690 13696
imp 13697 89
imp 13698 104
imp 13686 13699
all 13700
= 389 695
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 693 13706
imp 13707 89
= 389 845
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 844 13713
imp 13714 89
imp 13715 104
imp 13708 13716
all 13717
all 13718
all 13719
spec 858 5 3839
spec 13720 1 13721
spec 856 0 13722
spec 13701 17 13723
spec 13671 51 13724
mp 1339 13725 3839
mp 266 13726 3839
intro 13727
mp 1339 3839 3839
intro 13729
intro 13730
mp 3720 3839 13731
intro 13732
dne 13733
mp 1339 13728 13734
intro 13735
mp 3719 3839 3839
intro 13737
intro 13738
mp 3720 3839 13739
intro 13740
dne 13741
mp 3719 13736 13742
intro 13743
mp 3721 3839 3839
intro 13745
intro 13746
mp 3723 3839 13747
intro 13748
dne 13749
mp 3721 13744 13750
intro 13751
mp 3723 3839 13619
intro 13753
dne 13754
mp 266 13752 13755
intro 13756
mp 3724 13757 3839
mp 10245 3839 13758
intro 13759
gen 13760
mp 3726 3839 13761
intro 13762
dne 13763
mp 13644 3839 13764
intro 13765
gen 13766
mp 3729 3839 13767
intro 13768
dne 13769
intro 13770
gen 13771
gen 13772
mp 3733 13643 13773
intro 13774
= 3626 51
imp 13776 89
all 13777
imp 13778 89
= 3696 0
imp 13779 13780
= 470 3624
imp 13782 89
all 13783
imp 13784 89
= 3563 3636
* 59 3636
= 13787 17
imp 13788 89
imp 417 13789
imp 13790 89
imp 13791 89
imp 3598 13792
imp 13793 89
imp 13794 89
imp 3674 13795
imp 13796 89
imp 13797 89
imp 13786 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13785 13812
imp 13813 89
imp 13781 13814
imp 13815 89
imp 13779 191
imp 3674 3601
imp 13818 89
imp 13819 89
imp 13786 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
imp 13785 13834
imp 13835 89
imp 13817 13836
imp 13837 89
+ 112 51
s 13839
+ 13840 1
= 13841 51
imp 13842 89
all 13843
imp 13844 89
imp 13845 1471
= 470 13839
imp 13847 89
all 13848
imp 13849 89
+ 389 51
= 3563 13851
+ 1045 51
= 169 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 306
all 13858
all 13859
+ 341 51
s 13861
* 13862 5
s 13863
= 311 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 248
= 17 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
imp 13877 89
imp 13860 13878
imp 13879 89
imp 13880 89
imp 266 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 3598 1554
imp 13890 89
imp 13891 89
imp 13889 13892
imp 13893 89
imp 13894 89
imp 13852 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
all 13907
imp 13908 89
imp 13850 13909
imp 13910 89
imp 13846 13911
imp 13912 89
imp 13845 191
imp 13889 3601
imp 13915 89
imp 13916 89
imp 13852 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13850 13931
imp 13932 89
imp 13914 13933
imp 13934 89
imp 13935 104
imp 13913 13936
+ 127 51
s 13938
+ 13939 1
= 13940 51
imp 13941 89
all 13942
imp 13943 89
imp 13944 1471
= 470 13938
imp 13946 89
all 13947
imp 13948 89
+ 351 51
= 3563 13950
= 169 12519
imp 13952 89
all 13953
imp 13954 89
imp 13955 306
all 13956
all 13957
s 3638
* 13959 5
s 13960
= 311 13961
imp 13962 89
all 13963
imp 13964 89
* 1 13961
+ 13966 248
= 17 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13965 13972
imp 13973 89
imp 13974 89
imp 13958 13975
imp 13976 89
imp 13977 89
imp 266 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 13986 13892
imp 13987 89
imp 13988 89
imp 13951 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 13949 14003
imp 14004 89
imp 13945 14005
imp 14006 89
imp 13944 191
imp 13986 3601
imp 14009 89
imp 14010 89
imp 13951 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 13949 14025
imp 14026 89
imp 14008 14027
imp 14028 89
imp 14029 104
imp 14007 14030
all 14031
s 3636
+ 14033 1
= 14034 112
imp 14035 89
all 14036
imp 14037 89
imp 14038 1471
= 113 3636
imp 14040 89
all 14041
imp 14042 89
= 1781 3646
= 169 12531
imp 14045 89
all 14046
imp 14047 89
imp 14048 306
all 14049
all 14050
s 13853
* 14052 5
s 14053
= 311 14054
imp 14055 89
all 14056
imp 14057 89
* 1 14054
+ 14059 248
= 17 14060
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 14058 14065
imp 14066 89
imp 14067 89
imp 14051 14068
imp 14069 89
imp 14070 89
imp 266 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 1833
imp 14080 89
imp 14081 89
imp 14044 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14043 14096
imp 14097 89
imp 14039 14098
imp 14099 89
imp 14038 191
imp 14079 1858
imp 14102 89
imp 14103 89
imp 14044 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14043 14118
imp 14119 89
imp 14101 14120
imp 14121 89
imp 14122 104
imp 14100 14123
all 14124
all 14125
spec 1884 3696 3839
spec 14126 51 14127
spec 14032 1 14128
spec 13937 3696 14129
= 3696 3696
= 3624 3624
= 13841 112
imp 14133 89
all 14134
imp 14135 89
imp 14136 191
= 113 13839
imp 14138 89
all 14139
imp 14140 89
= 1781 13851
imp 13889 1858
imp 14143 89
imp 14144 89
imp 14142 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14141 14159
imp 14160 89
imp 14137 14161
imp 14162 89
imp 14163 13935
imp 14132 14164
= 135 13839
= 13940 127
imp 14167 89
all 14168
imp 14169 89
imp 14170 191
= 128 13938
imp 14172 89
all 14173
imp 14174 89
= 1477 13950
imp 1548 1628
imp 14177 89
imp 14178 89
imp 13986 14179
imp 14180 89
imp 14181 89
imp 14176 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14175 14196
imp 14197 89
imp 14171 14198
imp 14199 89
= 13940 17
imp 14201 89
all 14202
imp 14203 89
imp 14204 191
= 25 13938
imp 14206 89
all 14207
imp 14208 89
= 1043 13950
imp 13986 1745
imp 14211 89
imp 14212 89
imp 14210 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14209 14227
imp 14228 89
imp 14205 14229
imp 14230 89
imp 14200 14231
imp 14166 14232
all 14233
= 18 13938
= 14034 17
imp 14236 89
all 14237
imp 14238 89
imp 14239 191
= 25 3636
imp 14241 89
all 14242
imp 14243 89
= 1043 3646
imp 14079 1745
imp 14246 89
imp 14247 89
imp 14245 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
imp 14244 14262
imp 14263 89
imp 14240 14264
imp 14265 89
imp 14122 14266
imp 14235 14267
all 14268
all 14269
spec 3556 3696 3839
spec 14270 5 14271
spec 14234 51 14272
spec 14165 1 14273
refl 3696
law 14275
mp 14131 14274 14276
mp 3695 14277 3839
mp 13838 14130 14278
spec 3622 3696 3839
mp 13816 14279 14280
intro 14281
gen 14282
gen 14283
mp 3700 13775 14284
intro 14285
s 6
+ 14287 1
= 14288 51
imp 14289 89
all 14290
imp 14291 89
= 193 0
imp 14292 14293
= 3563 349
imp 12968 306
all 14296
all 14297
= 311 12974
imp 14299 89
all 14300
imp 14301 89
+ 12979 248
= 17 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 14302 14308
imp 14309 89
imp 14310 89
imp 14298 14311
imp 14312 89
imp 14313 89
imp 266 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
* 59 349
= 14323 17
imp 14324 89
imp 417 14325
imp 14326 89
imp 14327 89
imp 3598 14328
imp 14329 89
imp 14330 89
imp 14322 14331
imp 14332 89
imp 14333 89
imp 14295 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 474 14348
imp 14349 89
imp 14294 14350
imp 14351 89
imp 3622 14352
all 14353
= 470 51
imp 14355 89
all 14356
imp 14357 89
imp 14358 245
= 470 0
imp 14360 89
all 14361
imp 14362 89
= 3563 0
= 311 253
imp 14365 89
all 14366
imp 14367 89
+ 258 248
= 17 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 14368 14374
imp 14375 89
imp 14376 89
imp 457 14377
imp 14378 89
imp 14379 89
imp 266 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 3598 423
imp 14389 89
imp 14390 89
imp 14388 14391
imp 14392 89
imp 14393 89
imp 14364 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 14363 14408
imp 14409 89
imp 14359 14410
imp 14411 89
ind 3622
imp 483 245
imp 216 89
all 14415
imp 14416 89
= 247 0
imp 14388 426
imp 14419 89
imp 14420 89
imp 14418 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 14417 14435
imp 14436 89
imp 14414 14437
imp 14438 89
imp 483 14439
spec 449 0 3839
spec 14440 51 14441
spec 92 51 3839
mp 14358 14442 14443
mp 14412 14413 14444
+ 290 1
= 14446 51
imp 14447 89
all 14448
imp 14449 89
imp 14450 191
= 470 168
imp 14452 89
all 14453
imp 14454 89
= 3563 310
= 169 1521
imp 14457 89
all 14458
imp 14459 89
imp 14460 306
all 14461
all 14462
s 313
* 14464 5
s 14465
= 311 14466
imp 14467 89
all 14468
imp 14469 89
* 1 14466
+ 14471 248
= 17 14472
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14470 14477
imp 14478 89
imp 14479 89
imp 14463 14480
imp 14481 89
imp 14482 89
imp 266 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14491 3601
imp 14492 89
imp 14493 89
imp 14456 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 14455 14508
imp 14509 89
imp 14451 14510
imp 14511 89
= 1 6
= 6 1
spec 15 1 3839
spec 14 51 14515
= 3696 1
+ 1 0
s 14518
+ 5 0
s 14520
= 14521 193
add0 1
law 14523
refl 14519
law 14525
subst 14522 14518 1 14524 14526
addS 1 0
law 14528
subst 14517 14519 193 14527 14529
refl 6351
law 14531
subst 3697 6351 193 14530 14532
subst 14514 6351 470 14516 14533
refl 193
law 14535
subst 14513 193 470 14534 14536
imp 454 1241
= 2 17
imp 14539 89
all 14540
imp 14541 89
= 1243 248
imp 340 1301
imp 14544 89
imp 14545 89
imp 14543 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14542 14560
imp 14561 89
imp 14538 14562
imp 14563 89
imp 3568 191
= 3563 248
imp 340 3601
imp 14567 89
imp 14568 89
imp 14566 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
imp 479 14583
imp 14584 89
imp 14565 14585
imp 14586 89
imp 14450 14360
+ 51 127
* 59 14589
= 14590 17
imp 14591 89
imp 417 14592
imp 14593 89
imp 14594 89
imp 3598 14595
imp 14596 89
imp 14597 89
imp 14491 14598
imp 14599 89
imp 14600 89
imp 14456 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14455 14615
imp 14616 89
imp 14588 14617
imp 14618 89
imp 14587 14619
imp 14564 14620
= 388 0
imp 14622 89
all 14623
imp 14624 89
imp 14625 1471
= 2 112
imp 14627 89
all 14628
imp 14629 89
= 1243 389
imp 1292 1554
imp 14632 89
imp 14633 89
imp 1080 14634
imp 14635 89
imp 14636 89
imp 14631 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14630 14651
imp 14652 89
imp 14626 14653
imp 14654 89
= 388 51
imp 14656 89
all 14657
imp 14658 89
imp 14659 191
= 3563 389
imp 1080 3601
imp 14662 89
imp 14663 89
imp 14661 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 726 14678
imp 14679 89
imp 14660 14680
imp 14681 89
+ 2297 1
= 14683 51
imp 14684 89
all 14685
imp 14686 89
imp 14687 216
= 470 387
imp 14689 89
all 14690
imp 14691 89
= 3563 390
= 311 1933
imp 14694 89
all 14695
imp 14696 89
+ 1938 248
= 17 14698
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 14697 14703
imp 14704 89
imp 14705 89
imp 1930 14706
imp 14707 89
imp 14708 89
imp 266 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 3598 1702
imp 14718 89
imp 14719 89
imp 14717 14720
imp 14721 89
imp 14722 89
imp 14693 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 14692 14737
imp 14738 89
imp 14688 14739
imp 14740 89
imp 14682 14741
imp 14655 14742
all 14743
spec 2046 1 3839
spec 2045 0 14745
spec 14744 51 14746
spec 14621 1 14747
spec 1322 1 3839
mp 1322 14748 14749
mp 3622 14750 3839
subst 14512 470 193 14537 14751
intro 14752
gen 14753
mp 14354 14445 14754
mp 3623 14286 14755
intro 14756
imp 348 12874
imp 14758 89
imp 14759 89
imp 266 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
spec 1041 112 3839
= 311 112
imp 14772 89
all 14773
imp 14774 89
imp 14775 1471
= 113 248
imp 14777 89
all 14778
imp 14779 89
= 1781 312
imp 1513 1833
imp 14782 89
imp 14783 89
imp 14781 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14780 14798
imp 14799 89
imp 14776 14800
imp 14801 89
= 10014 127
imp 14803 89
all 14804
imp 14805 89
imp 14806 2487
= 128 389
imp 14808 89
all 14809
imp 14810 89
= 1477 341
= 311 1169
imp 14813 89
all 14814
imp 14815 89
+ 1174 248
= 17 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14816 14822
imp 14823 89
imp 14824 89
imp 1165 14825
imp 14826 89
imp 14827 89
imp 266 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 1548 2537
imp 14837 89
imp 14838 89
imp 14836 14839
imp 14840 89
imp 14841 89
imp 14812 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 14811 14856
imp 14857 89
imp 14807 14858
imp 14859 89
= 1107 248
imp 14861 89
all 14862
imp 14863 89
imp 14864 2377
= 2190 351
imp 14866 89
all 14867
imp 14868 89
= 2195 267
imp 2257 2458
imp 14871 89
imp 14872 89
imp 1157 14873
imp 14874 89
imp 14875 89
imp 14870 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14869 14890
imp 14891 89
imp 14865 14892
imp 14893 89
* 64 112
= 14895 17
+ 127 248
= 14897 389
+ 248 389
= 14899 351
= 10014 1523
imp 14901 89
all 14902
imp 14903 89
+ 1528 389
= 17 14905
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
imp 14904 14910
imp 14911 89
imp 14912 89
imp 1520 14913
imp 14914 89
imp 14915 89
imp 266 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
all 14922
imp 14923 89
imp 1052 13116
imp 14925 89
imp 14926 89
imp 266 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
= 1105 112
imp 3020 1112
imp 3050 1203
imp 14938 89
imp 14939 89
imp 3026 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 3025 14954
imp 14955 89
imp 14937 14956
imp 14957 89
imp 14936 14958
imp 14935 14959
imp 1104 14960
imp 14924 14961
imp 14900 14962
+ 389 351
= 14964 312
= 1107 1488
imp 14966 89
all 14967
imp 14968 89
+ 1493 351
= 17 14970
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14969 14975
imp 14976 89
imp 14977 89
imp 1485 14978
imp 14979 89
imp 14980 89
imp 266 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 6500 89
imp 1520 14990
imp 14991 89
imp 14992 89
imp 266 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
= 1549 127
imp 3815 7656
= 3804 341
imp 15004 89
all 15005
imp 15006 89
+ 267 112
= 15008 1166
imp 2566 306
all 15010
all 15011
= 311 2587
imp 15013 89
all 15014
imp 15015 89
+ 2592 248
= 17 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 15016 15022
imp 15023 89
imp 15024 89
imp 15012 15025
imp 15026 89
imp 15027 89
imp 266 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 8536 89
imp 1128 15037
imp 15038 89
imp 15039 89
imp 266 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 7699
imp 15049 89
imp 15050 89
imp 15036 15051
imp 15052 89
imp 15053 89
imp 15009 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15007 15068
imp 15069 89
imp 15003 15070
imp 15071 89
imp 15002 15072
imp 15001 15073
imp 1830 15074
imp 14989 15075
imp 14965 15076
all 15077
+ 351 312
= 15079 341
imp 1485 4020
imp 15081 89
imp 15082 89
imp 266 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
= 2184 312
imp 15092 89
all 15093
imp 15094 89
imp 15095 7729
= 2354 267
imp 15097 89
all 15098
imp 15099 89
= 2379 1129
imp 2452 7772
imp 15102 89
imp 15103 89
imp 2233 15104
imp 15105 89
imp 15106 89
imp 15101 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 15100 15121
imp 15122 89
imp 15096 15123
imp 15124 89
imp 2533 15125
imp 15091 15126
imp 1548 15127
imp 14836 15128
imp 15080 15129
all 15130
all 15131
= 4089 341
imp 15133 89
all 15134
imp 15135 89
imp 15136 6337
= 6328 1045
imp 15138 89
all 15139
imp 15140 89
+ 1166 112
= 15142 1158
imp 15012 2601
imp 15144 89
imp 15145 89
imp 266 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 7982
imp 15155 89
imp 15156 89
imp 4133 15157
imp 15158 89
imp 15159 89
imp 15143 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 15141 15174
imp 15175 89
imp 15137 15176
imp 15177 89
imp 2454 15178
imp 417 15179
imp 2257 15180
imp 1157 15181
imp 14870 15182
all 15183
all 15184
all 15185
= 3407 267
imp 15187 89
all 15188
imp 15189 89
imp 15190 1112
+ 267 1
= 15192 1166
imp 15193 89
all 15194
imp 15195 89
+ 1129 112
= 15197 1121
imp 2204 2898
imp 15199 89
imp 15200 89
imp 266 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 1200
imp 15210 89
imp 15211 89
imp 3444 15212
imp 15213 89
imp 15214 89
imp 15198 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15196 15229
imp 15230 89
imp 15191 15231
imp 15232 89
imp 1106 15233
imp 417 15234
imp 1194 15235
imp 3050 15236
imp 3026 15237
all 15238
all 15239
all 15240
all 15241
= 1043 1166
= 4398 389
imp 15244 89
all 15245
imp 15246 89
imp 15247 1112
= 1114 1129
imp 15249 89
all 15250
imp 15251 89
= 1119 2205
imp 4432 1203
imp 15254 89
imp 15255 89
imp 15253 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15252 15270
imp 15271 89
imp 15248 15272
imp 15273 89
imp 1106 15274
imp 417 15275
imp 1104 15276
imp 15036 15277
imp 15243 15278
all 15279
all 15280
all 15281
all 15282
all 15283
spec 1235 389 3839
spec 15284 127 15285
spec 15242 112 15286
spec 15186 248 15287
spec 15132 17 15288
spec 15078 1 15289
spec 14963 5 15290
= 14899 1
= 1 4579
+ 1 389
= 1114 15294
spec 15 248 3839
spec 15295 127 15296
refl 1696
law 15298
subst 15293 1696 14897 15297 15299
subst 15292 1696 389 3839 15300
mp 14898 15291 15301
mp 1080 15302 3839
mp 14768 15303 3839
mp 1104 15304 3839
* 5 17
* 15306 127
= 15307 1
* 59 112
= 1696 389
imp 1111 2377
imp 1157 3053
imp 15312 89
imp 15313 89
imp 1120 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 1118 15328
imp 15329 89
imp 15311 15330
imp 15331 89
= 3016 351
imp 15333 89
all 15334
imp 15335 89
imp 15336 1112
= 3804 312
imp 15338 89
all 15339
imp 15340 89
= 15008 1045
imp 15048 1200
imp 15343 89
imp 15344 89
imp 3050 15345
imp 15346 89
imp 15347 89
imp 15342 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 15341 15362
imp 15363 89
imp 15337 15364
imp 15365 89
= 4579 351
imp 309 13000
imp 15368 89
imp 15369 89
imp 266 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
* 70 127
= 15379 112
imp 15378 15380
imp 1080 15381
imp 14924 15382
imp 15367 15383
imp 15366 15384
= 3811 312
imp 15386 89
all 15387
imp 15388 89
imp 15389 7656
= 2354 341
imp 15391 89
all 15392
imp 15393 89
= 2379 1166
imp 2452 7699
imp 15396 89
imp 15397 89
imp 15036 15398
imp 15399 89
imp 15400 89
imp 15395 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15394 15415
imp 15416 89
imp 15390 15417
imp 15418 89
= 5685 312
imp 14935 15002
imp 1548 15421
imp 14989 15422
imp 15420 15423
imp 15419 15424
all 15425
= 2184 341
imp 15427 89
all 15428
imp 15429 89
imp 15430 7729
= 6328 267
imp 15432 89
all 15433
imp 15434 89
= 15142 1129
imp 15154 7772
imp 15437 89
imp 15438 89
imp 2233 15439
imp 15440 89
imp 15441 89
imp 15436 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15435 15456
imp 15457 89
imp 15431 15458
imp 15459 89
= 6314 341
imp 15001 2533
imp 2257 15462
imp 14836 15463
imp 15461 15464
imp 15460 15465
all 15466
all 15467
= 4089 267
imp 15469 89
all 15470
imp 15471 89
imp 15472 6337
= 15192 1045
imp 15474 89
all 15475
imp 15476 89
= 15197 1158
imp 15209 7982
imp 15479 89
imp 15480 89
imp 4133 15481
imp 15482 89
imp 15483 89
imp 15478 15484
imp 15485 89
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15477 15498
imp 15499 89
imp 15473 15500
imp 15501 89
imp 417 2454
imp 1194 15503
imp 1157 15504
imp 1120 15505
imp 15502 15506
all 15507
all 15508
all 15509
= 3407 1045
imp 15511 89
all 15512
imp 15513 89
imp 15514 1112
= 12332 1166
imp 15516 89
all 15517
imp 15518 89
+ 1158 112
= 15520 1121
= 350 4108
imp 15522 89
all 15523
imp 15524 89
+ 4113 127
= 17 15526
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 15525 15531
imp 15532 89
imp 15533 89
imp 4106 15534
imp 15535 89
imp 15536 89
imp 266 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 1200
imp 15546 89
imp 15547 89
imp 3444 15548
imp 15549 89
imp 15550 89
imp 15521 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15519 15565
imp 15566 89
imp 15515 15567
imp 15568 89
imp 15048 1453
imp 3050 15570
imp 15342 15571
imp 15569 15572
all 15573
all 15574
all 15575
all 15576
imp 15036 1454
imp 15243 15578
imp 15274 15579
all 15580
all 15581
all 15582
all 15583
all 15584
spec 1463 389 3839
spec 15585 248 15586
spec 15577 112 15587
spec 15510 127 15588
spec 15468 17 15589
spec 15426 5 15590
spec 15385 1 15591
mp 15332 15592 3839
mp 15310 15593 3839
mp 1080 15594 3839
mp 1104 15595 3839
mp 14768 15596 3839
* 5 112
* 1 15598
* 69 127
= 1 15600
= 15600 1
* 15306 1
* 5 70
= 15603 15604
spec 86 1 3839
spec 85 5 15606
spec 15605 112 15607
= 15600 12813
* 1 17
= 70 15610
spec 66 5 3839
spec 15611 1 15612
refl 15309
law 15614
subst 15609 59 64 15613 15615
subst 15602 14895 15599 15608 15616
subst 15601 15309 15599 15617 15615
subst 15308 15599 15309 15618 15608
subst 15308 15309 17 15597 15619
mp 14896 15305 15620
mp 14894 3839 15621
intro 15622
gen 15623
mp 14770 14771 15624
intro 15625
dne 15626
mp 14860 3839 15627
intro 15628
gen 15629
mp 14770 14771 15630
intro 15631
dne 15632
mp 14802 3839 15633
intro 15634
gen 15635
mp 14770 14771 15636
intro 15637
dne 15638
intro 15639
intro 15640
gen 15641
gen 15642
gen 15643
gen 15644
mp 3557 14757 15645
intro 15646
intro 3839
mp 3519 15647 15648
intro 15649
mp 3014 15650 15648
intro 15651
mp 2701 15652 15648
intro 15653
mp 2346 15654 15648
intro 15655
imp 3744 89
all 15657
imp 15658 89
imp 2150 15659
all 15660
imp 3730 89
all 15662
imp 15663 89
ind 2150
spec 15662 51 3839
spec 2082 1 3839
mp 2082 15666 15667
intro 15668
mp 15664 15665 15669
imp 12719 89
all 15671
imp 15672 89
spec 15671 15610 3839
s 12408
+ 15675 1
= 15676 12670
imp 15677 89
all 15678
imp 15679 89
+ 12675 12408
= 17 15681
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 15680 15686
imp 15687 89
imp 15688 89
imp 12668 15689
imp 15690 89
imp 15691 89
imp 266 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
imp 3774 15700
imp 910 12798
all 15702
all 15703
imp 15704 986
imp 15705 89
imp 15706 89
imp 266 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 1001 12798
all 15716
all 15717
* 112 351
s 15719
+ 15720 1
= 15721 1010
imp 15722 89
all 15723
imp 15724 89
+ 1015 15719
= 17 15726
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 15725 15731
imp 15732 89
imp 15733 89
imp 15718 15734
imp 15735 89
imp 15736 89
imp 266 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15715 15745
all 15746
spec 2146 17 3839
spec 15747 5 15748
spec 15701 1 15749
mp 2113 15750 3839
mp 2143 15674 15751
intro 15752
mp 15673 3839 15753
intro 15754
gen 15755
mp 2149 3839 15756
intro 15757
dne 15758
intro 15759
gen 15760
mp 15661 15670 15761
gen 15762
mp 2152 15656 15763
intro 15764
* 127 389
s 15766
+ 15767 1
= 15768 12670
imp 15769 89
all 15770
imp 15771 89
+ 12675 15766
= 17 15773
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 15772 15778
imp 15779 89
imp 15780 89
imp 12668 15781
imp 15782 89
imp 15783 89
imp 266 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
* 248 351
s 15793
+ 15794 1
= 15795 12829
imp 15796 89
all 15797
imp 15798 89
+ 12834 15793
= 17 15800
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 15799 15805
imp 15806 89
imp 15807 89
imp 12826 15808
imp 15809 89
imp 15810 89
imp 266 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
= 7 614
imp 15820 89
all 15821
imp 15822 89
* 1 614
+ 15824 5
= 389 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 15823 15830
imp 15831 89
imp 15832 286
imp 12823 15833
all 15834
all 15835
imp 15836 89
imp 15807 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
all 15843
imp 759 286
imp 12968 15845
all 15846
all 15847
imp 15848 89
imp 12987 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
= 341 918
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 916 15862
imp 15863 89
imp 15864 286
imp 910 15865
all 15866
all 15867
imp 15868 89
imp 906 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
all 15877
all 15878
spec 941 5 3839
spec 15879 1 15880
spec 939 387 15881
spec 15857 12411 15882
* 389 312
s 15884
+ 15885 1
= 15886 12974
imp 15887 89
all 15888
imp 15889 89
+ 12979 15884
= 17 15891
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
imp 15890 15896
imp 15897 89
imp 15898 89
imp 12971 15899
imp 15900 89
imp 15901 89
imp 266 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 14460 3090
all 15911
all 15912
* 351 341
s 15914
+ 15915 1
= 15916 14466
imp 15917 89
all 15918
imp 15919 89
+ 14471 15914
= 17 15921
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
imp 15920 15926
imp 15927 89
imp 15928 89
imp 15913 15929
imp 15930 89
imp 15931 89
imp 266 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
= 112 259
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 257 15945
imp 15946 89
= 248 12862
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
imp 12861 15952
imp 15953 89
imp 13214 15954
imp 12968 15955
all 15956
all 15957
= 112 15891
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 15890 15963
imp 15964 89
imp 15965 89
imp 15958 15966
imp 15967 89
imp 15968 89
imp 15947 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
spec 15938 5 3839
spec 15972 1 3839
= 251 13673
imp 15977 89
all 15978
imp 15979 89
+ 13678 51
= 127 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15980 15986
imp 15987 89
= 470 390
imp 15989 89
all 15990
imp 15991 89
= 470 352
imp 15993 89
all 15994
imp 15995 89
* 51 127
s 15997
= 7 15998
imp 15999 89
all 16000
imp 16001 89
* 1 15998
+ 16003 5
= 248 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 16002 16009
imp 16010 89
imp 16011 13668
imp 15996 16012
spec 15835 0 3839
spec 16013 51 16014
spec 474 248 3839
mp 15992 16015 16016
mp 15988 16017 3839
mp 266 3839 16018
= 5 351
imp 16020 89
* 290 248
s 16022
= 12785 16023
imp 16024 89
all 16025
imp 16026 89
* 1 16023
+ 16028 12783
= 389 16029
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
imp 16027 16034
imp 16035 89
= 14446 313
imp 16037 89
all 16038
imp 16039 89
= 14683 1053
imp 16041 89
all 16042
imp 16043 89
* 2297 389
s 16045
= 7 16046
imp 16047 89
all 16048
imp 16049 89
* 1 16046
+ 16051 5
= 351 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16050 16057
imp 16058 89
= 7 2299
imp 16060 89
all 16061
imp 16062 89
+ 2304 5
= 248 16064
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
imp 16063 16069
imp 16070 89
imp 16059 16071
imp 16044 16072
* 1 312
imp 925 15832
imp 14460 16075
all 16076
spec 16077 6 3839
spec 16073 16074 16078
= 14683 6
imp 16080 89
all 16081
imp 16082 89
imp 13379 16083
spec 175 6 3839
spec 16084 351 16085
mp 383 16086 3839
mp 16040 16079 16087
= 388 341
imp 16089 89
all 16090
imp 16091 89
* 387 389
s 16093
= 7 16094
imp 16095 89
all 16096
imp 16097 89
* 1 16094
+ 16099 5
= 351 16100
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 16098 16105
imp 16106 89
= 12857 16046
imp 16108 89
all 16109
imp 16110 89
+ 16051 12855
= 351 16112
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 16111 16117
imp 16118 89
imp 16107 16119
imp 16092 16120
* 290 351
s 16122
= 3077 16123
imp 16124 89
all 16125
imp 16126 89
* 1 16123
+ 16128 3075
= 312 16129
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 16127 16134
imp 16135 89
imp 925 16136
imp 271 16137
all 16138
spec 16139 5 3839
spec 16121 1 16140
mp 383 16141 3839
all 16077
imp 1927 958
all 16144
all 16145
= 388 1053
imp 16147 89
all 16148
imp 16149 89
imp 852 16107
imp 16150 16151
imp 16146 16152
* 168 341
s 16154
= 7 16155
imp 16156 89
all 16157
imp 16158 89
* 1 16155
+ 16160 5
= 267 16161
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 16159 16166
imp 16167 89
imp 16168 925
imp 1593 16169
all 16170
all 16171
imp 15832 925
imp 14460 16173
imp 16172 16174
all 16175
* 168 267
s 16177
= 7 16178
imp 16179 89
all 16180
imp 16181 89
* 1 16178
+ 16183 5
= 1045 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16182 16189
imp 16190 89
imp 16191 957
imp 744 16192
all 16193
all 16194
imp 759 957
imp 965 16196
imp 16195 16197
all 16198
all 16199
* 168 1045
s 16201
= 7 16202
imp 16203 89
all 16204
imp 16205 89
* 1 16202
+ 16207 5
= 1166 16208
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16206 16213
imp 16214 89
= 267 752
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 750 16220
imp 16221 89
imp 16215 16222
imp 744 16223
all 16224
all 16225
= 312 871
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
imp 869 16231
imp 16232 89
imp 16233 16168
imp 965 16234
imp 16226 16235
all 16236
all 16237
all 16238
* 168 1166
s 16240
= 7 16241
imp 16242 89
all 16243
imp 16244 89
* 1 16241
+ 16246 5
= 1129 16247
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
imp 16245 16252
imp 16253 89
imp 16254 759
imp 744 16255
all 16256
all 16257
imp 972 16191
imp 965 16259
imp 16258 16260
all 16261
all 16262
all 16263
all 16264
= 1158 950
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
imp 948 16270
imp 16271 89
imp 16272 759
imp 744 16273
all 16274
all 16275
= 1166 752
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
imp 750 16281
imp 16282 89
imp 972 16283
imp 965 16284
imp 16276 16285
all 16286
all 16287
all 16288
all 16289
all 16290
spec 981 248 3839
spec 16291 127 16292
spec 16265 112 16293
spec 16239 17 16294
spec 16200 352 16295
spec 16176 5 16296
spec 16153 1 16297
mp 16143 16298 3839
mp 12823 16299 3839
mp 286 16300 3839
mp 15832 16142 16301
mp 16036 16088 16302
intro 16303
= 25 312
imp 16305 89
all 16306
imp 16307 89
imp 6319 89
imp 16309 13379
imp 121 16310
spec 210 5 3839
spec 16311 351 16312
= 388 6
imp 16314 89
all 16315
imp 16316 89
imp 16317 121
spec 506 5 3839
spec 16318 351 16319
mp 12823 16320 3839
mp 16308 16313 16321
mp 16021 16322 3839
mp 383 16304 16323
mp 12797 3839 16324
intro 16325
* 17 267
s 16327
+ 16328 1
* 14287 127
s 16330
= 16329 16331
imp 16332 89
all 16333
imp 16334 89
* 1 16331
+ 16336 16327
= 248 16337
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 16335 16342
imp 16343 89
= 1 17
refl 5
law 16346
subst 16345 5 351 3839 16347
* 1931 127
s 16349
= 12857 16350
imp 16351 89
all 16352
imp 16353 89
* 1 16350
+ 16355 12855
= 248 16356
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
imp 16354 16361
imp 16362 89
* 313 112
s 16364
= 7 16365
imp 16366 89
all 16367
imp 16368 89
* 1 16365
+ 16370 5
= 127 16371
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
imp 16369 16376
imp 16377 89
= 1107 16365
imp 16379 89
all 16380
imp 16381 89
+ 16370 351
= 127 16383
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
imp 16382 16388
imp 16389 89
* 1053 127
s 16391
= 3016 16392
imp 16393 89
all 16394
imp 16395 89
* 1 16392
+ 16397 312
= 248 16398
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 16396 16403
imp 16404 89
= 7 16392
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
= 351 1
imp 16417 16418
imp 16405 16419
* 1521 248
s 16421
= 169 16422
imp 16423 89
all 16424
imp 16425 89
* 1 16422
+ 16427 17
= 389 16428
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 16426 16433
imp 16434 89
= 7 16422
imp 16436 89
all 16437
imp 16438 89
+ 16427 5
= 389 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16439 16445
imp 16446 89
imp 16447 104
imp 16435 16448
all 16449
= 169 16094
imp 16451 89
all 16452
imp 16453 89
+ 16099 17
= 351 16455
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 16454 16460
imp 16461 89
imp 16107 104
imp 16462 16463
all 16464
all 16465
= 312 695
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
imp 693 16471
imp 16472 89
= 312 845
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 844 16478
imp 16479 89
imp 16480 104
imp 16473 16481
all 16482
all 16483
all 16484
spec 858 112 3839
spec 16485 17 16486
spec 16466 351 16487
spec 16450 389 16488
spec 16420 1 16489
* 313 248
s 16491
= 1107 16492
imp 16493 89
all 16494
imp 16495 89
* 1 16492
+ 16497 351
= 389 16498
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
imp 16496 16503
imp 16504 89
= 3016 313
imp 16506 89
all 16507
imp 16508 89
= 3811 1053
imp 16510 89
all 16511
imp 16512 89
* 1053 389
s 16514
= 7 16515
imp 16516 89
all 16517
imp 16518 89
* 1 16515
+ 16520 5
= 351 16521
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 16519 16526
imp 16527 89
imp 16528 16417
imp 16513 16529
spec 16077 351 3839
spec 16530 389 16531
spec 92 352 3839
mp 16509 16532 16533
mp 16505 16534 3839
mp 16390 16490 16535
= 169 658
imp 16537 89
all 16538
imp 16539 89
* 1 658
+ 16541 17
= 248 16542
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
imp 16540 16547
imp 16548 89
subst 16549 5 351 3839 3839
mp 16378 16536 16550
subst 16363 389 1 16551 3839
subst 16344 351 5 16348 16552
mp 12797 3839 16553
intro 16554
mp 16021 16326 16555
intro 16556
dne 16557
intro 16558
intro 16559
gen 16560
gen 16561
mp 12826 3839 16562
mp 15807 16563 3839
intro 16564
mp 15810 16019 16565
intro 16566
mp 15813 15976 16567
intro 16568
mp 15974 15975 16569
intro 16570
intro 16571
mp 15836 3839 3839
intro 16573
intro 16574
mp 15838 3839 16575
intro 16576
dne 16577
mp 15836 16572 16578
intro 16579
mp 15807 3839 3839
intro 16581
intro 16582
mp 15838 3839 16583
intro 16584
dne 16585
mp 15807 16580 16586
intro 16587
mp 15839 16588 3839
mp 15940 3839 16589
intro 16590
gen 16591
mp 15841 3839 16592
intro 16593
dne 16594
mp 15910 3839 16595
intro 16596
gen 16597
mp 15844 15883 16598
intro 16599
dne 16600
intro 16601
mp 906 3839 3839
intro 16603
intro 16604
mp 2103 3839 16605
intro 16606
dne 16607
mp 906 16602 16608
intro 16609
mp 2102 3839 3839
intro 16611
intro 16612
mp 2103 3839 16613
intro 16614
dne 16615
mp 2102 16610 16616
intro 16617
mp 2104 3839 3839
intro 16619
intro 16620
mp 2106 3839 16621
intro 16622
dne 16623
mp 2104 16618 16624
intro 16625
mp 2106 3839 13619
intro 16627
dne 16628
mp 266 16626 16629
intro 16630
mp 2107 16631 3839
mp 15819 3839 16632
intro 16633
gen 16634
mp 2109 3839 16635
intro 16636
dne 16637
mp 15792 3839 16638
intro 16639
gen 16640
mp 2112 3839 16641
intro 16642
dne 16643
intro 16644
gen 16645
gen 16646
gen 16647
mp 2147 15765 16648
intro 16649
= 51 259
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 257 16655
imp 16656 89
= 51 279
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 277 16662
imp 16663 89
* 5 127
s 16665
+ 16666 1
= 16667 292
imp 16668 89
all 16669
imp 16670 89
+ 297 16665
= 51 16672
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
imp 16671 16677
imp 16678 89
imp 16664 16679
imp 454 16680
all 16681
all 16682
imp 16657 89
imp 16683 16684
imp 16685 89
imp 16686 89
imp 16657 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
spec 2080 51 3839
* 51 51
s 16694
= 251 16695
imp 16696 89
all 16697
imp 16698 89
* 1 16695
+ 16700 51
= 51 16701
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
imp 16699 16706
imp 16707 89
* 168 51
s 16709
= 7 16710
imp 16711 89
all 16712
imp 16713 89
* 1 16710
+ 16715 5
= 51 16716
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
imp 16714 16721
imp 16722 89
s 15598
+ 16724 1
* 290 51
s 16726
= 16725 16727
imp 16728 89
all 16729
imp 16730 89
* 1 16727
+ 16732 15598
= 51 16733
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 16731 16738
imp 16739 89
imp 16723 16740
imp 454 16741
all 16742
all 16743
imp 16708 89
imp 16744 16745
imp 16746 89
imp 16747 89
imp 16708 16748
imp 16749 89
spec 16690 51 3839
+ 250 0
= 16752 16695
spec 16697 0 3839
= 16752 1
+ 51 51
= 1 16695
= 16695 1
= 1 16756
= 16756 1
+ 51 0
s 16761
= 16762 193
add0 51
law 16764
refl 16762
law 16766
subst 16763 16761 51 16765 16767
addS 51 0
law 16769
subst 16760 16762 250 16768 16770
refl 16756
law 16772
subst 16759 16756 250 16771 16773
= 16695 193
spec 56 51 3839
refl 16695
law 16777
subst 16775 16694 51 16776 16778
subst 16758 250 16756 16774 16779
subst 16757 16695 16756 16780 16778
+ 16756 0
add0 16756
law 16783
= 16752 14518
refl 16752
law 16786
subst 16785 250 16756 16774 16787
subst 16755 16782 16756 16784 16788
subst 16755 16756 16695 16781 16789
mp 16753 16754 16790
intro 16791
mp 16699 3839 16792
* 0 16695
+ 16794 51
= 51 16795
spec 16703 0 3839
= 1 16795
= 16795 1
+ 0 51
spec 3 51 3839
= 16795 6351
= 16794 1
* 0 16756
spec 49 16756 3839
= 16794 48
refl 16794
law 16807
subst 16806 16695 16756 16780 16808
subst 16803 16804 0 16805 16809
refl 16795
law 16811
subst 16802 16794 0 16810 16812
subst 16799 16800 51 16801 16813
subst 16798 16795 51 16814 16812
mp 16796 16797 16815
intro 16816
mp 16705 16793 16817
intro 16818
mp 16708 3839 16819
= 169 17
imp 16821 89
all 16822
imp 16823 89
spec 181 5 3839
imp 97 13379
imp 14625 16826
spec 13388 0 13389
spec 16827 5 16828
mp 454 16829 3839
spec 97 5 3839
mp 14542 16830 16831
mp 16824 16825 16832
intro 16833
dne 16834
intro 16835
intro 16836
gen 16837
gen 16838
mp 16744 3839 16839
mp 16708 16840 16819
intro 16841
mp 16747 16820 16842
intro 16843
mp 16750 16751 16844
intro 16845
mp 16692 16693 16846
intro 16847
gen 16848
mp 2083 16650 16849
intro 16850
= 14683 17
imp 16852 89
all 16853
imp 16854 89
imp 16855 191
= 25 387
imp 16857 89
all 16858
imp 16859 89
= 1043 390
imp 14717 1745
imp 16862 89
imp 16863 89
imp 16861 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16860 16878
imp 16879 89
imp 16856 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
all 16885
imp 2051 16886
all 16887
imp 479 191
= 25 0
imp 16890 89
all 16891
imp 16892 89
= 1043 0
imp 14388 1745
imp 16895 89
imp 16896 89
imp 16894 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16893 16911
imp 16912 89
imp 16889 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
all 16918
ind 2051
spec 16916 0 3839
spec 14440 1 14441
= 0 1
imp 16923 89
imp 16924 483
imp 97 16925
spec 210 0 3839
spec 16926 1 16927
spec 97 1 3839
mp 97 16928 16929
refl 0
law 16931
subst 191 0 1 3839 16932
mp 191 3839 16933
intro 16934
mp 16924 16930 16935
mp 483 16922 16936
mp 14439 16921 16937
intro 16938
mp 16918 3839 16939
intro 16940
imp 483 1241
imp 14388 1890
imp 16943 89
imp 16944 89
imp 14418 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 14417 16959
imp 16960 89
imp 16942 16961
imp 16962 89
spec 16916 51 3839
subst 7533 1 0 3839 10002
spec 1322 0 3839
subst 16963 0 1 16965 16966
mp 16963 16964 16967
intro 16968
mp 16918 3839 16969
intro 16970
mp 192 16941 16971
intro 16972
dne 16973
gen 16974
mp 16919 16920 16975
spec 198 1 3839
mp 192 16977 3839
= 1983 112
imp 16979 89
all 16980
imp 16981 89
imp 16982 191
= 113 349
imp 16984 89
all 16985
imp 16986 89
= 1781 352
imp 2017 1858
imp 16989 89
imp 16990 89
imp 16988 16991
imp 16992 89
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 16987 17005
imp 17006 89
imp 16983 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 3551 89
all 17013
= 311 17
imp 17015 89
all 17016
imp 17017 89
imp 17018 191
= 25 248
imp 17020 89
all 17021
imp 17022 89
= 1043 312
imp 1513 1745
imp 17025 89
imp 17026 89
imp 17024 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 17023 17041
imp 17042 89
imp 17019 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
spec 17048 1 3839
= 1654 127
imp 17050 89
all 17051
imp 17052 89
imp 17053 191
= 128 310
imp 17055 89
all 17056
imp 17057 89
= 1477 313
imp 1695 14179
imp 17060 89
imp 17061 89
imp 17059 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 17058 17076
imp 17077 89
imp 17054 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
= 311 387
imp 17084 89
all 17085
imp 17086 89
imp 17087 191
= 388 248
imp 17089 89
all 17090
imp 17091 89
= 1922 312
imp 1513 1961
imp 17094 89
imp 17095 89
imp 17093 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
imp 17092 17110
imp 17111 89
imp 17088 17112
imp 17113 89
imp 17114 89
all 17115
= 10014 17
imp 17117 89
all 17118
imp 17119 89
imp 17120 191
= 25 389
imp 17122 89
all 17123
imp 17124 89
= 1043 341
imp 14836 1745
imp 17127 89
imp 17128 89
imp 17126 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17125 17143
imp 17144 89
imp 17121 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
spec 17150 6 3839
+ 12827 1
= 17152 248
imp 17153 89
all 17154
imp 17155 89
imp 17156 191
= 2190 390
imp 17158 89
all 17159
imp 17160 89
= 2195 1053
= 169 2425
imp 17163 89
all 17164
imp 17165 89
imp 17166 306
all 17167
all 17168
s 1167
* 17170 5
s 17171
= 311 17172
imp 17173 89
all 17174
imp 17175 89
* 1 17172
+ 17177 248
= 17 17178
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
imp 17176 17183
imp 17184 89
imp 17185 89
imp 17169 17186
imp 17187 89
imp 17188 89
imp 266 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 2260
imp 17198 89
imp 17199 89
imp 17162 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17161 17214
imp 17215 89
imp 17157 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
imp 17053 216
imp 1548 1702
imp 17223 89
imp 17224 89
imp 1695 17225
imp 17226 89
imp 17227 89
imp 17059 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
all 17240
imp 17241 89
imp 17058 17242
imp 17243 89
imp 17222 17244
imp 17245 89
spec 17219 8 3839
= 17152 5
imp 17248 89
all 17249
imp 17250 89
= 18 0
imp 17251 17252
= 8 390
imp 17254 89
all 17255
imp 17256 89
= 247 1053
* 59 4579
= 17259 17
imp 17260 89
imp 417 17261
imp 17262 89
imp 17263 89
imp 379 17264
imp 17265 89
imp 17266 89
imp 17197 17267
imp 17268 89
imp 17269 89
imp 17258 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 17257 17284
imp 17285 89
imp 17253 17286
imp 17287 89
subst 10006 112 168 3839 10288
= 10014 349
imp 17290 89
all 17291
imp 17292 89
imp 17293 191
= 350 389
imp 17295 89
all 17296
imp 17297 89
= 1588 341
imp 14836 1631
imp 17300 89
imp 17301 89
imp 17299 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17298 17316
imp 17317 89
imp 17294 17318
imp 17319 89
= 17152 349
imp 17321 89
all 17322
imp 17323 89
imp 17324 16890
= 350 390
imp 17326 89
all 17327
imp 17328 89
= 1588 1053
+ 389 127
* 59 17331
= 17332 17
imp 17333 89
imp 417 17334
imp 17335 89
imp 17336 89
imp 1624 17337
imp 17338 89
imp 17339 89
imp 17197 17340
imp 17341 89
imp 17342 89
imp 17330 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 17329 17357
imp 17358 89
imp 17325 17359
imp 17360 89
imp 17320 17361
imp 14860 17362
imp 14864 1471
imp 2257 1554
imp 17365 89
imp 17366 89
imp 1157 17367
imp 17368 89
imp 17369 89
imp 14870 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 14869 17384
imp 17385 89
imp 17364 17386
imp 17387 89
= 1107 310
imp 17389 89
all 17390
imp 17391 89
imp 17392 191
= 311 351
imp 17394 89
all 17395
imp 17396 89
+ 313 112
= 17398 267
= 350 1670
imp 17400 89
all 17401
imp 17402 89
+ 1675 127
= 17 17404
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
imp 17403 17409
imp 17410 89
imp 17411 89
imp 1667 17412
imp 17413 89
imp 17414 89
imp 266 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
all 17421
imp 17422 89
imp 17423 1628
imp 17424 89
imp 17425 89
imp 1157 17426
imp 17427 89
imp 17428 89
imp 17399 17429
imp 17430 89
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17397 17443
imp 17444 89
imp 17393 17445
imp 17446 89
+ 12972 1
= 17448 310
imp 17449 89
all 17450
imp 17451 89
imp 17452 216
= 311 352
imp 17454 89
all 17455
imp 17456 89
= 17398 1521
= 169 2371
imp 17459 89
all 17460
imp 17461 89
imp 17462 306
all 17463
all 17464
s 1130
* 17466 5
s 17467
= 311 17468
imp 17469 89
all 17470
imp 17471 89
* 1 17468
+ 17473 248
= 17 17474
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 17472 17479
imp 17480 89
imp 17481 89
imp 17465 17482
imp 17483 89
imp 17484 89
imp 266 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17423 1702
imp 17494 89
imp 17495 89
imp 17493 17496
imp 17497 89
imp 17498 89
imp 17458 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17457 17513
imp 17514 89
imp 17453 17515
imp 17516 89
imp 17447 17517
imp 17388 17518
all 17519
= 3016 112
imp 17521 89
all 17522
imp 17523 89
imp 17524 1471
= 113 312
imp 17526 89
all 17527
imp 17528 89
= 1781 1045
imp 3050 1833
imp 17531 89
imp 17532 89
imp 17530 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
imp 17529 17547
imp 17548 89
imp 17525 17549
imp 17550 89
= 3016 387
imp 17552 89
all 17553
imp 17554 89
imp 17555 191
= 1922 1045
imp 3050 1961
imp 17558 89
imp 17559 89
imp 17557 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 13375 17574
imp 17575 89
imp 17556 17576
imp 17577 89
+ 14464 1
= 17579 387
imp 17580 89
all 17581
imp 17582 89
imp 17583 216
= 1922 1486
= 169 2206
imp 17586 89
all 17587
imp 17588 89
imp 17589 306
all 17590
all 17591
s 2425
* 17593 5
s 17594
= 311 17595
imp 17596 89
all 17597
imp 17598 89
* 1 17595
+ 17600 248
= 17 17601
imp 17602 89
all 17603
imp 17604 89
imp 17605 89
imp 17599 17606
imp 17607 89
imp 17608 89
imp 17592 17609
imp 17610 89
imp 17611 89
imp 266 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
imp 17620 2020
imp 17621 89
imp 17622 89
imp 17585 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 13321 17637
imp 17638 89
imp 17584 17639
imp 17640 89
imp 17578 17641
imp 17551 17642
all 17643
all 17644
spec 2046 127 3839
spec 17645 17 17646
spec 17520 5 17647
spec 17363 1 17648
mp 14802 17649 3839
mp 17114 17650 3839
subst 17288 168 112 17289 17651
mp 17246 17247 17652
intro 17653
mp 17221 3839 17654
intro 17655
gen 17656
mp 17116 17151 17657
intro 17658
dne 17659
mp 17083 3839 17660
intro 17661
gen 17662
mp 17014 17049 17663
intro 17664
dne 17665
mp 17012 3839 17666
intro 17667
gen 17668
mp 196 16978 17669
intro 17670
dne 17671
mp 16885 3839 17672
intro 17673
= 14446 5
imp 17675 89
all 17676
imp 17677 89
imp 17678 1241
= 8 168
imp 17680 89
all 17681
imp 17682 89
= 247 310
imp 14491 1890
imp 17685 89
imp 17686 89
imp 17684 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
all 17699
imp 17700 89
imp 17683 17701
imp 17702 89
imp 17679 17703
imp 17704 89
spec 16883 51 3839
= 14683 5
imp 17707 89
all 17708
imp 17709 89
imp 17710 1241
= 8 387
imp 17712 89
all 17713
imp 17714 89
= 247 390
imp 14717 1890
imp 17717 89
imp 17718 89
imp 17716 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17715 17733
imp 17734 89
imp 17711 17735
imp 17736 89
spec 1322 6 3839
subst 17737 0 1 16965 17738
mp 17705 17706 17739
intro 17740
mp 16885 3839 17741
intro 17742
mp 192 17674 17743
intro 17744
dne 17745
gen 17746
intro 17747
gen 17748
mp 16888 16976 17749
mp 2052 16851 17750
intro 17751
imp 1775 89
imp 10010 89
= 17 112
imp 17755 89
imp 13669 89
imp 17757 13385
imp 863 17758
spec 210 17 3839
spec 17759 112 17760
= 311 5
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
= 8 248
imp 17767 89
all 17768
imp 17769 89
imp 17766 17770
spec 1326 112 3839
spec 17771 17 17772
mp 17753 17773 3839
mp 1780 17761 17774
subst 13078 17 112 3839 13086
mp 10010 3839 17776
intro 17777
mp 17756 17775 17778
imp 1658 17252
imp 1624 17264
imp 17781 89
imp 17782 89
imp 1695 17783
imp 17784 89
imp 17785 89
imp 1660 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 795 17800
imp 17801 89
imp 17780 17802
imp 17803 89
imp 1582 1471
imp 1624 1554
imp 17806 89
imp 17807 89
imp 1513 17808
imp 17809 89
imp 17810 89
imp 1589 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 1587 17825
imp 17826 89
imp 17805 17827
imp 17828 89
imp 1470 2487
imp 1513 14839
imp 17831 89
imp 17832 89
imp 1478 17833
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 1476 17847
imp 17848 89
imp 17830 17849
imp 17850 89
+ 349 5
= 17852 248
= 10014 248
imp 17854 89
all 17855
imp 17856 89
imp 17857 2377
= 2190 389
imp 17859 89
all 17860
imp 17861 89
= 2195 341
imp 14836 14873
imp 17864 89
imp 17865 89
imp 17863 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
imp 17862 17880
imp 17881 89
imp 17858 17882
imp 17883 89
= 10014 310
imp 17885 89
all 17886
imp 17887 89
imp 17888 191
= 311 389
imp 17890 89
all 17891
imp 17892 89
= 17398 341
imp 14836 17426
imp 17895 89
imp 17896 89
imp 17894 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17893 17911
imp 17912 89
imp 17889 17913
imp 17914 89
= 17152 310
imp 17916 89
all 17917
imp 17918 89
= 113 0
imp 17919 17920
= 311 390
imp 17922 89
all 17923
imp 17924 89
= 17398 1053
* 59 2359
= 17927 17
imp 17928 89
imp 417 17929
imp 17930 89
imp 17931 89
imp 17423 17932
imp 17933 89
imp 17934 89
imp 17197 17935
imp 17936 89
imp 17937 89
imp 17926 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 17925 17952
imp 17953 89
imp 17921 17954
imp 17955 89
imp 17915 17956
imp 17884 17957
imp 17853 17958
+ 310 17
= 17960 389
imp 1111 1471
imp 1194 1554
imp 17963 89
imp 17964 89
imp 1157 17965
imp 17966 89
imp 17967 89
imp 1120 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
all 17980
imp 17981 89
imp 1118 17982
imp 17983 89
imp 17962 17984
imp 17985 89
= 1107 390
imp 17987 89
all 17988
imp 17989 89
imp 17990 191
= 10014 351
imp 17992 89
all 17993
imp 17994 89
+ 1053 112
= 17996 267
= 350 17172
imp 17998 89
all 17999
imp 18000 89
+ 17177 127
= 17 18002
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
imp 18001 18007
imp 18008 89
imp 18009 89
imp 17169 18010
imp 18011 89
imp 18012 89
imp 266 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18021 1628
imp 18022 89
imp 18023 89
imp 1157 18024
imp 18025 89
imp 18026 89
imp 17997 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 17995 18041
imp 18042 89
imp 17991 18043
imp 18044 89
= 17448 390
imp 18046 89
all 18047
imp 18048 89
imp 18049 216
= 10014 352
imp 18051 89
all 18052
imp 18053 89
= 17996 1521
imp 18021 1702
imp 18056 89
imp 18057 89
imp 17493 18058
imp 18059 89
imp 18060 89
imp 18055 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 18054 18075
imp 18076 89
imp 18050 18077
imp 18078 89
imp 18045 18079
imp 17986 18080
imp 17961 18081
all 18082
+ 390 17
= 18084 351
imp 15336 1471
imp 15048 1554
imp 18087 89
imp 18088 89
imp 3050 18089
imp 18090 89
imp 18091 89
imp 15342 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
all 18104
imp 18105 89
imp 15341 18106
imp 18107 89
imp 18086 18108
imp 18109 89
= 3016 352
imp 18111 89
all 18112
imp 18113 89
imp 18114 191
= 1107 312
imp 18116 89
all 18117
imp 18118 89
+ 1521 112
= 18120 1045
= 350 17468
imp 18122 89
all 18123
imp 18124 89
+ 17473 127
= 17 18126
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
imp 18125 18131
imp 18132 89
imp 18133 89
imp 17465 18134
imp 18135 89
imp 18136 89
imp 266 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 1628
imp 18146 89
imp 18147 89
imp 3050 18148
imp 18149 89
imp 18150 89
imp 18121 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
all 18163
imp 18164 89
imp 18119 18165
imp 18166 89
imp 18115 18167
imp 18168 89
= 17579 352
imp 18170 89
all 18171
imp 18172 89
imp 18173 216
= 1107 313
imp 18175 89
all 18176
imp 18177 89
= 18120 1486
imp 18145 1702
imp 18180 89
imp 18181 89
imp 17620 18182
imp 18183 89
imp 18184 89
imp 18179 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
imp 18178 18199
imp 18200 89
imp 18174 18201
imp 18202 89
imp 18169 18203
imp 18110 18204
imp 18085 18205
all 18206
all 18207
= 1465 312
= 3811 127
imp 18210 89
all 18211
imp 18212 89
imp 18213 1471
= 128 341
imp 18215 89
all 18216
imp 18217 89
= 1477 1166
imp 15036 1557
imp 18220 89
imp 18221 89
imp 18219 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18218 18236
imp 18237 89
imp 18214 18238
imp 18239 89
= 3811 349
imp 18241 89
all 18242
imp 18243 89
imp 18244 191
= 350 341
imp 18246 89
all 18247
imp 18248 89
= 1588 1166
imp 15036 1631
imp 18251 89
imp 18252 89
imp 18250 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18249 18267
imp 18268 89
imp 18245 18269
imp 18270 89
+ 1931 1
= 18272 349
imp 18273 89
all 18274
imp 18275 89
imp 18276 216
= 350 1053
imp 18278 89
all 18279
imp 18280 89
= 1588 1167
= 169 3933
imp 18283 89
all 18284
imp 18285 89
imp 18286 306
all 18287
all 18288
* 7650 5
s 18290
= 311 18291
imp 18292 89
all 18293
imp 18294 89
* 1 18291
+ 18296 248
= 17 18297
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 18295 18302
imp 18303 89
imp 18304 89
imp 18289 18305
imp 18306 89
imp 18307 89
imp 266 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 18316 1705
imp 18317 89
imp 18318 89
imp 18282 18319
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 18281 18333
imp 18334 89
imp 18277 18335
imp 18336 89
imp 18271 18337
imp 18240 18338
imp 18209 18339
all 18340
all 18341
all 18342
spec 1733 127 3839
spec 18343 112 18344
spec 18208 1 18345
spec 18083 17 18346
spec 17959 5 18347
mp 1918 18348 3839
mp 17851 18349 3839
mp 17829 18350 3839
mp 17804 3839 18351
intro 18352
gen 18353
mp 1920 17779 18354
intro 18355
dne 18356
mp 2041 3839 18357
intro 18358
imp 1658 191
imp 1695 1631
imp 18361 89
imp 18362 89
imp 1660 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
all 18375
imp 18376 89
imp 795 18377
imp 18378 89
imp 18360 18379
imp 18380 89
= 1 18
= 13 51
= 388 112
imp 18384 89
all 18385
imp 18386 89
imp 18387 1241
= 113 112
imp 18389 89
all 18390
imp 18391 89
= 1781 389
imp 1830 1298
imp 18394 89
imp 18395 89
imp 1080 18396
imp 18397 89
imp 18398 89
imp 18393 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 18392 18413
imp 18414 89
imp 18388 18415
imp 18416 89
imp 18387 1471
imp 1080 1833
imp 18419 89
imp 18420 89
imp 18393 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
imp 18392 18435
imp 18436 89
imp 18418 18437
imp 18438 89
= 350 127
imp 18440 89
all 18441
imp 18442 89
imp 18443 2487
= 128 127
imp 18445 89
all 18446
imp 18447 89
= 1477 351
imp 1806 14839
imp 18450 89
imp 18451 89
imp 18449 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 18448 18466
imp 18467 89
imp 18444 18468
imp 18469 89
imp 18443 191
imp 1806 14179
imp 18472 89
imp 18473 89
imp 18449 18474
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18448 18488
imp 18489 89
imp 18471 18490
imp 18491 89
imp 18492 6319
imp 18470 18493
= 311 248
imp 18495 89
all 18496
imp 18497 89
imp 18498 1471
= 2190 248
imp 18500 89
all 18501
imp 18502 89
= 2195 312
imp 1513 17367
imp 18505 89
imp 18506 89
imp 18504 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
all 18516
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 18503 18521
imp 18522 89
imp 18499 18523
imp 18524 89
imp 18498 191
imp 1513 2260
imp 18527 89
imp 18528 89
imp 18504 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 18503 18543
imp 18544 89
imp 18526 18545
imp 18546 89
imp 18547 104
imp 18525 18548
all 18549
= 10014 112
imp 18551 89
all 18552
imp 18553 89
imp 18554 1471
= 113 389
imp 18556 89
all 18557
imp 18558 89
= 1781 341
imp 14836 1833
imp 18561 89
imp 18562 89
imp 18560 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 18559 18577
imp 18578 89
imp 18555 18579
imp 18580 89
imp 18554 191
imp 14836 1858
imp 18583 89
imp 18584 89
imp 18560 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 18559 18599
imp 18600 89
imp 18582 18601
imp 18602 89
imp 18603 104
imp 18581 18604
all 18605
all 18606
spec 1884 17 3839
spec 18607 17 18608
spec 18550 5 18609
spec 18494 51 18610
= 7 127
imp 18612 89
all 18613
imp 18614 89
imp 18615 2487
= 1477 127
imp 1268 14839
imp 18618 89
imp 18619 89
imp 18617 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
imp 863 18634
imp 18635 89
imp 18616 18636
imp 18637 89
subst 18638 112 17 3839 3839
mp 18439 18611 18639
spec 1911 17 3839
mp 18417 18640 18641
subst 16345 5 51 18642 16347
imp 1652 191
imp 1582 18644
imp 17147 191
imp 17120 18646
all 18647
spec 1770 112 3839
spec 18648 168 18649
spec 18645 1 18650
= 7 349
imp 18652 89
all 18653
imp 18654 89
subst 10006 112 17 3839 10288
spec 92 168 3839
subst 18655 17 112 18656 18657
mp 1916 18651 18658
mp 1982 18659 3839
subst 7533 1 0 18660 10002
subst 14355 0 1 18661 16765
subst 18383 51 5 18643 18662
refl 8
law 18664
subst 18382 8 51 18663 18665
imp 18655 1241
= 1588 127
imp 1624 1298
imp 18669 89
imp 18670 89
imp 1268 18671
imp 18672 89
imp 18673 89
imp 18668 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
all 18686
imp 18687 89
imp 13385 18688
imp 18689 89
imp 18667 18690
imp 18691 89
= 387 193
refl 168
law 18694
subst 18693 17 112 18656 18695
spec 1911 168 3839
subst 18692 168 387 18696 18697
subst 18381 51 8 18666 18698
mp 2041 3839 18699
intro 18700
mp 17754 18359 18701
intro 18702
dne 18703
mp 2041 3839 18704
intro 18705
= 13 0
imp 1470 191
imp 1513 14179
imp 18709 89
imp 18710 89
imp 1478 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 1476 18725
imp 18726 89
imp 18708 18727
imp 18728 89
imp 18729 191
imp 1470 18730
spec 18648 17 18649
spec 18731 5 18732
mp 1775 18733 3839
mp 1854 18734 3839
subst 16345 5 0 18735 16347
= 2 0
= 113 387
imp 18738 89
all 18739
imp 18740 89
imp 863 17765
imp 1470 18742
= 10014 5
imp 18744 89
all 18745
imp 18746 89
imp 108 18747
imp 17120 18748
all 18749
spec 125 387 3839
spec 18750 17 18751
spec 18743 168 18752
mp 1775 18753 3839
spec 102 17 3839
mp 18741 18754 18755
mp 1916 18651 18756
mp 1982 18757 3839
subst 7533 1 0 18758 10002
add0 0
law 18760
subst 18737 0 1 18759 18761
subst 18707 0 5 18736 18762
subst 18382 8 0 18763 18665
= 1654 5
imp 18765 89
all 18766
imp 18767 89
imp 18768 245
= 8 310
imp 18770 89
all 18771
imp 18772 89
= 247 313
imp 1695 426
imp 18775 89
imp 18776 89
imp 18774 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 18773 18791
imp 18792 89
imp 18769 18793
imp 18794 89
imp 18768 18795
spec 449 387 3839
spec 18796 168 18797
= 1654 6
imp 18799 89
all 18800
imp 18801 89
imp 17765 18802
spec 175 387 3839
spec 18803 17 18804
mp 1775 18805 3839
mp 1987 18798 18806
subst 18381 0 8 18764 18807
mp 2041 3839 18808
intro 18809
mp 17753 18706 18810
intro 18811
dne 18812
intro 18813
intro 18814
gen 18815
gen 18816
gen 18817
gen 18818
mp 2047 17752 18819
intro 18820
spec 1041 1 3839
imp 16824 1241
= 25 17
imp 18824 89
all 18825
imp 18826 89
= 1043 248
imp 1104 1298
imp 18829 89
imp 18830 89
imp 340 18831
imp 18832 89
imp 18833 89
imp 18828 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 18827 18848
imp 18849 89
imp 18823 18850
imp 18851 89
* 52 51
= 18853 1
= 14520 5
+ 17 0
= 18856 17
= 1293 5
imp 18858 18417
imp 1351 18859
imp 1447 18860
imp 1447 18861
imp 18857 18862
+ 112 0
= 18864 112
= 311 392
imp 18866 89
all 18867
imp 18868 89
+ 397 248
= 17 18870
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
imp 18869 18875
imp 18876 89
imp 18877 89
imp 386 18878
imp 18879 89
imp 18880 89
imp 266 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
all 18887
imp 18888 89
= 350 392
imp 18890 89
all 18891
imp 18892 89
+ 397 127
= 17 18894
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
imp 18893 18899
imp 18900 89
imp 18901 89
imp 386 18902
imp 18903 89
imp 18904 89
imp 266 18905
imp 18906 89
imp 18907 89
all 18908
imp 18909 89
imp 18910 89
all 18911
imp 18912 89
imp 18443 1241
imp 1548 1298
imp 18915 89
imp 18916 89
imp 1806 18917
imp 18918 89
imp 18919 89
imp 18449 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18448 18934
imp 18935 89
imp 18914 18936
imp 18937 89
imp 1294 18938
imp 1351 18939
imp 18913 18940
imp 18889 18941
imp 18865 18942
all 18943
+ 127 0
= 18945 127
imp 18498 1241
imp 2257 1298
imp 18948 89
imp 18949 89
imp 1513 18950
imp 18951 89
imp 18952 89
imp 18504 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18503 18967
imp 18968 89
imp 18947 18969
imp 18970 89
imp 1294 18971
imp 1351 18972
imp 379 18973
imp 1268 18974
imp 18946 18975
all 18976
all 18977
= 10014 389
imp 18979 89
all 18980
imp 18981 89
imp 18982 1241
= 1114 389
imp 18984 89
all 18985
imp 18986 89
= 1119 341
imp 1194 1298
imp 18989 89
imp 18990 89
imp 14836 18991
imp 18992 89
imp 18993 89
imp 18988 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 18987 19008
imp 19009 89
imp 18983 19010
imp 19011 89
imp 1294 19012
imp 417 19013
imp 1104 19014
imp 340 19015
imp 18828 19016
all 19017
all 19018
all 19019
= 1107 351
imp 19021 89
all 19022
imp 19023 89
imp 19024 1112
= 3804 351
imp 19026 89
all 19027
imp 19028 89
= 15008 267
imp 1157 15345
imp 19031 89
imp 19032 89
imp 19030 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
imp 19029 19047
imp 19048 89
imp 19025 19049
imp 19050 89
imp 1106 19051
imp 417 19052
imp 1830 19053
imp 1080 19054
imp 18393 19055
all 19056
all 19057
all 19058
all 19059
imp 1106 14958
imp 417 19061
imp 1104 19062
imp 1806 19063
imp 3530 19064
all 19065
all 19066
all 19067
all 19068
all 19069
spec 1235 5 3839
spec 19070 5 19071
spec 19060 51 19072
spec 19020 0 19073
spec 18978 1 19074
spec 18944 1 19075
spec 18863 51 19076
add0 5
law 19078
mp 18855 19077 19079
mp 997 19080 3839
mp 997 19081 3839
mp 469 19082 3839
* 5 51
* 19084 51
= 19085 1
spec 53 1 3839
= 19085 52
refl 18853
law 19089
subst 19088 52 1 19087 19090
subst 19086 52 1 19087 19091
mp 18854 19083 19092
mp 18852 3839 19093
intro 19094
gen 19095
mp 1040 18822 19096
intro 19097
dne 19098
gen 19099
mp 1912 18821 19100
intro 19101
imp 15378 89
all 19103
spec 1041 127 3839
= 127 112
imp 417 89
all 19107
spec 1041 17 3839
= 248 127
= 69 193
imp 19111 89
all 19112
= 59 0
imp 19114 89
spec 198 59 3839
= 0 59
imp 483 16924
spec 189 0 3839
spec 19118 59 19119
= 470 148
imp 19121 89
all 19122
imp 19123 89
imp 483 19124
imp 726 19125
spec 490 5 3839
spec 19126 1 19127
imp 15001 483
spec 1736 389 3839
spec 19129 5 19130
mp 1830 19131 3839
mp 479 19128 19132
imp 14768 483
spec 1736 112 3839
spec 19134 1 19135
mp 417 19136 3839
mp 483 19133 19137
mp 487 19120 19138
= 1 69
refl 59
law 19141
subst 19140 59 0 3839 19142
mp 19117 19139 19143
intro 19144
mp 19115 19116 19145
= 389 248
* 389 193
* 248 193
= 19148 19149
* 351 193
= 19151 19148
= 351 389
imp 19152 19153
* 312 193
= 19155 221
imp 19156 6357
all 19157
spec 229 389 3839
spec 19158 248 19159
spec 19154 1 19160
* 351 1
= 19162 12379
* 351 586
= 19164 1
* 69 389
* 248 69
* 586 351
= 19168 1
* 69 248
* 586 389
= 19171 1
* 5 12406
* 389 586
= 1 19174
= 19174 1
* 248 15306
* 17 112
* 389 19178
= 19179 1
* 5 12444
* 17 12446
= 19182 70
refl 19181
law 19184
subst 19183 12444 12406 12449 19185
* 2053 17
* 13076 1
* 17 12379
= 19188 19189
* 148 1
* 112 59
= 19191 19192
all 19193
spec 86 5 3839
spec 19194 248 19195
spec 19190 17 19196
* 248 5
* 19198 17
* 389 17
* 19200 112
= 19201 3775
spec 12392 5 12393
refl 19199
law 19204
subst 19202 19198 2053 19203 19205
= 1 19201
* 19200 1
* 389 70
= 19208 19209
* 351 5
* 19211 1
* 351 59
= 19212 19213
all 19214
spec 86 248 3839
spec 19215 5 19216
spec 19210 17 19217
subst 19207 19199 19177 19218 19205
subst 19180 19199 19187 19206 19219
subst 19180 19187 19181 19197 19220
subst 19180 19181 19173 19186 19221
= 19174 12379
= 492 3775
spec 66 17 3839
spec 19224 5 19225
refl 19167
law 19227
subst 19223 69 15306 19226 19228
subst 19176 19177 19173 19222 19229
subst 19175 19167 19173 19230 19228
* 15306 248
* 19178 1
* 17 492
= 19233 19234
spec 19194 17 19195
spec 19235 248 19236
= 19171 12391
refl 19170
law 19239
subst 19238 69 15306 19226 19240
subst 19172 19232 19173 19237 19241
subst 19172 19173 19167 19231 19242
= 1 19171
= 10014 1488
imp 19245 89
all 19246
imp 19247 89
+ 1493 389
= 17 19249
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 19248 19254
imp 19255 89
imp 19256 89
imp 1485 19257
imp 19258 89
imp 19259 89
imp 266 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
= 2359 312
+ 312 248
= 19270 341
= 1107 1169
imp 19272 89
all 19273
imp 19274 89
+ 1174 351
= 17 19276
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
imp 19275 19281
imp 19282 89
imp 19283 89
imp 1165 19284
imp 19285 89
imp 19286 89
imp 266 19287
imp 19288 89
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
* 492 389
= 19296 127
imp 15378 19297
imp 19268 19298
imp 19295 19299
imp 19271 19300
imp 15460 19301
+ 341 389
= 19303 267
= 3016 1132
imp 19305 89
all 19306
imp 19307 89
+ 1137 312
= 17 19309
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
imp 19308 19314
imp 19315 89
imp 19316 89
imp 1128 19317
imp 19318 89
imp 19319 89
imp 266 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
= 2453 248
imp 14935 19329
imp 1194 19330
imp 19328 19331
imp 19304 19332
imp 15502 19333
all 19334
imp 15514 8159
imp 15545 8205
imp 19337 89
imp 19338 89
imp 3444 19339
imp 19340 89
imp 19341 89
imp 15521 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 15519 19356
imp 19357 89
imp 19336 19358
imp 19359 89
+ 267 351
= 19361 1045
imp 15001 1196
imp 15048 19363
imp 3050 19364
imp 19362 19365
imp 19360 19366
all 19367
all 19368
= 4398 1166
imp 19370 89
all 19371
imp 19372 89
= 341 0
imp 19373 19374
= 12243 1129
imp 19376 89
all 19377
imp 19378 89
+ 1121 112
= 19380 2205
imp 3420 3293
imp 19382 89
imp 19383 89
imp 266 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
* 59 1129
= 19393 17
imp 19394 89
imp 417 19395
imp 19396 89
imp 19397 89
imp 19392 19398
imp 19399 89
imp 19400 89
imp 4432 19401
imp 19402 89
imp 19403 89
imp 19381 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19379 19418
imp 19419 89
imp 19375 19420
imp 19421 89
imp 417 7695
imp 2452 19423
imp 15036 19424
imp 15395 19425
imp 19422 19426
all 19427
all 19428
all 19429
= 7534 1129
imp 19431 89
all 19432
imp 19433 89
imp 19434 1112
= 2489 1158
imp 19436 89
all 19437
imp 19438 89
= 2494 2562
imp 2531 1200
imp 19441 89
imp 19442 89
imp 7568 19443
imp 19444 89
imp 19445 89
imp 19440 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 19439 19460
imp 19461 89
imp 19435 19462
imp 19463 89
imp 15154 1453
imp 2233 19465
imp 15436 19466
imp 19464 19467
all 19468
all 19469
all 19470
all 19471
= 2372 389
imp 19473 89
all 19474
imp 19475 89
imp 19476 1112
= 1114 1121
imp 19478 89
all 19479
imp 19480 89
= 1119 2197
imp 2417 1203
imp 19483 89
imp 19484 89
imp 19482 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 19481 19499
imp 19500 89
imp 19477 19501
imp 19502 89
= 1043 1158
imp 4133 1454
imp 19504 19505
imp 19503 19506
all 19507
all 19508
all 19509
all 19510
all 19511
spec 1463 312 3839
spec 19512 351 19513
spec 19472 248 19514
spec 19430 127 19515
spec 19369 112 19516
spec 19335 17 19517
spec 19302 5 19518
mp 15419 19519 3839
mp 19269 19520 3839
mp 19268 19521 3839
mp 1806 19522 3839
mp 379 19523 3839
subst 19244 19170 112 19524 19240
subst 10117 19170 19167 19243 19525
imp 15389 7729
imp 15036 15104
imp 19528 89
imp 19529 89
imp 15395 19530
imp 19531 89
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 15394 19544
imp 19545 89
imp 19527 19546
imp 19547 89
imp 15430 6337
imp 2233 15157
imp 19550 89
imp 19551 89
imp 15436 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
imp 15435 19566
imp 19567 89
imp 19549 19568
imp 19569 89
* 492 351
= 19571 127
imp 15378 19572
imp 19268 19573
imp 19295 19574
imp 19271 19575
imp 19570 19576
imp 15472 8159
imp 15209 8205
imp 19579 89
imp 19580 89
imp 4133 19581
imp 19582 89
imp 19583 89
imp 15478 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 15477 19598
imp 19599 89
imp 19578 19600
imp 19601 89
= 1195 248
imp 14935 19603
imp 1194 19604
imp 19328 19605
imp 19304 19606
imp 19602 19607
all 19608
imp 15514 19374
imp 15545 19398
imp 19611 89
imp 19612 89
imp 3444 19613
imp 19614 89
imp 19615 89
imp 15521 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 15519 19630
imp 19631 89
imp 19610 19632
imp 19633 89
imp 15001 7695
imp 15048 19635
imp 3050 19636
imp 19362 19637
imp 19634 19638
all 19639
all 19640
= 267 0
imp 19373 19642
* 59 1158
= 19644 17
imp 19645 89
imp 417 19646
imp 19647 89
imp 19648 89
imp 19392 19649
imp 19650 89
imp 19651 89
imp 4432 19652
imp 19653 89
imp 19654 89
imp 19381 19655
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 19379 19669
imp 19670 89
imp 19643 19671
imp 19672 89
imp 417 7768
imp 2452 19674
imp 15036 19675
imp 15395 19676
imp 19673 19677
all 19678
all 19679
all 19680
spec 19472 389 19514
spec 19681 127 19682
spec 19641 112 19683
spec 19609 17 19684
spec 19577 5 19685
mp 19548 19686 3839
mp 19269 19687 3839
mp 19268 19688 3839
mp 1806 19689 3839
mp 379 19690 3839
subst 19169 112 19167 19526 19691
* 5 13076
= 1 19168
* 15306 389
spec 19235 389 19236
= 19168 13062
refl 19166
law 19698
subst 19697 69 15306 19226 19699
subst 19169 19695 19693 19696 19700
subst 19694 19166 19693 19701 19699
* 389 15306
* 351 19178
= 19704 1
* 5 19200
* 351 112
* 17 19707
= 19708 70
= 19162 13062
spec 66 389 3839
spec 19710 17 19711
refl 19706
law 19713
subst 19709 19200 13076 19712 19714
* 3701 17
* 17 351
* 19717 1
* 17 19162
= 19718 19719
spec 19194 389 19195
spec 19720 17 19721
* 12382 17
* 351 17
* 19724 112
= 19725 3775
spec 19710 5 19711
refl 19723
law 19728
subst 19726 12382 3701 19727 19729
= 1 19725
* 19724 1
* 351 70
= 19732 19733
* 312 5
* 19735 1
* 312 59
= 19736 19737
all 19738
spec 86 389 3839
spec 19739 5 19740
spec 19734 17 19741
subst 19731 19723 19703 19742 19729
subst 19705 19723 19716 19730 19743
subst 19705 19716 19706 19722 19744
subst 19705 19706 19693 19715 19745
= 19164 19162
* 389 69
refl 19748
law 19749
subst 19747 69 15306 19226 19750
subst 19165 19703 19693 19746 19751
subst 19165 19693 19166 19702 19752
subst 19165 19166 19167 19692 19753
subst 19163 69 193 3839 19754
mp 19150 19161 19755
mp 19147 3839 19756
intro 19757
gen 19758
mp 19113 19146 19759
intro 19760
dne 19761
mp 19110 3839 19762
intro 19763
gen 19764
mp 19108 19109 19765
intro 19766
dne 19767
mp 19106 3839 19768
intro 19769
gen 19770
mp 19104 19105 19771
intro 19772
dne 19773
mp 10010 3839 19774
intro 19775
gen 19776
mp 19104 19105 19777
intro 19778
dne 19779
mp 37 3839 19780
intro 19781
gen 19782
mp 1779 17774 19783
intro 19784
dne 19785
mp 104 3839 19786
intro 19787
spec 18731 1 18732
mp 1775 19789 3839
mp 1879 19790 3839
subst 7533 1 0 19791 10002
subst 6319 0 1 19792 18735
mp 104 3839 19793
intro 19794
mp 17753 19788 19795
intro 19796
dne 19797
intro 19798
intro 19799
gen 19800
gen 19801
gen 19802
gen 19803
mp 1885 19102 19804
intro 19805
mp 1742 3839 3839
intro 19807
intro 19808
mp 1765 3839 19809
intro 19810
dne 19811
mp 1741 19812 3839
intro 19813
intro 19814
gen 19815
gen 19816
gen 19817
mp 1771 19806 19818
intro 19819
imp 1378 483
all 19821
imp 1736 19822
all 19823
imp 1351 483
all 19825
ind 1736
spec 1353 1 3839
mp 1351 19828 3839
subst 7533 1 51 19829 10002
spec 474 0 3839
subst 483 51 1 19830 19831
intro 19832
gen 19833
mp 19826 19827 19834
imp 12665 306
all 19836
all 19837
imp 19838 12708
imp 19839 89
imp 19840 89
imp 266 19841
imp 19842 89
imp 19843 89
all 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
= 5 541
imp 19850 89
imp 417 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
imp 19849 19856
spec 1422 5 3839
spec 19857 1 19858
mp 1378 19859 3839
subst 16345 5 1413 3839 16347
= 470 349
imp 19862 89
all 19863
imp 19864 89
= 470 796
imp 19866 89
all 19867
imp 19868 89
imp 483 19869
imp 19865 19870
spec 490 168 3839
spec 19871 1 19872
spec 474 17 3839
mp 14692 19873 19874
imp 417 483
spec 19876 1 3839
mp 1412 19877 3839
mp 483 19875 19878
subst 483 1413 5 19861 19879
intro 19880
mp 1414 3839 3839
intro 19882
intro 19883
mp 1416 3839 19884
intro 19885
dne 19886
mp 1414 19881 19887
intro 19888
mp 1412 3839 3839
intro 19890
intro 19891
mp 1416 3839 19892
intro 19893
dne 19894
mp 1412 19889 19895
intro 19896
mp 1417 19897 3839
mp 479 3839 19898
intro 19899
gen 19900
mp 1419 19860 19901
intro 19902
dne 19903
intro 19904
gen 19905
intro 19906
gen 19907
mp 19824 19835 19908
mp 1737 19820 19909
intro 19910
imp 17919 17252
imp 17423 17264
imp 19913 89
imp 19914 89
imp 17197 19915
imp 19916 89
imp 19917 89
imp 17926 19918
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
imp 17925 19932
imp 19933 89
imp 19912 19934
imp 19935 89
= 2702 0
imp 18049 19937
* 59 5685
= 19939 17
imp 19940 89
imp 417 19941
imp 19942 89
imp 19943 89
imp 18021 19944
imp 19945 89
imp 19946 89
imp 17493 19947
imp 19948 89
imp 19949 89
imp 18055 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
all 19962
imp 19963 89
imp 18054 19964
imp 19965 89
imp 19938 19966
imp 19967 89
imp 18173 14418
* 59 6314
= 19970 17
imp 19971 89
imp 417 19972
imp 19973 89
imp 19974 89
imp 18145 19975
imp 19976 89
imp 19977 89
imp 17620 19978
imp 19979 89
imp 19980 89
imp 18179 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 18178 19995
imp 19996 89
imp 19969 19997
imp 19998 89
* 310 1
* 391 20000
* 20001 247
* 352 17
= 20002 20003
+ 16365 1
= 20005 14466
imp 20006 89
all 20007
imp 20008 89
+ 14471 16364
= 17 20010
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
imp 20009 20015
imp 20016 89
imp 20017 89
imp 14463 20018
imp 20019 89
imp 20020 89
imp 266 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
+ 16392 1
= 20030 1933
imp 20031 89
all 20032
imp 20033 89
+ 1938 16391
= 17 20035
imp 20036 89
all 20037
imp 20038 89
imp 20039 89
imp 20034 20040
imp 20041 89
imp 20042 89
imp 1930 20043
imp 20044 89
imp 20045 89
imp 266 20046
imp 20047 89
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
all 20052
imp 20053 89
+ 16422 1
= 20055 1599
imp 20056 89
all 20057
imp 20058 89
+ 1604 16421
= 17 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20059 20065
imp 20066 89
imp 20067 89
imp 1596 20068
imp 20069 89
imp 20070 89
imp 266 20071
imp 20072 89
imp 20073 89
all 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
+ 390 310
= 20080 352
+ 352 390
= 20082 313
* 1486 389
s 20084
+ 20085 1
= 20086 1670
imp 20087 89
all 20088
imp 20089 89
+ 1675 20084
= 17 20091
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
imp 20090 20096
imp 20097 89
imp 20098 89
imp 1667 20099
imp 20100 89
imp 20101 89
imp 266 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
= 388 1933
imp 20111 89
all 20112
imp 20113 89
+ 1938 112
= 17 20115
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
imp 20114 20120
imp 20121 89
imp 20122 89
imp 1930 20123
imp 20124 89
imp 20125 89
imp 266 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
all 20132
imp 20133 89
* 20003 1
* 20135 1696
= 20136 16364
= 18272 313
imp 20138 89
all 20139
imp 20140 89
= 1696 0
imp 20141 20142
= 3016 1053
imp 20144 89
all 20145
imp 20146 89
+ 1486 112
= 20148 1167
= 350 17595
imp 20150 89
all 20151
imp 20152 89
+ 17600 127
= 17 20154
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
imp 20153 20159
imp 20160 89
imp 20161 89
imp 17592 20162
imp 20163 89
imp 20164 89
imp 266 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
all 20171
imp 20172 89
* 59 11627
= 20174 17
imp 20175 89
imp 417 20176
imp 20177 89
imp 20178 89
imp 20173 20179
imp 20180 89
imp 20181 89
imp 18316 20182
imp 20183 89
imp 20184 89
imp 20149 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
imp 20147 20199
imp 20200 89
imp 20143 20201
imp 20202 89
imp 20137 20203
imp 20134 20204
imp 20079 20205
imp 20110 20206
imp 20083 20207
+ 313 352
= 20209 1053
* 1167 351
s 20211
+ 20212 1
= 20213 17172
imp 20214 89
all 20215
imp 20216 89
+ 17177 20211
= 17 20218
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
imp 20217 20223
imp 20224 89
imp 20225 89
imp 17169 20226
imp 20227 89
imp 20228 89
imp 266 20229
imp 20230 89
imp 20231 89
all 20232
imp 20233 89
imp 20234 89
all 20235
imp 20236 89
= 388 1599
imp 20238 89
all 20239
imp 20240 89
+ 1604 112
= 17 20242
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
imp 20241 20247
imp 20248 89
imp 20249 89
imp 1596 20250
imp 20251 89
imp 20252 89
imp 266 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
= 17259 16391
= 3843 1053
imp 20263 89
all 20264
imp 20265 89
= 4579 0
imp 20266 20267
= 3811 1521
imp 20269 89
all 20270
imp 20271 89
+ 1167 112
= 20273 1130
= 350 18291
imp 20275 89
all 20276
imp 20277 89
+ 18296 127
= 17 20279
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
imp 20278 20284
imp 20285 89
imp 20286 89
imp 18289 20287
imp 20288 89
imp 20289 89
imp 266 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
all 20296
imp 20297 89
+ 267 341
* 59 20299
= 20300 17
imp 20301 89
imp 417 20302
imp 20303 89
imp 20304 89
imp 20298 20305
imp 20306 89
imp 20307 89
imp 3888 20308
imp 20309 89
imp 20310 89
imp 20274 20311
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20272 20325
imp 20326 89
imp 20268 20327
imp 20328 89
imp 20262 20329
imp 20261 20330
imp 17423 20331
imp 20237 20332
imp 20210 20333
all 20334
+ 1053 313
= 20336 1521
= 388 1670
imp 20338 89
all 20339
imp 20340 89
+ 1675 112
= 17 20342
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
imp 20341 20347
imp 20348 89
imp 20349 89
imp 1667 20350
imp 20351 89
imp 20352 89
imp 266 20353
imp 20354 89
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
all 20359
imp 20360 89
= 3915 1521
imp 20362 89
all 20363
imp 20364 89
= 5685 0
imp 20365 20366
= 2184 1486
imp 20368 89
all 20369
imp 20370 89
+ 1130 112
= 20372 2425
= 350 3863
imp 20374 89
all 20375
imp 20376 89
+ 3868 127
= 17 20378
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
imp 20377 20383
imp 20384 89
imp 20385 89
imp 3860 20386
imp 20387 89
imp 20388 89
imp 266 20389
imp 20390 89
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
+ 1045 267
* 59 20398
= 20399 17
imp 20400 89
imp 417 20401
imp 20402 89
imp 20403 89
imp 20397 20404
imp 20405 89
imp 20406 89
imp 3961 20407
imp 20408 89
imp 20409 89
imp 20373 20410
imp 20411 89
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
all 20416
imp 20417 89
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
imp 20371 20424
imp 20425 89
imp 20367 20426
imp 20427 89
imp 19940 20428
imp 20361 20429
imp 18021 20430
imp 17493 20431
imp 20337 20432
all 20433
all 20434
+ 17170 1
= 20436 1486
imp 20437 89
all 20438
imp 20439 89
= 6314 0
imp 20440 20441
= 4089 1167
imp 20443 89
all 20444
imp 20445 89
+ 2425 112
= 20447 2371
= 169 2815
imp 20449 89
all 20450
imp 20451 89
imp 20452 306
all 20453
all 20454
= 311 6457
imp 20456 89
all 20457
imp 20458 89
+ 6462 248
= 17 20460
imp 20461 89
all 20462
imp 20463 89
imp 20464 89
imp 20459 20465
imp 20466 89
imp 20467 89
imp 20455 20468
imp 20469 89
imp 20470 89
imp 266 20471
imp 20472 89
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
= 350 3936
imp 20480 89
all 20481
imp 20482 89
+ 3941 127
= 17 20484
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
imp 20483 20489
imp 20490 89
imp 20491 89
imp 3932 20492
imp 20493 89
imp 20494 89
imp 266 20495
imp 20496 89
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
all 20501
imp 20502 89
+ 1166 1045
* 59 20504
= 20505 17
imp 20506 89
imp 417 20507
imp 20508 89
imp 20509 89
imp 20503 20510
imp 20511 89
imp 20512 89
imp 20479 20513
imp 20514 89
imp 20515 89
imp 20448 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
all 20525
imp 20526 89
imp 20527 89
all 20528
imp 20529 89
imp 20446 20530
imp 20531 89
imp 20442 20532
imp 20533 89
imp 19971 20534
imp 417 20535
imp 18145 20536
imp 17620 20537
imp 18179 20538
all 20539
all 20540
all 20541
+ 17466 1
= 20543 1167
imp 20544 89
all 20545
imp 20546 89
imp 20547 1112
= 3407 1130
imp 20549 89
all 20550
imp 20551 89
+ 2371 112
= 20553 2206
= 169 2390
imp 20555 89
all 20556
imp 20557 89
imp 20558 306
all 20559
all 20560
= 311 6527
imp 20562 89
all 20563
imp 20564 89
+ 6532 248
= 17 20566
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
imp 20565 20571
imp 20572 89
imp 20573 89
imp 20561 20574
imp 20575 89
imp 20576 89
imp 266 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
= 350 6457
imp 20586 89
all 20587
imp 20588 89
+ 6462 127
= 17 20590
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
imp 20589 20595
imp 20596 89
imp 20597 89
imp 20455 20598
imp 20599 89
imp 20600 89
imp 266 20601
imp 20602 89
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 1200
imp 20610 89
imp 20611 89
imp 20585 20612
imp 20613 89
imp 20614 89
imp 20554 20615
imp 20616 89
imp 20617 89
all 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
all 20627
imp 20628 89
imp 20552 20629
imp 20630 89
imp 20548 20631
imp 20632 89
imp 1106 20633
imp 417 20634
imp 20173 20635
imp 18316 20636
imp 20149 20637
all 20638
all 20639
all 20640
all 20641
= 1043 1130
+ 17593 1
= 20644 389
imp 20645 89
all 20646
imp 20647 89
imp 20648 1112
= 1114 2425
imp 20650 89
all 20651
imp 20652 89
= 1119 3933
= 169 2746
imp 20655 89
all 20656
imp 20657 89
imp 20658 306
all 20659
all 20660
= 311 6739
imp 20662 89
all 20663
imp 20664 89
+ 6744 248
= 17 20666
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 20665 20671
imp 20672 89
imp 20673 89
imp 20661 20674
imp 20675 89
imp 20676 89
imp 266 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20685 1203
imp 20686 89
imp 20687 89
imp 20654 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
imp 20653 20702
imp 20703 89
imp 20649 20704
imp 20705 89
imp 1106 20706
imp 417 20707
imp 1104 20708
imp 3888 20709
imp 20643 20710
all 20711
all 20712
all 20713
all 20714
all 20715
spec 1235 352 3839
spec 20716 390 20717
spec 20642 247 20718
spec 20542 310 20719
spec 20435 20003 20720
spec 20335 391 20721
spec 20208 20000 20722
= 20082 1
+ 390 248
s 20725
+ 352 389
s 20727
= 20728 193
refl 20726
law 20730
subst 20729 20725 351 3839 20731
+ 51 14899
+ 51 20733
= 1 20728
= 20728 1
+ 20733 51
+ 51 14964
+ 20738 51
= 20739 1
+ 14899 51
+ 51 20741
+ 14964 51
+ 51 20743
= 20744 470
= 20743 1
+ 51 389
+ 248 20747
+ 389 470
+ 51 1114
= 20749 20750
+ 351 8
+ 5 3804
= 20752 20753
all 20754
spec 34 248 3839
spec 20755 51 20756
spec 20751 389 20757
+ 248 13851
+ 389 13950
= 20760 1114
= 3804 6350
spec 15 389 3839
spec 20762 51 20763
refl 20759
law 20765
subst 20761 13851 20747 20764 20766
+ 14964 1
+ 389 3804
= 20768 20769
+ 351 5
+ 20771 1
= 20772 20752
all 20773
spec 23 248 3839
spec 20774 389 20775
spec 20770 51 20776
subst 20746 20759 20748 20767 20777
subst 20746 20748 20733 20758 20778
refl 20742
law 20780
subst 20745 20741 20733 20779 20781
+ 20738 1
+ 51 20768
= 20783 20784
+ 12259 1
+ 51 8
= 20786 20787
all 20788
spec 23 51 3839
spec 20789 14899 20790
spec 20785 51 20791
subst 20740 20742 20734 20782 20792
s 20733
= 1 20739
+ 20733 0
s 20796
+ 20738 0
s 20798
= 20799 193
add0 20733
law 20801
refl 20797
law 20803
subst 20800 20796 20733 20802 20804
addS 20733 0
law 20806
subst 20740 20797 20794 20805 20807
refl 20737
law 20809
subst 20795 20737 20794 20808 20810
= 20727 1
+ 20747 248
+ 51 351
+ 20814 389
= 20815 1
+ 51 4579
+ 51 5685
= 20818 470
spec 20762 248 20763
refl 20817
law 20821
subst 20819 4579 14899 20820 20822
+ 20814 1
+ 51 3804
= 20824 20825
spec 20789 389 20790
spec 20826 248 20827
subst 20816 20817 20733 20823 20828
= 20727 15294
= 352 1
= 1 13950
= 13950 1
+ 389 0
s 20834
+ 351 0
s 20836
= 20837 193
add0 389
law 20839
refl 20835
law 20841
subst 20838 20834 389 20840 20842
addS 389 0
law 20844
subst 20833 20835 390 20843 20845
refl 13851
law 20847
subst 20832 13851 390 20846 20848
subst 20831 13851 20747 20764 20849
refl 20725
law 20851
subst 20830 390 20747 20850 20852
subst 20812 20813 20733 20829 20853
subst 20729 20725 20733 20854 20731
subst 20736 20794 20737 20811 20855
subst 20736 20737 20734 20793 20856
subst 20735 20726 20734 20857 20731
+ 51 248
+ 20747 20859
+ 20814 20747
= 20861 1
+ 389 20859
+ 51 20863
+ 351 20747
+ 51 20865
= 20866 470
= 20865 1
+ 351 470
= 20869 20825
+ 312 8
+ 5 2354
= 20871 20872
all 20873
spec 34 389 3839
spec 20874 51 20875
spec 20870 248 20876
subst 20868 20817 20733 20823 20877
refl 20864
law 20879
subst 20867 20863 20733 20878 20880
spec 20826 20859 20827
subst 20862 20864 20734 20881 20882
+ 20747 310
+ 20814 390
= 20885 20824
= 390 1
spec 15295 51 15296
= 1 13851
= 13851 1
+ 248 0
s 20891
= 20835 193
add0 248
law 20894
refl 20892
law 20896
subst 20893 20891 248 20895 20897
addS 248 0
law 20899
subst 20890 20892 310 20898 20900
refl 3636
law 20902
subst 20889 3636 310 20901 20903
subst 20887 3636 20859 20888 20904
refl 20884
law 20906
subst 20886 310 20859 20905 20907
+ 1 390
= 20082 20909
refl 20080
law 20911
subst 20910 390 20747 20850 20912
subst 20724 20884 20860 20908 20913
subst 20724 20860 20734 20883 20914
subst 20724 20734 20726 20858 20915
subst 20724 20726 352 20732 20916
mp 20081 20723 20917
* 1486 112
s 20919
+ 20920 1
= 20921 1670
imp 20922 89
all 20923
imp 20924 89
+ 1675 20919
= 17 20926
imp 20927 89
all 20928
imp 20929 89
imp 20930 89
imp 20925 20931
imp 20932 89
imp 20933 89
imp 1667 20934
imp 20935 89
imp 20936 89
imp 266 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 15091 20945
spec 1037 351 3839
spec 20946 17 20947
mp 1806 20948 3839
mp 20079 20918 20949
* 1521 112
s 20951
+ 20952 1
= 20953 1599
imp 20954 89
all 20955
imp 20956 89
+ 1604 20951
= 17 20958
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
imp 20957 20963
imp 20964 89
imp 20965 89
imp 1596 20966
imp 20967 89
imp 20968 89
imp 266 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
imp 15001 20977
spec 1037 389 3839
spec 20978 5 20979
mp 1830 20980 3839
mp 20054 20950 20981
* 1053 112
s 20983
+ 20984 1
= 20985 1933
imp 20986 89
all 20987
imp 20988 89
+ 1938 20983
= 17 20990
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
imp 20989 20995
imp 20996 89
imp 20997 89
imp 1930 20998
imp 20999 89
imp 21000 89
imp 266 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 14935 21009
spec 1037 248 3839
spec 21010 1 21011
mp 15378 21012 3839
mp 20029 20982 21013
* 20003 391
* 21015 1696
= 21016 1
* 5 20000
* 21018 127
* 390 21019
* 391 1
* 21021 112
* 310 21022
+ 21020 21023
* 17 391
* 21025 248
* 352 21026
* 20003 5
* 21028 127
* 390 21029
+ 21027 21030
= 21031 1
* 390 17
+ 21033 13191
* 352 112
+ 21035 13545
* 193 112
= 21036 21037
= 1 20727
subst 21039 20725 351 3839 20852
subst 6330 351 20725 21040 6411
= 21036 1
+ 12406 13076
+ 17 21043
+ 17 21044
* 20726 17
* 20728 112
= 1 21047
= 21047 1
* 20734 17
+ 51 20738
* 21051 112
= 21052 1
* 20733 17
+ 13277 21054
* 20738 112
+ 13672 21056
= 21057 1
+ 17 21054
+ 112 21056
= 21060 113
= 21056 1
* 14899 17
+ 13277 21063
* 14964 112
+ 13672 21065
= 21066 1
+ 17 21063
+ 112 21065
= 21069 113
= 21065 1
+ 12444 19200
+ 12446 19707
= 21073 1
+ 12406 19200
+ 12408 19707
+ 12408 1
= 21076 21077
refl 21075
law 21079
subst 21078 19200 13076 19712 21080
+ 1 19707
= 21073 21082
refl 21072
law 21084
subst 21083 12444 12406 12449 21085
subst 21074 21075 21043 21081 21086
* 14964 1
+ 12379 19162
= 21088 21089
* 20771 1
+ 19162 59
= 21091 21092
all 21093
spec 80 248 3839
spec 21094 389 21095
spec 21090 17 21096
subst 21071 21072 21043 21087 21097
refl 21068
law 21099
subst 21070 21063 21043 21098 21100
+ 1 21065
= 21066 21102
spec 56 17 3839
refl 21064
law 21105
subst 21103 13277 17 21104 21106
subst 21067 21068 21044 21101 21107
* 20738 1
+ 55 21088
= 21109 21110
spec 12263 14899 12264
spec 21111 17 21112
subst 21062 21064 21044 21108 21113
refl 21059
law 21115
subst 21061 21054 21044 21114 21116
+ 1 21056
= 21057 21118
refl 21055
law 21120
subst 21119 13277 17 21104 21121
subst 21058 21059 21045 21117 21122
* 21051 1
+ 55 21109
= 21124 21125
spec 12263 20733 12264
spec 21126 17 21127
subst 21053 21055 21045 21123 21128
= 21047 3775
refl 21046
law 21131
subst 21130 20726 20734 20857 21132
subst 21049 21050 21045 21129 21133
subst 21048 21046 21045 21134 21132
+ 17 13076
+ 17 12406
+ 21136 21137
+ 112 15719
+ 112 12408
+ 21139 21140
= 21141 1
+ 13076 21137
+ 17 21143
+ 15719 21140
+ 112 21145
= 21146 113
= 21145 1
+ 13076 12406
+ 17 21149
+ 15719 12408
+ 112 21151
= 21152 113
+ 15719 1
+ 1 15719
= 21154 21155
spec 15 13076 3839
spec 21156 12406 21157
refl 21150
law 21159
subst 21153 21149 21043 21158 21160
+ 15719 113
+ 112 21154
= 21162 21163
* 127 312
+ 21165 8
+ 21165 1
+ 5 21167
= 21166 21168
all 21169
spec 34 13076 3839
spec 21170 17 21171
spec 21164 12406 21172
subst 21148 21150 21044 21161 21173
refl 21144
law 21175
subst 21147 21143 21044 21174 21176
+ 21139 1
= 21178 21163
+ 127 5
+ 21180 1
+ 127 8
= 21181 21182
all 21183
spec 23 17 3839
spec 21184 13076 21185
spec 21179 21137 21186
subst 21142 21144 21045 21177 21187
+ 21136 13191
+ 21139 13545
= 21190 21178
= 13545 1
* 20859 17
* 20747 112
= 21194 1
+ 13277 12444
+ 13672 12446
= 21197 1
+ 17 12444
+ 112 12446
= 21200 113
refl 21199
law 21202
subst 21201 12444 12406 12449 21203
+ 1 12446
= 21197 21205
refl 21196
law 21207
subst 21206 13277 17 21104 21208
subst 21198 21199 21137 21204 21209
* 20747 1
+ 55 12379
= 21211 21212
spec 12263 248 12264
spec 21213 17 21214
subst 21195 21196 21137 21210 21215
= 13545 3775
refl 13191
law 21218
subst 21217 310 20859 20905 21219
subst 21192 21193 21137 21216 21220
refl 21189
law 21222
subst 21191 13191 21137 21221 21223
+ 1 13545
= 21036 21225
= 21035 1
* 20747 17
* 20814 112
= 21229 1
+ 13277 19200
+ 13672 19707
= 21232 1
+ 17 19200
+ 112 19707
= 21235 113
refl 21234
law 21237
subst 21236 19200 13076 19712 21238
= 21232 21082
refl 21231
law 21241
subst 21240 13277 17 21104 21242
subst 21233 21234 21136 21239 21243
* 20814 1
+ 55 19162
= 21245 21246
spec 12263 389 12264
spec 21247 17 21248
subst 21230 21231 21136 21244 21249
= 21035 3775
refl 21033
law 21252
subst 21251 390 20747 20850 21253
subst 21227 21228 21136 21250 21254
refl 21034
law 21256
subst 21226 21033 21136 21255 21257
subst 21042 21189 21138 21224 21258
subst 21042 21138 21045 21188 21259
subst 21042 21045 21046 21135 21260
subst 21038 20725 351 21041 21261
* 352 1
+ 21263 21030
= 21264 21036
= 1 21026
+ 389 310
= 21267 351
+ 351 390
= 21269 312
* 70 248
= 21271 112
imp 20134 21272
imp 1806 21273
imp 19268 21274
imp 21270 21275
imp 15419 21276
+ 312 352
= 21278 341
= 2532 127
imp 20261 21280
imp 2257 21281
imp 19295 21282
imp 21279 21283
imp 15460 21284
all 21285
+ 341 313
= 21287 267
imp 20361 2454
imp 1194 21289
imp 1157 21290
imp 21288 21291
imp 15502 21292
all 21293
all 21294
imp 417 1196
imp 15048 21296
imp 3050 21297
imp 15342 21298
imp 19360 21299
all 21300
all 21301
all 21302
imp 19373 1112
imp 19392 1200
imp 21305 89
imp 21306 89
imp 4432 21307
imp 21308 89
imp 21309 89
imp 19381 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
imp 19379 21324
imp 21325 89
imp 21304 21326
imp 21327 89
imp 2452 1453
imp 15036 21329
imp 15395 21330
imp 21328 21331
all 21332
all 21333
all 21334
all 21335
= 7534 389
imp 21337 89
all 21338
imp 21339 89
imp 21340 1112
= 1114 1158
imp 21342 89
all 21343
imp 21344 89
= 1119 2562
imp 7568 1203
imp 21347 89
imp 21348 89
imp 21346 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
all 21355
imp 21356 89
imp 21357 89
all 21358
imp 21359 89
imp 21360 89
all 21361
imp 21362 89
imp 21345 21363
imp 21364 89
imp 21341 21365
imp 21366 89
= 1043 1129
imp 2233 1454
imp 21368 21369
imp 21367 21370
all 21371
all 21372
all 21373
all 21374
all 21375
spec 1463 351 3839
spec 21376 389 21377
spec 21336 127 21378
spec 21303 310 21379
spec 21295 17 21380
spec 21286 5 21381
spec 21277 20000 21382
mp 15366 21383 3839
= 21269 1
subst 21039 20725 20733 20854 20852
= 21269 3804
refl 21267
law 21388
subst 21387 310 20859 20905 21389
subst 21385 20863 20733 20878 21390
subst 21385 20733 20725 21386 21391
subst 21385 20725 351 3839 21392
mp 21268 21384 21393
mp 1806 21394 3839
mp 1830 21395 3839
mp 20029 21396 21013
refl 21019
law 21398
subst 21266 21019 17 21397 21399
* 390 1
+ 21035 21401
= 21402 21036
= 1 21029
= 20725 351
imp 18114 2377
imp 18145 2458
imp 21407 89
imp 21408 89
imp 3050 21409
imp 21410 89
imp 21411 89
imp 18121 21412
imp 21413 89
imp 21414 89
all 21415
imp 21416 89
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 18119 21426
imp 21427 89
imp 21406 21428
imp 21429 89
= 3811 313
imp 21431 89
all 21432
imp 21433 89
imp 21434 1112
= 3016 341
imp 21436 89
all 21437
imp 21438 89
= 20148 1166
imp 20173 1200
imp 21441 89
imp 21442 89
imp 15036 21443
imp 21444 89
imp 21445 89
imp 21440 21446
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
imp 21454 89
all 21455
imp 21456 89
imp 21457 89
all 21458
imp 21459 89
imp 21439 21460
imp 21461 89
imp 21435 21462
imp 21463 89
= 20727 312
* 20135 127
= 21466 112
imp 14935 21467
imp 20079 21468
imp 19268 21469
imp 21465 21470
imp 21464 21471
= 2184 1053
imp 21473 89
all 21474
imp 21475 89
imp 21476 7656
= 3811 267
imp 21478 89
all 21479
imp 21480 89
= 20273 1129
imp 20298 7699
imp 21483 89
imp 21484 89
imp 2233 21485
imp 21486 89
imp 21487 89
imp 21482 21488
imp 21489 89
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
all 21500
imp 21501 89
imp 21481 21502
imp 21503 89
imp 21477 21504
imp 21505 89
+ 313 351
= 21507 341
imp 15001 15002
imp 17423 21509
imp 19295 21510
imp 21508 21511
imp 21506 21512
all 21513
= 4089 1521
imp 21515 89
all 21516
imp 21517 89
imp 21518 7729
= 2184 1045
imp 21520 89
all 21521
imp 21522 89
= 20372 1158
imp 20397 7772
imp 21525 89
imp 21526 89
imp 4133 21527
imp 21528 89
imp 21529 89
imp 21524 21530
imp 21531 89
imp 21532 89
all 21533
imp 21534 89
imp 21535 89
all 21536
imp 21537 89
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
imp 21523 21544
imp 21545 89
imp 21519 21546
imp 21547 89
+ 1053 312
= 21549 267
imp 15091 2533
imp 18021 21551
imp 1157 21552
imp 21550 21553
imp 21548 21554
all 21555
all 21556
= 3407 1486
imp 21558 89
all 21559
imp 21560 89
imp 21561 6337
= 4089 1166
imp 21563 89
all 21564
imp 21565 89
= 20447 1121
imp 20503 7982
imp 21568 89
imp 21569 89
imp 3444 21570
imp 21571 89
imp 21572 89
imp 21567 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
imp 21578 89
all 21579
imp 21580 89
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
all 21585
imp 21586 89
imp 21566 21587
imp 21588 89
imp 21562 21589
imp 21590 89
imp 18145 15503
imp 3050 21592
imp 18121 21593
imp 21591 21594
all 21595
all 21596
all 21597
= 4398 1167
imp 21599 89
all 21600
imp 21601 89
imp 21602 1112
= 3407 1129
imp 21604 89
all 21605
imp 21606 89
= 20553 2205
imp 4432 20612
imp 21609 89
imp 21610 89
imp 21608 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
imp 21607 21625
imp 21626 89
imp 21603 21627
imp 21628 89
imp 20173 1453
imp 15036 21630
imp 21440 21631
imp 21629 21632
all 21633
all 21634
all 21635
all 21636
spec 21376 390 21377
spec 21637 112 21638
spec 21598 248 21639
spec 21557 17 21640
spec 21514 391 21641
spec 21472 1 21642
mp 21430 21643 3839
mp 21405 21644 3839
mp 1806 21645 3839
mp 20054 21646 20981
mp 15378 21647 3839
refl 21022
law 21649
subst 21404 21022 17 21648 21650
subst 21403 17 21022 21651 21257
subst 21265 17 21019 21400 21652
subst 21032 21034 20003 21262 21653
* 5 2117
* 1 21655
* 5 12372
* 1 21657
* 5 12408
* 1 21659
* 1 16665
* 5 12364
* 1 21662
* 127 12371
* 5 21664
* 1 21665
* 5 15766
* 1 21667
+ 21666 21668
+ 21663 21669
+ 21661 21670
+ 21660 21671
+ 21658 21672
+ 21656 21673
+ 15599 21674
= 1 21031
+ 21658 21660
+ 21656 21677
+ 15599 21678
+ 21671 21679
* 17 12371
* 5 21681
* 248 12486
* 17 21683
* 5 21684
* 17 15793
* 5 21686
+ 21685 21687
+ 21682 21688
+ 19173 21689
* 5 12411
* 17 15766
* 5 21692
* 127 12486
* 17 21694
* 5 21695
* 127 351
* 17 21697
* 5 21698
+ 21696 21699
+ 21693 21700
+ 21691 21701
+ 21690 21702
= 21703 1
+ 21660 21670
+ 21658 21705
+ 21656 21706
+ 15599 21707
+ 21661 21708
+ 21699 21689
+ 21696 21710
+ 21693 21711
+ 21691 21712
+ 19173 21713
= 21714 1
+ 21661 21707
+ 15599 21716
+ 19173 21712
+ 21691 21718
+ 21691 1
= 21719 21720
= 21718 1
+ 21661 21706
+ 21656 21723
+ 19173 21711
+ 21693 21725
+ 21693 1
= 21726 21727
= 21725 1
+ 21661 21705
+ 21658 21730
+ 19173 21710
+ 21696 21732
+ 21696 1
= 21733 21734
+ 21699 1
+ 19173 21736
+ 19173 1
+ 21699 21738
= 21737 21739
* 17 12408
+ 21741 8
+ 21741 1
+ 5 21743
= 21742 21744
all 21745
spec 34 21661 3839
spec 21746 21660 21747
spec 21740 21670 21748
refl 21731
law 21750
subst 21735 21730 21672 21749 21751
+ 19173 21734
+ 21696 21738
= 21753 21754
spec 21746 21658 21747
spec 21755 21705 21756
subst 21729 21731 21673 21752 21757
refl 21724
law 21759
subst 21728 21723 21673 21758 21760
+ 19173 21727
+ 21693 21738
= 21762 21763
spec 21746 21656 21747
spec 21764 21706 21765
subst 21722 21724 21674 21761 21766
refl 21717
law 21768
subst 21721 21716 21674 21767 21769
+ 19173 21720
+ 21691 21738
= 21771 21772
spec 21746 15599 21747
spec 21773 21707 21774
subst 21715 21717 21675 21770 21775
+ 21670 21679
+ 21661 21777
+ 21689 21702
+ 19173 21779
= 21780 21738
= 21779 1
+ 21660 21669
+ 21658 21783
+ 21656 21784
+ 15599 21785
+ 21663 21786
+ 21699 21688
+ 21696 21788
+ 21693 21789
+ 21691 21790
+ 21682 21791
= 21792 1
+ 21663 21785
+ 15599 21794
+ 21682 21790
+ 21691 21796
= 21797 21720
= 21796 1
+ 21663 21784
+ 21656 21800
+ 21682 21789
+ 21693 21802
= 21803 21727
= 21802 1
+ 21663 21783
+ 21658 21806
+ 21682 21788
+ 21696 21808
= 21809 21734
+ 21682 21736
+ 21682 1
+ 21699 21812
= 21811 21813
* 112 12486
* 17 21815
+ 21816 8
+ 21816 1
+ 5 21818
= 21817 21819
all 21820
spec 34 21663 3839
spec 21821 21660 21822
spec 21814 21669 21823
refl 21807
law 21825
subst 21810 21806 21705 21824 21826
+ 21682 21734
+ 21696 21812
= 21828 21829
spec 21821 21658 21822
spec 21830 21783 21831
subst 21805 21807 21706 21827 21832
refl 21801
law 21834
subst 21804 21800 21706 21833 21835
+ 21682 21727
+ 21693 21812
= 21837 21838
spec 21821 21656 21822
spec 21839 21784 21840
subst 21799 21801 21707 21836 21841
refl 21795
law 21843
subst 21798 21794 21707 21842 21844
+ 21682 21720
+ 21691 21812
= 21846 21847
spec 21821 15599 21822
spec 21848 21785 21849
subst 21793 21795 21708 21845 21850
+ 21669 21679
+ 21663 21852
+ 21688 21702
+ 21682 21854
= 21855 21812
= 21854 1
+ 21660 21668
+ 21658 21858
+ 21656 21859
+ 15599 21860
+ 21666 21861
+ 21699 21687
+ 21696 21863
+ 21693 21864
+ 21691 21865
+ 21685 21866
= 21867 1
+ 21666 21860
+ 15599 21869
+ 21685 21865
+ 21691 21871
= 21872 21720
= 21871 1
+ 21666 21859
+ 21656 21875
+ 21685 21864
+ 21693 21877
= 21878 21727
= 21877 1
+ 21666 21858
+ 21658 21881
+ 21685 21863
+ 21696 21883
= 21884 21734
+ 21685 21736
+ 21685 1
+ 21699 21887
= 21886 21888
* 351 312
* 389 21890
* 112 21891
* 17 21892
+ 21893 8
+ 21893 1
+ 5 21895
= 21894 21896
all 21897
spec 34 21666 3839
spec 21898 21660 21899
spec 21889 21668 21900
refl 21882
law 21902
subst 21885 21881 21783 21901 21903
+ 21685 21734
+ 21696 21887
= 21905 21906
spec 21898 21658 21899
spec 21907 21858 21908
subst 21880 21882 21784 21904 21909
refl 21876
law 21911
subst 21879 21875 21784 21910 21912
+ 21685 21727
+ 21693 21887
= 21914 21915
spec 21898 21656 21899
spec 21916 21859 21917
subst 21874 21876 21785 21913 21918
refl 21870
law 21920
subst 21873 21869 21785 21919 21921
+ 21685 21720
+ 21691 21887
= 21923 21924
spec 21898 15599 21899
spec 21925 21860 21926
subst 21868 21870 21786 21922 21927
+ 21668 21679
+ 21666 21929
+ 21687 21702
+ 21685 21931
= 21932 21887
= 21931 1
+ 21668 21678
+ 15599 21935
+ 21687 21701
+ 21691 21937
= 21938 21720
= 21937 1
+ 21668 21677
+ 21656 21941
+ 21687 21700
+ 21693 21943
= 21944 21727
= 21943 1
+ 21668 21660
+ 21658 21947
+ 21687 21699
+ 21696 21949
= 21950 21734
+ 21687 1
+ 1 21687
= 21952 21953
spec 15 21668 3839
spec 21954 21660 21955
refl 21948
law 21957
subst 21951 21947 21858 21956 21958
+ 21687 21734
+ 21696 21952
= 21960 21961
* 112 15884
* 17 21963
+ 21964 8
+ 21964 1
+ 5 21966
= 21965 21967
all 21968
spec 34 21668 3839
spec 21969 21658 21970
spec 21962 21660 21971
subst 21946 21948 21859 21959 21972
refl 21942
law 21974
subst 21945 21941 21859 21973 21975
+ 21687 21727
+ 21693 21952
= 21977 21978
spec 21969 21656 21970
spec 21979 21677 21980
subst 21940 21942 21860 21976 21981
refl 21936
law 21983
subst 21939 21935 21860 21982 21984
+ 21687 21720
+ 21691 21952
= 21986 21987
spec 21969 15599 21970
spec 21988 21678 21989
subst 21934 21936 21861 21985 21990
refl 21930
law 21992
subst 21933 21929 21861 21991 21993
+ 21688 1
+ 21685 21952
= 21995 21996
+ 21893 5
+ 21998 1
= 21999 21894
all 22000
spec 23 21666 3839
spec 22001 21668 22002
spec 21997 21679 22003
subst 21857 21930 21862 21994 22004
subst 21857 21862 21786 21928 22005
refl 21853
law 22007
subst 21856 21852 21786 22006 22008
+ 21689 1
+ 21682 21995
= 22010 22011
+ 21816 5
+ 22013 1
= 22014 21817
all 22015
spec 23 21663 3839
spec 22016 21669 22017
spec 22012 21679 22018
subst 21782 21853 21787 22009 22019
subst 21782 21787 21708 21851 22020
refl 21778
law 22022
subst 21781 21777 21708 22021 22023
+ 21690 1
+ 19173 22010
= 22025 22026
+ 21741 5
+ 22028 1
= 22029 21742
all 22030
spec 23 21661 3839
spec 22031 21670 22032
spec 22027 21679 22033
subst 21704 21778 21709 22024 22034
subst 21704 21709 21675 21776 22035
+ 21671 21023
+ 21690 21030
= 22038 22025
= 21030 1
+ 15599 21660
* 20859 22041
+ 21691 21699
* 20747 22043
= 22044 1
+ 21656 21658
+ 22041 22046
+ 21693 21696
+ 22043 22048
= 22049 1
+ 21660 22046
+ 15599 22051
+ 21699 22048
+ 21691 22053
= 22054 21720
= 22053 1
+ 21660 21658
+ 21656 22057
+ 21699 21696
+ 21693 22059
= 22060 21727
+ 1 21699
= 21736 22062
spec 15 21660 3839
spec 22063 21658 22064
refl 22058
law 22066
subst 22061 22057 21677 22065 22067
+ 21699 21727
+ 21693 21736
= 22069 22070
* 248 312
* 112 22072
* 17 22073
+ 22074 8
+ 22074 1
+ 5 22076
= 22075 22077
all 22078
spec 34 21660 3839
spec 22079 21656 22080
spec 22071 21658 22081
subst 22056 22058 21678 22068 22082
refl 22052
law 22084
subst 22055 22051 21678 22083 22085
+ 22043 1
+ 21691 21736
= 22087 22088
* 17 2117
+ 22090 5
+ 22091 1
+ 22090 8
= 22092 22093
all 22094
spec 23 15599 3839
spec 22095 21660 22096
spec 22089 22046 22097
subst 22050 22052 21679 22086 22098
* 51 22041
* 248 22041
+ 22100 22101
* 51 22043
* 389 22043
+ 22103 22104
= 22105 1
+ 22041 22101
+ 22043 22104
= 22108 22087
= 22104 1
* 248 15599
* 248 21660
+ 22111 22112
* 389 21691
* 389 21699
+ 22114 22115
= 22116 1
+ 21656 22112
+ 21693 22115
= 22119 21727
= 22115 1
* 248 21659
* 1 22122
* 389 21698
* 5 22124
= 22125 59
= 22124 1
* 5 12409
* 389 21697
* 17 22129
= 22130 70
= 22129 1
* 2117 389
* 15766 1
* 127 12379
= 22134 22135
* 19198 1
* 248 59
= 22137 22138
all 22139
spec 86 112 3839
spec 22140 248 22141
spec 22136 389 22142
* 389 127
* 22144 351
= 22145 13062
spec 12392 112 12393
refl 12427
law 22148
subst 22146 12426 2117 22147 22149
= 1 22145
* 22144 1
* 127 1
* 389 22153
= 22152 22154
spec 19215 112 19216
spec 22155 389 22156
subst 22151 12427 12409 22157 22149
subst 22132 12427 22133 22150 22158
subst 22132 22133 12372 22143 22159
refl 22128
law 22161
subst 22131 12409 12372 22160 22162
* 2053 12408
spec 19190 12408 19196
* 19198 12408
* 19200 21697
* 1 21697
= 22167 22168
refl 22166
law 22170
subst 22169 19198 2053 19203 22171
= 1 22167
spec 19210 12408 19217
subst 22173 22166 22122 22174 22171
subst 22127 22166 22164 22172 22175
subst 22127 22164 22128 22165 22176
subst 22127 22128 21657 22163 22177
refl 22123
law 22179
subst 22126 22122 21657 22178 22180
* 11652 21659
* 3701 1
* 5 12379
= 22183 22184
spec 85 248 15606
spec 22185 21659 22186
* 12414 21659
* 12382 21698
* 1 21698
= 22189 22190
spec 12392 1 12393
refl 22188
law 22193
subst 22191 12414 11652 22192 22194
= 1 22189
spec 19215 1 19216
spec 12385 21659 22197
subst 22196 22188 22112 22198 22194
subst 22121 22188 22182 22195 22199
subst 22121 22182 22123 22187 22200
subst 22121 22123 21658 22181 22201
refl 22118
law 22203
subst 22120 22112 21658 22202 22204
+ 1 22115
= 22116 22206
= 22114 1
* 248 15598
* 1 22209
* 389 12411
* 5 22211
= 22212 59
= 22211 1
* 5 12426
* 17 22144
= 22216 70
refl 22215
law 22218
subst 22217 12426 2117 22147 22219
* 2053 112
spec 19190 112 19196
* 19198 112
* 19200 127
= 22224 12813
refl 22223
law 22226
subst 22225 19198 2053 19203 22227
= 1 22224
spec 19210 112 19217
subst 22229 22223 22209 22230 22227
subst 22214 22223 22221 22228 22231
subst 22214 22221 22215 22222 22232
subst 22214 22215 21655 22220 22233
refl 22210
law 22235
subst 22213 22209 21655 22234 22236
* 11652 15598
spec 22185 15598 22186
* 12414 15598
* 12382 12411
* 1 12411
= 22241 22242
refl 22240
law 22244
subst 22243 12414 11652 22192 22245
= 1 22241
spec 12385 15598 22197
subst 22247 22240 22111 22248 22245
subst 22208 22240 22238 22246 22249
subst 22208 22238 22210 22239 22250
subst 22208 22210 21656 22237 22251
refl 22113
law 22253
subst 22207 22111 21656 22252 22254
subst 22117 22118 22046 22205 22255
* 389 21720
+ 22114 12379
= 22257 22258
* 351 8
+ 19211 19162
= 22260 22261
all 22262
spec 74 248 3839
spec 22263 15599 22264
spec 22259 21660 22265
subst 22110 22113 22046 22256 22266
refl 22107
law 22268
subst 22109 22101 22046 22267 22269
+ 1 22104
= 22105 22271
= 22103 1
* 51 15599
* 51 21660
+ 22274 22275
* 51 21691
* 51 21699
+ 22277 22278
= 22279 1
+ 15599 22275
+ 21691 22278
= 22282 21720
spec 56 21660 3839
refl 22281
law 22285
subst 22283 22275 21660 22284 22286
+ 1 22278
= 22279 22288
spec 56 15599 3839
refl 22276
law 22291
subst 22289 22274 15599 22290 22292
subst 22280 22281 22041 22287 22293
* 51 21720
+ 22277 55
= 22295 22296
* 51 8
+ 252 55
= 22298 22299
all 22300
spec 74 51 3839
spec 22301 15599 22302
spec 22297 21660 22303
subst 22273 22276 22041 22294 22304
refl 22102
law 22306
subst 22272 22100 22041 22305 22307
subst 22106 22107 22047 22270 22308
spec 21213 22041 21214
subst 22045 22102 22047 22309 22310
subst 22045 22047 21679 22099 22311
* 20859 21022
* 20747 21029
= 22314 21211
= 21029 1
* 1 3701
+ 64 22317
* 22318 112
* 5 19717
+ 15306 22320
* 22321 127
= 22322 1
* 22317 112
+ 14895 22324
* 22320 127
+ 15307 22326
= 22327 1
+ 15599 22324
+ 21691 22326
= 22330 21720
= 22326 1
* 3701 112
* 1 22333
* 19717 127
* 5 22335
= 22336 59
= 22335 1
* 5 12446
* 351 127
* 17 22340
= 22341 70
spec 19710 112 19711
refl 22339
law 22344
subst 22342 12446 12408 22343 22345
spec 19720 112 19721
subst 22338 22339 21659 22346 22347
refl 22334
law 22349
subst 22337 22333 21659 22348 22350
* 22320 1
* 5 19718
= 22352 22353
spec 85 3701 15606
spec 22354 112 22355
subst 22332 22334 21660 22351 22356
refl 22329
law 22358
subst 22331 22324 21660 22357 22359
+ 1 22326
= 22327 22361
refl 22325
law 22363
subst 22362 14895 15599 15608 22364
subst 22328 22329 22041 22360 22365
* 22321 1
+ 15603 22352
= 22367 22368
+ 19178 5
* 22370 1
+ 19233 59
= 22371 22372
all 22373
spec 80 64 3839
spec 22374 22317 22375
spec 22369 112 22376
subst 22323 22325 22041 22366 22377
= 21029 12813
= 21028 1
+ 5 3701
* 22381 1
+ 17 19717
* 22383 5
= 22384 1
+ 59 22183
* 19717 5
+ 69 22387
= 22388 1
+ 64 22183
+ 15306 22387
+ 15306 1
= 22391 22392
= 22387 1
* 5 12391
* 17 2084
= 22396 1
* 64 389
spec 15605 389 15607
* 69 351
= 22400 13062
refl 2532
law 22402
subst 22401 59 64 15613 22403
= 1 22400
spec 19194 1 19195
spec 84 389 22406
subst 22405 2532 22395 22407 22403
subst 22397 2532 22398 22404 22408
subst 22397 22398 22317 22399 22409
* 17 19211
= 22411 70
spec 19710 1 19711
refl 22184
law 22414
subst 22412 12379 12391 22413 22415
spec 19720 1 19721
subst 22394 22184 22395 22416 22417
subst 22394 22395 22317 22410 22418
refl 22390
law 22420
subst 22393 22183 22317 22419 22421
+ 1 22387
= 22388 22423
refl 22386
law 22425
subst 22424 59 64 15613 22426
subst 22389 22390 22318 22422 22427
* 22383 1
+ 70 19718
= 22429 22430
* 135 1
+ 492 59
= 22432 22433
all 22434
spec 80 5 3839
spec 22435 3701 22436
spec 22431 1 22437
subst 22385 22386 22318 22428 22438
= 21028 64
= 20003 1
* 20747 5
* 20814 17
= 22443 1
+ 252 12382
+ 13277 19724
= 22446 1
+ 5 12382
+ 17 19724
= 22449 25
refl 22448
law 22451
subst 22450 12382 3701 19727 22452
+ 1 19724
= 22446 22454
spec 56 5 3839
refl 22445
law 22457
subst 22455 252 5 22456 22458
subst 22447 22448 22381 22453 22459
spec 21247 5 21248
subst 22444 22445 22381 22460 22461
= 20003 15610
refl 391
law 22464
subst 22463 390 20747 20850 22465
subst 22441 22442 22381 22462 22466
refl 21021
law 22468
subst 22440 391 22381 22467 22469
subst 22380 22382 22318 22439 22470
subst 22379 21021 22318 22471 21650
subst 22316 22319 22041 22378 22472
refl 22313
law 22474
subst 22315 21022 22041 22473 22475
* 1 21029
= 21030 22477
refl 21023
law 22479
subst 22478 310 20859 20905 22480
subst 22040 22313 22042 22476 22481
subst 22040 22042 21679 22312 22482
refl 22037
law 22484
subst 22039 21023 21679 22483 22485
+ 1 21030
= 21031 22487
= 21027 1
+ 21661 21663
* 20747 22490
+ 19173 21682
* 20814 22492
= 22493 1
+ 22490 21669
+ 22492 1
+ 19173 21812
= 22496 22497
spec 22031 21663 22032
spec 22498 21669 22499
* 51 22490
* 389 22490
+ 22501 22502
* 51 22492
* 351 22492
+ 22504 22505
= 22506 1
+ 22490 22502
+ 22492 22505
= 22509 22496
= 22505 1
+ 21668 21666
spec 21954 21666 21955
* 389 21661
* 389 21663
+ 22514 22515
* 351 19173
* 351 21682
+ 22517 22518
= 22519 1
+ 21668 22515
+ 21687 22518
= 22522 21952
= 22518 1
* 389 21662
* 1 22525
* 351 21681
* 5 22527
= 22528 59
= 22527 1
* 389 12364
* 5 22531
* 351 12371
* 17 22533
= 22534 70
= 22533 1
* 127 6322
* 248 8143
= 22538 12414
spec 19710 248 19711
refl 22537
law 22541
subst 22539 6322 12371 22540 22542
* 15766 248
* 15793 1
* 248 19162
= 22545 22546
spec 12386 389 12387
spec 22547 248 22548
* 22144 248
* 351 248
* 22551 389
= 22552 12391
spec 19710 127 19711
refl 22550
law 22555
subst 22553 22144 15766 22554 22556
= 1 22552
* 22551 1
* 351 12414
= 22559 22560
spec 19739 127 19740
spec 22561 248 22562
subst 22558 22550 22531 22563 22556
subst 22536 22550 22544 22557 22564
subst 22536 22544 22537 22549 22565
subst 22536 22537 21664 22543 22566
refl 22532
law 22568
subst 22535 22531 21664 22567 22569
* 3701 12364
spec 19720 12364 19721
* 12382 12364
* 19724 12371
* 1 12371
= 22574 22575
refl 22573
law 22577
subst 22576 12382 3701 19727 22578
= 1 22574
spec 19734 12364 19741
subst 22580 22573 22525 22581 22578
subst 22530 22573 22571 22579 22582
subst 22530 22571 22532 22572 22583
subst 22530 22532 21665 22570 22584
refl 22526
law 22586
subst 22529 22525 21665 22585 22587
* 12391 21662
* 2084 1
* 5 19162
= 22590 22591
spec 85 389 15606
spec 22592 21662 22593
* 12379 21662
* 19211 21681
* 1 21681
= 22596 22597
refl 22595
law 22599
subst 22598 12379 12391 22413 22600
= 1 22596
spec 19739 1 19740
spec 19214 21662 22603
subst 22602 22595 22515 22604 22600
subst 22524 22595 22589 22601 22605
subst 22524 22589 22526 22594 22606
subst 22524 22526 21666 22588 22607
refl 22521
law 22609
subst 22523 22515 21666 22608 22610
+ 1 22518
= 22519 22612
= 22517 1
* 389 16665
* 1 22615
* 351 12406
* 5 22617
= 22618 59
= 22617 1
* 5 22144
* 17 22551
= 22622 70
refl 22621
law 22624
subst 22623 22144 15766 22554 22625
* 3701 127
spec 19720 127 19721
* 12382 127
* 19724 248
= 22630 11652
refl 22629
law 22632
subst 22631 12382 3701 19727 22633
= 1 22630
spec 19734 127 19741
subst 22635 22629 22615 22636 22633
subst 22620 22629 22627 22634 22637
subst 22620 22627 22621 22628 22638
subst 22620 22621 21667 22626 22639
refl 22616
law 22641
subst 22619 22615 21667 22640 22642
* 12391 16665
spec 22592 16665 22593
* 12379 16665
* 19211 12406
* 1 12406
= 22647 22648
refl 22646
law 22650
subst 22649 12379 12391 22413 22651
= 1 22647
spec 19214 16665 22603
subst 22653 22646 22514 22654 22651
subst 22614 22646 22644 22652 22655
subst 22614 22644 22616 22645 22656
subst 22614 22616 21668 22643 22657
refl 22516
law 22659
subst 22613 22514 21668 22658 22660
subst 22520 22521 22512 22611 22661
* 351 21738
+ 22517 19162
= 22663 22664
* 312 8
* 312 1
+ 19735 22667
= 22666 22668
all 22669
spec 74 389 3839
spec 22670 21661 22671
spec 22665 21663 22672
subst 22511 22516 22512 22662 22673
subst 22511 22512 21669 22513 22674
refl 22508
law 22676
subst 22510 22502 21669 22675 22677
+ 1 22505
= 22506 22679
= 22504 1
* 51 21661
* 51 21663
+ 22682 22683
* 51 19173
* 51 21682
+ 22685 22686
= 22687 1
+ 21661 22683
+ 19173 22686
= 22690 21738
spec 56 21663 3839
refl 22689
law 22693
subst 22691 22683 21663 22692 22694
+ 1 22686
= 22687 22696
spec 56 21661 3839
refl 22684
law 22699
subst 22697 22682 21661 22698 22700
subst 22688 22689 22490 22695 22701
* 51 21738
+ 22685 55
= 22703 22704
spec 22301 21661 22302
spec 22705 21663 22706
subst 22681 22684 22490 22702 22707
refl 22503
law 22709
subst 22680 22501 22490 22708 22710
subst 22507 22508 22495 22678 22711
spec 21247 22490 21248
subst 22494 22503 22495 22712 22713
subst 22494 22495 21671 22500 22714
* 20747 21019
* 20814 21026
= 22717 21245
= 21026 1
* 1 2053
+ 64 22720
* 22721 127
+ 15306 19693
* 22723 248
= 22724 1
* 64 127
* 22720 127
+ 22726 22727
* 19693 248
+ 19232 22729
= 22730 1
+ 21661 22727
+ 19173 22729
= 22733 21738
= 22729 1
* 2053 127
* 1 22736
* 13076 248
* 5 22738
= 22739 59
= 22738 1
* 5 6320
* 17 6322
= 22743 70
refl 22742
law 22745
subst 22744 6320 12364 12394 22746
spec 19190 127 19196
subst 22741 22742 21662 22747 22748
refl 22737
law 22750
subst 22740 22736 21662 22749 22751
* 19693 1
* 5 19188
= 22753 22754
spec 85 2053 15606
spec 22755 127 22756
subst 22735 22737 21663 22752 22757
refl 22732
law 22759
subst 22734 22727 21663 22758 22760
+ 1 22729
= 22730 22762
spec 15605 127 15607
refl 22728
law 22765
subst 22763 22726 21661 22764 22766
subst 22731 22732 22490 22761 22767
* 22723 1
+ 15603 22753
= 22769 22770
spec 22374 22720 22375
spec 22771 127 22772
subst 22725 22728 22490 22768 22773
= 21026 11652
= 21025 1
+ 1 11652
* 5 22777
* 17 22381
= 22779 1
* 5 11652
+ 59 22781
* 17 3701
+ 69 22783
= 22784 1
+ 64 22781
+ 15306 22783
= 22787 22392
= 22783 1
* 64 248
spec 15605 248 15607
= 19166 12391
refl 1549
law 22793
subst 22792 59 64 15613 22794
= 1 19166
spec 84 248 22406
subst 22796 1549 22781 22797 22794
subst 22789 1549 22790 22795 22798
subst 22789 22790 22720 22791 22799
refl 22786
law 22801
subst 22788 22781 22720 22800 22802
+ 1 22783
= 22784 22804
refl 22782
law 22806
subst 22805 59 64 15613 22807
subst 22785 22786 22721 22803 22808
* 112 8
+ 148 492
= 22810 22811
all 22812
spec 74 5 3839
spec 22813 1 22814
spec 72 11652 22815
subst 22780 22782 22721 22809 22816
= 21025 70
= 391 1
* 20859 1
= 22442 1
+ 55 12414
= 22445 1
+ 1 12414
= 22448 8
refl 22824
law 22826
subst 22825 12414 11652 22192 22827
+ 1 12382
= 22445 22829
spec 56 1 3839
refl 22822
law 22832
subst 22830 55 1 22831 22833
subst 22823 22824 22777 22828 22834
spec 21213 1 21214
subst 22821 22822 22777 22835 22836
= 391 64
refl 20000
law 22839
subst 22838 310 20859 20905 22840
subst 22819 22820 22777 22837 22841
refl 21018
law 22843
subst 22818 20000 22777 22842 22844
subst 22776 22778 22721 22817 22845
subst 22775 21018 22721 22846 21399
subst 22719 22722 22490 22774 22847
refl 22716
law 22849
subst 22718 21019 22490 22848 22850
* 1 21026
= 21027 22852
refl 21020
law 22854
subst 22853 390 20747 20850 22855
subst 22489 22716 22491 22851 22856
subst 22489 22491 21671 22715 22857
refl 21024
law 22859
subst 22488 21020 21671 22858 22860
subst 21032 22037 21680 22486 22861
subst 21032 21680 21675 22036 22862
subst 21676 21024 21675 22863 22860
* 5 12371
* 1 22865
+ 22866 22317
+ 22720 22867
+ 64 22868
+ 112 127
* 22869 22870
* 17 12486
* 5 22872
+ 22873 22320
+ 19693 22874
+ 15306 22875
* 22876 14897
= 22877 1
+ 15599 21661
+ 22879 21707
+ 21691 19173
+ 22881 21712
= 22882 1
+ 22881 1
= 22884 21772
spec 22095 21661 22096
spec 22885 21707 22886
subst 22883 21717 21675 21770 22887
* 64 22870
* 22868 22870
+ 22889 22890
* 15306 14897
* 22875 14897
+ 22892 22893
= 22894 1
+ 22879 22890
+ 22881 22893
= 22897 22884
= 22893 1
+ 21656 21663
+ 22900 21784
+ 21693 21682
+ 22902 21789
= 22903 1
+ 22902 1
= 22905 21838
* 112 15793
* 17 22907
+ 22908 5
+ 22909 1
+ 22908 8
= 22910 22911
all 22912
spec 23 21656 3839
spec 22913 21663 22914
spec 22906 21784 22915
subst 22904 21801 21707 21836 22916
* 22720 22870
* 22867 22870
+ 22918 22919
* 19693 14897
* 22874 14897
+ 22921 22922
= 22923 1
+ 22900 22919
+ 22902 22922
= 22926 22905
= 22922 1
+ 21658 21666
+ 22929 21858
+ 21696 21685
+ 22931 21863
= 22932 1
+ 22931 1
= 22934 21906
* 248 21890
* 112 22936
* 17 22937
+ 22938 5
+ 22939 1
+ 22938 8
= 22940 22941
all 22942
spec 23 21658 3839
spec 22943 21666 22944
spec 22935 21858 22945
subst 22933 21882 21784 21904 22946
* 22866 22870
* 22317 22870
+ 22948 22949
* 22873 14897
* 22320 14897
+ 22951 22952
= 22953 1
+ 22929 22949
+ 22931 22952
= 22956 22934
= 22952 1
* 22317 127
+ 22324 22959
* 22320 248
+ 22326 22961
= 22962 1
+ 21660 22959
+ 21699 22961
= 22965 21736
= 22961 1
* 1 22627
* 19717 248
* 5 22969
= 22970 59
= 22969 1
subst 22972 22621 21667 22626 22628
refl 22968
law 22974
subst 22971 22627 21667 22973 22975
spec 22354 127 22355
subst 22967 22968 21668 22976 22977
refl 22964
law 22979
subst 22966 22959 21668 22978 22980
+ 1 22961
= 22962 22982
refl 22960
law 22984
subst 22983 22324 21660 22357 22985
subst 22963 22964 21858 22981 22986
* 22320 128
+ 22326 22352
= 22988 22989
* 112 312
* 17 22991
* 22992 8
* 22992 5
* 22992 1
+ 22994 22995
= 22993 22996
all 22997
spec 74 22317 3839
spec 22998 112 22999
spec 22990 127 23000
subst 22958 22960 21858 22987 23001
refl 22955
law 23003
subst 22957 22949 21858 23002 23004
+ 1 22952
= 22953 23006
= 22951 1
* 22866 112
* 22866 127
+ 23009 23010
* 22873 127
* 22873 248
+ 23012 23013
= 23014 1
+ 21658 23010
+ 21696 23013
= 23017 21734
= 23013 1
* 22865 127
* 1 23020
* 22872 248
* 5 23022
= 23023 59
= 23022 1
* 12371 127
* 5 23026
* 12486 248
* 17 23028
= 23029 70
= 23028 1
* 248 15766
* 389 15793
= 23033 1
* 12364 389
spec 12381 389 12388
* 6320 389
* 6322 351
= 23038 13062
refl 23037
law 23040
subst 23039 6320 12364 12394 23041
= 1 23038
* 389 12414
= 7899 23044
spec 19215 127 19216
spec 23045 389 23046
subst 23043 23037 23032 23047 23041
subst 23034 23037 23035 23042 23048
subst 23034 23035 21664 23036 23049
* 248 22144
* 389 22551
= 23052 12379
refl 23051
law 23054
subst 23053 22144 15766 22554 23055
* 389 19162
= 12489 23057
spec 19215 389 19216
spec 23058 127 23059
subst 23031 23051 23032 23056 23060
subst 23031 23032 21664 23050 23061
refl 23027
law 23063
subst 23030 23026 21664 23062 23064
* 22872 1
* 17 12489
= 23066 23067
spec 19194 12371 19195
spec 23068 127 23069
subst 23025 23027 21665 23065 23070
refl 23021
law 23072
subst 23024 23020 21665 23071 23073
* 22873 1
* 5 23066
= 23075 23076
spec 85 22865 15606
spec 23077 127 23078
subst 23019 23021 21666 23074 23079
refl 23016
law 23081
subst 23018 23010 21666 23080 23082
+ 1 23013
= 23014 23084
= 23012 1
* 22865 112
* 1 23087
* 22872 127
* 5 23089
= 23090 59
= 23089 1
* 5 12404
* 12486 127
* 17 23094
= 23095 70
= 23094 1
* 389 22340
= 23098 12379
refl 12447
law 23100
subst 23099 12446 12408 22343 23101
spec 23058 112 23059
subst 23097 12447 12409 23102 23103
subst 23097 12409 12372 22160 23104
refl 23093
law 23106
subst 23096 12404 12372 23105 23107
spec 23068 112 23069
subst 23092 23093 21657 23108 23109
refl 23088
law 23111
subst 23091 23087 21657 23110 23112
spec 23077 112 23078
subst 23086 23088 21658 23113 23114
refl 23011
law 23116
subst 23085 23009 21658 23115 23117
subst 23015 23016 22929 23083 23118
* 22873 128
+ 23012 23075
= 23120 23121
* 112 21890
* 17 23123
* 23124 8
* 23124 5
* 23124 1
+ 23126 23127
= 23125 23128
all 23129
spec 74 22866 3839
spec 23130 112 23131
spec 23122 127 23132
subst 23008 23011 22929 23119 23133
refl 22950
law 23135
subst 23007 22948 22929 23134 23136
subst 22954 22955 22930 23005 23137
* 22874 1
+ 23075 22352
= 23139 23140
+ 23124 5
* 23142 1
+ 23127 59
= 23143 23144
all 23145
spec 80 22866 3839
spec 23146 22317 23147
spec 23141 22870 23148
subst 22928 22950 22930 23138 23149
subst 22928 22930 21784 22947 23150
refl 22925
law 23152
subst 22927 22919 21784 23151 23153
+ 1 22922
= 22923 23155
= 22921 1
* 22720 112
+ 23158 22727
* 19693 127
+ 23160 22729
= 23161 1
+ 21656 22727
+ 21693 22729
= 23164 21727
refl 23163
law 23166
subst 23165 22727 21663 22758 23167
= 23161 22762
= 23160 1
* 1 22221
* 13076 127
* 5 23172
= 23173 59
= 23172 1
subst 23175 22215 21655 22220 22222
refl 23171
law 23177
subst 23174 22221 21655 23176 23178
spec 22755 112 22756
subst 23170 23171 21656 23179 23180
refl 23159
law 23182
subst 23169 23158 21656 23181 23183
subst 23162 23163 22900 23168 23184
* 19693 128
+ 23160 22753
= 23186 23187
* 17 15719
* 23189 8
* 23189 5
* 23189 1
+ 23191 23192
= 23190 23193
all 23194
spec 74 22720 3839
spec 23195 112 23196
spec 23188 127 23197
subst 23157 23159 22900 23185 23198
refl 22920
law 23200
subst 23156 22918 22900 23199 23201
subst 22924 22925 22901 23154 23202
* 22875 1
+ 22753 23139
= 23204 23205
+ 23189 5
* 23207 1
+ 23192 59
= 23208 23209
all 23210
spec 80 22720 3839
spec 23211 22867 23212
spec 23206 22870 23213
subst 22899 22920 22901 23203 23214
subst 22899 22901 21707 22917 23215
refl 22896
law 23217
subst 22898 22890 21707 23216 23218
+ 1 22893
= 22894 23220
= 22892 1
+ 14895 22726
+ 15307 19232
= 23224 1
+ 15599 22726
+ 21691 19232
= 23227 21720
refl 23226
law 23229
subst 23228 22726 21661 22764 23230
+ 1 19232
= 23224 23232
refl 23223
law 23234
subst 23233 14895 15599 15608 23235
subst 23225 23226 22879 23231 23236
* 15306 128
+ 15307 15603
= 23238 23239
* 19178 8
* 19178 5
+ 23242 19233
= 23241 23243
all 23244
spec 74 64 3839
spec 23245 112 23246
spec 23240 127 23247
subst 23222 23223 22879 23237 23248
refl 22891
law 23250
subst 23221 22889 22879 23249 23251
subst 22895 22896 22880 23219 23252
* 22876 1
+ 15603 23204
= 23254 23255
spec 22374 22868 22375
spec 23256 22870 23257
subst 22878 22891 22880 23253 23258
subst 22878 22880 21675 22888 23259
* 22869 247
* 22876 1696
= 23262 23254
+ 1 248
= 2190 23264
spec 15 127 3839
spec 23265 112 23266
refl 23261
law 23268
subst 23263 247 22870 23267 23269
* 1 1696
= 21016 23271
= 21015 1
* 22381 22777
* 22383 22381
= 23275 1
+ 22721 22867
+ 22723 1
+ 19693 1
+ 15306 23279
= 23278 23280
+ 22370 1
+ 19178 8
= 23282 23283
all 23284
spec 23 64 3839
spec 23285 22720 23286
spec 23281 22867 23287
* 3701 22777
+ 22778 23289
* 19717 22381
+ 22779 23291
= 23292 1
+ 22721 23289
+ 22723 23291
= 23295 23278
= 23291 1
+ 22317 22866
+ 22320 1
+ 1 22320
= 23299 23300
spec 15 22317 3839
spec 23301 22866 23302
* 3701 11652
+ 22183 23304
* 19717 3701
+ 22387 23306
= 23307 1
+ 22317 23304
+ 22320 23306
= 23310 23299
= 23306 1
* 5 22575
* 5 12486
* 17 23314
= 23315 1
* 64 12371
spec 15605 12371 15607
* 59 12371
* 69 12486
* 1 12486
= 23320 23321
refl 23319
law 23323
subst 23322 59 64 15613 23324
= 1 23320
spec 84 12371 22406
subst 23326 23319 23313 23327 23324
subst 23316 23319 23317 23325 23328
subst 23316 23317 22866 23318 23329
* 389 11652
* 5 23331
* 351 3701
* 17 23333
= 23334 70
= 23333 1
* 1 6322
* 5 8143
= 23338 59
refl 23337
law 23340
subst 23339 6322 12371 22540 23341
* 12391 248
spec 22592 248 22593
* 12379 248
* 19211 389
= 23346 12391
refl 23345
law 23348
subst 23347 12379 12391 22413 23349
= 1 23346
spec 19214 248 22603
subst 23351 23345 23331 23352 23349
subst 23336 23345 23343 23350 23353
subst 23336 23343 23337 23344 23354
subst 23336 23337 22575 23342 23355
refl 23332
law 23357
subst 23335 23331 22575 23356 23358
spec 19720 11652 19721
subst 23312 23332 23313 23359 23360
subst 23312 23313 22866 23330 23361
refl 23309
law 23363
subst 23311 23304 22866 23362 23364
+ 1 23306
= 23307 23366
refl 23305
law 23368
subst 23367 22183 22317 22419 23369
subst 23308 23309 23298 23365 23370
* 19717 8
+ 22387 19718
= 23372 23373
* 22991 8
* 22991 5
* 22991 1
+ 23376 23377
= 23375 23378
all 23379
spec 74 3701 3839
spec 23380 1 23381
spec 23374 11652 23382
subst 23297 23305 23298 23371 23383
subst 23297 23298 22867 23303 23384
refl 23294
law 23386
subst 23296 23289 22867 23385 23387
+ 1 23291
= 23292 23389
refl 23290
law 23391
subst 23390 22778 22721 22817 23392
subst 23293 23294 23277 23388 23393
spec 22431 22777 22437
subst 23276 23290 23277 23394 23395
subst 23276 23277 22869 23288 23396
* 22381 20000
* 22383 391
= 23399 22429
refl 23398
law 23401
subst 23400 20000 22777 22842 23402
* 1 391
= 21015 23404
refl 20001
law 23406
subst 23405 391 22381 22467 23407
subst 23273 23398 23274 23403 23408
subst 23273 23274 22869 23397 23409
refl 20002
law 23411
subst 23272 20001 22869 23410 23412
subst 21017 23261 22871 23270 23413
subst 21017 22871 21675 23260 23414
subst 21017 21675 21024 22864 23415
subst 21017 21024 20003 21654 23416
mp 20004 21014 23417
mp 19999 3839 23418
intro 23419
gen 23420
mp 19104 19105 23421
intro 23422
dne 23423
mp 19968 3839 23424
intro 23425
gen 23426
mp 19104 19105 23427
intro 23428
dne 23429
mp 19936 3839 23430
intro 23431
gen 23432
mp 19104 19105 23433
intro 23434
dne 23435
intro 23436
intro 23437
intro 23438
gen 23439
gen 23440
gen 23441
gen 23442
gen 23443
mp 1734 19911 23444
intro 23445
mp 1221 3839 3839
intro 23447
intro 23448
mp 1223 3839 23449
intro 23450
dne 23451
spec 1116 112 3839
mp 1044 23453 3839
intro 23454
mp 1118 23452 23455
= 19170 112
= 19171 127
* 127 112
* 23459 351
= 23460 248
* 6320 312
= 23462 389
* 6322 341
= 23464 1
= 3811 1132
imp 23466 89
all 23467
imp 23468 89
+ 1137 341
= 17 23470
imp 23471 89
all 23472
imp 23473 89
imp 23474 89
imp 23469 23475
imp 23476 89
imp 23477 89
imp 1128 23478
imp 23479 89
imp 23480 89
imp 266 23481
imp 23482 89
imp 23483 89
all 23484
imp 23485 89
imp 23486 89
all 23487
imp 23488 89
= 2184 2427
imp 23490 89
all 23491
imp 23492 89
+ 2432 267
= 17 23494
imp 23495 89
all 23496
imp 23497 89
imp 23498 89
imp 23493 23499
imp 23500 89
imp 23501 89
imp 2424 23502
imp 23503 89
imp 23504 89
imp 266 23505
imp 23506 89
imp 23507 89
all 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
= 388 2427
imp 23514 89
all 23515
imp 23516 89
+ 2432 112
= 17 23518
imp 23519 89
all 23520
imp 23521 89
imp 23522 89
imp 23517 23523
imp 23524 89
imp 23525 89
imp 2424 23526
imp 23527 89
imp 23528 89
imp 266 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
imp 23534 89
all 23535
imp 23536 89
imp 23537 16418
imp 23513 23538
= 388 2587
imp 23540 89
all 23541
imp 23542 89
+ 2592 112
= 17 23544
imp 23545 89
all 23546
imp 23547 89
imp 23548 89
imp 23543 23549
imp 23550 89
imp 23551 89
imp 15012 23552
imp 23553 89
imp 23554 89
imp 266 23555
imp 23556 89
imp 23557 89
all 23558
imp 23559 89
imp 23560 89
all 23561
imp 23562 89
imp 23563 104
imp 15154 23564
all 23565
spec 1451 267 3839
spec 23566 389 23567
spec 23539 17 23568
mp 23489 23569 3839
mp 1157 23570 3839
subst 12534 389 17 23571 12536
* 11652 341
= 23573 112
= 3016 1169
imp 23575 89
all 23576
imp 23577 89
+ 1174 312
= 17 23579
imp 23580 89
all 23581
imp 23582 89
imp 23583 89
imp 23578 23584
imp 23585 89
imp 23586 89
imp 1165 23587
imp 23588 89
imp 23589 89
imp 266 23590
imp 23591 89
imp 23592 89
all 23593
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 8700 89
imp 1128 23599
imp 23600 89
imp 23601 89
imp 266 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
all 23608
imp 23609 89
imp 23610 11657
imp 23489 23611
imp 23537 104
imp 2452 23613
all 23614
spec 1451 341 3839
spec 23615 248 23616
spec 23612 5 23617
mp 23598 23618 3839
mp 1194 23619 3839
subst 11656 248 5 23620 11888
* 70 341
= 23622 112
imp 10079 89
imp 1520 23624
imp 23625 89
imp 23626 89
imp 266 23627
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
imp 23632 89
all 23633
imp 23634 89
= 3016 1488
imp 23636 89
all 23637
imp 23638 89
+ 1493 312
= 17 23640
imp 23641 89
all 23642
imp 23643 89
imp 23644 89
imp 23639 23645
imp 23646 89
imp 23647 89
imp 1485 23648
imp 23649 89
imp 23650 89
imp 266 23651
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
imp 23656 89
all 23657
imp 23658 89
imp 15091 11997
imp 23659 23660
imp 8270 89
imp 1165 23662
imp 23663 89
imp 23664 89
imp 266 23665
imp 23666 89
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
all 23671
imp 23672 89
imp 23673 104
imp 1194 23674
all 23675
spec 1451 351 3839
spec 23676 127 23677
spec 23661 1 23678
mp 23635 23679 3839
imp 744 306
all 23681
all 23682
= 350 12078
imp 23684 89
all 23685
imp 23686 89
+ 12083 127
= 17 23688
imp 23689 89
all 23690
imp 23691 89
imp 23692 89
imp 23687 23693
imp 23694 89
imp 23695 89
imp 23683 23696
imp 23697 89
imp 23698 89
imp 266 23699
imp 23700 89
imp 23701 89
all 23702
imp 23703 89
imp 23704 89
all 23705
imp 23706 89
+ 341 351
= 1119 23708
+ 1 127
= 23710 6355
= 127 312
imp 23711 23712
= 23264 13
= 248 5
imp 23714 23715
all 23716
spec 46 112 3839
spec 23717 351 23718
spec 23713 341 23719
+ 267 127
= 23721 1
+ 267 312
= 1 23723
refl 23708
law 23725
subst 23724 23708 267 3839 23726
subst 23722 267 23708 23727 3839
mp 23709 23720 23728
subst 23707 112 351 23729 3839
mp 15001 23680 23730
subst 11894 127 1 23731 12108
subst 23623 1 127 23732 3839
subst 23574 5 248 23621 23733
subst 23465 17 389 23572 23734
intro 23735
mp 1196 3839 3839
intro 23737
intro 23738
mp 1198 3839 23739
intro 23740
dne 23741
mp 1196 23736 23742
intro 23743
mp 417 3839 3839
intro 23745
intro 23746
mp 1198 3839 23747
intro 23748
dne 23749
mp 417 23744 23750
intro 23751
mp 1199 3839 3839
intro 23753
intro 23754
mp 1201 3839 23755
intro 23756
dne 23757
mp 1199 23752 23758
intro 23759
mp 1194 3839 3839
intro 23761
intro 23762
mp 1201 3839 23763
intro 23764
dne 23765
mp 1194 23760 23766
intro 23767
mp 1202 3839 3839
intro 23769
intro 23770
mp 1204 3839 23771
intro 23772
dne 23773
mp 1202 23768 23774
intro 23775
mp 1157 3839 3839
intro 23777
intro 23778
mp 1204 3839 23779
intro 23780
dne 23781
mp 1157 23776 23782
intro 23783
mp 1205 3839 3839
intro 23785
intro 23786
mp 1207 3839 23787
intro 23788
dne 23789
mp 1205 23784 23790
intro 23791
mp 1120 3839 3839
intro 23793
intro 23794
mp 1207 3839 23795
intro 23796
dne 23797
mp 1120 23792 23798
intro 23799
mp 1208 23800 3839
mp 23463 3839 23801
intro 23802
gen 23803
mp 1210 3839 23804
intro 23805
dne 23806
mp 23461 3839 23807
intro 23808
gen 23809
mp 1213 3839 23810
intro 23811
dne 23812
mp 23458 3839 23813
intro 23814
gen 23815
mp 1216 3839 23816
intro 23817
dne 23818
mp 23457 3839 23819
intro 23820
gen 23821
mp 1219 23456 23822
intro 23823
dne 23824
intro 23825
intro 23826
intro 23827
intro 23828
intro 23829
gen 23830
gen 23831
gen 23832
gen 23833
gen 23834
gen 23835
gen 23836
mp 1464 23446 23837
intro 23838
imp 19838 12684
imp 23840 89
imp 23841 89
imp 266 23842
imp 23843 89
imp 23844 89
all 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
imp 19849 104
imp 23850 23851
all 23852
all 23853
imp 1451 23854
all 23855
imp 1351 104
imp 1292 23857
all 23858
all 23859
ind 1451
spec 1353 5 3839
mp 1292 23862 3839
subst 6319 51 1 19830 23863
intro 23864
intro 23865
gen 23866
gen 23867
mp 23860 23861 23868
= 17 541
imp 23870 89
imp 417 23871
imp 23872 89
imp 23873 89
all 23874
imp 12823 306
all 23876
all 23877
imp 23878 12843
imp 23879 89
imp 23880 89
imp 266 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
imp 23886 89
all 23887
imp 23888 89
= 5 799
imp 23890 89
imp 14768 23891
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
imp 23889 23896
spec 1422 17 3839
spec 23897 5 23898
mp 23850 23899 3839
= 17 799
imp 23901 89
imp 14768 23902
imp 23903 89
imp 23904 89
all 23905
imp 23878 12953
imp 23907 89
imp 23908 89
imp 266 23909
imp 23910 89
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
all 23915
imp 23916 89
imp 14298 12988
imp 23918 89
imp 23919 89
imp 266 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
= 5 20000
imp 23929 89
imp 15378 23930
imp 23931 89
imp 23932 89
all 23933
imp 23934 89
imp 23928 23935
spec 1422 112 3839
spec 23936 5 23937
mp 23917 23938 3839
= 13191 1
mp 23901 3839 3839
intro 23941
intro 23942
mp 23903 3839 23943
intro 23944
dne 23945
subst 13078 17 799 23946 13086
= 13191 20000
imp 15378 6319
imp 340 23949
imp 14935 104
imp 1830 23951
all 23952
spec 23953 5 3839
spec 23950 1 23954
= 112 796
imp 23956 89
imp 379 23957
mp 379 3839 3839
intro 23959
intro 23960
mp 23958 3839 23961
intro 23962
dne 23963
mp 379 23955 23964
mp 14768 3839 3839
intro 23966
intro 23967
mp 23903 3839 23968
intro 23969
dne 23970
mp 14768 23965 23971
refl 796
law 23973
subst 23948 5 1 23972 23974
subst 23940 799 17 23947 23975
mp 23956 3839 3839
intro 23977
intro 23978
mp 23958 3839 23979
intro 23980
dne 23981
subst 10117 796 17 23976 23982
mp 10010 3839 23983
intro 23984
gen 23985
mp 23906 23939 23986
intro 23987
dne 23988
mp 37 3839 23989
intro 23990
gen 23991
mp 23875 23900 23992
intro 23993
dne 23994
intro 23995
intro 23996
gen 23997
gen 23998
intro 23999
gen 24000
mp 23856 23869 24001
mp 1452 23839 24002
intro 24003
imp 23875 89
= 112 799
imp 24006 89
imp 14768 24007
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
= 127 20000
imp 24013 89
imp 15378 24014
imp 24015 89
imp 24016 89
all 24017
imp 24018 89
spec 24017 1 3839
= 389 298
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 296 24025
imp 24026 89
imp 13243 24027
imp 383 24028
all 24029
all 24030
imp 24031 13267
imp 24032 89
imp 24033 89
imp 13236 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
spec 14766 17 3839
= 289 13293
imp 24041 89
all 24042
imp 24043 89
+ 13298 287
= 248 24045
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 24044 24050
imp 24051 89
imp 972 24052
imp 1382 24053
all 24054
all 24055
imp 24056 13206
imp 24057 89
imp 24058 89
imp 13291 24059
imp 24060 89
spec 24037 5 3839
+ 12078 1
= 24063 13336
imp 24064 89
all 24065
imp 24066 89
+ 13341 12077
= 389 24068
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
imp 24067 24073
imp 24074 89
imp 13334 24075
imp 13321 24076
= 289 13353
imp 24078 89
all 24079
imp 24080 89
+ 13358 287
= 351 24082
imp 24083 89
all 24084
imp 24085 89
imp 24086 89
imp 24081 24087
imp 24088 89
imp 759 24089
imp 12968 24090
all 24091
spec 24092 5 3839
spec 24077 1 24093
mp 12665 24094 13393
mp 972 24095 3839
intro 24096
intro 24097
gen 24098
gen 24099
mp 24056 3839 24100
mp 13205 24101 3839
intro 24102
mp 24058 13317 24103
intro 24104
mp 24061 24062 24105
intro 24106
mp 24039 24040 24107
intro 24108
mp 14768 3839 24109
+ 1387 1
= 24111 13411
imp 24112 89
all 24113
imp 24114 89
+ 13416 1386
= 112 24116
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
imp 24115 24121
imp 24122 89
spec 13465 799 13534
mp 13436 24124 3839
+ 392 1
= 24126 13438
imp 24127 89
all 24128
imp 24129 89
+ 13443 391
= 127 24131
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
imp 24130 24136
imp 24137 89
imp 13559 24138
imp 13544 24139
imp 12665 24053
all 24141
spec 24142 127 3839
spec 24140 1 24143
mp 13540 24144 13578
mp 13205 24145 3839
mp 24123 24125 24146
mp 24006 24110 24147
intro 24148
mp 24009 24020 24149
intro 24150
mp 24019 3839 24151
intro 24152
gen 24153
mp 13207 13221 24154
intro 24155
dne 24156
intro 24157
mp 1368 3839 13595
intro 24159
dne 24160
mp 1366 24158 24161
intro 24162
mp 1004 3839 3839
intro 24164
intro 24165
mp 1368 3839 24166
intro 24167
dne 24168
mp 1004 24163 24169
intro 24170
mp 1369 3839 3839
intro 24172
intro 24173
mp 1371 3839 24174
intro 24175
dne 24176
mp 1369 24171 24177
intro 24178
mp 1371 3839 13619
intro 24180
dne 24181
mp 266 24179 24182
intro 24183
mp 1372 24184 3839
mp 24012 3839 24185
intro 24186
gen 24187
mp 1374 3839 24188
intro 24189
dne 24190
mp 24005 3839 24191
intro 24192
gen 24193
mp 1377 3839 24194
intro 24195
dne 24196
intro 24197
gen 24198
gen 24199
mp 1423 24004 24200
intro 24201
mp 1341 3839 13731
intro 24203
dne 24204
mp 1339 13728 24205
intro 24206
mp 457 3839 3839
intro 24208
intro 24209
mp 1341 3839 24210
intro 24211
dne 24212
mp 457 24207 24213
intro 24214
mp 1342 3839 3839
intro 24216
intro 24217
mp 1344 3839 24218
intro 24219
dne 24220
mp 1342 24215 24221
intro 24222
mp 1344 3839 13619
intro 24224
dne 24225
mp 266 24223 24226
intro 24227
mp 1345 24228 3839
mp 10245 3839 24229
intro 24230
gen 24231
mp 1347 3839 24232
intro 24233
dne 24234
mp 13644 3839 24235
intro 24236
gen 24237
mp 1350 3839 24238
intro 24239
dne 24240
intro 24241
gen 24242
mp 1354 24202 24243
intro 24244
imp 204 89
spec 790 1 3839
spec 789 5 24247
mp 24246 24248 3839
mp 186 3839 24249
intro 24250
dne 24251
intro 24252
gen 24253
gen 24254
mp 1327 24245 24255
intro 24256
* 55 51
= 24258 1
+ 0 5
= 24260 5
+ 0 17
= 24262 17
= 24258 5
imp 14625 1241
imp 1080 1301
imp 24266 89
imp 24267 89
imp 14631 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
imp 24273 89
all 24274
imp 24275 89
imp 24276 89
all 24277
imp 24278 89
imp 24279 89
all 24280
imp 24281 89
imp 14630 24282
imp 24283 89
imp 24265 24284
imp 24285 89
imp 24264 24286
imp 1412 24287
imp 469 24288
imp 1447 24289
imp 24263 24290
= 1243 112
= 350 0
imp 24293 89
all 24294
imp 24295 89
imp 24296 1241
= 2 127
imp 24298 89
all 24299
imp 24300 89
= 1243 351
imp 1806 1301
imp 24303 89
imp 24304 89
imp 24302 24305
imp 24306 89
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
all 24311
imp 24312 89
imp 24313 89
all 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 24301 24319
imp 24320 89
imp 24297 24321
imp 24322 89
imp 1294 24323
imp 417 24324
imp 1292 24325
imp 18889 24326
imp 24292 24327
all 24328
+ 0 127
= 24330 127
= 311 0
imp 24332 89
all 24333
imp 24334 89
imp 24335 1241
= 2 248
imp 24337 89
all 24338
imp 24339 89
= 1243 312
imp 1513 1301
imp 24342 89
imp 24343 89
imp 24341 24344
imp 24345 89
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
all 24353
imp 24354 89
imp 24355 89
all 24356
imp 24357 89
imp 24340 24358
imp 24359 89
imp 24336 24360
imp 24361 89
imp 1294 24362
imp 14768 24363
imp 1292 24364
imp 1268 24365
imp 24331 24366
all 24367
all 24368
= 10014 0
imp 24370 89
all 24371
imp 24372 89
imp 24373 1241
= 2 389
imp 24375 89
all 24376
imp 24377 89
= 1243 341
imp 14836 1301
imp 24380 89
imp 24381 89
imp 24379 24382
imp 24383 89
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
all 24391
imp 24392 89
imp 24393 89
all 24394
imp 24395 89
imp 24378 24396
imp 24397 89
imp 24374 24398
imp 24399 89
imp 1294 24400
imp 417 24401
imp 1292 24402
imp 340 24403
imp 14543 24404
all 24405
all 24406
all 24407
= 1107 0
imp 24409 89
all 24410
imp 24411 89
imp 24412 1112
= 2 351
imp 24414 89
all 24415
imp 24416 89
= 1243 267
imp 1292 1200
imp 24419 89
imp 24420 89
imp 1157 24421
imp 24422 89
imp 24423 89
imp 24418 24424
imp 24425 89
imp 24426 89
all 24427
imp 24428 89
imp 24429 89
all 24430
imp 24431 89
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 24417 24438
imp 24439 89
imp 24413 24440
imp 24441 89
imp 1106 24442
imp 417 24443
imp 1292 24444
imp 1080 24445
imp 14631 24446
all 24447
all 24448
all 24449
all 24450
spec 19070 0 19071
spec 24451 51 24452
spec 24408 5 24453
spec 24369 1 24454
spec 24329 51 24455
spec 24291 1 24456
spec 3 5 3839
mp 24261 24457 24458
mp 997 24459 3839
mp 469 24460 3839
mp 997 24461 3839
* 252 51
= 24463 1
= 24463 52
refl 24258
law 24466
subst 24465 55 1 22831 24467
subst 24464 52 1 19087 24468
mp 24259 24462 24469
mp 14564 3839 24470
intro 24471
gen 24472
mp 1040 18822 24473
intro 24474
dne 24475
gen 24476
mp 1323 24257 24477
intro 24478
spec 181 389 3839
= 3804 5
imp 24481 89
all 24482
imp 24483 89
imp 24484 12607
imp 15336 24485
= 3811 17
imp 24487 89
all 24488
imp 24489 89
= 3811 5
imp 24491 89
all 24492
imp 24493 89
imp 108 24494
imp 24490 24495
all 24496
spec 125 390 3839
spec 24497 248 24498
spec 24486 389 24499
mp 1111 24500 3839
mp 1118 24501 23455
mp 19024 24480 24502
intro 24503
dne 24504
intro 24505
mp 1113 3839 24506
+ 312 389
= 24508 341
imp 14935 2455
imp 24510 89
imp 24511 89
imp 2257 24512
imp 24513 89
imp 24514 89
imp 14836 24515
imp 24516 89
imp 24517 89
imp 24509 24518
imp 24519 89
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
all 24524
imp 24525 89
imp 24526 89
all 24527
imp 24528 89
spec 1218 112 3839
+ 351 248
= 24531 312
imp 21280 89
imp 15378 24533
imp 24534 89
imp 24535 89
imp 1548 24536
imp 24537 89
imp 24538 89
imp 14989 24539
imp 24540 89
imp 24541 89
imp 24532 24542
imp 24543 89
imp 24544 89
all 24545
imp 24546 89
imp 24547 89
all 24548
imp 24549 89
spec 24527 17 3839
= 17331 351
imp 21272 89
imp 14768 24553
imp 24554 89
imp 24555 89
imp 1080 24556
imp 24557 89
imp 24558 89
imp 14924 24559
imp 24560 89
imp 24561 89
imp 24552 24562
imp 24563 89
imp 24564 89
all 24565
imp 24566 89
spec 24548 5 3839
spec 24565 1 3839
mp 1044 3839 3839
mp 1080 3839 3839
mp 1104 3839 3839
mp 1106 23745 3839
intro 24573
mp 1627 24572 24574
intro 24575
mp 1744 24571 24576
intro 24577
mp 1747 24570 24578
intro 24579
mp 1750 24569 24580
intro 24581
mp 24567 24568 24582
intro 24583
mp 24550 24551 24584
intro 24585
mp 24529 24530 24586
intro 24587
intro 24588
mp 1221 24507 24589
intro 24590
intro 24591
intro 24592
intro 24593
intro 24594
intro 24595
gen 24596
gen 24597
gen 24598
gen 24599
gen 24600
gen 24601
gen 24602
mp 1236 24479 24603
intro 24604
imp 1378 89
all 24606
imp 24607 89
imp 1041 24608
all 24609
imp 1351 89
all 24611
imp 24612 89
ind 1041
spec 24611 51 3839
mp 469 24615 3839
intro 24616
mp 24613 24614 24617
imp 19849 89
all 24619
imp 24620 89
spec 24619 58 3839
* 310 112
s 24623
+ 24624 1
= 24625 12670
imp 24626 89
all 24627
imp 24628 89
+ 12675 24623
= 17 24630
imp 24631 89
all 24632
imp 24633 89
imp 24634 89
imp 24629 24635
imp 24636 89
imp 24637 89
imp 19838 24638
imp 24639 89
imp 24640 89
imp 266 24641
imp 24642 89
imp 24643 89
all 24644
imp 24645 89
imp 24646 89
all 24647
imp 24648 89
imp 1412 24649
spec 1037 5 3839
spec 24650 1 24651
mp 997 24652 3839
mp 1035 24622 24653
intro 24654
mp 24621 3839 24655
intro 24656
gen 24657
mp 1040 3839 24658
intro 24659
dne 24660
intro 24661
gen 24662
mp 24610 24618 24663
mp 1042 24605 24664
intro 24665
* 310 127
s 24667
+ 24668 1
= 24669 12670
imp 24670 89
all 24671
imp 24672 89
+ 12675 24667
= 17 24674
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
imp 24673 24679
imp 24680 89
imp 24681 89
imp 19838 24682
imp 24683 89
imp 24684 89
imp 266 24685
imp 24686 89
imp 24687 89
all 24688
imp 24689 89
imp 24690 89
all 24691
imp 24692 89
* 390 248
s 24694
+ 24695 1
= 24696 12829
imp 24697 89
all 24698
imp 24699 89
+ 12834 24694
= 17 24701
imp 24702 89
all 24703
imp 24704 89
imp 24705 89
imp 24700 24706
imp 24707 89
imp 24708 89
imp 23878 24709
imp 24710 89
imp 24711 89
imp 266 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 24708 15837
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
all 24726
* 387 17
spec 15857 24728 15882
* 352 389
s 24730
+ 24731 1
= 24732 12974
imp 24733 89
all 24734
imp 24735 89
+ 12979 24730
= 17 24737
imp 24738 89
all 24739
imp 24740 89
imp 24741 89
imp 24736 24742
imp 24743 89
imp 24744 89
imp 14298 24745
imp 24746 89
imp 24747 89
imp 266 24748
imp 24749 89
imp 24750 89
all 24751
imp 24752 89
imp 24753 89
all 24754
imp 24755 89
* 313 351
s 24757
+ 24758 1
= 24759 14466
imp 24760 89
all 24761
imp 24762 89
+ 14471 24757
= 17 24764
imp 24765 89
all 24766
imp 24767 89
imp 24768 89
imp 24763 24769
imp 24770 89
imp 24771 89
imp 14463 24772
imp 24773 89
imp 24774 89
imp 266 24775
imp 24776 89
imp 24777 89
all 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
= 248 298
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
imp 296 24788
imp 24789 89
imp 13214 24790
imp 12968 24791
all 24792
all 24793
= 112 24737
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
imp 24736 24799
imp 24800 89
imp 24801 89
imp 24794 24802
imp 24803 89
imp 24804 89
imp 15947 24805
imp 24806 89
imp 24807 89
all 24808
imp 24809 89
spec 24781 5 3839
spec 24808 1 3839
= 289 16023
imp 24813 89
all 24814
imp 24815 89
+ 16028 287
= 389 24817
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
imp 24816 24822
imp 24823 89
spec 16073 58 16078
mp 16040 24825 16087
= 24063 16046
imp 24827 89
all 24828
imp 24829 89
+ 16051 12077
= 351 24831
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
imp 24830 24836
imp 24837 89
imp 16107 24838
imp 16092 24839
= 289 16123
imp 24841 89
all 24842
imp 24843 89
+ 16128 287
= 312 24845
imp 24846 89
all 24847
imp 24848 89
imp 24849 89
imp 24844 24850
imp 24851 89
imp 925 24852
imp 271 24853
all 24854
spec 24855 5 3839
spec 24840 1 24856
mp 383 24857 3839
mp 15832 24858 16301
mp 24824 24826 24859
intro 24860
mp 383 24861 16323
mp 305 3839 24862
intro 24863
* 6 17
s 24865
+ 24866 1
= 24867 16331
imp 24868 89
all 24869
imp 24870 89
+ 16336 24865
= 248 24872
imp 24873 89
all 24874
imp 24875 89
imp 24876 89
imp 24871 24877
imp 24878 89
+ 1055 1
= 24880 16350
imp 24881 89
all 24882
imp 24883 89
+ 16355 1054
= 248 24885
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
imp 24884 24890
imp 24891 89
subst 24892 389 1 16551 3839
subst 24879 351 5 16348 24893
mp 305 3839 24894
intro 24895
mp 16021 24864 24896
intro 24897
dne 24898
intro 24899
intro 24900
gen 24901
gen 24902
mp 23878 3839 24903
mp 24708 24904 3839
intro 24905
mp 24711 16019 24906
intro 24907
mp 24714 24812 24908
intro 24909
mp 24810 24811 24910
intro 24911
intro 24912
mp 24721 3839 16575
intro 24914
dne 24915
mp 15836 24913 24916
intro 24917
mp 24708 3839 3839
intro 24919
intro 24920
mp 24721 3839 24921
intro 24922
dne 24923
mp 24708 24918 24924
intro 24925
mp 24722 24926 3839
mp 24783 3839 24927
intro 24928
gen 24929
mp 24724 3839 24930
intro 24931
dne 24932
mp 24756 3839 24933
intro 24934
gen 24935
mp 24727 24729 24936
intro 24937
dne 24938
intro 24939
mp 987 3839 16605
intro 24941
dne 24942
mp 906 24940 24943
intro 24944
mp 985 3839 3839
intro 24946
intro 24947
mp 987 3839 24948
intro 24949
dne 24950
mp 985 24945 24951
intro 24952
mp 988 3839 3839
intro 24954
intro 24955
mp 990 3839 24956
intro 24957
dne 24958
mp 988 24953 24959
intro 24960
mp 990 3839 13619
intro 24962
dne 24963
mp 266 24961 24964
intro 24965
mp 991 24966 3839
mp 24720 3839 24967
intro 24968
gen 24969
mp 993 3839 24970
intro 24971
dne 24972
mp 24693 3839 24973
intro 24974
gen 24975
mp 996 3839 24976
intro 24977
dne 24978
intro 24979
gen 24980
gen 24981
mp 1038 24666 24982
intro 24983
* 387 351
s 24985
= 7 24986
imp 24987 89
all 24988
imp 24989 89
* 1 24986
+ 24991 5
= 312 24992
imp 24993 89
all 24994
imp 24995 89
imp 24996 89
imp 24990 24997
imp 24998 89
imp 24999 89
all 25000
imp 957 89
all 25002
imp 25003 89
= 267 279
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
imp 277 25009
imp 25010 89
imp 25011 89
all 25012
imp 25013 89
all 25014
spec 573 389 3839
spec 25015 248 25016
spec 25004 5 25017
= 169 24986
imp 25019 89
all 25020
imp 25021 89
+ 24991 17
= 312 25023
imp 25024 89
all 25025
imp 25026 89
imp 25027 89
imp 25022 25028
imp 25029 89
* 349 312
s 25031
= 7 25032
imp 25033 89
all 25034
imp 25035 89
* 1 25032
+ 25037 5
= 341 25038
imp 25039 89
all 25040
imp 25041 89
imp 25042 89
imp 25036 25043
imp 25044 89
* 349 389
s 25046
= 169 25047
imp 25048 89
all 25049
imp 25050 89
* 1 25047
+ 25052 17
= 351 25053
imp 25054 89
all 25055
imp 25056 89
imp 25057 89
imp 25051 25058
imp 25059 89
= 7 25047
imp 25061 89
all 25062
imp 25063 89
+ 25052 5
= 351 25065
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
imp 25064 25070
imp 25071 89
imp 25072 104
imp 25060 25073
* 310 351
s 25075
= 169 25076
imp 25077 89
all 25078
imp 25079 89
* 1 25076
+ 25081 17
= 312 25082
imp 25083 89
all 25084
imp 25085 89
imp 25086 89
imp 25080 25087
imp 25088 89
= 7 25076
imp 25090 89
all 25091
imp 25092 89
+ 25081 5
= 312 25094
imp 25095 89
all 25096
imp 25097 89
imp 25098 89
imp 25093 25099
imp 25100 89
imp 25101 104
imp 25089 25102
all 25103
* 387 312
s 25105
= 169 25106
imp 25107 89
all 25108
imp 25109 89
* 1 25106
+ 25111 17
= 341 25112
imp 25113 89
all 25114
imp 25115 89
imp 25116 89
imp 25110 25117
imp 25118 89
= 7 25106
imp 25120 89
all 25121
imp 25122 89
+ 25111 5
= 341 25124
imp 25125 89
all 25126
imp 25127 89
imp 25128 89
imp 25123 25129
imp 25130 89
imp 25131 104
imp 25119 25132
all 25133
all 25134
= 267 695
imp 25136 89
all 25137
imp 25138 89
imp 25139 89
imp 693 25140
imp 25141 89
= 267 845
imp 25143 89
all 25144
imp 25145 89
imp 25146 89
imp 844 25147
imp 25148 89
imp 25149 104
imp 25142 25150
all 25151
all 25152
all 25153
spec 858 248 3839
spec 25154 127 25155
spec 25135 17 25156
spec 25104 1 25157
spec 25074 5 25158
imp 25045 25072
imp 1587 25160
imp 910 16169
all 25162
spec 25163 17 3839
spec 25161 1 25164
mp 1921 25165 3839
mp 24999 25166 3839
mp 13334 25159 25167
mp 13507 25168 3839
subst 25045 1 5 25169 3839
mp 25030 3839 25170
intro 25171
gen 25172
mp 25001 25018 25173
intro 25174
dne 25175
intro 25176
intro 25177
intro 25178
gen 25179
gen 25180
gen 25181
gen 25182
gen 25183
gen 25184
gen 25185
mp 982 24984 25186
intro 25187
imp 601 522
imp 483 25189
all 25190
+ 248 17
+ 25192 1
= 25193 5
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
imp 25191 25198
imp 25199 89
imp 25200 89
imp 483 25201
imp 25202 89
imp 25203 89
all 25204
+ 1781 1
= 25206 5
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
imp 525 25211
imp 25212 89
imp 25213 89
imp 483 25214
imp 25215 89
imp 25216 89
all 25217
imp 25218 89
spec 535 113 3839
spec 25219 5 25220
imp 957 286
imp 1382 25222
all 25223
all 25224
imp 25225 89
imp 1435 25226
imp 25227 89
imp 25228 89
all 25229
imp 25230 89
imp 25231 89
all 25232
imp 25233 89
imp 925 878
imp 910 25235
all 25236
all 25237
imp 25238 89
all 25239
= 2190 5
imp 25241 89
all 25242
imp 25243 89
imp 17770 522
imp 483 25245
all 25246
= 1114 5
imp 25248 89
all 25249
imp 25250 89
imp 957 878
imp 1382 25252
all 25253
all 25254
imp 25255 89
all 25256
imp 25257 89
imp 25251 25258
imp 25247 25259
imp 483 25260
imp 16168 878
imp 744 25262
all 25263
all 25264
imp 25265 89
all 25266
imp 25267 89
imp 24484 25268
imp 525 25269
imp 483 25270
all 25271
= 1045 752
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
imp 750 25277
imp 25278 89
imp 25279 878
imp 744 25280
all 25281
all 25282
imp 25283 89
all 25284
imp 25285 89
imp 12611 25286
imp 525 25287
imp 483 25288
all 25289
all 25290
spec 891 127 3839
spec 25291 112 25292
spec 25272 17 25293
spec 25261 1 25294
mp 483 25295 3839
mp 25191 25296 3839
= 2190 25192
imp 25298 89
all 25299
imp 25300 89
= 1114 1781
imp 25302 89
all 25303
imp 25304 89
imp 25210 25251
imp 25305 25306
= 3804 17
imp 25308 89
all 25309
imp 25310 89
imp 108 24484
imp 25311 25312
all 25313
spec 125 127 3839
spec 25314 21180 25315
spec 25307 1 25316
= 21180 21180
spec 25299 5 3839
refl 21180
law 25320
mp 25318 25319 25321
intro 25322
mp 25301 25317 25323
mp 25197 25324 3839
mp 25244 25297 25325
imp 16168 286
imp 383 25327
all 25328
all 25329
imp 25330 89
imp 18877 25331
imp 25332 89
imp 25333 89
all 25334
imp 25335 89
imp 25336 89
all 25337
imp 25338 89
= 350 24624
imp 25340 89
all 25341
imp 25342 89
* 1 24624
+ 25344 127
= 5 25345
imp 25346 89
all 25347
imp 25348 89
imp 25349 89
imp 25343 25350
imp 25351 89
= 127 15825
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
imp 15823 25357
imp 25358 89
= 112 15825
imp 25360 89
all 25361
imp 25362 89
imp 25363 89
imp 15823 25364
imp 25365 89
imp 25359 25366
imp 1382 25367
all 25368
all 25369
imp 25370 89
imp 25352 25371
imp 25372 89
imp 25373 89
all 25374
imp 17770 649
imp 483 25376
all 25377
= 8 389
imp 25379 89
all 25380
imp 25381 89
imp 25382 730
imp 483 25383
all 25384
* 390 127
s 25386
= 169 25387
imp 25388 89
all 25389
imp 25390 89
* 1 25387
+ 25392 17
= 5 25393
imp 25394 89
all 25395
imp 25396 89
imp 25397 89
imp 25391 25398
imp 25399 89
= 248 752
imp 25401 89
all 25402
imp 25403 89
imp 25404 89
imp 750 25405
imp 25406 89
imp 25407 766
imp 383 25408
all 25409
all 25410
imp 25411 89
imp 25400 25412
imp 25413 89
imp 25414 89
all 25415
imp 25416 89
imp 518 25417
imp 25385 25418
imp 726 25419
imp 518 605
imp 483 25421
all 25422
= 5 13500
imp 25424 89
all 25425
imp 25426 89
imp 25427 89
imp 13499 25428
imp 25429 89
= 389 918
imp 25431 89
all 25432
imp 25433 89
imp 25434 89
imp 916 25435
imp 25436 89
= 112 918
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
imp 916 25442
imp 25443 89
imp 25437 25444
imp 744 25445
all 25446
all 25447
imp 25448 89
imp 25430 25449
imp 25450 89
imp 25451 89
all 25452
imp 25453 89
imp 601 25454
imp 25423 25455
imp 597 25456
all 25457
spec 782 1 3839
spec 781 5 25459
spec 25458 112 25460
spec 25420 17 25461
mp 479 25462 3839
mp 25378 25463 3839
= 25206 17
imp 25465 89
all 25466
imp 25467 89
= 113 1781
imp 25469 89
all 25470
imp 25471 89
= 128 2359
imp 25473 89
all 25474
imp 25475 89
+ 2359 1
= 25477 5
imp 25478 89
all 25479
imp 25480 89
imp 25481 863
imp 25476 25482
= 2190 17
imp 25484 89
all 25485
imp 25486 89
imp 108 25244
imp 25487 25488
all 25489
spec 125 17 3839
spec 25490 25192 25491
spec 25483 5 25492
+ 17 248
= 25494 25192
spec 25470 248 3839
+ 1 112
= 113 25497
spec 15 17 3839
spec 25498 248 25499
mp 25495 25496 25500
intro 25501
mp 25472 25493 25502
mp 25468 25503 3839
mp 117 25464 25504
= 10014 354
imp 25506 89
all 25507
imp 25508 89
+ 359 389
= 17 25510
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
imp 25509 25515
imp 25516 89
imp 16191 286
imp 345 25518
all 25519
all 25520
imp 25521 89
imp 25517 25522
imp 25523 89
imp 25524 89
all 25525
imp 25526 89
imp 25527 89
all 25528
imp 25529 89
spec 25528 1 3839
imp 957 25366
imp 1382 25532
all 25533
all 25534
imp 25535 89
imp 25352 25536
imp 25537 89
spec 25334 17 3839
mp 25352 3839 3839
= 248 16100
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
imp 16098 25545
imp 25546 89
= 127 16100
imp 25548 89
all 25549
imp 25550 89
imp 25551 89
imp 16098 25552
imp 25553 89
imp 25547 25554
imp 13375 25555
= 248 918
imp 25557 89
all 25558
imp 25559 89
imp 25560 89
imp 916 25561
imp 25562 89
imp 25437 25563
imp 345 25564
all 25565
spec 25566 5 3839
spec 25556 1 25567
mp 1382 25568 3839
* 387 341
s 25570
= 7 25571
imp 25572 89
all 25573
imp 25574 89
* 1 25571
+ 25576 5
= 267 25577
imp 25578 89
all 25579
imp 25580 89
imp 25581 89
imp 25575 25582
imp 25583 89
imp 25584 25547
imp 13375 25585
imp 16191 25437
imp 345 25587
all 25588
spec 25589 5 3839
spec 25586 1 25590
mp 1382 25591 3839
mp 957 25592 3839
mp 25359 25569 25593
intro 25594
intro 25595
gen 25596
gen 25597
mp 25535 25540 25598
intro 25599
mp 25538 25539 25600
intro 25601
mp 25336 25531 25602
intro 25603
intro 25604
mp 25370 3839 3839
intro 25606
intro 25607
mp 25372 3839 25608
intro 25609
dne 25610
mp 25370 25605 25611
intro 25612
intro 25540
intro 25614
mp 25372 3839 25615
intro 25616
dne 25617
mp 25352 25613 25618
intro 25619
mp 25373 25620 3839
mp 25530 3839 25621
intro 25622
gen 25623
mp 25375 25505 25624
intro 25625
dne 25626
mp 25339 3839 25627
intro 25628
gen 25629
mp 25240 25326 25630
intro 25631
dne 25632
intro 25633
mp 25197 3839 3839
intro 25635
intro 25636
mp 25199 3839 25637
intro 25638
dne 25639
mp 25197 25634 25640
intro 25641
mp 25191 3839 3839
intro 25643
intro 25644
mp 25199 3839 25645
intro 25646
dne 25647
mp 25191 25642 25648
intro 25649
mp 25200 3839 3839
intro 25651
intro 25652
mp 25202 3839 25653
intro 25654
dne 25655
mp 25200 25650 25656
intro 25657
mp 483 3839 3839
intro 25659
intro 25660
mp 25202 3839 25661
intro 25662
dne 25663
mp 483 25658 25664
intro 25665
mp 25203 25666 3839
mp 25234 3839 25667
intro 25668
gen 25669
mp 25205 25221 25670
intro 25671
dne 25672
gen 25673
gen 25674
gen 25675
gen 25676
mp 942 25188 25677
intro 25678
= 169 127
imp 25680 89
all 25681
imp 25682 89
imp 925 25366
imp 25683 25684
all 25685
all 25686
imp 25687 89
all 25688
imp 25689 89
imp 518 25690
all 25691
spec 25691 5 3839
spec 92 5 3839
mp 18827 25693 25694
intro 25695
= 169 349
imp 25697 89
all 25698
imp 25699 89
imp 25700 25684
all 25701
all 25702
imp 25703 89
all 25704
imp 25705 89
imp 656 25706
imp 25691 25707
all 25708
imp 454 879
all 25710
all 25711
imp 25712 89
all 25713
imp 25714 89
imp 14542 25715
ind 25691
= 0 279
imp 25718 89
all 25719
imp 25720 89
imp 25721 89
imp 277 25722
imp 25723 89
imp 15832 25724
imp 454 25725
all 25726
all 25727
spec 25713 0 3839
mp 25728 25729 16839
intro 25730
intro 25731
mp 25716 25717 25732
mp 518 3839 3839
= 169 310
imp 25735 89
all 25736
imp 25737 89
imp 957 766
imp 25738 25739
all 25740
all 25741
imp 25742 89
all 25743
imp 25744 89
imp 16107 89
all 25746
imp 925 89
all 25748
imp 25749 89
= 341 279
imp 25751 89
all 25752
imp 25753 89
imp 25754 89
imp 277 25755
imp 25756 89
imp 25757 89
all 25758
imp 25759 89
all 25760
spec 573 248 3839
spec 25761 127 25762
spec 25750 5 25763
imp 16168 25444
imp 1001 25765
all 25766
all 25767
imp 25768 89
all 25769
imp 25770 89
* 349 248
s 25772
= 169 25773
imp 25774 89
all 25775
imp 25776 89
* 1 25773
+ 25778 17
= 5 25779
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
imp 25777 25784
imp 25785 89
imp 25563 25444
imp 910 25787
all 25788
all 25789
imp 25790 89
imp 25786 25791
imp 25792 89
imp 25793 89
all 25794
= 470 248
imp 25796 89
all 25797
imp 25798 89
= 59 389
imp 25800 89
all 25801
imp 25802 89
imp 17770 25803
imp 483 25804
all 25805
* 310 389
s 25807
= 169 25808
imp 25809 89
all 25810
imp 25811 89
* 1 25808
+ 25813 17
= 5 25814
imp 25815 89
all 25816
imp 25817 89
imp 25818 89
imp 25812 25819
imp 25820 89
= 389 950
imp 25822 89
all 25823
imp 25824 89
imp 25825 89
imp 948 25826
imp 25827 89
= 112 950
imp 25829 89
all 25830
imp 25831 89
imp 25832 89
imp 948 25833
imp 25834 89
imp 25828 25835
imp 1382 25836
all 25837
all 25838
imp 25839 89
imp 25821 25840
imp 25841 89
imp 25842 89
all 25843
imp 25844 89
imp 17770 25845
imp 25806 25846
imp 25799 25847
= 470 389
imp 25849 89
all 25850
imp 25851 89
= 59 351
imp 25853 89
all 25854
imp 25855 89
imp 518 25856
imp 483 25857
all 25858
= 5 25023
imp 25860 89
all 25861
imp 25862 89
imp 25863 89
imp 25022 25864
imp 25865 89
= 351 16161
imp 25867 89
all 25868
imp 25869 89
imp 25870 89
imp 16159 25871
imp 25872 89
= 112 16161
imp 25874 89
all 25875
imp 25876 89
imp 25877 89
imp 16159 25878
imp 25879 89
imp 25873 25880
imp 744 25881
all 25882
all 25883
imp 25884 89
imp 25866 25885
imp 25886 89
imp 25887 89
all 25888
imp 25889 89
imp 25382 25890
imp 25859 25891
imp 25852 25892
all 25893
= 312 752
imp 25895 89
all 25896
imp 25897 89
imp 25898 89
imp 750 25899
imp 25900 89
imp 25901 766
imp 744 25902
all 25903
all 25904
imp 25905 89
imp 740 25906
imp 25907 89
imp 25908 89
all 25909
imp 25910 89
imp 518 25911
imp 733 25912
imp 726 25913
all 25914
all 25915
spec 782 5 3839
spec 25916 112 25917
spec 25894 17 25918
spec 25848 1 25919
mp 597 25920 3839
= 8 351
imp 25922 89
all 25923
imp 25924 89
imp 25925 25803
imp 483 25926
spec 25927 1 3839
mp 483 25928 3839
imp 25244 108
imp 17023 25930
spec 125 1 3839
spec 124 112 25932
spec 25931 248 25933
mp 601 25934 3839
mp 14811 25935 3839
mp 25382 25929 25936
intro 25937
intro 25938
gen 25939
mp 608 25921 25940
= 3804 127
imp 25942 89
all 25943
imp 25944 89
imp 12611 108
imp 16308 25946
spec 124 389 25932
spec 25947 112 25948
* 349 351
s 25950
= 7 25951
imp 25952 89
all 25953
imp 25954 89
* 1 25951
+ 25956 5
= 312 25957
imp 25958 89
all 25959
imp 25960 89
imp 25961 89
imp 25955 25962
imp 25963 89
= 8 312
imp 25965 89
all 25966
imp 25967 89
imp 25964 25968
= 8 341
imp 25970 89
all 25971
imp 25972 89
imp 957 25973
all 25974
= 8 267
imp 25976 89
all 25977
imp 25978 89
imp 25011 25979
all 25980
all 25981
spec 787 389 3839
spec 25982 248 25983
spec 25975 17 25984
spec 25969 1 25985
mp 16107 25986 3839
mp 25925 25949 25987
mp 25945 25988 3839
mp 601 25941 25989
imp 16191 25835
imp 12665 25991
all 25992
all 25993
imp 25994 89
all 25995
imp 25996 89
spec 25995 1 3839
= 5 248
imp 25999 89
= 388 351
imp 26001 89
all 26002
imp 26003 89
= 389 25124
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
imp 25123 26009
imp 26010 89
= 127 25124
imp 26012 89
all 26013
imp 26014 89
imp 26015 89
imp 25123 26016
imp 26017 89
imp 26011 26018
imp 26004 26019
= 248 16161
imp 26021 89
all 26022
imp 26023 89
imp 26024 89
imp 16159 26025
imp 26026 89
imp 25873 26027
imp 383 26028
all 26029
spec 26030 5 3839
spec 26020 1 26031
mp 910 26032 3839
* 387 267
s 26034
= 7 26035
imp 26036 89
all 26037
imp 26038 89
* 1 26035
+ 26040 5
= 1045 26041
imp 26042 89
all 26043
imp 26044 89
imp 26045 89
imp 26039 26046
imp 26047 89
imp 26048 26011
imp 26004 26049
imp 16215 25873
imp 383 26051
all 26052
spec 26053 5 3839
spec 26050 1 26054
mp 910 26055 3839
mp 16168 26056 3839
mp 25563 26033 26057
intro 26058
spec 16311 248 16312
spec 16318 248 16319
mp 1001 26061 3839
mp 17125 26060 26062
mp 26000 26063 3839
mp 910 26059 26064
mp 25444 3839 26065
intro 26066
* 6 312
s 26068
= 169 26069
imp 26070 89
all 26071
imp 26072 89
* 1 26069
+ 26074 17
= 127 26075
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
imp 26073 26080
imp 26081 89
subst 16345 5 248 3839 16347
* 390 341
s 26084
= 7 26085
imp 26086 89
all 26087
imp 26088 89
* 1 26085
+ 26090 5
= 267 26091
imp 26092 89
all 26093
imp 26094 89
imp 26095 89
imp 26089 26096
imp 26097 89
* 352 312
s 26099
= 7 26100
imp 26101 89
all 26102
imp 26103 89
* 1 26100
+ 26105 5
= 127 26106
imp 26107 89
all 26108
imp 26109 89
imp 26110 89
imp 26104 26111
imp 26112 89
= 350 26085
imp 26114 89
all 26115
imp 26116 89
+ 26090 127
= 267 26118
imp 26119 89
all 26120
imp 26121 89
imp 26122 89
imp 26117 26123
imp 26124 89
* 352 267
s 26126
= 311 26127
imp 26128 89
all 26129
imp 26130 89
* 1 26127
+ 26132 248
= 1045 26133
imp 26134 89
all 26135
imp 26136 89
imp 26137 89
imp 26131 26138
imp 26139 89
= 7 26127
imp 26141 89
all 26142
imp 26143 89
+ 26132 5
= 1045 26145
imp 26146 89
all 26147
imp 26148 89
imp 26149 89
imp 26144 26150
imp 26151 89
imp 26152 10117
imp 26140 26153
* 313 1045
s 26155
= 169 26156
imp 26157 89
all 26158
imp 26159 89
* 1 26156
+ 26161 17
= 1166 26162
imp 26163 89
all 26164
imp 26165 89
imp 26166 89
imp 26160 26167
imp 26168 89
= 7 26156
imp 26170 89
all 26171
imp 26172 89
+ 26161 5
= 1166 26174
imp 26175 89
all 26176
imp 26177 89
imp 26178 89
imp 26173 26179
imp 26180 89
imp 26181 104
imp 26169 26182
all 26183
* 387 1166
s 26185
= 169 26186
imp 26187 89
all 26188
imp 26189 89
* 1 26186
+ 26191 17
= 1129 26192
imp 26193 89
all 26194
imp 26195 89
imp 26196 89
imp 26190 26197
imp 26198 89
= 7 26186
imp 26200 89
all 26201
imp 26202 89
+ 26191 5
= 1129 26204
imp 26205 89
all 26206
imp 26207 89
imp 26208 89
imp 26203 26209
imp 26210 89
imp 26211 104
imp 26199 26212
all 26213
all 26214
= 1158 695
imp 26216 89
all 26217
imp 26218 89
imp 26219 89
imp 693 26220
imp 26221 89
= 1158 845
imp 26223 89
all 26224
imp 26225 89
imp 26226 89
imp 844 26227
imp 26228 89
imp 26229 104
imp 26222 26230
all 26231
all 26232
all 26233
spec 858 341 3839
spec 26234 312 26235
spec 26215 248 26236
spec 26184 112 26237
spec 26154 1 26238
mp 26125 26239 3839
mp 26098 26240 3839
subst 26113 112 1 26241 3839
intro 26242
* 6 267
s 26244
= 169 26245
imp 26246 89
all 26247
imp 26248 89
* 1 26245
+ 26250 17
= 1045 26251
imp 26252 89
all 26253
imp 26254 89
imp 26255 89
imp 26249 26256
imp 26257 89
subst 11656 248 5 26083 11888
subst 26258 5 248 26259 3839
mp 26098 26243 26260
subst 26082 248 5 26083 26261
mp 25444 3839 26262
intro 26263
mp 26000 26067 26264
intro 26265
dne 26266
intro 26267
intro 26268
gen 26269
gen 26270
mp 25768 25998 26271
intro 26272
intro 26273
mp 25790 3839 3839
intro 26275
intro 26276
mp 25792 3839 26277
intro 26278
dne 26279
mp 25790 26274 26280
intro 26281
mp 25786 3839 3839
intro 26283
intro 26284
mp 25792 3839 26285
intro 26286
dne 26287
mp 25786 26282 26288
intro 26289
mp 25793 26290 3839
mp 25997 3839 26291
intro 26292
gen 26293
mp 25795 25990 26294
intro 26295
dne 26296
mp 25771 3839 26297
intro 26298
gen 26299
mp 25747 25764 26300
intro 26301
dne 26302
mp 25745 3839 26303
intro 26304
gen 26305
mp 25689 25734 26306
intro 26307
dne 26308
intro 26309
= 25 168
imp 26311 89
all 26312
imp 26313 89
imp 186 108
imp 26314 26315
spec 124 193 25932
spec 26316 17 26317
spec 102 1 3839
mp 102 26318 26319
mp 656 26320 3839
mp 518 26310 26321
intro 26322
intro 26323
gen 26324
mp 25709 25733 26325
mp 25692 25696 26326
intro 26327
intro 26328
intro 26329
gen 26330
gen 26331
gen 26332
gen 26333
mp 892 25679 26334
intro 26335
+ 703 5
= 26337 248
imp 26338 89
all 26339
imp 26340 89
imp 26341 89
imp 844 26342
imp 26343 89
+ 703 17
= 26345 248
imp 26346 89
all 26347
imp 26348 89
imp 26349 89
imp 693 26350
imp 26351 89
= 388 25773
imp 26353 89
all 26354
imp 26355 89
* 25773 1
+ 26357 112
= 26358 389
imp 26359 89
all 26360
imp 26361 89
imp 26362 89
imp 26356 26363
imp 26364 89
= 7 25773
imp 26366 89
all 26367
imp 26368 89
+ 26357 5
= 26370 389
imp 26371 89
all 26372
imp 26373 89
imp 26374 89
imp 26369 26375
imp 26376 89
imp 26377 6319
imp 26365 26378
* 25808 1
+ 26380 17
= 26381 351
imp 26382 89
all 26383
imp 26384 89
imp 26385 89
imp 25812 26386
imp 26387 89
= 7 25808
imp 26389 89
all 26390
imp 26391 89
+ 26380 5
= 26393 351
imp 26394 89
all 26395
imp 26396 89
imp 26397 89
imp 26392 26398
imp 26399 89
imp 26400 104
imp 26388 26401
all 26402
= 815 312
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
imp 814 26408
imp 26409 89
= 542 312
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
imp 540 26415
imp 26416 89
imp 26417 104
imp 26410 26418
all 26419
all 26420
spec 834 127 3839
spec 26421 272 26422
spec 26403 5 26423
spec 26379 1 26424
+ 25778 5
= 389 26426
imp 26427 89
all 26428
imp 26429 89
imp 26430 89
imp 26369 26431
imp 26432 89
imp 26433 26377
* 746 1
+ 26435 5
= 26436 351
imp 26437 89
all 26438
imp 26439 89
imp 26440 89
imp 750 26441
imp 26442 89
imp 759 26443
all 26444
= 312 279
imp 26446 89
all 26447
imp 26448 89
imp 26449 89
imp 277 26450
imp 26451 89
= 556 312
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
imp 277 26457
imp 26458 89
imp 26452 26459
all 26460
all 26461
spec 839 127 3839
spec 26462 112 26463
spec 26445 17 26464
spec 26434 5 26465
mp 702 26466 3839
mp 26352 26425 26467
spec 26434 1 26465
mp 852 26469 3839
mp 26344 26468 26470
intro 26471
intro 26472
gen 26473
gen 26474
gen 26475
gen 26476
gen 26477
mp 859 26336 26478
intro 26479
mp 277 3839 3839
intro 26481
intro 26482
mp 285 3839 26483
intro 26484
dne 26485
mp 277 3839 26486
mp 283 3839 3839
intro 26488
intro 26489
mp 285 3839 26490
intro 26491
dne 26492
spec 26347 1 3839
* 661 5
+ 26495 17
= 26496 1
subst 11894 127 279 3839 12108
= 26496 42
= 703 694
spec 66 273 3839
spec 26500 1 26501
refl 556
law 26503
subst 26499 555 278 26502 26504
subst 26497 279 127 26498 26505
mp 557 26494 26506
intro 26507
mp 26349 3839 26508
intro 26509
gen 26510
mp 282 26493 26511
intro 26512
dne 26513
mp 560 26487 26514
intro 26515
intro 26516
gen 26517
gen 26518
gen 26519
gen 26520
mp 840 26480 26521
intro 26522
imp 801 89
all 26524
+ 796 17
= 797 26526
= 23710 25497
imp 26528 19106
spec 23717 17 23718
spec 26529 796 26530
+ 13191 127
= 26532 1
+ 20000 112
+ 13191 112
= 26534 26535
imp 518 6319
imp 121 26537
spec 214 5 3839
spec 26538 1 26539
= 388 310
imp 26541 89
all 26542
imp 26543 89
+ 1386 112
= 26545 389
+ 20000 127
= 26547 389
imp 26548 204
imp 26546 26549
imp 17329 26550
+ 391 127
= 26552 351
+ 21401 248
= 26554 351
imp 26555 204
imp 26553 26556
imp 17457 26557
all 26558
= 10014 313
imp 26560 89
all 26561
imp 26562 89
+ 353 248
= 26564 312
+ 21263 17
= 26566 312
imp 26567 204
imp 26565 26568
imp 26563 26569
all 26570
all 26571
+ 314 112
= 26573 341
* 313 1
+ 26575 17
= 26576 341
imp 26577 204
imp 26574 26578
imp 18281 26579
all 26580
all 26581
all 26582
= 797 267
= 800 267
imp 26585 204
imp 26584 26586
imp 795 26587
all 26588
all 26589
all 26590
all 26591
spec 809 248 3839
spec 26592 127 26593
spec 26583 17 26594
spec 26572 112 26595
spec 26559 1 26596
spec 26551 5 26597
mp 26544 26598 3839
mp 801 26599 3839
mp 798 26600 3839
mp 108 26540 26601
= 26532 389
= 26534 389
imp 26604 518
imp 26603 26605
imp 17925 26606
+ 391 248
= 26608 351
+ 21401 127
= 26610 351
imp 26611 204
imp 26609 26612
imp 18054 26613
all 26614
+ 353 389
= 26616 312
imp 26617 26568
imp 18178 26618
all 26619
all 26620
spec 26583 112 26594
spec 26621 17 26622
spec 26615 5 26623
spec 26607 1 26624
mp 795 26625 3839
mp 798 26626 3839
mp 801 26627 3839
mp 204 26602 26628
subst 16345 5 1 26629 16347
subst 7533 1 5 26630 10002
refl 26526
law 26632
subst 26536 5 1 26631 26633
= 1 26545
refl 800
law 26636
subst 26635 800 248 3839 26637
subst 11657 800 26526 26634 26638
subst 26533 248 26526 26639 3839
mp 26527 26531 26640
mp 10010 3839 26641
intro 26642
gen 26643
mp 26525 3839 26644
intro 26645
dne 26646
mp 37 3839 26647
intro 26648
gen 26649
mp 818 3839 26650
intro 26651
dne 26652
intro 26653
mp 826 3839 3839
intro 26655
intro 26656
mp 828 3839 26657
intro 26658
dne 26659
mp 826 26654 26660
intro 26661
mp 540 3839 3839
intro 26663
intro 26664
mp 828 3839 26665
intro 26666
dne 26667
mp 540 26662 26668
intro 26669
mp 829 26670 3839
intro 26671
mp 819 3839 3839
intro 26673
intro 26674
mp 821 3839 26675
intro 26676
dne 26677
mp 819 26672 26678
intro 26679
mp 814 3839 3839
intro 26681
intro 26682
mp 821 3839 26683
intro 26684
dne 26685
mp 814 26680 26686
intro 26687
mp 822 26688 3839
intro 26689
intro 26690
gen 26691
gen 26692
gen 26693
gen 26694
mp 835 26523 26695
intro 26696
s 26532
+ 26698 1
= 26699 26532
imp 26700 89
all 26701
imp 26702 89
spec 181 797 3839
+ 26545 1
= 26705 26532
imp 26706 89
all 26707
imp 26708 89
= 26699 26545
imp 26710 89
all 26711
imp 26712 89
+ 13545 248
s 26714
+ 26715 1
+ 21033 127
= 26716 26717
imp 26718 89
all 26719
imp 26720 89
+ 26717 1
= 26722 5
imp 26723 89
all 26724
imp 26725 89
= 26716 5
imp 26727 89
all 26728
imp 26729 89
imp 26726 26730
imp 26721 26731
* 352 127
+ 26733 389
s 26734
+ 26735 1
= 26736 17
imp 26737 89
all 26738
imp 26739 89
= 26736 5
imp 26741 89
all 26742
imp 26743 89
imp 108 26744
imp 26740 26745
all 26746
s 797
spec 125 26748 3839
spec 26747 800 26749
spec 26732 797 26750
+ 13191 310
+ 26752 1
= 26753 26545
imp 26754 89
all 26755
imp 26756 89
= 26699 26752
imp 26758 89
all 26759
imp 26760 89
+ 13545 390
= 26716 26762
imp 26763 89
all 26764
imp 26765 89
+ 26762 1
= 26767 5
imp 26768 89
all 26769
imp 26770 89
imp 26771 26730
imp 26766 26772
+ 796 349
spec 26747 26774 26749
spec 26773 800 26775
+ 13191 349
+ 26777 1
= 26778 26752
imp 26779 89
all 26780
imp 26781 89
= 26699 26777
imp 26783 89
all 26784
imp 26785 89
+ 13545 310
= 26716 26787
imp 26788 89
all 26789
imp 26790 89
+ 26787 1
= 26792 5
imp 26793 89
all 26794
imp 26795 89
imp 26796 26730
imp 26791 26797
+ 796 387
spec 26747 26799 26749
spec 26798 26774 26800
= 26748 26799
= 26698 1
imp 26803 26730
spec 110 26748 3839
spec 26804 26799 26805
= 1 26777
addS 796 112
law 26808
refl 26799
law 26810
subst 26807 26799 26748 26809 26811
mp 26802 26806 26812
mp 26786 26801 26813
+ 13191 1
= 26815 13191
imp 26816 89
all 26817
imp 26818 89
+ 13545 1
= 26820 13545
imp 26821 89
all 26822
imp 26823 89
+ 13545 5
= 26792 26825
imp 26826 89
all 26827
imp 26828 89
imp 17765 26829
imp 26824 26830
+ 26733 1
= 26832 26733
imp 26833 89
all 26834
imp 26835 89
+ 26733 17
+ 26837 1
+ 26733 5
= 26838 26839
imp 26840 89
all 26841
imp 26842 89
imp 108 26843
imp 26836 26844
all 26845
+ 16491 1
= 26847 112
imp 26848 89
all 26849
imp 26850 89
+ 16491 17
+ 26852 1
= 26853 135
imp 26854 89
all 26855
imp 26856 89
imp 108 26857
imp 26851 26858
all 26859
all 26860
spec 144 796 3839
spec 26861 796 26862
spec 26846 387 26863
spec 26831 349 26864
spec 92 796 3839
mp 26819 26865 26866
mp 795 26867 3839
mp 26782 26814 26868
mp 26761 26776 26869
+ 1386 1
= 26871 26545
imp 26872 89
all 26873
imp 26874 89
= 26753 1386
imp 26876 89
all 26877
imp 26878 89
= 26767 21033
imp 26880 89
all 26881
imp 26882 89
+ 21033 1
= 26884 5
imp 26885 89
all 26886
imp 26887 89
imp 26888 26771
imp 26883 26889
+ 26733 352
+ 26891 1
= 26892 17
imp 26893 89
all 26894
imp 26895 89
= 26892 5
imp 26897 89
all 26898
imp 26899 89
imp 108 26900
imp 26896 26901
all 26902
spec 125 26774 3839
spec 26903 799 26904
spec 26890 800 26905
* 310 168
+ 26907 1
= 26908 1386
imp 26909 89
all 26910
imp 26911 89
= 26753 26907
imp 26913 89
all 26914
imp 26915 89
* 390 387
= 26767 26917
imp 26918 89
all 26919
imp 26920 89
+ 26917 1
= 26922 5
imp 26923 89
all 26924
imp 26925 89
imp 26926 26771
imp 26921 26927
* 349 6
spec 26903 26929 26904
spec 26928 799 26930
= 26774 26929
= 26752 1
imp 26933 26771
spec 110 26774 3839
spec 26934 26929 26935
= 1 26907
mulS 349 5
law 26938
refl 26929
law 26940
subst 26937 26929 26774 26939 26941
mp 26932 26936 26942
mp 26916 26931 26943
= 26922 391
imp 26945 89
all 26946
imp 26947 89
imp 13379 26948
imp 13544 26949
= 1107 352
imp 26951 89
all 26952
imp 26953 89
+ 20003 1
= 26955 353
imp 26956 89
all 26957
imp 26958 89
imp 108 26959
imp 26954 26960
all 26961
* 313 17
+ 26963 1
= 26964 148
imp 26965 89
all 26966
imp 26967 89
imp 108 26968
imp 17524 26969
all 26970
all 26971
spec 157 349 3839
spec 26972 349 26973
spec 26962 6 26974
spec 26950 1 26975
mp 13540 26976 13578
mp 186 26977 3839
mp 26912 26944 26978
mp 26879 26906 26979
= 800 800
spec 26873 17 3839
mp 26981 26982 26637
intro 26983
mp 26875 26980 26984
mp 26757 26870 26985
mp 26713 26751 26986
= 800 797
= 26545 1
imp 26989 26726
spec 110 800 3839
spec 26990 797 26991
= 1 26532
refl 797
law 26994
subst 26993 797 248 3839 26995
subst 26989 248 797 26996 3839
mp 26988 26992 26997
mp 26709 26987 26998
mp 26703 26704 26999
intro 27000
mp 186 27001 24249
intro 27002
dne 27003
intro 27004
intro 27005
intro 27006
gen 27007
gen 27008
gen 27009
gen 27010
gen 27011
gen 27012
mp 810 26697 27013
intro 27014
imp 7533 89
spec 210 1 3839
spec 209 5 27017
imp 526 518
spec 206 5 3839
spec 27019 1 27020
mp 200 27021 3839
mp 204 27018 27022
imp 6319 121
spec 110 5 3839
spec 27024 1 27025
subst 7533 1 5 3839 10002
mp 104 27026 27027
mp 108 3839 27028
intro 27029
mp 27016 27023 27030
intro 27031
gen 27032
gen 27033
mp 791 27015 27034
intro 27035
+ 5 278
= 27037 127
spec 17021 278 3839
* 5 661
+ 17 27040
= 27041 1
= 25 42
spec 15 5 3839
spec 27043 278 27044
subst 27042 279 127 26498 27045
mp 27038 27039 27046
intro 27047
mp 17023 3839 27048
intro 27049
gen 27050
mp 282 26493 27051
intro 27052
dne 27053
intro 27054
gen 27055
gen 27056
gen 27057
gen 27058
mp 788 27036 27059
intro 27060
* 6 248
s 27062
* 27063 1
* 25773 17
s 27065
= 27064 27066
imp 27067 89
all 27068
imp 27069 89
imp 18615 27070
all 27071
imp 27072 89
all 27073
imp 204 605
imp 483 27075
all 27076
* 6 389
s 27078
* 27079 1
* 16094 17
s 27081
= 27080 27082
imp 27083 89
all 27084
imp 27085 89
imp 656 27086
all 27087
imp 27088 89
all 27089
imp 27090 89
imp 27077 27091
imp 597 27092
spec 675 17 3839
spec 27093 5 27094
mp 726 27095 3839
mp 733 27096 3839
+ 25778 112
= 5 27098
imp 27099 89
all 27100
imp 27101 89
imp 27102 89
imp 26356 27103
imp 27104 89
imp 925 25444
imp 910 27106
all 27107
all 27108
imp 27109 89
imp 27105 27110
imp 27111 89
imp 27112 89
all 27113
imp 27114 89
s 26495
* 660 248
+ 27117 17
* 27116 27118
+ 248 27119
= 27120 695
imp 27121 89
all 27122
imp 27123 89
imp 27124 89
imp 693 27125
imp 27126 89
* 25808 112
s 27128
* 25807 351
+ 27130 127
* 27129 27131
+ 351 27132
= 27133 752
imp 27134 89
all 27135
imp 27136 89
imp 27137 89
imp 750 27138
imp 27139 89
imp 759 27140
imp 744 27141
all 27142
all 27143
imp 27144 89
imp 27127 27145
imp 27146 89
s 555
* 272 127
+ 27149 5
* 27148 27150
+ 127 27151
spec 27113 27152 3839
= 25 660
imp 27154 89
all 27155
imp 27156 89
imp 121 16317
spec 175 5 3839
spec 27158 272 27159
= 128 660
imp 27161 89
all 27162
imp 27163 89
imp 25244 121
imp 14780 27165
= 128 17
imp 27167 89
all 27168
imp 27169 89
imp 108 863
imp 27170 27171
all 27172
spec 125 5 3839
spec 27173 112 27174
spec 27166 272 27175
mp 3529 27176 3839
+ 15997 1
= 27178 660
imp 27179 89
all 27180
imp 27181 89
= 128 15997
imp 27183 89
all 27184
imp 27185 89
* 51 248
= 2190 27187
imp 27188 89
all 27189
imp 27190 89
+ 27187 1
= 27192 5
imp 27193 89
all 27194
imp 27195 89
imp 27196 25244
imp 27191 27197
= 1114 17
imp 27199 89
all 27200
imp 27201 89
imp 108 25251
imp 27202 27203
all 27204
spec 125 112 3839
spec 27205 13672 27206
spec 27198 272 27207
= 112 13672
imp 10117 25244
spec 110 112 3839
spec 27210 13672 27211
= 1 15997
spec 56 112 3839
refl 13672
law 27215
subst 27213 13672 112 27214 27216
mp 27209 27212 27217
mp 27186 27208 27218
= 27192 796
imp 27220 89
all 27221
imp 27222 89
imp 25244 27223
imp 19865 27224
= 470 310
imp 27226 89
all 27227
imp 27228 89
+ 13277 1
= 27230 1386
imp 27231 89
all 27232
imp 27233 89
imp 108 27234
imp 27229 27235
all 27236
= 27230 148
imp 27238 89
all 27239
imp 27240 89
imp 108 27241
imp 726 27242
all 27243
all 27244
spec 157 51 3839
spec 27245 168 27246
spec 27237 112 27247
spec 27225 112 27248
mp 14692 27249 19874
spec 92 112 3839
mp 18448 27250 27251
mp 27182 27219 27252
mp 27164 27177 27253
mp 27157 27160 27254
mp 693 3839 27255
* 1 27150
+ 27257 127
* 27258 273
+ 27259 5
= 27152 27260
spec 27122 27258 3839
s 703
* 27263 27118
+ 248 27264
* 1 27118
+ 27266 248
* 27267 661
+ 27268 17
= 27265 27269
s 26357
* 25772 389
+ 27272 5
* 27271 27273
+ 389 27274
* 1 27273
+ 27276 389
* 27277 25773
+ 27278 5
= 27275 27279
all 27280
s 26380
* 25807 17
+ 27283 5
* 27282 27284
+ 17 27285
* 1 27284
+ 27287 17
* 27288 25808
+ 27289 5
= 27286 27290
all 27291
all 27292
spec 688 272 3839
spec 27293 127 27294
spec 27281 5 27295
spec 27270 1 27296
mp 27261 27262 27297
intro 27298
mp 27124 27256 27299
intro 27300
mp 27127 3839 27301
= 26435 27132
imp 27303 89
all 27304
imp 27305 89
* 24986 1
= 27307 5
imp 27308 89
all 27309
imp 27310 89
+ 312 5
= 27312 25023
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
imp 25022 27317
imp 27318 89
imp 27311 27319
imp 25030 27320
+ 27272 112
* 27066 27322
= 169 25032
imp 27324 89
all 27325
imp 27326 89
+ 25037 17
= 341 27328
imp 27329 89
all 27330
imp 27331 89
imp 27332 89
imp 27327 27333
imp 27334 89
* 25032 1
= 27336 5
imp 27337 89
all 27338
imp 27339 89
+ 341 5
= 27341 27328
imp 27342 89
all 27343
imp 27344 89
imp 27345 89
imp 27327 27346
imp 27347 89
imp 27340 27348
imp 27335 27349
all 27350
= 169 25571
imp 27352 89
all 27353
imp 27354 89
+ 25576 17
= 267 27356
imp 27357 89
all 27358
imp 27359 89
imp 27360 89
imp 27355 27361
imp 27362 89
* 25571 1
= 27364 5
imp 27365 89
all 27366
imp 27367 89
+ 267 5
= 27369 27356
imp 27370 89
all 27371
imp 27372 89
imp 27373 89
imp 27355 27374
imp 27375 89
imp 27368 27376
imp 27363 27377
all 27378
all 27379
= 1045 695
imp 27381 89
all 27382
imp 27383 89
imp 27384 89
imp 693 27385
imp 27386 89
+ 1045 5
= 27388 695
imp 27389 89
all 27390
imp 27391 89
imp 27392 89
imp 693 27393
imp 27394 89
imp 707 27395
imp 27387 27396
all 27397
all 27398
all 27399
spec 721 389 3839
spec 27400 248 27401
spec 27380 5 27402
spec 27351 1 27403
spec 27321 27323 27404
mp 759 27405 3839
= 26435 27129
imp 27407 89
all 27408
imp 27409 89
* 390 351
s 27411
* 27412 127
s 27413
= 27307 27414
imp 27415 89
all 27416
imp 27417 89
* 27414 5
= 27307 27419
imp 27420 89
all 27421
imp 27422 89
imp 27418 27423
= 27336 17
imp 27425 89
all 27426
imp 27427 89
= 27336 69
imp 27429 89
all 27430
imp 27431 89
imp 27428 27432
all 27433
spec 503 27063 3839
spec 27434 27066 27435
spec 27424 27322 27436
* 6 351
s 27438
* 27439 1
= 27440 27414
imp 27441 89
all 27442
imp 27443 89
imp 2988 27444
spec 27445 5 3839
mp 744 27446 3839
mp 27410 27437 27447
mp 27306 27406 27448
intro 27449
intro 27450
gen 27451
gen 27452
mp 27144 27302 27453
intro 27454
mp 27147 27153 27455
intro 27456
mp 27115 3839 27457
intro 27458
gen 27459
mp 27074 27097 27460
intro 27461
dne 27462
intro 27463
intro 27464
intro 27465
gen 27466
gen 27467
gen 27468
gen 27469
mp 783 27061 27470
intro 27471
mp 693 3839 3839
intro 27473
intro 27474
mp 701 3839 27475
intro 27476
dne 27477
mp 693 3839 27478
mp 699 3839 3839
intro 27480
intro 27481
mp 701 3839 27482
intro 27483
dne 27484
+ 389 17
= 27486 27098
imp 27487 89
all 27488
imp 27489 89
= 26357 17
imp 27491 89
all 27492
+ 25813 127
= 1477 27494
imp 27495 89
all 27496
imp 27497 89
* 8 25773
+ 27499 112
= 27486 27500
spec 27496 8 3839
* 18 25808
+ 27503 127
= 25497 27504
* 5 25773
+ 27506 112
subst 12534 389 27507 3839 12536
* 17 25808
+ 27509 127
+ 27510 1
= 27511 27504
* 25808 5
= 1 27513
refl 26357
law 27515
subst 27514 26357 17 3839 27516
subst 13078 17 26357 27517 13086
+ 27510 27513
= 27519 1
* 1 12364
+ 2053 112
+ 21662 27522
+ 5 27523
+ 11652 27524
+ 27521 27525
+ 1 27526
= 1 27504
= 27504 1
+ 21662 2053
+ 5 27530
+ 11652 27531
+ 27521 27532
+ 1 27533
+ 27534 112
+ 21681 13076
+ 17 27536
+ 3701 27537
+ 22865 27538
+ 5 27539
+ 27540 127
= 27541 1
+ 27533 112
+ 1 27543
+ 27539 127
+ 5 27545
= 27546 8
= 27545 1
+ 27532 112
+ 27521 27549
+ 27538 127
+ 22865 27551
+ 22865 1
= 27552 27553
= 27551 1
+ 27531 112
+ 11652 27556
+ 27537 127
+ 3701 27558
+ 3701 1
= 27559 27560
= 27558 1
+ 27530 112
+ 5 27563
+ 27536 127
+ 17 27565
= 27566 25
+ 27536 1
+ 13076 1
+ 21681 27569
= 27568 27570
+ 21815 5
+ 27572 1
+ 21815 8
= 27573 27574
all 27575
spec 23 21662 3839
spec 27576 2053 27577
spec 27571 112 27578
refl 27564
law 27580
subst 27567 27563 27523 27579 27581
+ 27537 1
+ 17 27568
= 27583 27584
+ 112 8
= 159 27586
all 27587
spec 23 5 3839
spec 27588 27530 27589
spec 27585 112 27590
subst 27562 27564 27524 27582 27591
refl 27557
law 27593
subst 27561 27556 27524 27592 27594
+ 27538 1
+ 3701 27583
= 27596 27597
+ 19717 5
+ 27599 1
+ 19717 8
= 27600 27601
all 27602
spec 23 11652 3839
spec 27603 27531 27604
spec 27598 112 27605
subst 27555 27557 27525 27595 27606
refl 27550
law 27608
subst 27554 27549 27525 27607 27609
+ 27539 1
+ 22865 27596
= 27611 27612
+ 22872 5
+ 27614 1
+ 22872 8
= 27615 27616
all 27617
spec 23 27521 3839
spec 27618 27532 27619
spec 27613 112 27620
subst 27548 27550 27526 27610 27621
refl 27544
law 27623
subst 27547 27543 27526 27622 27624
+ 27540 1
+ 5 27611
= 27626 27627
spec 23 1 3839
spec 22 27533 27629
spec 27628 112 27630
subst 27542 27544 27527 27625 27631
= 27504 23710
= 27503 1
+ 12364 248
+ 51 27635
* 13 27636
+ 5 17
+ 12371 389
+ 51 27639
* 27638 27640
= 27641 1
+ 27521 11652
+ 1 27643
+ 27644 27531
+ 22865 3701
+ 5 27646
+ 27647 27537
= 27648 1
+ 27643 27531
+ 1 27650
+ 27646 27537
+ 5 27652
= 27653 8
+ 27646 1
+ 22865 27560
= 27655 27656
spec 27618 11652 27619
spec 27657 27531 27658
refl 27651
law 27660
subst 27654 27650 27533 27659 27661
+ 27647 1
+ 5 27655
= 27663 27664
spec 22 27643 27629
spec 27665 27531 27666
subst 27649 27651 27534 27662 27667
* 1 27636
* 5 27636
+ 27669 27670
* 5 27640
* 17 27640
+ 27672 27673
= 27674 1
+ 27644 27670
+ 27647 27673
= 27677 27663
= 27673 1
* 5 27635
+ 19084 27680
* 17 51
* 17 27639
+ 27682 27683
= 27684 1
+ 5 27680
+ 17 27683
= 27687 25
+ 12371 1
* 17 27689
+ 21681 70
= 27690 27691
spec 22813 12364 22814
spec 27692 248 27693
refl 27686
law 27695
subst 27688 27680 27530 27694 27696
+ 1 27683
= 27684 27698
spec 53 5 3839
refl 27681
law 27701
subst 27699 19084 5 27700 27702
subst 27685 27686 27531 27697 27703
* 17 470
+ 27682 70
= 27705 27706
spec 22813 51 22814
spec 27707 27635 27708
subst 27679 27681 27531 27704 27709
refl 27676
law 27711
subst 27678 27670 27531 27710 27712
+ 1 27673
= 27674 27714
= 27672 1
* 1 27635
+ 52 27717
* 5 27639
+ 19084 27719
= 27720 1
+ 1 27717
+ 5 27719
= 27723 8
* 5 27689
+ 22865 59
= 27725 27726
spec 74 1 3839
spec 73 12364 27728
spec 27727 248 27729
refl 27722
law 27731
subst 27724 27717 27643 27730 27732
+ 1 27719
= 27720 27734
refl 27718
law 27736
subst 27735 52 1 19087 27737
subst 27721 27722 27644 27733 27738
* 5 470
+ 19084 59
= 27740 27741
spec 73 51 27728
spec 27742 27635 27743
subst 27716 27718 27644 27739 27744
refl 27671
law 27746
subst 27715 27669 27644 27745 27747
subst 27675 27676 27645 27713 27748
* 27638 1
+ 59 70
= 27750 27751
spec 80 1 3839
spec 79 5 27753
spec 27752 27636 27754
subst 27642 27671 27645 27749 27755
subst 27642 27645 27534 27668 27756
* 13 25773
* 27638 25808
= 27759 27750
= 25808 1
+ 27635 51
+ 27639 51
= 27763 1
+ 12364 20859
+ 12371 470
+ 51 27689
= 27766 27767
+ 12486 8
+ 12486 1
+ 5 27770
= 27769 27771
all 27772
spec 34 12364 3839
spec 27773 51 27774
spec 27768 248 27775
+ 12364 3636
+ 12371 13851
= 27778 27689
refl 27777
law 27780
subst 27779 3636 20859 20888 27781
+ 27639 1
+ 12371 1114
= 27783 27784
+ 12486 5
+ 27786 1
= 27787 27769
all 27788
spec 23 12364 3839
spec 27789 248 27790
spec 27785 51 27791
subst 27764 27777 27765 27782 27792
subst 27764 27765 27636 27776 27793
s 27635
= 1 27763
+ 27635 0
s 27797
+ 27639 0
s 27799
= 27800 193
add0 27635
law 27802
refl 27798
law 27804
subst 27801 27797 27635 27803 27805
addS 27635 0
law 27807
subst 27764 27798 27795 27806 27808
refl 27762
law 27810
subst 27796 27762 27795 27809 27811
= 25808 193
= 25807 1
* 14589 248
* 20859 389
= 27816 1
+ 248 12364
spec 15295 12364 15296
+ 27187 12364
* 51 389
+ 27821 12371
+ 1 12371
= 27822 27823
spec 56 248 3839
refl 27820
law 27826
subst 27824 27187 248 27825 27827
= 22820 22822
spec 12263 127 12264
spec 27829 248 27830
subst 27817 27820 27818 27828 27831
subst 27817 27818 27635 27819 27832
= 25807 12391
= 310 1
spec 23265 51 23266
= 1 3636
= 3636 1
s 18945
= 20892 193
add0 127
law 27841
refl 27839
law 27843
subst 27840 18945 127 27842 27844
addS 127 0
law 27846
subst 27838 27839 349 27845 27847
refl 13938
law 27849
subst 27837 13938 349 27848 27850
subst 27835 13938 14589 27836 27851
refl 25772
law 27853
subst 27834 349 14589 27852 27854
subst 27814 27815 27635 27833 27855
refl 25773
law 27857
subst 27813 25772 27635 27856 27858
subst 27761 27795 27762 27812 27859
subst 27761 27762 27636 27794 27860
refl 27758
law 27862
subst 27760 25773 27636 27861 27863
= 27503 25813
spec 27043 1 27044
refl 27499
law 27867
subst 27865 8 13 27866 27868
subst 27634 27758 27637 27864 27869
subst 27634 27637 27534 27757 27870
refl 27500
law 27872
subst 27633 27499 27534 27871 27873
subst 27529 27535 27527 27632 27874
subst 27528 27500 27527 27875 27873
+ 27524 27644
+ 13076 127
+ 21681 27878
+ 17 27879
+ 27880 27647
= 27881 1
+ 11652 27523
+ 27521 27883
+ 1 27884
+ 5 27885
+ 3701 27879
+ 22865 27887
+ 5 27888
+ 17 27889
= 27890 1
+ 5 27884
+ 1 27892
+ 17 27888
+ 5 27894
= 27895 8
= 27894 1
+ 5 27883
+ 27521 27898
+ 17 27887
+ 22865 27900
= 27901 27553
+ 17 27560
+ 3701 25
= 27903 27904
+ 5 113
= 27586 27906
all 27907
spec 34 5 3839
spec 27908 11652 27909
spec 27905 27523 27910
refl 27899
law 27912
subst 27902 27898 27525 27911 27913
+ 17 27553
+ 22865 25
= 27915 27916
spec 27908 27521 27909
spec 27917 27883 27918
subst 27897 27899 27526 27914 27919
refl 27893
law 27921
subst 27896 27892 27526 27920 27922
spec 27908 1 27909
spec 32 27884 27924
subst 27891 27893 27527 27923 27925
+ 27523 27644
+ 5 27927
+ 27879 27647
+ 17 27929
= 27930 25
= 27929 1
+ 11652 27522
+ 27521 27933
+ 1 27934
+ 21662 27935
+ 3701 27878
+ 22865 27937
+ 5 27938
+ 21681 27939
= 27940 1
+ 21662 27934
+ 1 27942
+ 21681 27938
+ 5 27944
= 27945 8
= 27944 1
+ 21662 27933
+ 27521 27948
+ 21681 27937
+ 22865 27950
= 27951 27553
+ 21681 27560
+ 21681 1
+ 3701 27954
= 27953 27955
+ 21815 1
+ 5 27957
= 27574 27958
all 27959
spec 34 21662 3839
spec 27960 11652 27961
spec 27956 27522 27962
refl 27949
law 27964
subst 27952 27948 27883 27963 27965
+ 21681 27553
+ 22865 27954
= 27967 27968
spec 27960 27521 27961
spec 27969 27933 27970
subst 27947 27949 27884 27966 27971
refl 27943
law 27973
subst 27946 27942 27884 27972 27974
+ 21681 8
+ 5 27954
= 27976 27977
spec 27960 1 27961
spec 27978 27934 27979
subst 27941 27943 27885 27975 27980
+ 27522 27644
+ 21662 27982
+ 27878 27647
+ 21681 27984
= 27985 27954
= 27984 1
+ 11652 112
+ 27521 27988
+ 1 27989
+ 2053 27990
+ 3701 127
+ 22865 27992
+ 5 27993
+ 13076 27994
= 27995 1
+ 2053 27989
+ 1 27997
+ 13076 27993
+ 5 27999
= 28000 8
= 27999 1
+ 2053 27988
+ 27521 28003
+ 13076 27992
+ 22865 28005
= 28006 27553
+ 13076 27560
+ 3701 27569
= 28008 28009
+ 15719 8
+ 5 21154
= 28011 28012
all 28013
spec 34 2053 3839
spec 28014 11652 28015
spec 28010 112 28016
refl 28004
law 28018
subst 28007 28003 27933 28017 28019
+ 13076 27553
+ 22865 27569
= 28021 28022
spec 28014 27521 28015
spec 28023 27988 28024
subst 28002 28004 27934 28020 28025
refl 27998
law 28027
subst 28001 27997 27934 28026 28028
+ 13076 8
+ 5 27569
= 28030 28031
spec 28014 1 28015
spec 28032 27989 28033
subst 27996 27998 27935 28029 28034
+ 112 27644
+ 2053 28036
+ 127 27647
+ 13076 28038
= 28039 27569
= 28038 1
+ 112 27643
+ 1 28042
+ 127 27646
+ 5 28044
= 28045 8
= 28044 1
+ 112 11652
+ 27521 28048
+ 127 3701
+ 22865 28050
= 28051 27553
= 128 23710
spec 15 112 3839
spec 28053 11652 28054
refl 28049
law 28056
subst 28052 28048 27988 28055 28057
+ 127 27553
+ 22865 128
= 28059 28060
+ 248 8
+ 5 2190
= 28062 28063
all 28064
spec 34 112 3839
spec 28065 27521 28066
spec 28061 11652 28067
subst 28047 28049 27989 28058 28068
refl 28043
law 28070
subst 28046 28042 27989 28069 28071
+ 5 128
= 21182 28073
spec 28065 1 28066
spec 28074 27643 28075
subst 28041 28043 27990 28072 28076
refl 28037
law 28078
subst 28040 28036 27990 28077 28079
+ 27878 1
+ 13076 128
= 28081 28082
+ 15719 5
+ 28084 1
= 28085 28011
all 28086
spec 23 2053 3839
spec 28087 112 28088
spec 28083 27644 28089
subst 27987 28037 27991 28080 28090
subst 27987 27991 27935 28035 28091
refl 27983
law 28093
subst 27986 27982 27935 28092 28094
+ 27879 1
+ 21681 28081
= 28096 28097
spec 27576 27522 27577
spec 28098 27644 28099
subst 27932 27983 27936 28095 28100
subst 27932 27936 27885 27981 28101
refl 27928
law 28103
subst 27931 27927 27885 28102 28104
+ 27880 1
+ 17 28096
= 28106 28107
spec 27588 27523 27589
spec 28108 27644 28109
subst 27882 27928 27886 28105 28110
subst 27882 27886 27527 27926 28111
+ 27524 26357
+ 27880 27513
= 28114 28106
= 27513 1
* 27636 1
* 27640 5
= 28118 1
* 27635 1
+ 55 28120
* 27639 5
+ 252 28122
= 28123 1
+ 1 28120
+ 5 28122
= 28126 8
= 28122 1
* 12364 1
+ 28129 12414
* 12371 5
+ 28131 12382
= 28132 1
+ 27521 12414
+ 22865 12382
= 28135 27553
refl 28134
law 28137
subst 28136 12414 11652 22192 28138
= 28132 22829
= 28131 1
* 127 11652
* 248 3701
= 28143 1
* 12813 248
* 2053 1
* 5 12414
= 28146 28147
spec 85 127 15606
spec 28148 248 28149
* 22153 248
* 19198 389
= 28152 12391
spec 12429 1 12430
refl 28151
law 28155
subst 28153 22153 12813 28154 28156
= 1 28152
spec 12386 1 12387
spec 22139 248 28159
subst 28158 28151 28142 28160 28156
subst 28144 28151 28145 28157 28161
subst 28144 28145 27521 28150 28162
* 127 12414
* 248 12382
= 28165 12414
refl 28164
law 28167
subst 28166 12414 11652 22192 28168
spec 12381 1 12388
subst 28141 28164 28142 28169 28170
subst 28141 28142 27521 28163 28171
refl 28130
law 28173
subst 28140 28129 27521 28172 28174
subst 28133 28134 27643 28139 28175
* 27639 1
+ 12378 12379
= 28177 28178
* 27786 1
+ 12489 59
= 28180 28181
all 28182
spec 80 12364 3839
spec 28183 248 28184
spec 28179 1 28185
subst 28128 28130 27643 28176 28186
refl 28125
law 28188
subst 28127 28120 27643 28187 28189
+ 1 28122
= 28123 28191
refl 28121
law 28193
subst 28192 55 1 22831 28194
subst 28124 28125 27644 28190 28195
* 27640 1
+ 55 28177
= 28197 28198
spec 12263 27635 12264
spec 28199 1 28200
subst 28119 28121 27644 28196 28201
= 27513 64
subst 28203 25773 27636 27861 27516
subst 28116 28117 27644 28202 28204
refl 28113
law 28206
subst 28115 26357 27644 28205 28207
+ 1 27513
= 27519 28209
= 27510 1
= 27510 23710
= 27509 1
= 27509 70
refl 27506
law 28215
subst 28214 25773 27636 27861 28216
subst 28213 27670 27531 27710 28217
refl 27507
law 28219
subst 28212 27506 27531 28218 28220
subst 28211 27556 27524 27592 28221
+ 27507 26357
refl 28223
law 28224
subst 28210 27507 27524 28222 28225
subst 27520 28113 27877 28208 28226
subst 27520 27877 27527 28112 28227
subst 27520 27527 27500 27876 28228
subst 27512 26357 17 27518 28229
subst 27505 27507 389 27508 28230
mp 27501 27502 28231
intro 28232
mp 27498 3839 28233
intro 28234
gen 28235
mp 27493 3839 28236
intro 28237
dne 28238
mp 27490 3839 28239
intro 28240
gen 28241
mp 698 27485 28242
intro 28243
dne 28244
mp 712 27479 28245
intro 28246
intro 28247
intro 28248
gen 28249
gen 28250
gen 28251
gen 28252
gen 28253
mp 722 27472 28254
intro 28255
+ 23459 17
* 893 28257
+ 112 28258
= 28259 1
* 1 19178
* 112 112
* 17 28262
* 1 28263
+ 17 19178
+ 5 28265
+ 28264 28266
+ 28261 28267
+ 15599 28268
+ 64 28269
* 5 28257
+ 28271 112
* 28272 349
+ 28273 17
= 1 28274
= 28274 1
+ 28264 28265
+ 28261 28277
+ 15599 28278
+ 64 28279
+ 28280 5
* 112 127
* 5 28282
* 127 127
* 112 28284
* 5 28285
+ 112 28282
+ 28286 28287
+ 28283 28288
+ 21691 28289
+ 15306 28290
+ 28291 17
= 28292 1
+ 28279 5
+ 64 28294
+ 28290 17
+ 15306 28296
= 28297 22392
= 28296 1
+ 28278 5
+ 15599 28300
+ 28289 17
+ 21691 28302
= 28303 21720
= 28302 1
+ 28277 5
+ 28261 28306
+ 28288 17
+ 28283 28308
+ 28283 1
= 28309 28310
= 28308 1
+ 28265 5
+ 28264 28313
+ 28287 17
+ 28286 28315
+ 28286 1
= 28316 28317
= 28315 1
+ 5 19178
+ 17 28320
+ 112 25
+ 17 113
= 28322 28323
all 28074
spec 34 17 3839
spec 28325 5 28326
spec 28324 19178 28327
+ 17 22370
+ 28282 17
+ 112 28330
= 28331 113
+ 28282 1
+ 1 28282
= 28333 28334
spec 15 19178 3839
spec 28335 5 28336
refl 28329
law 28338
subst 28332 22370 28320 28337 28339
+ 28287 1
+ 112 28333
= 28341 28342
spec 21184 19178 21185
spec 28343 5 28344
subst 28319 28329 28321 28340 28345
subst 28319 28321 28266 28328 28346
refl 28314
law 28348
subst 28318 28313 28266 28347 28349
+ 28288 1
+ 28286 28341
= 28351 28352
* 248 248
* 127 28354
* 17 28355
+ 28356 5
+ 28357 1
+ 28356 8
= 28358 28359
all 28360
spec 23 28264 3839
spec 28361 28265 28362
spec 28353 5 28363
subst 28312 28314 28267 28350 28364
refl 28307
law 28366
subst 28311 28306 28267 28365 28367
+ 28289 1
+ 28283 28351
= 28369 28370
+ 12365 5
+ 28372 1
+ 12365 8
= 28373 28374
all 28375
spec 23 28261 3839
spec 28376 28277 28377
spec 28371 5 28378
subst 28305 28307 28268 28368 28379
refl 28301
law 28381
subst 28304 28300 28268 28380 28382
+ 28290 1
+ 21691 28369
= 28384 28385
spec 22095 28278 22096
spec 28386 5 28387
subst 28299 28301 28269 28383 28388
refl 28295
law 28390
subst 28298 28294 28269 28389 28391
+ 28291 1
+ 15306 28384
= 28393 28394
spec 23285 28279 23286
spec 28395 5 28396
subst 28293 28295 28270 28392 28397
= 28274 42
= 28273 1
+ 28261 17
+ 64 28401
* 28402 3563
+ 28283 112
+ 15306 28404
* 28405 14589
= 28406 1
+ 64 15599
+ 28408 28278
+ 15306 21691
+ 28410 1
+ 15306 21720
= 28411 28412
spec 23285 15599 23286
spec 28413 28278 28414
* 64 3563
* 28401 3563
+ 28416 28417
* 15306 14589
* 28404 14589
+ 28419 28420
= 28421 1
+ 28408 28417
+ 28410 28420
= 28424 28411
= 28420 1
+ 28261 28264
+ 28427 28265
+ 28283 28286
+ 28429 1
+ 28283 28317
= 28430 28431
spec 28376 28264 28377
spec 28432 28265 28433
* 28261 3563
* 17 3563
+ 28435 28436
* 28283 14589
* 112 14589
+ 28438 28439
= 28440 1
+ 28427 28436
+ 28429 28439
= 28443 28430
= 28439 1
+ 27682 19178
* 112 51
+ 28447 28282
= 28448 28334
spec 53 17 3839
refl 28446
law 28451
subst 28449 27682 17 28450 28452
* 112 470
+ 28447 492
= 28454 28455
* 127 8
+ 12417 22153
= 28457 28458
all 28459
spec 74 17 3839
spec 28460 51 28461
spec 28456 112 28462
subst 28445 28446 28265 28453 28463
refl 28442
law 28465
subst 28444 28436 28265 28464 28466
+ 1 28439
= 28440 28468
= 28438 1
* 28261 51
* 28261 112
+ 28471 28472
* 28283 51
* 28283 127
+ 28474 28475
= 28476 1
+ 28261 28472
+ 28283 28475
= 28479 28310
= 28475 1
* 19178 112
* 1 28482
* 28282 127
* 5 28484
= 28485 59
* 28282 1
* 112 22153
= 28487 28488
spec 12421 112 12422
spec 28489 112 28490
refl 28483
law 28492
subst 28486 28482 28263 28491 28493
* 28283 1
* 5 28487
= 28495 28496
spec 85 19178 15606
spec 28497 112 28498
subst 28481 28483 28264 28494 28499
refl 28478
law 28501
subst 28480 28472 28264 28500 28502
+ 1 28475
= 28476 28504
spec 53 28261 3839
refl 28473
law 28507
subst 28505 28471 28261 28506 28508
subst 28477 28478 28427 28503 28509
* 28283 470
+ 28474 28495
= 28511 28512
* 12365 8
* 12365 5
* 12365 1
+ 28515 28516
= 28514 28517
all 28518
spec 74 28261 3839
spec 28519 51 28520
spec 28513 112 28521
subst 28470 28473 28427 28510 28522
refl 28437
law 28524
subst 28469 28435 28427 28523 28525
subst 28441 28442 28428 28467 28526
* 28404 1
+ 28495 492
= 28528 28529
* 28372 1
+ 28516 59
= 28531 28532
all 28533
spec 80 28261 3839
spec 28534 17 28535
spec 28530 3563 28536
subst 28426 28437 28428 28527 28537
subst 28426 28428 28278 28434 28538
refl 28423
law 28540
subst 28425 28417 28278 28539 28541
+ 1 28420
= 28421 28543
= 28419 1
* 64 51
+ 28546 14895
* 15306 51
+ 28548 15307
= 28549 1
+ 64 14895
+ 15306 15307
= 28552 22392
refl 28551
law 28554
subst 28553 14895 15599 15608 28555
+ 1 15307
= 28549 28557
spec 53 64 3839
refl 28547
law 28560
subst 28558 28546 64 28559 28561
subst 28550 28551 28408 28556 28562
* 15306 470
+ 28548 15603
= 28564 28565
spec 23245 51 23246
spec 28566 112 28567
subst 28545 28547 28408 28563 28568
refl 28418
law 28570
subst 28544 28416 28408 28569 28571
subst 28422 28423 28409 28542 28572
* 28405 1
+ 15603 28528
= 28574 28575
spec 22374 28401 22375
spec 28576 3563 28577
subst 28407 28418 28409 28573 28578
subst 28407 28409 28280 28415 28579
* 28402 387
* 28405 349
= 28582 28574
= 349 1
spec 28053 51 28054
= 1 13938
= 13938 1
s 18864
= 27839 193
add0 112
law 28590
refl 28588
law 28592
subst 28589 18864 112 28591 28593
addS 112 0
law 28595
subst 28587 28588 387 28594 28596
refl 13839
law 28598
subst 28586 13839 387 28597 28599
subst 28584 13839 3563 28585 28600
refl 28581
law 28602
subst 28583 387 3563 28601 28603
* 1 349
= 28273 28605
= 28272 1
+ 64 28261
+ 28608 17
+ 15306 28283
+ 28610 1
+ 15306 28310
= 28611 28612
spec 23285 28261 23286
spec 28613 17 28614
= 28272 25497
= 28271 1
* 1 28320
* 5 25
+ 15306 59
= 28619 28620
spec 73 5 27728
spec 28621 19178 28622
= 28271 59
= 28257 1
= 28257 42
= 22153 12813
spec 66 112 3839
spec 28627 17 28628
refl 678
law 28630
subst 28626 586 19178 28629 28631
subst 28625 22370 28320 28337 28632
refl 681
law 28634
subst 28624 678 28320 28633 28635
subst 28617 28618 28608 28623 28636
refl 682
law 28638
subst 28616 681 28608 28637 28639
subst 28607 28609 28402 28615 28640
refl 683
law 28642
subst 28606 682 28402 28641 28643
subst 28400 28581 28403 28604 28644
subst 28400 28403 28280 28580 28645
refl 684
law 28647
subst 28399 683 28280 28646 28648
subst 28276 28281 28270 28398 28649
subst 28275 684 28270 28650 28648
+ 28264 28320
+ 28261 28652
+ 15599 28653
+ 64 28654
+ 17 28655
+ 17 28282
+ 28286 28657
+ 28283 28658
+ 21691 28659
+ 15306 28660
+ 112 28661
= 28662 1
+ 17 28654
+ 64 28664
+ 112 28660
+ 15306 28666
= 28667 22392
= 28666 1
+ 17 28653
+ 15599 28670
+ 112 28659
+ 21691 28672
= 28673 21720
= 28672 1
+ 17 28652
+ 28261 28676
+ 112 28658
+ 28283 28678
= 28679 28310
= 28678 1
+ 28264 28321
+ 112 28657
+ 28286 28683
= 28684 28317
refl 28682
law 28686
subst 28685 28321 28266 28328 28687
+ 112 28317
+ 28286 113
= 28689 28690
spec 28325 28264 28326
spec 28691 28320 28692
subst 28681 28682 28267 28688 28693
refl 28677
law 28695
subst 28680 28676 28267 28694 28696
+ 112 28310
+ 28283 113
= 28698 28699
spec 28325 28261 28326
spec 28700 28652 28701
subst 28675 28677 28268 28697 28702
refl 28671
law 28704
subst 28674 28670 28268 28703 28705
+ 112 21720
+ 21691 113
= 28707 28708
spec 28325 15599 28326
spec 28709 28653 28710
subst 28669 28671 28269 28706 28711
refl 28665
law 28713
subst 28668 28664 28269 28712 28714
+ 112 22392
+ 15306 113
= 28716 28717
spec 28325 64 28326
spec 28718 28654 28719
subst 28663 28665 28270 28715 28720
= 28259 113
= 28258 1
+ 1 3775
+ 51 28724
* 28725 28320
+ 5 16665
+ 51 28727
* 28728 28657
= 28729 1
+ 15599 28427
+ 64 28731
+ 28320 28732
+ 21691 28429
+ 15306 28734
+ 28657 28735
= 28736 1
+ 28264 19178
+ 28261 28738
+ 15599 28739
+ 64 28740
+ 5 28741
+ 28286 28282
+ 28283 28743
+ 21691 28744
+ 15306 28745
+ 17 28746
= 28747 1
+ 5 28740
+ 64 28749
+ 17 28745
+ 15306 28751
= 28752 22392
= 28751 1
+ 5 28739
+ 15599 28755
+ 17 28744
+ 21691 28757
= 28758 21720
= 28757 1
+ 5 28738
+ 28261 28761
+ 17 28743
+ 28283 28763
= 28764 28310
+ 17 28317
+ 28286 25
= 28766 28767
spec 27908 28264 27909
spec 28768 19178 28769
refl 28762
law 28771
subst 28765 28761 28652 28770 28772
+ 17 28310
+ 28283 25
= 28774 28775
spec 27908 28261 27909
spec 28776 28738 28777
subst 28760 28762 28653 28773 28778
refl 28756
law 28780
subst 28759 28755 28653 28779 28781
+ 17 21720
+ 21691 25
= 28783 28784
spec 27908 15599 27909
spec 28785 28739 28786
subst 28754 28756 28654 28782 28787
refl 28750
law 28789
subst 28753 28749 28654 28788 28790
+ 17 22392
+ 15306 25
= 28792 28793
spec 27908 64 27909
spec 28794 28740 28795
subst 28748 28750 28655 28791 28796
+ 19178 28732
+ 5 28798
+ 28282 28735
+ 17 28800
= 28801 25
= 28800 1
+ 19178 28731
+ 64 28804
+ 28282 28734
+ 15306 28806
= 28807 22392
= 28806 1
+ 19178 28427
+ 15599 28810
+ 28282 28429
+ 21691 28812
= 28813 21720
= 28812 1
+ 19178 28264
+ 28261 28816
+ 28282 28286
+ 28283 28818
= 28819 28310
spec 28335 28264 28336
refl 28817
law 28822
subst 28820 28816 28738 28821 28823
+ 28282 28310
+ 28283 28333
= 28825 28826
+ 12364 8
+ 12364 1
+ 5 28829
= 28828 28830
all 28831
spec 34 19178 3839
spec 28832 28261 28833
spec 28827 28264 28834
subst 28815 28817 28739 28824 28835
refl 28811
law 28837
subst 28814 28810 28739 28836 28838
+ 28282 21720
+ 21691 28333
= 28840 28841
spec 28832 15599 28833
spec 28842 28427 28843
subst 28809 28811 28740 28839 28844
refl 28805
law 28846
subst 28808 28804 28740 28845 28847
+ 28282 22392
+ 15306 28333
= 28849 28850
spec 28832 64 28833
spec 28851 28731 28852
subst 28803 28805 28741 28848 28853
refl 28799
law 28855
subst 28802 28798 28741 28854 28856
+ 28657 1
+ 17 28333
= 28858 28859
spec 27588 19178 27589
spec 28860 28732 28861
subst 28737 28799 28742 28857 28862
subst 28737 28742 28655 28797 28863
* 51 28320
* 28724 28320
+ 28865 28866
* 51 28657
* 28727 28657
+ 28868 28869
= 28870 1
+ 28320 28866
+ 28657 28869
= 28873 28858
= 28869 1
+ 15599 28264
+ 28608 28876
+ 21691 28286
+ 28610 28878
= 28879 1
+ 28261 28876
+ 64 28881
+ 28283 28878
+ 15306 28883
= 28884 22392
+ 28283 21720
+ 21691 28310
= 28886 28887
+ 12365 1
+ 5 28889
= 28374 28890
all 28891
spec 34 28261 3839
spec 28892 15599 28893
spec 28888 28264 28894
refl 28882
law 28896
subst 28885 28881 28731 28895 28897
spec 28613 28876 28614
subst 28880 28882 28732 28898 28899
* 3775 28320
+ 28618 28901
* 5 28657
* 16665 28657
+ 28903 28904
= 28905 1
+ 28608 28901
+ 28610 28904
= 28908 28611
= 28904 1
* 3775 5
* 3775 19178
+ 28911 28912
* 16665 17
* 16665 28282
+ 28914 28915
= 28916 1
+ 15599 28912
+ 21691 28915
= 28919 21720
= 28915 1
* 112 19178
* 1 28922
* 127 28282
* 5 28924
= 28925 59
= 28924 1
* 586 112
* 23459 127
= 28929 12813
refl 28928
law 28931
subst 28930 586 19178 28629 28932
= 1 28929
* 23459 1
* 127 492
= 28935 28936
spec 22140 17 22141
spec 28937 112 28938
subst 28934 28928 28922 28939 28932
subst 28927 28928 28482 28933 28940
subst 28927 28482 28263 28491 28941
refl 28923
law 28943
subst 28926 28922 28263 28942 28944
* 16665 1
* 5 22153
= 28946 28947
spec 85 112 15606
spec 28948 19178 28949
subst 28921 28923 28264 28945 28950
refl 28918
law 28952
subst 28920 28912 28264 28951 28953
+ 1 28915
= 28916 28955
= 28914 1
* 1 148
* 5 146
= 28959 59
spec 28627 5 28628
refl 28958
law 28962
subst 28960 148 15598 28961 28963
spec 28948 5 28949
subst 28957 28958 15599 28964 28965
refl 28913
law 28967
subst 28956 28911 15599 28966 28968
subst 28917 28918 28876 28954 28969
* 16665 25
+ 28914 28946
= 28971 28972
* 12406 8
* 12406 5
* 12406 1
+ 28975 28976
= 28974 28977
all 28978
spec 74 3775 3839
spec 28979 5 28980
spec 28973 19178 28981
subst 28910 28913 28876 28970 28982
refl 28907
law 28984
subst 28909 28901 28876 28983 28985
+ 1 28904
= 28905 28987
refl 28902
law 28989
subst 28988 28618 28608 28623 28990
subst 28906 28907 28877 28986 28991
* 28727 1
+ 59 28946
= 28993 28994
spec 79 3775 27753
spec 28995 28320 28996
subst 28875 28902 28877 28992 28997
subst 28875 28877 28732 28900 28998
refl 28872
law 29000
subst 28874 28866 28732 28999 29001
+ 1 28869
= 28870 29003
= 28868 1
* 51 19178
+ 252 29006
* 51 28282
+ 13277 29008
= 29009 1
+ 5 29006
+ 17 29008
= 29012 25
spec 56 19178 3839
refl 29011
law 29015
subst 29013 29006 19178 29014 29016
+ 1 29008
= 29009 29018
refl 29007
law 29020
subst 29019 252 5 22456 29021
subst 29010 29011 28320 29017 29022
* 51 25
+ 13277 55
= 29024 29025
spec 22301 5 22302
spec 29026 19178 29027
subst 29005 29007 28320 29023 29028
refl 28867
law 29030
subst 29004 28865 28320 29029 29031
subst 28871 28872 28733 29002 29032
* 28728 1
+ 55 28993
= 29034 29035
spec 12263 28724 12264
spec 29036 28320 29037
subst 28730 28867 28733 29033 29038
subst 28730 28733 28655 28864 29039
* 28725 678
* 28728 28257
= 29042 29034
refl 29041
law 29044
subst 29043 678 28320 28633 29045
* 1 28257
= 28258 29047
= 893 1
+ 28724 51
+ 28727 51
= 29051 1
+ 51 3775
+ 1 29053
+ 5 470
= 29055 20787
spec 34 1 3839
spec 33 51 29057
spec 29056 3775 29058
+ 3775 51
+ 1 29060
+ 16665 51
+ 5 29062
= 29063 8
+ 16665 1
+ 1 16665
= 29065 29066
spec 15 3775 3839
spec 29067 51 29068
refl 29061
law 29070
subst 29064 29060 29053 29069 29071
+ 28727 1
+ 5 29065
= 29073 29074
spec 22 3775 27629
spec 29075 51 29076
subst 29052 29061 29054 29072 29077
subst 29052 29054 28725 29059 29078
s 28724
= 1 29051
+ 28724 0
s 29082
+ 28727 0
s 29084
= 29085 193
add0 28724
law 29087
refl 29083
law 29089
subst 29086 29082 28724 29088 29090
addS 28724 0
law 29092
subst 29052 29083 29080 29091 29093
refl 29050
law 29095
subst 29081 29050 29080 29094 29096
= 893 193
= 796 1
* 3563 1
* 14589 5
= 29101 1
+ 55 492
+ 252 12417
= 29104 1
+ 1 492
+ 5 12417
= 29107 8
spec 28627 1 28628
refl 29106
law 29110
subst 29108 492 3775 29109 29111
+ 1 12417
= 29104 29113
refl 29103
law 29115
subst 29114 55 1 22831 29116
subst 29105 29106 28724 29112 29117
* 14589 1
+ 55 22153
= 29119 29120
spec 12263 112 12264
spec 29121 1 29122
subst 29102 29103 28724 29118 29123
= 796 64
refl 541
law 29126
subst 29125 387 3563 28601 29127
subst 29099 29100 28724 29124 29128
refl 677
law 29130
subst 29098 541 28724 29129 29131
subst 29049 29080 29050 29097 29132
subst 29049 29050 28725 29079 29133
refl 679
law 29135
subst 29048 677 28725 29134 29136
subst 28723 29041 28726 29046 29137
subst 28723 28726 28655 29040 29138
refl 680
law 29140
subst 28722 679 28655 29139 29141
subst 28260 28656 28270 28721 29142
subst 28260 28270 684 28651 29143
gen 29144
gen 29145
gen 29146
gen 29147
mp 689 28256 29148
intro 29149
imp 656 27070
all 29151
imp 29152 89
all 29153
imp 29154 89
imp 204 29155
all 29156
spec 29156 1 3839
spec 92 1 3839
mp 92 29158 29159
intro 29160
imp 540 27070
all 29162
imp 29163 89
all 29164
imp 29165 89
imp 612 29166
imp 29156 29167
all 29168
imp 1240 667
all 29170
imp 29171 89
all 29172
imp 29173 89
imp 97 29174
ind 29156
* 6 112
s 29177
* 29178 1
* 273 0
s 29180
= 29179 29181
imp 29182 89
all 29183
imp 29184 89
imp 1240 29185
all 29186
spec 29172 0 3839
spec 181 1 3839
imp 97 186
imp 454 29190
imp 108 13379
imp 1741 29192
all 29193
spec 125 193 3839
spec 29194 0 29195
spec 29191 1 29196
mp 1240 29197 3839
mp 97 29198 16929
mp 180 29189 29199
intro 29200
dne 29201
intro 29202
gen 29203
mp 29187 29188 29204
intro 29205
intro 29206
mp 29175 29176 29207
spec 26316 5 26317
mp 102 29209 26319
mp 612 29210 3839
mp 204 3839 29211
* 25808 17
s 29213
= 27080 29214
imp 29215 89
all 29216
imp 29217 89
imp 18655 29218
all 29219
imp 29220 89
all 29221
imp 29222 89
* 617 5
= 29224 27271
imp 29225 89
all 29226
imp 29227 89
imp 29228 89
all 29229
* 746 5
= 29231 27282
imp 29232 89
all 29233
imp 29234 89
imp 29235 89
all 29236
imp 29237 89
imp 18615 29238
imp 18448 29239
imp 25806 29240
imp 25799 29241
imp 25382 25856
imp 483 29243
all 29244
* 912 5
s 27307
= 29246 29247
imp 29248 89
all 29249
imp 29250 89
imp 29251 89
all 29252
imp 29253 89
imp 612 29254
imp 17023 29255
imp 29245 29256
imp 25852 29257
all 29258
= 470 351
imp 29260 89
all 29261
imp 29262 89
= 59 312
imp 29264 89
all 29265
imp 29266 89
imp 601 29267
imp 483 29268
all 29269
* 944 5
* 25106 1
s 29272
= 29271 29273
imp 29274 89
all 29275
imp 29276 89
imp 29277 89
all 29278
imp 29279 89
imp 612 29280
imp 234 29281
imp 29270 29282
imp 29263 29283
all 29284
all 29285
spec 633 112 3839
spec 29286 17 29287
spec 29259 17 29288
spec 29242 5 29289
mp 597 29290 3839
mp 608 29291 3839
spec 92 17 3839
mp 18392 29292 29293
mp 965 29294 3839
= 7 310
imp 29296 89
all 29297
imp 29298 89
* 27412 17
s 29300
= 27440 29301
imp 29302 89
all 29303
imp 29304 89
imp 29299 29305
all 29306
imp 29307 89
all 29308
imp 29309 89
= 7 390
imp 29311 89
all 29312
imp 29313 89
* 26069 1
* 26100 17
s 29316
= 29315 29317
imp 29318 89
all 29319
imp 29320 89
imp 29314 29321
all 29322
imp 29323 89
all 29324
imp 29325 89
* 127 29301
+ 29327 17
* 27412 29328
s 29329
= 27440 29330
imp 29331 89
all 29332
imp 29333 89
imp 29299 29334
all 29335
* 17 27271
+ 29337 1
spec 29324 29338 3839
* 944 1
= 29340 5
imp 29341 89
all 29342
imp 29343 89
s 27513
* 27129 29345
* 112 29345
+ 29347 5
* 25808 29348
s 29349
= 1 29330
* 27412 1
s 29352
* 127 29353
+ 29354 1
* 27412 29355
s 29356
* 27414 29353
= 29357 29358
* 26100 1
s 29360
* 5 29361
+ 29362 1
* 26100 29363
s 29364
* 26100 5
s 29366
* 29367 29361
= 29365 29368
all 29369
spec 644 25808 3839
spec 29370 112 29371
spec 29359 5 29372
refl 29350
law 29374
subst 29351 29350 29346 29373 29375
imp 10006 89
* 27414 29301
= 27440 29378
imp 29379 89
all 29380
imp 29381 89
* 26100 248
s 29383
= 29340 29384
imp 29385 89
all 29386
imp 29387 89
* 29384 5
= 29340 29389
imp 29390 89
all 29391
imp 29392 89
imp 29388 29393
= 27364 17
imp 29395 89
all 29396
imp 29397 89
= 27364 69
imp 29399 89
all 29400
imp 29401 89
imp 29398 29402
all 29403
* 193 389
s 29405
spec 503 29406 3839
spec 29404 27129 29407
spec 29394 29345 29408
= 29315 29384
imp 29410 89
all 29411
imp 29412 89
imp 2988 29413
spec 29414 1 3839
spec 209 127 27017
spec 506 1 3839
spec 505 127 29417
mp 29299 29418 3839
mp 17770 29416 29419
mp 29377 29420 3839
mp 2168 29415 29421
mp 27444 29409 29422
mp 29382 3839 29423
intro 29424
* 26100 112
s 29426
* 29384 29427
= 29315 29428
imp 29429 89
all 29430
imp 29431 89
subst 7533 1 127 3839 10002
* 390 312
s 29434
* 29435 1
= 29436 5
imp 29437 89
all 29438
imp 29439 89
* 29345 27129
= 1 29378
* 27414 1
* 1 27414
= 29443 29444
spec 66 27129 3839
spec 29445 29345 29446
refl 29346
law 29448
subst 29442 29346 29441 29447 29449
* 25076 1
= 29451 29301
imp 29452 89
all 29453
imp 29454 89
= 29436 29427
imp 29456 89
all 29457
imp 29458 89
* 29427 5
= 29436 29460
imp 29461 89
all 29462
imp 29463 89
imp 29459 29464
* 352 341
s 29466
* 29467 1
= 29468 17
imp 29469 89
all 29470
imp 29471 89
= 29468 69
imp 29473 89
all 29474
imp 29475 89
imp 29472 29476
all 29477
spec 503 25047 3839
spec 29478 29345 29479
spec 29465 27129 29480
* 25047 17
= 29482 29345
spec 29453 17 3839
mp 29483 29484 3839
intro 29485
mp 29455 29481 29486
subst 29440 29441 29346 29450 29487
subst 29432 127 1 29433 29488
mp 29382 3839 29489
intro 29490
mp 29377 29425 29491
intro 29492
dne 29493
subst 29344 29346 29350 29376 29494
intro 29495
gen 29496
mp 29336 29339 29497
intro 29498
mp 29326 3839 29499
intro 29500
gen 29501
mp 29227 3839 29502
intro 29503
dne 29504
mp 29310 3839 29505
intro 29506
gen 29507
mp 29230 29295 29508
intro 29509
dne 29510
mp 29223 3839 29511
intro 29512
gen 29513
mp 29154 29212 29514
intro 29515
dne 29516
intro 29517
intro 29518
gen 29519
mp 29169 29208 29520
mp 29157 29161 29521
intro 29522
intro 29523
gen 29524
gen 29525
mp 676 29150 29526
intro 29527
s 148
* 17 29529
+ 29530 5
* 112 29531
s 29532
= 29533 1
* 17 17
* 5 29535
* 1 29536
+ 15610 15306
+ 29537 29538
+ 51 29539
s 586
* 29541 29529
= 1 29542
= 29542 1
+ 51 15306
+ 51 15610
* 29545 29546
+ 51 19178
+ 51 15598
* 29548 29549
= 29550 1
+ 29537 15306
+ 29546 29552
* 5 28263
+ 29554 19178
+ 29549 29555
= 29556 1
+ 15610 29552
+ 51 29558
+ 15598 29555
+ 51 29560
= 29561 470
+ 29554 1
+ 15598 29563
+ 15598 1
+ 29554 29565
= 29564 29566
+ 12411 8
+ 12411 1
+ 5 29569
= 29568 29570
all 29571
spec 34 15610 3839
spec 29572 29537 29573
spec 29567 15306 29574
refl 29559
law 29576
subst 29562 29558 29539 29575 29577
+ 29549 1
+ 51 29565
= 29579 29580
spec 20789 15610 20790
spec 29581 29552 29582
subst 29557 29559 29540 29578 29583
* 51 29546
* 15306 29546
+ 29585 29586
* 51 29549
* 19178 29549
+ 29588 29589
= 29590 1
+ 29546 29586
+ 29549 29589
= 29593 29579
= 29589 1
+ 15306 29537
+ 19178 1
+ 1 19178
= 29597 29598
spec 15 15306 3839
spec 29599 29537 29600
* 15306 15610
+ 28548 29602
* 19178 51
* 19178 15598
+ 29604 29605
= 29606 1
+ 15306 29602
+ 19178 29605
= 29609 29597
= 29605 1
* 1 29535
* 5 29612
* 5 28262
* 17 29614
= 29615 1
* 64 29535
spec 15605 29535 15607
* 59 29535
* 69 28262
* 1 28262
= 29620 29621
refl 29619
law 29623
subst 29622 59 64 15613 29624
= 1 29620
spec 84 29535 22406
subst 29626 29619 29613 29627 29624
subst 29616 29619 29617 29625 29628
subst 29616 29617 29537 29618 29629
* 17 15610
* 5 29631
* 112 15598
* 17 29633
= 29634 70
= 29633 1
* 15610 17
* 15598 1
* 5 492
= 29638 29639
spec 85 17 15606
spec 29640 17 29641
* 70 17
* 148 112
= 29644 3775
spec 19224 1 19225
refl 29643
law 29647
subst 29645 70 15610 29646 29648
= 1 29644
spec 12421 1 12422
spec 19193 17 29651
subst 29650 29643 29631 29652 29648
subst 29636 29643 29637 29649 29653
subst 29636 29637 29612 29642 29654
refl 29632
law 29656
subst 29635 29631 29612 29655 29657
spec 19235 15610 19236
subst 29611 29632 29613 29658 29659
subst 29611 29613 29537 29630 29660
refl 29608
law 29662
subst 29610 29602 29537 29661 29663
+ 1 29605
= 29606 29665
spec 53 15306 3839
refl 29603
law 29668
subst 29666 28548 15306 29667 29669
subst 29607 29608 29596 29664 29670
* 19178 470
+ 29604 19233
= 29672 29673
* 28282 8
* 28282 5
+ 29676 28487
= 29675 29677
all 29678
spec 74 15306 3839
spec 29679 51 29680
spec 29674 15610 29681
subst 29595 29603 29596 29671 29682
subst 29595 29596 29552 29601 29683
refl 29592
law 29685
subst 29594 29586 29552 29684 29686
+ 1 29589
= 29590 29688
= 29588 1
* 51 15610
+ 16694 29691
* 51 15598
+ 16694 29693
= 29694 1
+ 51 29691
+ 51 29693
= 29697 470
spec 56 15610 3839
refl 29696
law 29700
subst 29698 29691 15610 29699 29701
+ 1 29693
= 29694 29703
refl 29692
law 29705
subst 29704 16694 51 16776 29706
subst 29695 29696 29546 29702 29707
* 51 470
+ 16694 55
= 29709 29710
spec 22301 51 22302
spec 29711 15610 29712
subst 29690 29692 29546 29708 29713
refl 29587
law 29715
subst 29689 29585 29546 29714 29716
subst 29591 29592 29553 29687 29717
* 29548 1
+ 55 19233
= 29719 29720
spec 12263 15306 12264
spec 29721 29546 29722
subst 29551 29587 29553 29718 29723
subst 29551 29553 29540 29584 29724
* 29545 635
* 29548 29529
= 29727 29719
= 29529 1
+ 15610 51
+ 1 15598
= 29565 29731
spec 15 15610 3839
spec 29732 51 29733
s 15610
+ 15598 51
= 1 29736
= 29736 1
+ 15610 0
s 29739
+ 15598 0
s 29741
= 29742 193
add0 15610
law 29744
refl 29740
law 29746
subst 29743 29739 15610 29745 29747
addS 15610 0
law 29749
subst 29738 29740 29735 29748 29750
refl 29730
law 29752
subst 29737 29730 29735 29751 29753
= 29529 193
refl 635
law 29756
subst 29755 70 15610 29646 29757
subst 29729 29735 29730 29754 29758
subst 29729 29730 29546 29734 29759
refl 29726
law 29761
subst 29728 635 29546 29760 29762
* 1 29529
= 29542 29764
= 29541 1
+ 15306 51
spec 29599 51 29600
s 15306
+ 19178 51
= 1 29770
= 29770 1
+ 15306 0
s 29773
+ 19178 0
s 29775
= 29776 193
add0 15306
law 29778
refl 29774
law 29780
subst 29777 29773 15306 29779 29781
addS 15306 0
law 29783
subst 29772 29774 29769 29782 29784
refl 29767
law 29786
subst 29771 29767 29769 29785 29787
= 29541 193
refl 640
law 29790
subst 29789 69 15306 19226 29791
subst 29766 29769 29767 29788 29792
subst 29766 29767 29545 29768 29793
refl 641
law 29795
subst 29765 640 29545 29794 29796
subst 29544 29726 29547 29763 29797
subst 29544 29547 29540 29725 29798
subst 29543 641 29540 29799 29796
+ 29539 51
+ 15598 19178
+ 29554 29802
+ 29803 51
= 29804 1
+ 51 29538
+ 29537 29806
+ 29554 470
+ 51 29563
= 29808 29809
* 17 28285
+ 29811 8
+ 29811 1
+ 5 29813
= 29812 29814
all 29815
spec 34 29537 3839
spec 29816 51 29817
spec 29810 29538 29818
+ 29538 51
+ 29537 29820
+ 29802 51
+ 29554 29822
= 29823 29563
= 29822 1
+ 15610 29545
+ 15598 470
= 29827 29580
spec 29572 51 29573
spec 29828 15306 29829
+ 15610 29767
+ 15598 29770
= 29832 29565
refl 29831
law 29834
subst 29833 29767 29545 29768 29835
+ 29802 1
+ 15598 29597
= 29837 29838
+ 12411 5
+ 29840 1
= 29841 29568
all 29842
spec 23 15610 3839
spec 29843 15306 29844
spec 29839 51 29845
subst 29825 29831 29826 29836 29846
subst 29825 29826 29806 29830 29847
refl 29821
law 29849
subst 29824 29820 29806 29848 29850
+ 29803 1
+ 29554 29837
= 29852 29853
+ 29811 5
+ 29855 1
= 29856 29812
all 29857
spec 23 29537 3839
spec 29858 29538 29859
spec 29854 51 29860
subst 29805 29821 29807 29851 29861
subst 29805 29807 29540 29819 29862
s 29539
= 1 29804
+ 29539 0
s 29866
+ 29803 0
s 29868
= 29869 193
add0 29539
law 29871
refl 29867
law 29873
subst 29870 29866 29539 29872 29874
addS 29539 0
law 29876
subst 29805 29867 29864 29875 29877
refl 29801
law 29879
subst 29865 29801 29864 29878 29880
= 29533 193
= 29532 1
* 1 15306
+ 29884 5
+ 1 29885
* 17 29886
* 5 19178
+ 29888 17
+ 5 29889
* 112 29890
= 29891 1
* 17 29885
+ 70 29893
* 112 29889
+ 148 29895
= 29896 1
+ 15610 29893
+ 15598 29895
= 29899 29565
= 29895 1
* 17 29884
+ 29902 69
* 112 29888
+ 29904 586
= 29905 1
+ 29537 69
+ 29554 586
= 29908 29563
refl 29907
law 29910
subst 29909 69 15306 19226 29911
+ 1 586
= 29905 29913
= 29904 1
* 17 15306
* 1 29916
* 5 28922
= 29918 59
= 28922 1
* 15306 17
spec 19235 17 19236
* 69 17
= 28928 3775
refl 29923
law 29925
subst 29924 69 15306 19226 29926
= 1 28928
* 112 70
= 3502 29929
spec 12421 5 12422
spec 29930 17 29931
subst 29928 29923 29916 29932 29926
subst 29920 29923 29921 29927 29933
subst 29920 29921 29536 29922 29934
refl 29917
law 29936
subst 29919 29916 29536 29935 29937
* 15610 15306
spec 29640 15306 29641
* 70 15306
* 148 19178
= 29942 28261
refl 29941
law 29944
subst 29943 70 15610 29646 29945
= 1 29942
spec 19193 15306 29651
subst 29947 29941 29902 29948 29945
subst 29915 29941 29939 29946 29949
subst 29915 29939 29917 29940 29950
subst 29915 29917 29537 29938 29951
refl 29903
law 29953
subst 29914 29902 29537 29952 29954
subst 29906 29907 29552 29912 29955
+ 29888 1
* 112 29957
+ 29904 492
= 29958 29959
spec 28460 29884 28461
spec 29960 5 29961
subst 29901 29903 29552 29956 29962
refl 29898
law 29964
subst 29900 29893 29552 29963 29965
+ 1 29895
= 29896 29967
refl 29894
law 29969
subst 29968 70 15610 29646 29970
subst 29897 29898 29558 29966 29971
spec 28460 1 28461
spec 22812 29885 29973
subst 29892 29894 29558 29972 29974
subst 29892 29558 29539 29575 29975
= 29532 492
= 29531 1
+ 29885 1
+ 29889 5
= 29980 1
+ 29884 13
+ 29888 8
+ 5 29957
= 29983 29984
* 17 28282
+ 29986 8
+ 29986 1
+ 5 29988
= 29987 29989
all 29990
spec 34 29884 3839
spec 29991 1 29992
spec 29985 5 29993
+ 29884 8
+ 29888 18
= 29996 29957
refl 29995
law 29998
subst 29997 8 13 27866 29999
+ 29889 1
+ 29888 25
= 30001 30002
+ 29986 5
+ 30004 1
= 30005 29987
all 30006
spec 23 29884 3839
spec 30007 5 30008
spec 30003 1 30009
subst 29981 29995 29982 30000 30010
subst 29981 29982 29886 29994 30011
= 29531 13
= 29530 1
* 5 29546
* 17 29549
= 30016 1
+ 5 29884
spec 27043 29884 27044
* 5 15610
+ 19084 30020
* 17 15598
+ 27682 30022
= 30023 1
+ 5 30020
+ 17 30022
= 30026 25
= 30022 1
* 64 17
spec 15605 17 15607
* 59 17
* 69 112
= 30032 3775
refl 30031
law 30034
subst 30033 59 64 15613 30035
= 1 30032
spec 84 17 22406
subst 30037 30031 30020 30038 30035
subst 30028 30031 30029 30036 30039
subst 30028 30029 29884 30030 30040
refl 30025
law 30042
subst 30027 30020 29884 30041 30043
+ 1 30022
= 30023 30045
refl 30021
law 30047
subst 30046 19084 5 27700 30048
subst 30024 30025 30018 30044 30049
spec 27707 15610 27708
subst 30017 30021 30018 30050 30051
subst 30017 30018 29885 30019 30052
= 29530 70
refl 636
law 30055
subst 30054 635 29546 29760 30056
subst 30014 30015 29885 30053 30057
refl 637
law 30059
subst 30013 636 29885 30058 30060
subst 29978 29979 29886 30012 30061
refl 638
law 30063
subst 29977 637 29886 30062 30064
subst 29883 29887 29539 29976 30065
refl 639
law 30067
subst 29882 638 29539 30066 30068
subst 29534 29864 29801 29881 30069
subst 29534 29801 29540 29863 30070
subst 29534 29540 641 29800 30071
gen 30072
gen 30073
gen 30074
mp 645 29528 30075
intro 30076
* 16094 5
* 25047 1
s 30079
= 30078 30080
imp 30081 89
all 30082
imp 30083 89
imp 30084 89
all 30085
imp 30086 89
= 58 248
imp 30088 89
all 30089
spec 25805 193 3839
spec 474 1 3839
mp 474 30091 30092
imp 863 186
imp 25683 30094
spec 29194 17 29195
spec 30095 112 30096
+ 193 5
= 30098 17
spec 654 5 3839
+ 6 17
= 30101 1
+ 51 13
+ 168 5
= 1 30104
= 30104 1
+ 51 17
+ 30107 5
= 30108 1
+ 51 18
= 30110 470
refl 20787
law 30112
subst 30111 8 13 27866 30113
+ 30107 1
+ 51 25
= 30115 30116
spec 20789 5 20790
spec 30117 1 30118
subst 30109 20787 30103 30114 30119
= 30104 13
= 168 1
spec 27043 51 27044
= 1 3624
= 3624 1
s 18856
= 30126 193
refl 14521
law 30128
subst 30127 14520 5 19079 30129
addS 5 0
law 30131
subst 30125 14521 6 30130 30132
subst 30124 3696 6 30133 14276
subst 30122 3696 12259 30123 30134
refl 7
law 30136
subst 30121 6 12259 30135 30137
subst 30106 20786 30103 30120 30138
subst 30105 7 30103 30139 30137
+ 470 5
spec 20789 1 20790
spec 20788 5 30142
= 30101 42
refl 30098
law 30145
subst 30144 193 470 14534 30146
subst 30102 30141 30103 30143 30147
subst 30102 30103 7 30140 30148
subst 30102 7 17 3839 30149
mp 30099 30100 30150
intro 30151
mp 656 30097 30152
mp 1780 30153 3839
mp 18615 30093 30154
* 25951 5
s 29451
= 30156 30157
imp 30158 89
all 30159
imp 30160 89
imp 30161 89
all 30162
imp 30163 89
* 16094 1
* 16093 16093
* 16093 30166
s 30167
= 30165 30168
imp 30169 89
all 30170
= 470 16093
imp 30172 89
all 30173
imp 30174 89
spec 584 613 3839
spec 19871 248 19872
mp 14692 30177 19874
mp 25852 30178 3839
mp 30175 30176 30179
* 310 312
s 30181
* 30182 5
s 29436
= 30183 30184
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
all 30189
imp 30190 89
* 349 17
* 349 25950
* 30192 30193
+ 30194 5
* 25951 30195
= 30196 30157
imp 30197 89
all 30198
imp 30199 89
* 387 16093
* 12077 30201
+ 30202 1
spec 30189 30203 3839
* 16094 30203
* 25047 30202
s 30206
= 30205 30207
spec 30198 30202 3839
= 30196 1
* 16094 30202
+ 30211 30165
* 25951 30194
+ 30213 30156
= 30214 1
+ 30211 30168
* 25950 25950
* 25950 30217
s 30218
+ 30213 30219
= 30220 1
* 745 30202
s 30222
+ 30211 30223
* 24985 30194
s 30225
+ 30213 30226
= 30227 1
+ 16094 745
* 30229 30202
s 30230
+ 25951 24985
* 30232 30194
s 30233
* 1 30194
s 30235
= 30234 30236
= 1 25076
= 25076 1
+ 387 168
* 30240 389
s 30241
+ 349 387
* 30243 351
s 30244
= 30245 1
+ 16093 745
s 30247
= 1 30232
+ 25951 1
+ 25950 1
s 30251
= 30250 30252
spec 11 16093 3839
spec 30253 745 30254
refl 30229
law 30256
subst 30249 30229 30248 30255 30257
= 30245 193
* 30243 1
+ 799 541
= 30260 30261
+ 310 5
* 30263 1
+ 20000 59
= 30264 30265
all 30266
spec 80 387 3839
spec 30267 168 30268
spec 30262 389 30269
refl 30242
law 30271
subst 30259 30241 30247 30270 30272
subst 30246 30248 30229 30258 30273
s 13062
= 25076 30275
s 1465
= 1 30243
addS 387 17
law 30279
refl 30240
law 30281
subst 30278 30240 30277 30280 30282
= 310 193
+ 349 112
= 1 30285
refl 1465
law 30287
subst 30286 1465 127 3839 30288
refl 349
law 30290
subst 30284 127 1465 30289 30291
subst 27835 30277 30240 30283 30292
refl 25047
law 30294
subst 30276 349 30240 30293 30295
subst 30239 30242 30229 30274 30296
subst 30238 25047 30229 30297 30295
refl 30231
law 30299
subst 30237 30229 25047 30298 30300
+ 30211 30222
s 30302
+ 30213 30225
s 30304
= 30305 193
= 1 30233
* 30232 1
* 25951 1
* 24985 1
+ 30309 30310
= 30308 30311
+ 30182 5
* 30313 1
* 30182 1
+ 30315 59
= 30314 30316
all 30317
spec 80 16094 3839
spec 30318 745 30319
spec 30312 30202 30320
refl 30230
law 30322
subst 30307 30230 30302 30321 30323
refl 30303
law 30325
subst 30306 30302 30230 30324 30326
addS 30211 30222
law 30328
subst 30228 30303 30231 30327 30329
subst 30228 30231 30207 30301 30330
+ 30213 193
= 30220 30332
= 1 30225
= 30225 1
* 168 12077
* 389 30201
* 30336 30337
* 351 30193
* 1 30339
= 30340 30218
* 387 30192
= 1 30342
= 30342 1
* 387 287
* 349 24728
= 30346 799
refl 30345
law 30348
subst 30347 287 389 3839 30349
+ 29888 15598
+ 15306 30351
+ 5 30352
= 1 30346
= 30346 1
+ 5 15306
* 3563 30356
* 14589 28265
= 30358 1
+ 30356 30351
+ 28265 1
+ 17 29597
= 30361 30362
spec 27588 15306 27589
spec 30363 30351 30364
* 51 30356
* 112 30356
+ 30366 30367
* 51 28265
* 127 28265
+ 30369 30370
= 30371 1
+ 30356 30367
+ 28265 30370
= 30374 30361
= 30370 1
+ 15598 29888
+ 1 12411
= 29569 30378
spec 15 15598 3839
spec 30379 29888 30380
* 112 15306
+ 148 30382
* 127 19178
+ 146 30384
= 30385 1
+ 15598 30382
+ 12411 30384
= 30388 29569
= 30384 1
* 5 586
* 17 23459
= 30392 70
refl 30391
law 30394
subst 30393 586 19178 28629 30395
* 15598 17
* 12411 1
* 17 22153
= 30398 30399
spec 19194 112 19195
spec 30400 17 30401
* 148 17
* 146 112
= 30404 3775
refl 30403
law 30406
subst 30405 148 15598 28961 30407
= 1 30404
* 146 1
* 127 70
= 30410 30411
spec 22140 5 22141
spec 30412 17 30413
subst 30409 30403 30382 30414 30407
subst 30390 30403 30397 30408 30415
subst 30390 30397 30391 30402 30416
subst 30390 30391 29888 30396 30417
refl 30387
law 30419
subst 30389 30382 29888 30418 30420
+ 1 30384
= 30385 30422
refl 30383
law 30424
subst 30423 148 15598 28961 30425
subst 30386 30387 30377 30421 30426
* 127 25
+ 146 22153
= 30428 30429
* 248 8
+ 19198 12414
= 30431 30432
all 30433
spec 74 112 3839
spec 30434 5 30435
spec 30430 15306 30436
subst 30376 30383 30377 30427 30437
subst 30376 30377 30351 30381 30438
refl 30373
law 30440
subst 30375 30367 30351 30439 30441
+ 1 30370
= 30371 30443
= 30369 1
* 51 15306
+ 252 30446
+ 13277 29006
= 30448 1
+ 5 30446
+ 17 29006
= 30451 25
spec 56 15306 3839
refl 30450
law 30454
subst 30452 30446 15306 30453 30455
+ 1 29006
= 30448 30457
refl 30447
law 30459
subst 30458 252 5 22456 30460
subst 30449 30450 30356 30456 30461
spec 29026 15306 29027
subst 30445 30447 30356 30462 30463
refl 30368
law 30465
subst 30444 30366 30356 30464 30466
subst 30372 30373 30360 30442 30467
spec 29121 30356 29122
subst 30359 30368 30360 30468 30469
subst 30359 30360 30353 30365 30470
* 3563 287
* 14589 24728
= 30473 29119
= 24728 1
* 30107 5
* 3563 17
= 30477 1
+ 252 69
+ 13277 586
= 30480 1
+ 5 69
+ 17 586
= 30483 25
refl 30482
law 30485
subst 30484 69 15306 19226 30486
= 30480 29913
refl 30479
law 30489
subst 30488 252 5 22456 30490
subst 30481 30482 30356 30487 30491
= 29100 29103
spec 12263 17 12264
spec 30493 5 30494
subst 30478 30479 30356 30492 30495
= 24728 15610
= 387 1
spec 25498 51 25499
= 1 13839
= 13839 1
= 28588 193
add0 17
law 30503
refl 30126
law 30505
subst 30502 18856 17 30504 30506
addS 17 0
law 30508
subst 30501 30126 168 30507 30509
refl 3624
law 30511
subst 30500 3624 168 30510 30512
subst 30498 3624 30107 30499 30513
refl 287
law 30515
subst 30497 168 30107 30514 30516
subst 30475 30476 30356 30496 30517
refl 30472
law 30519
subst 30474 287 30356 30518 30520
* 1 24728
= 30346 30522
subst 30523 387 3563 28601 30349
subst 30355 30472 30357 30521 30524
subst 30355 30357 30353 30471 30525
subst 30354 30345 30353 30526 30349
+ 5 15598
* 30107 30528
+ 17 12411
* 3563 30530
= 30531 1
+ 15306 29888
+ 30528 30533
+ 19178 29986
+ 30530 30535
= 30536 1
+ 15598 30533
+ 5 30538
+ 12411 30535
+ 17 30540
= 30541 25
= 30540 1
+ 15306 30377
+ 12411 29986
+ 19178 30545
= 30546 29597
refl 30544
law 30548
subst 30547 30377 30351 30381 30549
+ 12411 29597
+ 19178 29569
= 30551 30552
+ 2117 8
+ 2117 1
+ 5 30555
= 30554 30556
all 30557
spec 34 15598 3839
spec 30558 15306 30559
spec 30553 29888 30560
subst 30543 30544 30352 30550 30561
refl 30539
law 30563
subst 30542 30538 30352 30562 30564
+ 30530 1
+ 17 29569
= 30566 30567
spec 27588 15598 27589
spec 30568 30533 30569
subst 30537 30539 30353 30565 30570
* 51 30528
* 17 30528
+ 30572 30573
* 51 30530
* 112 30530
+ 30575 30576
= 30577 1
+ 30528 30573
+ 30530 30576
= 30580 30566
= 30576 1
+ 69 30022
* 112 12411
+ 586 30584
= 30585 1
+ 15306 30022
+ 19178 30584
= 30588 29597
= 30584 1
* 15306 112
spec 19235 112 19236
* 586 127
= 30593 12813
refl 30032
law 30595
subst 30594 69 15306 19226 30596
= 1 30593
spec 29930 112 29931
subst 30598 30032 30022 30599 30596
subst 30590 30032 30591 30597 30600
subst 30590 30591 29888 30592 30601
refl 30587
law 30603
subst 30589 30022 29888 30602 30604
+ 1 30584
= 30585 30606
refl 30583
law 30608
subst 30607 69 15306 19226 30609
subst 30586 30587 30533 30605 30610
* 112 25
+ 586 492
= 30612 30613
spec 28460 5 28461
spec 30614 15598 30615
subst 30582 30583 30533 30611 30616
refl 30579
law 30618
subst 30581 30573 30533 30617 30619
+ 1 30576
= 30577 30621
= 30575 1
+ 252 29693
* 51 12411
+ 13277 30625
= 30626 1
+ 5 29693
+ 17 30625
= 30629 25
spec 56 15598 3839
refl 30628
law 30632
subst 30630 29693 15598 30631 30633
+ 1 30625
= 30626 30635
refl 30624
law 30637
subst 30636 252 5 22456 30638
subst 30627 30628 30528 30634 30639
spec 29026 15598 29027
subst 30623 30624 30528 30640 30641
refl 30574
law 30643
subst 30622 30572 30528 30642 30644
subst 30578 30579 30534 30620 30645
spec 30493 30528 30494
subst 30532 30574 30534 30646 30647
subst 30532 30534 30353 30571 30648
* 30107 12077
* 3563 30192
= 30651 29100
= 30192 1
* 3563 5
* 14589 17
= 30655 1
+ 252 148
+ 13277 146
= 30658 1
+ 5 148
+ 17 146
= 30661 25
refl 30660
law 30663
subst 30662 148 15598 28961 30664
+ 1 146
= 30658 30666
refl 30657
law 30668
subst 30667 252 5 22456 30669
subst 30659 30660 30528 30665 30670
spec 29121 5 29122
subst 30656 30657 30528 30671 30672
= 30192 15610
refl 12077
law 30675
subst 30674 387 3563 28601 30676
subst 30653 30654 30528 30673 30677
refl 30650
law 30679
subst 30652 12077 30528 30678 30680
* 1 30192
= 30342 30682
refl 30336
law 30684
subst 30683 168 30107 30514 30685
subst 30344 30650 30529 30681 30686
subst 30344 30529 30353 30649 30687
subst 30344 30353 30345 30527 30688
subst 30344 30345 16093 30350 30689
subst 30343 30336 16093 30690 30685
* 25950 1
= 30692 30218
= 1 30339
= 30339 1
* 389 387
* 30696 16093
* 351 349
* 30698 25950
* 1 25950
= 30699 30700
spec 19710 387 19711
refl 30697
law 30703
subst 30701 30696 16093 30702 30704
= 1 30699
* 30698 1
* 351 799
= 30707 30708
spec 19739 387 19740
spec 30709 16093 30710
subst 30706 30697 30337 30711 30704
subst 30695 30697 30166 30705 30712
refl 30337
law 30714
subst 30694 30337 30166 30713 30715
refl 30167
law 30717
subst 30693 30166 30337 30716 30718
subst 30341 16093 30336 30691 30719
* 30192 1
* 24985 30721
* 30342 19162
= 30722 30723
* 25031 59
* 796 22667
= 30725 30726
all 30727
* 13191 59
* 1386 70
= 30729 30730
all 30731
all 30732
spec 592 168 3839
spec 30733 389 30734
spec 30728 12077 30735
spec 30724 30201 30736
subst 30335 30338 30167 30720 30737
refl 30222
law 30739
subst 30334 30222 30167 30738 30740
refl 30216
law 30742
subst 30333 30167 30222 30741 30743
subst 30221 30224 30207 30331 30744
+ 30213 1
= 30214 30746
refl 30212
law 30748
subst 30747 30165 30168 3839 30749
subst 30215 30216 30207 30745 30750
+ 30194 1
* 25951 30752
+ 30213 30309
= 30753 30754
* 30182 8
+ 30183 30315
= 30756 30757
all 30758
spec 74 16094 3839
spec 30759 30202 30760
spec 30755 1 30761
subst 30210 30212 30207 30751 30762
mp 30208 30209 30763
intro 30764
mp 30200 30204 30765
intro 30766
mp 30191 3839 30767
intro 30768
gen 30769
mp 30171 30180 30770
intro 30771
dne 30772
mp 30164 3839 30773
intro 30774
gen 30775
mp 30090 30155 30776
intro 30777
dne 30778
mp 30087 3839 30779
intro 30780
gen 30781
mp 611 3839 30782
intro 30783
dne 30784
intro 30785
intro 30786
intro 30787
intro 30788
gen 30789
gen 30790
gen 30791
gen 30792
mp 634 30077 30793
intro 30794
* 23459 69
= 30796 1
* 112 83
* 112 69
* 127 30799
= 30800 1
* 112 15604
* 146 148
= 1 30803
spec 30412 70 30413
refl 588
law 30806
subst 30804 588 30802 30805 30807
= 30800 22153
= 30799 1
* 17 148
= 1 30811
= 30811 1
= 30811 70
refl 15604
law 30815
subst 30814 70 15610 29646 30816
subst 30813 30020 29884 30041 30817
subst 30812 15604 29884 30818 30816
* 17 64
= 30382 1
* 1 69
= 30391 59
refl 30822
law 30824
subst 30823 69 15306 19226 30825
* 15610 5
spec 29640 5 29641
* 70 5
= 30403 15610
refl 30829
law 30831
subst 30830 70 15610 29646 30832
= 1 30403
spec 19193 5 29651
subst 30834 30829 30820 30835 30832
subst 30821 30829 30827 30833 30836
subst 30821 30827 30822 30828 30837
subst 30821 30822 29884 30826 30838
= 30799 492
refl 83
law 30841
subst 30840 59 64 15613 30842
subst 30810 30820 29884 30839 30843
subst 30810 29884 15604 30819 30844
refl 30798
law 30846
subst 30809 83 15604 30845 30847
subst 30801 30802 588 30808 30848
spec 28937 59 28938
subst 30797 30798 588 30849 30850
gen 30851
gen 30852
gen 30853
gen 30854
mp 593 30795 30855
intro 30856
spec 575 1 3839
mp 483 30858 3839
* 17 29535
s 30860
= 1413 30861
imp 30862 89
all 30863
imp 30864 89
s 59
* 6 30866
= 30867 579
spec 30863 30866 3839
s 64
* 193 30870
* 1 1
* 1 30872
s 30873
= 30871 30874
subst 16345 5 193 3839 16347
* 6 5
s 30877
* 14287 30878
= 30879 1
+ 30872 30873
+ 30872 30881
+ 30872 30882
+ 1 30883
+ 1 30884
+ 1 30885
+ 51 30886
+ 51 30887
* 193 193
* 193 30889
s 30890
* 6 6
* 6 30892
s 30893
= 1 30894
= 30894 1
+ 30887 51
+ 577 578
+ 577 30898
+ 577 30899
+ 5 30900
+ 5 30901
+ 5 30902
+ 51 30903
+ 30904 51
= 30905 1
+ 30886 51
+ 51 30907
+ 30903 51
+ 51 30909
= 30910 470
= 30909 1
+ 51 30885
+ 1 30913
spec 29056 30885 29058
+ 30885 51
+ 1 30916
+ 30902 51
+ 5 30918
= 30919 8
= 30918 1
+ 51 30884
+ 1 30922
spec 29056 30884 29058
+ 30884 51
+ 1 30925
+ 30901 51
+ 5 30927
= 30928 8
= 30927 1
+ 51 30883
+ 1 30931
spec 29056 30883 29058
+ 30883 51
+ 1 30934
+ 30900 51
+ 5 30936
= 30937 8
= 30936 1
+ 51 30882
+ 30872 30940
+ 577 470
+ 577 1
+ 51 30943
= 30942 30944
+ 29535 8
+ 29535 1
+ 5 30947
= 30946 30948
all 30949
spec 34 30872 3839
spec 30950 51 30951
spec 30945 30882 30952
+ 30882 51
+ 30872 30954
+ 30899 51
+ 577 30956
= 30957 30943
= 30956 1
+ 51 30881
+ 30872 30960
spec 30945 30881 30952
+ 30881 51
+ 30872 30963
+ 30898 51
+ 577 30965
= 30966 30943
= 30965 1
+ 51 30873
+ 30872 30969
spec 30945 30873 30952
+ 30873 51
+ 30872 30972
+ 578 51
+ 577 30974
= 30975 30943
+ 578 1
+ 1 578
= 30977 30978
spec 15 30873 3839
spec 30979 51 30980
refl 30973
law 30982
subst 30976 30972 30969 30981 30983
+ 30898 1
+ 577 30977
= 30985 30986
+ 29535 5
+ 30988 1
= 30989 30946
all 30990
spec 23 30872 3839
spec 30991 30873 30992
spec 30987 51 30993
subst 30968 30973 30970 30984 30994
subst 30968 30970 30960 30971 30995
refl 30964
law 30997
subst 30967 30963 30960 30996 30998
+ 30899 1
+ 577 30985
= 31000 31001
spec 30991 30881 30992
spec 31002 51 31003
subst 30959 30964 30961 30999 31004
subst 30959 30961 30940 30962 31005
refl 30955
law 31007
subst 30958 30954 30940 31006 31008
+ 30900 1
+ 577 31000
= 31010 31011
spec 30991 30882 30992
spec 31012 51 31013
subst 30939 30955 30941 31009 31014
subst 30939 30941 30931 30953 31015
refl 30935
law 31017
subst 30938 30934 30931 31016 31018
+ 30901 1
+ 5 31010
= 31020 31021
spec 22 30883 27629
spec 31022 51 31023
subst 30930 30935 30932 31019 31024
subst 30930 30932 30922 30933 31025
refl 30926
law 31027
subst 30929 30925 30922 31026 31028
+ 30902 1
+ 5 31020
= 31030 31031
spec 22 30884 27629
spec 31032 51 31033
subst 30921 30926 30923 31029 31034
subst 30921 30923 30913 30924 31035
refl 30917
law 31037
subst 30920 30916 30913 31036 31038
+ 30903 1
+ 5 31030
= 31040 31041
spec 22 30885 27629
spec 31042 51 31043
subst 30912 30917 30914 31039 31044
subst 30912 30914 30887 30915 31045
refl 30908
law 31047
subst 30911 30907 30887 31046 31048
+ 30904 1
+ 51 31040
= 31050 31051
spec 20789 30886 20790
spec 31052 51 31053
subst 30906 30908 30888 31049 31054
s 30887
= 1 30905
+ 30887 0
s 31058
+ 30904 0
s 31060
= 31061 193
add0 30887
law 31063
refl 31059
law 31065
subst 31062 31058 30887 31064 31066
addS 30887 0
law 31068
subst 30906 31059 31056 31067 31069
refl 30897
law 31071
subst 31057 30897 31056 31070 31072
= 30894 193
= 30893 1
+ 1 30872
+ 1 31076
+ 51 31077
* 470 31078
+ 5 577
+ 5 31080
+ 51 31081
* 12259 31082
= 31083 1
+ 1 30882
+ 31078 31085
+ 5 30899
+ 31082 31087
= 31088 1
+ 31077 31085
+ 51 31090
+ 31081 31087
+ 51 31092
= 31093 470
= 31092 1
+ 31076 31085
+ 1 31096
+ 31080 31087
+ 5 31098
= 31099 8
= 31098 1
+ 30872 31085
+ 1 31102
+ 577 31087
+ 5 31104
= 31105 8
+ 577 8
+ 5 30943
= 31107 31108
spec 30950 1 30951
spec 31109 30882 31110
refl 31103
law 31112
subst 31106 31102 30884 31111 31113
+ 31080 1
= 31115 31108
spec 22 30872 27629
spec 31116 31085 31117
subst 31101 31103 30885 31114 31118
refl 31097
law 31120
subst 31100 31096 30885 31119 31121
+ 31081 1
+ 5 31115
= 31123 31124
spec 22 31076 27629
spec 31125 31085 31126
subst 31095 31097 30886 31122 31127
refl 31091
law 31129
subst 31094 31090 30886 31128 31130
+ 31082 1
+ 51 31123
= 31132 31133
spec 20789 31077 20790
spec 31134 31085 31135
subst 31089 31091 30887 31131 31136
* 51 31078
* 1 31078
+ 31138 31139
* 51 31082
* 5 31082
+ 31141 31142
= 31143 1
+ 31078 31139
+ 31082 31142
= 31146 31132
= 31142 1
* 1 31077
+ 52 31149
* 5 31081
+ 19084 31151
= 31152 1
+ 1 31149
+ 5 31151
= 31155 8
= 31151 1
* 1 31076
+ 30872 31158
* 5 31080
+ 577 31160
= 31161 30943
* 5 8
+ 577 59
= 31163 31164
spec 73 1 27728
spec 31165 30872 31166
refl 31159
law 31168
subst 31162 31158 30881 31167 31169
spec 31165 31076 31166
subst 31157 31159 30882 31170 31171
refl 31154
law 31173
subst 31156 31149 30882 31172 31174
+ 1 31151
= 31152 31176
refl 31150
law 31178
subst 31177 52 1 19087 31179
subst 31153 31154 31085 31175 31180
spec 27742 31077 27743
subst 31148 31150 31085 31181 31182
refl 31145
law 31184
subst 31147 31139 31085 31183 31185
+ 1 31142
= 31143 31187
= 31141 1
* 51 31077
+ 16694 31190
* 51 31081
+ 16694 31192
= 31193 1
+ 51 31190
+ 51 31192
= 31196 470
= 31192 1
* 51 31076
+ 55 31199
* 51 31080
+ 252 31201
= 31202 1
+ 1 31199
+ 5 31201
= 31205 8
= 31201 1
* 51 30872
+ 55 31208
* 51 577
+ 252 31210
= 31211 1
+ 1 31208
+ 5 31210
= 31214 8
spec 56 30872 3839
refl 31213
law 31217
subst 31215 31208 30872 31216 31218
+ 1 31210
= 31211 31220
refl 31209
law 31222
subst 31221 55 1 22831 31223
subst 31212 31213 31076 31219 31224
spec 22301 1 22302
spec 22300 30872 31226
subst 31207 31209 31076 31225 31227
refl 31204
law 31229
subst 31206 31199 31076 31228 31230
+ 1 31201
= 31202 31232
refl 31200
law 31234
subst 31233 55 1 22831 31235
subst 31203 31204 31077 31231 31236
spec 22300 31076 31226
subst 31198 31200 31077 31237 31238
refl 31195
law 31240
subst 31197 31190 31077 31239 31241
+ 1 31192
= 31193 31243
refl 31191
law 31245
subst 31244 16694 51 16776 31246
subst 31194 31195 31078 31242 31247
spec 29711 31077 29712
subst 31189 31191 31078 31248 31249
refl 31140
law 31251
subst 31188 31138 31078 31250 31252
subst 31144 31145 31086 31186 31253
spec 12263 1 12264
spec 12262 31078 31255
subst 31084 31140 31086 31254 31256
subst 31084 31086 30887 31137 31257
* 470 30889
* 12259 30892
= 31260 12260
= 30892 1
* 470 470
* 12259 12259
= 31264 1
+ 470 31076
spec 20788 31076 30142
* 1 470
+ 29709 31268
* 51 12259
* 5 12259
+ 31270 31271
= 31272 1
+ 470 31268
+ 12259 31271
= 31275 20786
= 31271 1
+ 52 30872
+ 19084 577
+ 1 577
= 31279 31280
refl 31278
law 31282
subst 31281 52 1 19087 31283
spec 27742 1 27743
subst 31277 31278 31076 31284 31285
refl 31274
law 31287
subst 31276 31268 31076 31286 31288
+ 1 31271
= 31272 31290
= 31270 1
+ 16694 252
= 31293 1
+ 51 55
+ 51 252
= 31296 470
refl 31295
law 31298
subst 31297 55 1 22831 31299
+ 1 252
= 31293 31301
refl 29710
law 31303
subst 31302 16694 51 16776 31304
subst 31294 31295 470 31300 31305
spec 29711 1 29712
subst 31292 29710 470 31306 31307
refl 31269
law 31309
subst 31291 29709 470 31308 31310
subst 31273 31274 31266 31289 31311
spec 12262 470 31255
subst 31265 31269 31266 31312 31313
subst 31265 31266 31078 31267 31314
* 470 193
* 12259 6
= 31317 12260
refl 31316
law 31319
subst 31318 193 470 14534 31320
* 1 6
= 30892 31322
refl 30889
law 31324
subst 31323 193 470 14534 31325
subst 31262 31316 31263 31321 31326
subst 31262 31263 31078 31315 31327
refl 31259
law 31329
subst 31261 30889 31078 31328 31330
* 1 30892
= 30893 31332
refl 30890
law 31334
subst 31333 193 470 14534 31335
subst 31075 31259 31079 31331 31336
subst 31075 31079 30887 31258 31337
refl 30891
law 31339
subst 31074 30890 30887 31338 31340
subst 30896 31056 30897 31073 31341
subst 30896 30897 30888 31055 31342
subst 30895 30891 30888 31343 31340
+ 51 470
+ 51 31076
* 31345 31346
+ 51 12259
+ 51 31080
* 31348 31349
= 31350 1
+ 1 31085
+ 51 31352
+ 31346 31353
+ 5 31087
+ 51 31355
+ 31349 31356
= 31357 1
+ 31076 31353
+ 51 31359
+ 31080 31356
+ 51 31361
= 31362 470
= 31361 1
+ 30872 31353
+ 1 31365
+ 577 31356
+ 5 31367
= 31368 8
= 31367 1
+ 30872 31352
+ 51 31371
+ 577 31355
+ 51 31373
= 31374 470
= 31373 1
spec 31109 31085 31110
subst 31376 31103 30885 31114 31377
refl 31372
law 31379
subst 31375 31371 30885 31378 31380
spec 30945 31352 30952
subst 31370 31372 30913 31381 31382
refl 31366
law 31384
subst 31369 31365 30913 31383 31385
spec 31116 31353 31117
subst 31364 31366 30914 31386 31387
subst 31364 30914 30887 30915 31388
refl 31360
law 31390
subst 31363 31359 30887 31389 31391
+ 31349 1
+ 51 31115
= 31393 31394
spec 20789 31076 20790
spec 31395 31353 31396
subst 31358 31360 30888 31392 31397
* 51 31346
* 470 31346
+ 31399 31400
* 51 31349
* 12259 31349
+ 31402 31403
= 31404 1
+ 31346 31400
+ 31349 31403
= 31407 31393
= 31403 1
+ 1 30881
+ 31346 31410
+ 5 30898
+ 31349 31412
= 31413 1
+ 31076 31410
+ 51 31415
+ 31080 31412
+ 51 31417
= 31418 470
= 31417 1
+ 30872 31410
+ 1 31421
+ 577 31412
+ 5 31423
= 31424 8
spec 31109 30881 31110
refl 31422
law 31427
subst 31425 31421 31085 31426 31428
spec 31116 31410 31117
subst 31420 31422 31352 31429 31430
refl 31416
law 31432
subst 31419 31415 31352 31431 31433
spec 31395 31410 31396
subst 31414 31416 31353 31434 31435
* 1 31346
+ 31399 31437
* 5 31349
+ 31402 31439
= 31440 1
+ 31346 31437
+ 31349 31439
= 31443 31393
= 31439 1
+ 52 31158
+ 19084 31160
= 31447 1
+ 1 31158
+ 5 31160
= 31450 8
refl 31449
law 31452
subst 31451 31158 30881 31167 31453
+ 1 31160
= 31447 31455
refl 31446
law 31457
subst 31456 52 1 19087 31458
subst 31448 31449 31410 31454 31459
spec 27742 31076 27743
subst 31445 31446 31410 31460 31461
refl 31442
law 31463
subst 31444 31437 31410 31462 31464
+ 1 31439
= 31440 31466
= 31402 1
+ 16694 31199
+ 16694 31201
= 31470 1
+ 51 31199
+ 51 31201
= 31473 470
refl 31472
law 31475
subst 31474 31199 31076 31228 31476
= 31470 31232
refl 31469
law 31479
subst 31478 16694 51 16776 31480
subst 31471 31472 31346 31477 31481
spec 29711 31076 29712
subst 31468 31469 31346 31482 31483
refl 31438
law 31485
subst 31467 31399 31346 31484 31486
subst 31441 31442 31411 31465 31487
spec 12262 31346 31255
subst 31409 31438 31411 31488 31489
subst 31409 31411 31353 31436 31490
refl 31406
law 31492
subst 31408 31400 31353 31491 31493
+ 1 31403
= 31404 31495
refl 31401
law 31497
subst 31496 31399 31346 31484 31498
subst 31405 31406 31354 31494 31499
* 31348 1
+ 55 12260
= 31501 31502
spec 12263 470 12264
spec 31503 31346 31504
subst 31351 31401 31354 31500 31505
subst 31351 31354 30888 31398 31506
* 193 1
s 31508
* 31345 31509
* 31348 30878
= 31511 31501
= 30878 1
+ 31076 51
+ 31080 51
= 31515 1
+ 51 30872
+ 1 31517
spec 29056 30872 29058
+ 30872 51
+ 1 31520
+ 577 51
+ 5 31522
= 31523 8
= 30943 31280
spec 15 30872 3839
spec 31525 51 31526
refl 31521
law 31528
subst 31524 31520 31517 31527 31529
spec 31116 51 31117
subst 31516 31521 31518 31530 31531
subst 31516 31518 31346 31519 31532
s 31076
= 1 31515
+ 31076 0
s 31536
+ 31080 0
s 31538
= 31539 193
add0 31076
law 31541
refl 31537
law 31543
subst 31540 31536 31076 31542 31544
addS 31076 0
law 31546
subst 31516 31537 31534 31545 31547
refl 31514
law 31549
subst 31535 31514 31534 31548 31550
= 30878 193
= 30877 1
* 470 1
* 12259 5
= 31555 1
+ 55 30872
+ 252 577
= 31558 31280
refl 31557
law 31560
subst 31559 55 1 22831 31561
spec 12262 1 31255
subst 31556 31557 31076 31562 31563
= 30877 64
refl 31508
law 31566
subst 31565 193 470 14534 31567
subst 31553 31554 31076 31564 31568
refl 31509
law 31570
subst 31552 31508 31076 31569 31571
subst 31513 31534 31514 31551 31572
subst 31513 31514 31346 31533 31573
refl 31510
law 31575
subst 31512 31509 31346 31574 31576
* 1 30878
= 30879 31578
s 193
= 14287 1
+ 470 51
+ 12259 51
= 31583 1
+ 51 6351
+ 51 3696
= 31586 470
refl 31585
law 31588
subst 31587 6351 470 14516 31589
spec 20788 51 30142
subst 31584 31585 31345 31590 31591
s 470
= 1 31583
+ 470 0
s 31595
+ 12259 0
s 31597
= 31598 193
add0 470
law 31600
refl 31596
law 31602
subst 31599 31595 470 31601 31603
addS 470 0
law 31605
subst 31584 31596 31593 31604 31606
refl 31582
law 31608
subst 31594 31582 31593 31607 31609
= 14287 193
refl 31580
law 31612
subst 31611 193 470 14534 31613
subst 31581 31593 31582 31610 31614
subst 31581 31582 31345 31592 31615
* 31580 31509
refl 31617
law 31618
subst 31579 31580 31345 31616 31619
subst 30880 31510 31347 31577 31620
subst 30880 31347 30888 31507 31621
subst 30880 30888 30891 31344 31622
subst 30875 193 5 30876 31623
mp 30868 30869 31624
intro 31625
mp 30865 3839 31626
intro 31627
gen 31628
mp 196 30859 31629
intro 31630
dne 31631
intro 31632
gen 31633
mp 585 30857 31634
intro 31635
spec 19118 1 19119
mp 483 31637 3839
mp 16923 31638 16965
intro 31639
mp 192 16977 31640
intro 31641
gen 31642
mp 576 31636 31643
intro 31644
imp 563 89
all 31646
= 26337 17
imp 31648 89
all 31649
imp 31650 89
imp 31651 89
imp 844 31652
imp 31653 89
imp 31654 89
all 31655
imp 31656 89
* 193 5
spec 553 31658 3839
spec 31657 17 31659
imp 852 89
all 31661
imp 31662 89
spec 31661 1 3839
imp 26344 852
* 614 1
+ 31666 5
= 31667 389
imp 31668 89
all 31669
imp 31670 89
imp 31671 89
imp 15823 31672
imp 31673 89
imp 31674 15832
all 31675
= 556 351
imp 31677 89
all 31678
imp 31679 89
imp 31680 89
imp 277 31681
imp 31682 89
= 351 279
imp 31684 89
all 31685
imp 31686 89
imp 31687 89
imp 277 31688
imp 31689 89
imp 31683 31690
all 31691
all 31692
spec 567 112 3839
spec 31693 17 31694
spec 31676 5 31695
spec 31665 1 31696
mp 563 31697 3839
mp 286 31664 31698
intro 31699
mp 31663 3839 31700
intro 31701
gen 31702
mp 31647 31660 31703
intro 31704
dne 31705
gen 31706
gen 31707
gen 31708
mp 574 31645 31709
intro 31710
mp 562 3839 26483
intro 31712
dne 31713
mp 277 3839 31714
mp 560 3839 3839
intro 31716
intro 31717
mp 562 3839 31718
intro 31719
dne 31720
spec 697 1 3839
= 1 26496
subst 31723 556 127 3839 26504
subst 11997 556 279 26505 31724
mp 280 31722 31725
intro 31726
mp 699 3839 31727
intro 31728
gen 31729
mp 559 31721 31730
intro 31731
dne 31732
mp 283 31715 31733
intro 31734
intro 31735
gen 31736
gen 31737
gen 31738
gen 31739
mp 568 31711 31740
intro 31741
= 542 168
imp 31743 89
all 31744
imp 31745 89
imp 31746 89
imp 540 31747
imp 31748 89
imp 31749 89
all 31750
imp 31751 89
imp 552 31752
all 31753
= 7 168
imp 31755 89
all 31756
imp 31757 89
+ 1413 5
= 31759 0
imp 31760 89
all 31761
imp 31762 89
imp 31763 89
imp 31758 31764
imp 31765 89
imp 31766 89
all 31767
imp 31768 89
ind 552
+ 58 0
= 31771 0
imp 31772 89
all 31773
imp 31774 89
imp 31775 89
imp 474 31776
imp 31777 89
spec 31767 0 3839
mp 474 3839 30092
* 193 0
+ 31781 0
= 31782 0
spec 31773 0 3839
* 6 0
+ 31785 0
= 31786 1
mul0 193
law 31788
add0 31781
law 31790
subst 31787 31781 0 31789 31791
mp 31783 31784 31792
intro 31793
mp 31775 31780 31794
intro 31795
mp 31778 31779 31796
intro 31797
mp 31769 31770 31798
+ 799 5
= 31800 387
imp 31801 89
all 31802
imp 31803 89
imp 31804 89
imp 18655 31805
imp 31806 89
imp 31807 89
all 31808
imp 31809 89
mp 546 3839 3839
intro 31811
intro 31812
mp 548 3839 31813
intro 31814
dne 31815
+ 20000 5
= 31817 349
imp 31818 89
all 31819
imp 31820 89
imp 31821 89
imp 29299 31822
imp 31823 89
imp 31824 89
all 31825
imp 31826 89
= 6 387
imp 31828 89
= 14446 349
imp 31830 89
all 31831
imp 31832 89
+ 799 168
= 31834 387
imp 31835 89
all 31836
imp 31837 89
imp 31838 89
imp 31833 31839
imp 31840 89
spec 31825 6 3839
imp 30122 89
imp 31843 17710
imp 13379 31844
spec 210 6 3839
spec 31845 387 31846
mp 25700 31847 3839
mp 31829 31848 3839
mp 31833 3839 31849
+ 541 6
= 31851 168
spec 31836 1 3839
+ 796 168
= 31854 1
s 542
s 26526
= 31857 193
refl 31856
law 31859
subst 31858 542 17 3839 31860
addS 541 5
law 31862
subst 31855 31856 168 31861 31863
mp 31852 31853 31864
intro 31865
mp 31838 31850 31866
intro 31867
mp 31841 31842 31868
intro 31869
mp 31827 3839 31870
intro 31871
+ 799 0
= 31873 387
imp 31874 89
all 31875
imp 31876 89
imp 31877 89
imp 19865 31878
imp 31879 89
spec 31825 0 3839
spec 474 112 3839
mp 19865 3839 31882
* 387 193
+ 31884 0
= 31885 168
spec 31875 193 3839
+ 26929 0
= 31888 1
+ 541 387
= 26774 1
+ 64 1
+ 64 168
= 31892 31893
= 1 349
= 1 168
refl 6
law 31897
subst 31896 6 387 3839 31898
refl 387
law 31900
subst 31895 387 6 31899 31901
+ 58 6
refl 31903
law 31904
subst 31894 6 387 31902 31905
subst 31891 31851 168 31864 31906
mulS 387 1
law 31908
add0 31884
law 31910
subst 31889 31884 31890 31909 31911
subst 31889 31890 168 31907 31912
mp 31886 31887 31913
intro 31914
mp 31877 31883 31915
intro 31916
mp 31880 31881 31917
intro 31918
mp 31827 3839 31919
intro 31920
mp 31829 31872 31921
intro 31922
dne 31923
mp 31827 3839 31924
intro 31925
gen 31926
mp 545 31816 31927
intro 31928
dne 31929
intro 31930
mp 548 3839 26665
intro 31932
dne 31933
mp 540 31931 31934
mp 31810 3839 31935
intro 31936
gen 31937
mp 551 3839 31938
intro 31939
dne 31940
intro 31941
gen 31942
mp 31754 31799 31943
gen 31944
mp 554 31742 31945
intro 31946
imp 17715 522
imp 483 31948
all 31949
imp 31950 526
imp 31951 89
imp 31952 89
imp 483 31953
imp 31954 89
imp 31955 89
all 31956
imp 31957 89
imp 534 31958
all 31959
imp 14417 522
imp 483 31961
all 31962
imp 31963 200
imp 31964 89
imp 31965 89
imp 483 31966
imp 31967 89
imp 31968 89
all 31969
imp 31970 89
ind 534
= 59 168
imp 31973 89
all 31974
imp 31975 89
imp 14417 31976
imp 483 31977
all 31978
imp 102 89
imp 31979 31980
imp 31981 89
imp 31982 89
imp 474 31983
imp 31984 89
spec 31969 193 3839
spec 181 0 3839
imp 108 483
imp 479 31988
all 31989
spec 125 51 3839
spec 31990 1 31991
spec 31989 0 31992
mp 483 31993 3839
mp 14417 31994 3839
mp 14363 31987 31995
intro 31996
dne 31997
intro 31998
intro 31999
gen 32000
mp 31979 3839 32001
mp 102 32002 26319
intro 32003
mp 31982 31780 32004
intro 32005
mp 31985 31986 32006
intro 32007
mp 31971 31972 32008
= 8 349
imp 32010 89
all 32011
imp 32012 89
imp 32013 522
imp 483 32014
all 32015
imp 863 89
imp 32016 32017
imp 32018 89
imp 32019 89
imp 483 32020
imp 32021 89
imp 32022 89
all 32023
imp 32024 89
* 5 168
= 470 32026
imp 32027 89
all 32028
imp 32029 89
* 17 387
= 59 32031
imp 32032 89
all 32033
imp 32034 89
imp 17715 32035
imp 483 32036
all 32037
= 113 32026
imp 32039 89
all 32040
imp 32041 89
imp 32042 89
imp 32038 32043
imp 32044 89
imp 32045 89
imp 32030 32046
imp 32047 89
spec 32023 31322 3839
spec 490 1 3839
spec 489 6 32050
mp 483 32051 3839
spec 474 5 3839
mp 14455 32052 32053
mp 32030 3839 32054
imp 31896 89
= 70 112
imp 32057 89
all 32058
imp 32059 89
= 70 148
imp 32061 89
all 32062
imp 32063 89
imp 32060 32064
spec 503 1 3839
spec 502 5 32066
spec 32065 168 32067
imp 601 649
imp 483 32069
spec 32070 1 3839
mp 483 32071 3839
spec 505 17 29417
spec 209 168 27017
mp 17715 32074 3839
mp 32056 32075 3839
mp 540 32073 32076
mp 518 32072 32077
mp 522 32068 32078
mp 32035 3839 32079
intro 32080
= 64 32026
spec 32033 5 3839
= 15610 32031
subst 7533 1 168 3839 10002
* 1 387
= 541 32086
spec 66 168 3839
spec 32087 5 32088
subst 32084 168 1 32085 32089
mp 32082 32083 32090
intro 32091
mp 32035 3839 32092
intro 32093
mp 32056 32081 32094
intro 32095
dne 32096
intro 32097
intro 32098
gen 32099
mp 32038 3839 32100
= 8 32026
imp 32102 89
all 32103
imp 32104 89
spec 25490 1 25491
spec 27172 31322 32106
mp 121 32107 3839
spec 513 1 3839
spec 512 6 32109
mp 14455 32110 32053
mp 32105 32108 32111
mp 32042 32101 32112
intro 32113
mp 32045 32055 32114
intro 32115
mp 32048 32049 32116
intro 32117
intro 32118
mp 121 3839 3839
intro 32120
intro 32121
mp 527 3839 32122
intro 32123
dne 32124
mp 121 32119 32125
intro 32126
mp 525 3839 3839
intro 32128
intro 32129
mp 527 3839 32130
intro 32131
dne 32132
mp 525 32127 32133
intro 32134
mp 528 3839 3839
intro 32136
intro 32137
mp 530 3839 32138
intro 32139
dne 32140
mp 528 32135 32141
intro 32142
mp 530 3839 25661
intro 32144
dne 32145
mp 483 32143 32146
intro 32147
mp 531 32148 3839
mp 32025 3839 32149
intro 32150
gen 32151
mp 533 3839 32152
intro 32153
dne 32154
intro 32155
gen 32156
mp 31960 32009 32157
gen 32158
mp 536 31947 32159
intro 32160
+ 27682 1
= 32162 69
imp 32163 89
all 32164
imp 32165 89
= 25 27682
imp 32167 89
all 32168
imp 32169 89
= 113 28447
imp 32171 89
all 32172
imp 32173 89
+ 28447 1
= 32175 5
imp 32176 89
all 32177
imp 32178 89
imp 32179 121
imp 32174 32180
spec 27173 19084 27174
spec 32181 59 32182
= 5 19084
spec 27024 19084 27025
= 1 27682
refl 19084
law 32187
subst 32186 19084 5 27700 32188
mp 32184 32185 32189
mp 32170 32183 32190
= 32175 148
imp 32192 89
all 32193
imp 32194 89
imp 483 32195
imp 18392 32196
= 147 12417
imp 32198 89
all 32199
imp 32200 89
imp 108 32201
imp 18448 32202
all 32203
= 2190 112
imp 32205 89
all 32206
imp 32207 89
+ 12444 1
= 32209 148
imp 32210 89
all 32211
imp 32212 89
imp 108 32213
imp 32208 32214
all 32215
all 32216
spec 157 5 3839
spec 32217 5 32218
spec 32204 51 32219
spec 32197 1 32220
mp 18827 32221 25694
mp 483 32222 3839
mp 32166 32191 32223
intro 32224
gen 32225
gen 32226
mp 514 32161 32227
intro 32228
+ 3624 1
= 32230 3696
imp 32231 89
all 32232
imp 32233 89
= 21181 18
imp 32235 89
all 32236
imp 32237 89
imp 32238 27170
all 32239
spec 166 5 3839
spec 32240 1 32241
spec 164 51 32242
= 169 3696
imp 32244 89
all 32245
imp 32246 89
= 32230 168
imp 32248 89
all 32249
imp 32250 89
+ 13839 1
= 32252 387
imp 32253 89
all 32254
imp 32255 89
= 32252 5
imp 32257 89
all 32258
imp 32259 89
imp 13379 32260
imp 32256 32261
+ 13938 1
= 32263 17
imp 32264 89
all 32265
imp 32266 89
= 32263 5
imp 32268 89
all 32269
imp 32270 89
imp 108 32271
imp 32267 32272
all 32273
spec 125 3696 3839
spec 32274 6 32275
spec 32262 6351 32276
= 3696 6
imp 30125 32260
spec 110 3696 3839
spec 32279 6 32280
subst 31896 6 12259 30135 31898
subst 30125 12259 6 32282 30123
mp 32278 32281 32283
mp 32251 32277 32284
= 7 3696
imp 32286 89
all 32287
imp 32288 89
= 388 168
imp 32290 89
all 32291
imp 32292 89
imp 186 13379
imp 32293 32294
spec 13388 193 13389
spec 32295 6351 32296
mp 173 32297 3839
= 193 6351
imp 14514 186
spec 110 193 3839
spec 32300 6351 32301
subst 3697 6351 470 14516 14532
subst 14514 470 6351 32303 14534
mp 32299 32302 32304
mp 32289 32298 32305
mp 32247 32285 32306
mp 32234 32243 32307
intro 32308
gen 32309
gen 32310
mp 507 32229 32311
intro 32312
= 22153 586
imp 32314 89
all 32315
imp 32316 89
* 112 64
= 32318 69
spec 32315 64 3839
* 127 15306
= 32321 1
* 492 5
* 12417 17
= 32324 15610
refl 32323
law 32326
subst 32325 492 17 3839 32327
= 1 32324
spec 22140 1 22141
spec 12420 5 32330
subst 32329 32323 32318 32331 32327
subst 32322 32323 69 32328 32332
mp 32319 32320 32333
intro 32334
mp 32317 3839 32335
intro 32336
gen 32337
mp 495 3839 32338
intro 32339
dne 32340
intro 32341
gen 32342
gen 32343
gen 32344
mp 504 32313 32345
intro 32346
+ 16694 1
= 32348 69
imp 32349 89
all 32350
imp 32351 89
= 470 16694
imp 32353 89
all 32354
imp 32355 89
= 32348 5
imp 32357 89
all 32358
imp 32359 89
imp 32360 483
imp 32356 32361
spec 31990 16694 31991
spec 32362 59 32363
= 51 16694
= 51 1
imp 32366 483
spec 110 51 3839
spec 32367 16694 32368
= 1 16694
refl 16694
law 32371
subst 32370 16694 51 16776 32372
mp 32365 32369 32373
mp 32356 32364 32374
= 32348 148
imp 32376 89
all 32377
imp 32378 89
imp 483 32379
imp 726 32380
= 27230 12417
imp 32382 89
all 32383
imp 32384 89
imp 108 32385
imp 597 32386
all 32387
spec 27245 5 27246
spec 32388 51 32389
spec 32381 1 32390
mp 479 32391 3839
mp 483 32392 3839
mp 32352 32375 32393
intro 32394
intro 32395
gen 32396
gen 32397
mp 491 32347 32398
intro 32399
imp 97 474
spec 175 0 3839
spec 32401 1 32402
mp 97 32403 16929
gen 32404
mp 475 32400 32405
intro 32406
= 51 298
imp 32408 89
all 32409
imp 32410 89
imp 32411 89
imp 296 32412
imp 32413 89
imp 16664 32414
imp 454 32415
all 32416
all 32417
imp 32418 16684
imp 32419 89
imp 32420 89
imp 16657 32421
imp 32422 89
imp 32423 89
all 32424
imp 32425 89
spec 467 51 3839
= 289 16727
imp 32428 89
all 32429
imp 32430 89
+ 16732 287
= 51 32432
imp 32433 89
all 32434
imp 32435 89
imp 32436 89
imp 32431 32437
imp 32438 89
imp 16723 32439
imp 454 32440
all 32441
all 32442
imp 32443 16745
imp 32444 89
imp 32445 89
imp 16708 32446
imp 32447 89
spec 32424 51 3839
mp 32443 3839 16839
mp 16708 32450 16819
intro 32451
mp 32445 16820 32452
intro 32453
mp 32448 32449 32454
intro 32455
mp 32426 32427 32456
intro 32457
mp 469 32407 32458
intro 32459
intro 16932
mp 246 3839 32461
spec 13388 1 13389
spec 29193 5 32463
mp 186 32464 3839
mp 204 32465 3839
mp 16824 16825 32466
intro 32467
dne 32468
intro 32469
mp 444 32462 32470
intro 32471
intro 32472
gen 32473
gen 32474
mp 450 32460 32475
intro 32476
imp 1780 231
imp 132 191
imp 32479 89
imp 32478 32480
imp 32481 89
imp 32482 89
all 32483
imp 32484 89
spec 32483 1 3839
mp 235 3839 15648
mp 117 3839 3839
intro 32488
dne 32489
intro 32490
mp 236 32487 32491
intro 32492
mp 239 32486 32493
intro 32494
mp 32485 3839 32495
intro 32496
gen 32497
mp 203 27022 32498
intro 32499
dne 32500
mp 242 3839 32501
intro 32502
= 14518 5
imp 204 32504
imp 108 245
imp 32506 89
imp 32505 32507
imp 32508 89
spec 240 0 3839
= 14520 1
spec 214 1 3839
spec 213 5 32512
mp 204 32513 3839
mp 108 32514 3839
subst 32511 1 5 32515 14524
intro 32516
mp 32505 3839 32517
mp 32506 32518 32461
intro 32519
mp 32509 32510 32520
intro 32521
mp 242 3839 32522
intro 32523
mp 200 32503 32524
intro 32525
dne 32526
gen 32527
gen 32528
mp 244 32477 32529
intro 32530
imp 117 89
= 221 220
* 112 193
= 220 32534
imp 32535 17755
imp 1780 32536
= 32534 221
= 112 5
imp 32538 32539
imp 27170 32540
all 32541
spec 226 5 3839
spec 32542 17 32543
spec 32537 1 32544
imp 32017 601
spec 206 17 3839
spec 32546 5 32547
mp 32532 32548 3839
mp 234 32545 32549
* 112 6
= 1 32551
refl 220
law 32553
subst 32552 220 221 3839 32554
mp 32533 32550 32555
subst 16345 5 17 32556 16347
mp 37 3839 32557
intro 32558
= 32534 220
imp 32560 10010
imp 132 32561
* 127 193
= 32563 221
= 127 5
imp 32564 32565
imp 25487 32566
all 32567
spec 226 17 3839
spec 32568 5 32569
spec 32562 1 32570
mp 117 32571 3839
mp 222 32572 3839
mp 37 3839 32573
intro 32574
mp 32532 32559 32575
intro 32576
dne 32577
intro 32578
gen 32579
gen 32580
gen 32581
mp 230 32531 32582
intro 32583
= 31322 0
= 127 128
= 1 18945
refl 18864
law 32588
subst 32587 18864 112 28591 32589
subst 32586 0 1 16965 32590
subst 10117 113 17 3839 32591
intro 32592
= 31892 0
= 22392 0
imp 32595 191
spec 218 64 3839
spec 32596 1 32597
+ 15306 5
= 32599 1
= 1 32026
mulS 1 5
law 32602
refl 31322
law 32604
subst 32601 31322 31892 32603 32605
subst 32600 31322 0 3839 32606
mp 32594 32598 32607
mp 191 32593 32608
intro 32609
+ 32551 31322
+ 32551 0
= 32611 32612
+ 1 32026
= 32614 14518
= 32026 0
imp 32615 32616
+ 1 32031
= 32618 13
= 32031 5
imp 32619 32620
all 32621
spec 46 31322 3839
spec 32622 0 32623
spec 32617 32551 32624
* 127 168
+ 32626 32026
= 32627 1
* 113 6
* 21180 168
= 32630 1
* 17 6
* 112 168
= 32633 1
+ 32626 0
= 1 32635
add0 32551
law 32637
refl 32612
law 32639
subst 32636 32612 32551 32638 32640
= 1 32626
refl 32551
law 32643
subst 32642 32551 32632 3839 32644
subst 32634 32551 32612 32641 32645
* 1 168
= 32630 32647
refl 32629
law 32649
subst 32648 113 17 3839 32650
subst 32631 32632 32612 32646 32651
+ 15598 112
+ 64 32653
+ 1 32654
= 1 32630
* 25497 12259
+ 5 127
* 32658 30107
= 32659 1
+ 1 64
+ 32661 32653
+ 30356 1
+ 5 22392
= 32663 32664
spec 22 64 27629
spec 32665 32653 32666
* 1 12259
* 112 12259
+ 32668 32669
* 5 30107
* 127 30107
+ 32671 32672
= 32673 1
+ 32661 32669
+ 30356 32672
= 32676 32663
= 32672 1
+ 112 15598
spec 28053 15598 28054
+ 28447 148
* 127 51
+ 32682 146
= 32683 1
+ 112 148
+ 127 146
= 32686 128
refl 32685
law 32688
subst 32687 148 15598 28961 32689
= 32683 30666
spec 53 112 3839
refl 32681
law 32693
subst 32691 28447 112 32692 32694
subst 32684 32685 32679 32690 32695
* 127 470
+ 32682 22153
= 32697 32698
spec 30434 51 30435
spec 32699 5 32700
subst 32678 32681 32679 32696 32701
subst 32678 32679 32653 32680 32702
refl 32675
law 32704
subst 32677 32669 32653 32703 32705
+ 1 32672
= 32673 32707
= 32671 1
+ 52 64
+ 19084 15306
+ 1 15306
= 32711 32712
refl 32710
law 32714
subst 32713 52 1 19087 32715
spec 27742 5 27743
subst 32709 32710 32661 32716 32717
refl 32670
law 32719
subst 32708 32668 32661 32718 32720
subst 32674 32675 32662 32706 32721
* 32658 1
+ 59 22153
= 32723 32724
spec 79 112 27753
spec 32725 12259 32726
subst 32660 32670 32662 32722 32727
subst 32660 32662 32655 32667 32728
* 25497 6
* 32658 168
= 32731 32723
refl 32730
law 32733
subst 32732 6 12259 30135 32734
spec 28053 1 28054
subst 32648 113 25497 32736 32650
subst 32631 32730 32657 32735 32737
subst 32631 32657 32655 32729 32738
subst 32656 32629 32655 32739 32650
+ 32653 32661
+ 12411 127
+ 32742 30356
= 32743 1
+ 64 112
+ 1 32745
+ 15598 32746
+ 15306 127
+ 5 32748
+ 12411 32749
= 32750 1
+ 15598 32745
+ 1 32752
+ 12411 32748
+ 5 32754
= 32755 8
+ 12411 22392
+ 15306 29569
= 32757 32758
spec 30558 64 30559
spec 32759 112 32760
refl 32753
law 32762
subst 32756 32752 32654 32761 32763
spec 30558 1 30559
spec 29571 32745 32765
subst 32751 32753 32655 32764 32766
+ 112 32661
+ 15598 32768
+ 127 30356
+ 12411 32770
= 32771 29569
= 32770 1
+ 112 64
+ 1 32774
+ 127 15306
+ 5 32776
= 32777 8
spec 28053 64 28054
refl 32775
law 32780
subst 32778 32774 32745 32779 32781
spec 28074 64 28075
subst 32773 32775 32746 32782 32783
refl 32769
law 32785
subst 32772 32768 32746 32784 32786
+ 32742 1
+ 12411 128
= 32788 32789
+ 2117 5
+ 32791 1
= 32792 30554
all 32793
spec 23 15598 3839
spec 32794 112 32795
spec 32790 32661 32796
subst 32744 32769 32747 32787 32797
subst 32744 32747 32655 32767 32798
+ 32653 31322
+ 32742 32026
= 32801 32788
= 32026 1
= 32026 59
subst 32804 6 12259 30135 32605
subst 32803 32668 32661 32718 32805
refl 32800
law 32807
subst 32802 31322 32661 32806 32808
= 32627 32614
= 32626 1
= 32626 22153
subst 32812 6 12259 30135 32644
subst 32811 32669 32653 32703 32813
refl 32611
law 32815
subst 32810 32551 32653 32814 32816
subst 32628 32800 32741 32809 32817
subst 32628 32741 32655 32799 32818
subst 32628 32655 32629 32740 32819
subst 32628 32629 32612 32652 32820
mp 32613 32625 32821
mp 32585 32610 32822
mp 10010 3839 32823
intro 32824
gen 32825
mp 116 3839 32826
intro 32827
dne 32828
intro 32829
intro 32830
gen 32831
gen 32832
gen 32833
mp 227 32584 32834
intro 32835
+ 5 193
= 32837 0
imp 32838 14293
imp 217 32839
all 32840
= 14518 0
imp 32842 245
ind 217
mp 32843 32844 32461
= 9 0
nz 8
law 32847
= 2295 1
+ 17 6
= 1 32850
addS 5 1
law 32852
refl 32837
law 32854
subst 32851 32837 9 32853 32855
subst 32849 32837 0 3839 32856
mp 32846 32848 32857
intro 32858
dne 32859
intro 32860
intro 32861
gen 32862
mp 32841 32845 32863
gen 32864
mp 219 32836 32865
intro 32866
spec 16311 1 16312
mp 108 32868 3839
mp 187 32869 3839
mp 186 32464 32870
mp 204 32871 3839
mp 16824 16825 32872
intro 32873
dne 32874
intro 32875
intro 32876
gen 32877
gen 32878
mp 215 32867 32879
intro 32880
spec 1773 1 3839
= 17852 1
= 1 133
refl 135
law 32885
subst 32884 135 17 3839 32886
subst 13078 17 135 32887 13086
= 17852 128
+ 51 25497
+ 112 193
+ 127 6
= 1 32892
= 32892 1
+ 112 470
+ 127 12259
= 32896 1
+ 51 113
+ 51 21180
= 32899 470
refl 32898
law 32901
subst 32900 113 25497 32736 32902
+ 127 470
+ 51 128
= 32904 32905
spec 28065 51 28066
spec 32906 1 32907
subst 32897 32898 32890 32903 32908
= 32892 128
refl 32891
law 32911
subst 32910 193 470 14534 32912
subst 32894 32895 32890 32909 32913
subst 32893 32891 32890 32914 32912
+ 3563 1
+ 14589 5
= 32917 1
+ 14589 1
= 32919 32905
spec 20789 112 20790
spec 32920 1 32921
subst 32918 32898 32890 32903 32922
= 17852 13
refl 388
law 32925
subst 32924 387 3563 28601 32926
subst 32883 32916 32890 32923 32927
subst 32883 32890 32891 32915 32928
subst 32889 193 5 30876 32929
subst 32883 135 17 32888 32930
mp 1738 32882 32931
intro 32932
mp 1775 3839 32933
intro 32934
gen 32935
mp 196 16978 32936
intro 32937
dne 32938
mp 1741 3839 32939
intro 32940
= 112 113
= 1 18864
refl 18856
law 32944
subst 32943 18856 17 30504 32945
subst 32942 0 1 16965 32946
subst 13669 25 5 3839 32947
mp 37 3839 32948
intro 32949
dne 32950
mp 1741 3839 32951
intro 32952
mp 192 32941 32953
intro 32954
dne 32955
mp 1741 3839 32956
intro 32957
gen 32958
mp 107 3839 32959
intro 32960
dne 32961
intro 32962
intro 32963
gen 32964
gen 32965
mp 211 32881 32966
intro 32967
imp 1324 17683
all 32969
imp 206 32970
all 32971
imp 97 89
imp 32973 14417
all 32974
ind 206
mp 97 3839 16929
intro 32977
dne 32978
intro 32979
gen 32980
mp 32975 32976 32981
spec 175 1 3839
spec 174 17 32983
spec 32546 1 3839
= 350 6
imp 32986 89
all 32987
imp 32988 89
imp 863 32989
spec 175 17 3839
spec 32990 1 32991
mp 121 32992 3839
subst 13385 193 5 30876 32993
mp 1741 3839 32994
intro 32995
mp 526 32985 32996
mp 518 32984 32997
subst 32013 193 5 30876 32998
mp 16860 3839 32999
intro 33000
gen 33001
mp 196 16978 33002
intro 33003
dne 33004
mp 17683 3839 33005
intro 33006
spec 97 6 3839
subst 17715 0 1 16965 33008
mp 17683 3839 33009
intro 33010
mp 192 33007 33011
intro 33012
dne 33013
intro 33014
gen 33015
intro 33016
gen 33017
mp 32972 32982 33018
mp 207 32968 33019
intro 33020
imp 14293 89
= 6 193
imp 33023 89
all 33024
imp 33025 89
imp 33022 33026
imp 198 33027
all 33028
imp 245 89
= 0 193
imp 33031 89
all 33032
imp 33033 89
imp 33030 33034
ind 198
mp 245 3839 16932
intro 33037
dne 33038
intro 33039
mp 33035 33036 33040
= 193 193
spec 33024 1 3839
mp 33042 33043 14536
intro 33044
intro 33045
intro 33046
gen 33047
mp 33029 33041 33048
mp 199 33021 33049
intro 33050
spec 110 1 3839
spec 109 5 33052
subst 16345 5 1 3839 16347
mp 7533 33053 33054
mp 204 32465 33055
mp 16824 16825 33056
intro 33057
intro 33058
gen 33059
gen 33060
mp 190 33051 33061
intro 33062
nz 1
law 33064
= 32837 14520
+ 1 6
= 33067 14518
= 6 0
imp 33068 33069
+ 1 168
= 33071 13
= 168 5
imp 33072 33073
all 33074
spec 46 193 3839
spec 33075 0 33076
spec 33070 5 33077
= 32850 1
= 1 18856
refl 14520
law 33081
subst 33080 14520 5 19079 33082
subst 30106 5 14520 33083 3839
+ 17 12259
= 33085 1
+ 17 470
= 33087 30116
spec 27908 51 27909
spec 33088 1 33089
subst 33086 20787 30103 30114 33090
= 32850 25
subst 33092 193 470 14534 32855
subst 33079 29055 30103 33091 33093
subst 33079 30103 7 30140 33094
subst 33079 7 14520 33084 33095
mp 33066 33078 33096
mp 14293 33065 33097
mp 89 3839 33098
intro 33099
gen 33100
mp 179 3839 33101
intro 33102
dne 33103
intro 33104
gen 33105
mp 182 33063 33106
intro 33107
spec 32291 1 3839
+ 387 5
= 33110 193
= 1 135
refl 25
law 33113
subst 33112 25 5 3839 33114
subst 16345 5 25 33115 16347
= 33110 1
+ 51 42
s 25
s 135
= 1 33120
= 33120 1
+ 42 51
+ 5 112
+ 33124 51
= 33125 1
+ 1 30107
spec 29056 17 29058
+ 1 3624
+ 5 13839
= 33130 8
refl 33129
law 33132
subst 33131 3624 30107 30499 33133
+ 33124 1
= 33135 27906
spec 22 17 27629
spec 33136 51 33137
subst 33126 33129 33127 33134 33138
subst 33126 33127 33118 33128 33139
s 42
= 1 33125
+ 42 0
s 33143
+ 33124 0
s 33145
= 33146 193
add0 42
law 33148
refl 33144
law 33150
subst 33147 33143 42 33149 33151
addS 42 0
law 33153
subst 33126 33144 33141 33152 33154
refl 33123
law 33156
subst 33142 33123 33141 33155 33157
= 33120 193
spec 25498 1 25499
refl 33119
law 33161
subst 33159 25 42 33160 33162
subst 33122 33141 33123 33158 33163
subst 33122 33123 33118 33140 33164
subst 33121 33119 33118 33165 33162
+ 3563 5
= 33167 1
+ 51 135
= 33169 470
refl 30116
law 33171
subst 33170 25 42 33160 33172
= 32916 32898
spec 20789 17 20790
spec 33174 1 33175
subst 33168 30116 33118 33173 33176
= 33110 13
refl 169
law 33179
subst 33178 168 30107 30514 33180
subst 33117 30115 33118 33177 33181
subst 33117 33118 33119 33166 33182
subst 33111 25 5 33116 33183
mp 170 33109 33184
intro 33185
mp 32293 3839 33186
intro 33187
gen 33188
mp 107 3839 33189
intro 33190
dne 33191
intro 33192
gen 33193
gen 33194
mp 176 33108 33195
intro 33196
spec 130 1 3839
+ 113 5
= 33199 18
= 21181 113
= 21180 112
imp 33201 33202
= 25193 8
= 25192 5
imp 33204 33205
all 33206
spec 40 113 3839
spec 33207 17 33208
spec 33203 5 33209
+ 21180 17
= 33211 1
+ 1 33124
+ 133 5
= 1 33214
= 33214 1
+ 17 127
+ 33217 5
= 33218 1
+ 5 25497
spec 32 112 27924
+ 17 21180
= 33222 25
refl 27906
law 33224
subst 33223 113 25497 32736 33225
+ 33217 1
+ 17 128
= 33227 33228
spec 27588 112 27589
spec 33229 1 33230
subst 33219 27906 33220 33226 33231
subst 33219 33220 33213 33221 33232
= 33214 13
spec 28053 5 28054
refl 159
law 33236
subst 33234 135 33124 33235 33237
subst 33216 33135 33213 33233 33238
subst 33215 159 33213 33239 33237
+ 25497 5
+ 32658 17
= 33242 1
+ 1 135
+ 5 133
= 33245 8
refl 33244
law 33247
subst 33246 135 33124 33235 33248
+ 32658 1
= 33250 28073
spec 22 112 27629
spec 33251 5 33252
subst 33243 33244 33213 33249 33253
= 33211 42
refl 33199
law 33256
subst 33255 113 25497 32736 33257
subst 33212 33241 33213 33254 33258
subst 33212 33213 159 33240 33259
subst 33212 159 18 3839 33260
mp 33200 33210 33261
mp 114 33198 33262
intro 33263
mp 132 3839 33264
intro 33265
gen 33266
mp 162 3839 33267
intro 33268
dne 33269
intro 33270
gen 33271
gen 33272
gen 33273
mp 167 33197 33274
intro 33275
+ 12426 1
= 33277 146
imp 33278 89
all 33279
imp 33280 89
+ 22144 1
= 33282 12426
imp 33283 89
all 33284
imp 33285 89
+ 15598 22153
+ 12426 33287
= 33288 146
spec 33284 33287 3839
+ 12411 64
+ 22144 33291
= 33292 3775
= 1 27486
refl 708
law 33295
subst 33294 708 127 3839 33296
subst 11894 127 708 33297 12108
* 27486 5
+ 12411 33299
+ 22144 33300
* 27486 1
= 33301 33302
= 1 21180
refl 113
law 33305
subst 33304 113 17 3839 33306
subst 13078 17 113 33307 13086
= 33301 1
+ 15598 2117
+ 11652 33310
+ 64 33311
* 708 113
* 27486 21180
= 1 33314
= 33314 1
+ 5 248
* 33317 25497
+ 17 389
* 33319 32658
= 33320 1
+ 64 15598
+ 11652 2117
+ 33322 33323
+ 15306 12411
+ 3701 15766
+ 33325 33326
= 33327 1
+ 15598 33323
+ 64 33329
+ 12411 33326
+ 15306 33331
= 33332 22392
+ 12411 27560
+ 3701 29569
= 33334 33335
spec 30558 11652 30559
spec 33336 2117 33337
refl 33330
law 33339
subst 33333 33329 33311 33338 33340
+ 33325 1
= 33342 32758
spec 23285 15598 23286
spec 33343 33323 33344
subst 33328 33330 33312 33341 33345
* 5 25497
* 248 25497
+ 33347 33348
* 17 32658
* 389 32658
+ 33350 33351
= 33352 1
+ 33322 33348
+ 33325 33351
= 33355 33342
= 33351 1
+ 12414 12426
+ 12382 22144
= 33359 1
+ 11652 12426
+ 3701 22144
= 33362 27560
refl 33361
law 33364
subst 33363 12426 2117 22147 33365
+ 1 22144
= 33359 33367
refl 33358
law 33369
subst 33368 12414 11652 22192 33370
subst 33360 33361 33323 33366 33371
* 389 8
+ 12382 12379
= 33373 33374
spec 22263 1 22264
spec 33375 112 33376
subst 33357 33358 33323 33372 33377
refl 33354
law 33379
subst 33356 33348 33323 33378 33380
+ 1 33351
= 33352 33382
= 33350 1
+ 59 15598
+ 69 12411
= 33386 30378
refl 33385
law 33388
subst 33387 59 64 15613 33389
spec 72 112 22815
subst 33384 33385 33322 33390 33391
refl 33349
law 33393
subst 33383 33347 33322 33392 33394
subst 33353 33354 33324 33381 33395
* 33319 1
+ 70 12379
= 33397 33398
spec 22435 248 22436
spec 33399 25497 33400
subst 33321 33349 33324 33396 33401
subst 33321 33324 33312 33346 33402
* 33317 113
* 33319 21180
= 33405 33397
refl 33404
law 33407
subst 33406 113 25497 32736 33408
* 1 21180
= 33314 33410
spec 15295 5 15296
refl 33313
law 33413
subst 33411 708 33317 33412 33414
subst 33316 33404 33318 33409 33415
subst 33316 33318 33312 33403 33416
subst 33315 33313 33312 33417 33414
+ 11652 15598
+ 64 33419
+ 2117 33420
+ 3701 12411
+ 15306 33422
+ 15766 33423
= 33424 1
+ 2117 33419
+ 64 33426
+ 15766 33422
+ 15306 33428
= 33429 22392
= 33428 1
+ 2117 15598
+ 11652 33432
+ 15766 12411
+ 3701 33434
= 33435 27560
+ 15766 1
+ 1 15766
= 33437 33438
spec 15 2117 3839
spec 33439 15598 33440
refl 33433
law 33442
subst 33436 33432 33310 33441 33443
+ 15766 27560
+ 3701 33437
= 33445 33446
+ 15793 8
+ 15793 1
+ 5 33449
= 33448 33450
all 33451
spec 34 2117 3839
spec 33452 11652 33453
spec 33447 15598 33454
subst 33431 33433 33311 33444 33455
refl 33427
law 33457
subst 33430 33426 33311 33456 33458
+ 15766 22392
+ 15306 33437
= 33460 33461
spec 33452 64 33453
spec 33462 33419 33463
subst 33425 33427 33312 33459 33464
* 708 1
+ 15598 33466
+ 2117 33467
+ 15766 33300
= 33469 33437
= 33300 1
+ 64 11652
+ 15598 33472
+ 15306 3701
+ 12411 33474
= 33475 1
+ 15598 11652
+ 64 33477
+ 12411 3701
+ 15306 33479
= 33480 22392
spec 30379 11652 30380
refl 33478
law 33483
subst 33481 33477 33419 33482 33484
spec 32759 11652 32760
subst 33476 33478 33420 33485 33486
= 33300 29569
= 33299 1
* 33317 1
* 33319 5
= 33491 1
+ 59 12414
+ 69 12382
= 33494 1
+ 64 12414
+ 15306 12382
= 33497 22392
refl 33496
law 33499
subst 33498 12414 11652 22192 33500
= 33494 22829
refl 33493
law 33503
subst 33502 59 64 15613 33504
subst 33495 33496 33472 33501 33505
spec 33399 1 33400
subst 33492 33493 33472 33506 33507
= 33299 64
refl 33466
law 33510
subst 33509 708 33317 33412 33511
subst 33489 33490 33472 33508 33512
refl 33467
law 33514
subst 33488 33466 33472 33513 33515
subst 33471 33473 33420 33487 33516
refl 33468
law 33518
subst 33470 33467 33420 33517 33519
+ 1 33300
= 33301 33521
+ 12426 33467
refl 33523
law 33524
subst 33522 12426 2117 22147 33525
subst 33309 33468 33421 33520 33526
subst 33309 33421 33312 33465 33527
subst 33309 33312 33313 33418 33528
subst 33303 113 17 33308 33529
subst 33293 708 127 33298 33530
mp 33289 33290 33531
intro 33532
mp 33286 3839 33533
intro 33534
gen 33535
mp 116 3839 33536
intro 33537
dne 33538
mp 33281 3839 33539
intro 33540
gen 33541
mp 131 3839 33542
intro 33543
dne 33544
intro 33545
intro 33546
gen 33547
gen 33548
gen 33549
gen 33550
mp 158 33276 33551
intro 33552
+ 1043 1
= 33554 133
imp 33555 89
all 33556
imp 33557 89
+ 17331 1
= 33559 1043
imp 33560 89
all 33561
imp 33562 89
+ 1043 8
= 33564 133
spec 33561 8 3839
+ 17331 18
= 33567 25497
+ 27486 1
= 33567 33569
= 33567 1
+ 112 248
+ 5 33572
+ 1 33573
+ 708 113
+ 27486 21180
= 1 33576
= 33576 1
+ 33317 25497
+ 33319 32658
= 33580 1
+ 1 33572
+ 5 33582
spec 32 33572 27924
+ 248 25497
+ 5 33585
+ 389 32658
+ 17 33587
= 33588 25
= 33587 1
+ 1 1043
+ 5 17331
= 33592 8
spec 15295 112 15296
refl 33591
law 33595
subst 33593 1043 33572 33594 33596
+ 389 8
+ 5 1114
= 33598 33599
spec 20755 1 20756
spec 33600 112 33601
subst 33590 33591 33582 33597 33602
refl 33586
law 33604
subst 33589 33585 33582 33603 33605
+ 33319 1
+ 17 1114
= 33607 33608
spec 27588 248 27589
spec 33609 25497 33610
subst 33581 33586 33583 33606 33611
subst 33581 33583 33574 33584 33612
+ 33317 113
+ 33319 21180
= 33615 33607
refl 33614
law 33617
subst 33616 113 25497 32736 33618
+ 1 21180
= 33576 33620
refl 33575
law 33622
subst 33621 708 33317 33412 33623
subst 33578 33614 33579 33619 33624
subst 33578 33579 33574 33613 33625
subst 33577 33575 33574 33626 33623
+ 33572 13
+ 127 389
+ 33629 27638
= 33630 1
+ 1 33317
+ 112 33632
+ 5 33319
+ 127 33634
= 33635 1
+ 112 33317
+ 1 33637
+ 127 33319
+ 5 33639
= 33640 8
+ 127 25
= 33642 33228
spec 28065 5 28066
spec 33643 248 33644
refl 33638
law 33646
subst 33641 33637 33573 33645 33647
spec 28074 33317 28075
subst 33636 33638 33574 33648 33649
+ 248 13
+ 112 33651
+ 389 27638
+ 127 33653
= 33654 128
= 33653 1
+ 1 708
+ 5 27486
= 33658 8
refl 33657
law 33660
subst 33659 708 33317 33412 33661
spec 33600 5 33601
subst 33656 33657 33632 33662 33663
refl 33652
law 33665
subst 33655 33651 33632 33664 33666
+ 33629 1
+ 127 1114
= 33668 33669
+ 708 1
= 33671 28062
all 33672
spec 23 112 3839
spec 33673 248 33674
spec 33670 13 33675
subst 33631 33652 33633 33667 33676
subst 33631 33633 33574 33650 33677
+ 33572 8
+ 33629 18
= 33680 33668
refl 33679
law 33682
subst 33681 8 13 27866 33683
+ 1 18
= 33567 33685
refl 33564
law 33687
subst 33686 1043 33572 33594 33688
subst 33571 33679 33628 33684 33689
subst 33571 33628 33574 33678 33690
subst 33571 33574 33575 33627 33691
subst 33570 113 17 33308 33692
subst 33568 708 127 33298 33693
mp 33565 33566 33694
intro 33695
mp 33563 3839 33696
intro 33697
gen 33698
mp 116 3839 33699
intro 33700
dne 33701
mp 33558 3839 33702
intro 33703
gen 33704
mp 131 3839 33705
intro 33706
dne 33707
intro 33708
intro 33709
gen 33710
gen 33711
gen 33712
gen 33713
mp 145 33553 33714
intro 33715
= 21182 17
spec 32206 8 3839
+ 248 18
= 33719 1
= 33719 13
= 1 25192
subst 33722 21180 112 3839 25321
subst 10006 112 21180 33723 10288
+ 1 32658
+ 25192 5
= 1 33726
= 33726 1
+ 25494 5
= 33729 1
+ 5 23710
spec 32 127 27924
+ 17 708
= 33733 25
spec 23265 1 23266
refl 28073
law 33736
subst 33734 128 23710 33735 33737
+ 25494 1
+ 17 2190
= 33739 33740
spec 27588 127 27589
spec 33741 1 33742
subst 33730 28073 33731 33738 33743
subst 33730 33731 33725 33732 33744
= 33726 13
spec 23265 5 23266
refl 21181
law 33748
subst 33746 21180 32658 33747 33749
subst 33728 33250 33725 33745 33750
subst 33727 21181 33725 33751 33749
+ 127 13
+ 248 27638
= 33754 1
+ 5 25192
= 33756 8
refl 33620
law 33758
subst 33757 21180 32658 33747 33759
all 33600
spec 34 127 3839
spec 33761 1 33762
spec 28064 5 33763
subst 33755 33620 33725 33760 33764
= 33719 2190
refl 21182
law 33767
subst 33766 8 13 27866 33768
subst 33720 33753 33725 33765 33769
subst 33720 33725 21181 33752 33770
subst 33721 21180 112 33724 33771
subst 33720 113 17 33308 33772
mp 33717 33718 33773
intro 33774
mp 32208 3839 33775
intro 33776
gen 33777
mp 116 3839 33778
intro 33779
dne 33780
mp 27170 3839 33781
intro 33782
gen 33783
mp 116 3839 33784
intro 33785
dne 33786
intro 33787
intro 33788
gen 33789
gen 33790
gen 33791
mp 126 33716 33792
intro 33793
spec 106 0 3839
= 18856 1
subst 33796 5 1 3839 19079
mp 32511 33795 33797
intro 33798
intro 33799
gen 33800
gen 33801
mp 111 33794 33802
intro 33803
= 6351 193
spec 100 51 3839
subst 14517 470 193 14537 14516
mp 33805 33806 33807
intro 33808
gen 33809
mp 103 33804 33810
intro 33811
spec 95 1 3839
spec 3 1 3839
mp 3 33813 33814
intro 33815
gen 33816
mp 98 33812 33817
intro 33818
= 14518 1
spec 90 0 3839
mp 33820 33821 14524
intro 33822
gen 33823
mp 93 33819 33824
intro 33825
* 69 193
* 17 221
= 33827 33828
imp 84 33829
all 33830
* 1 0
* 5 33832
= 418 33833
ind 84
* 69 0
= 33836 1
* 5 0
* 17 0
= 33839 70
= 1 33838
mul0 1
law 33842
refl 33832
law 33844
subst 33841 33832 0 33843 33845
refl 33838
law 33847
subst 33840 0 33832 33846 33848
= 1 33839
mul0 5
law 33851
subst 33850 33838 0 33852 33848
subst 16923 33838 33833 33849 33853
mul0 59
law 33855
subst 33837 0 33833 33854 33856
mp 33834 33835 33857
* 586 6
= 33859 1
+ 82 69
+ 2628 586
= 33862 1
+ 83 69
+ 30799 586
= 33865 1
+ 59 5
* 17 33867
+ 69 17
* 112 33869
= 33870 492
= 1 32632
mulS 5 1
law 33873
refl 221
law 33875
subst 33872 221 33867 33874 33876
refl 33868
law 33878
subst 33871 33867 221 33877 33879
= 1 33870
+ 69 1
* 112 33882
+ 30799 492
= 33883 33884
spec 28460 59 28461
spec 33885 5 33886
subst 33881 33868 33864 33887 33879
subst 33866 33868 33828 33880 33888
= 33862 29913
refl 33861
law 33891
subst 33890 82 83 3839 33892
subst 33863 33864 33828 33889 33893
mulS 69 1
law 33895
subst 33860 33861 33828 33894 33896
intro 33897
gen 33898
mp 33831 33858 33899
gen 33900
gen 33901
mp 87 33826 33902
intro 33903
* 2702 5
= 33905 1
* 1 18
* 5 2702
= 33908 1
+ 15610 64
+ 15598 15306
= 33911 1
+ 70 64
+ 148 15306
+ 148 1
= 33914 33915
spec 66 1 3839
spec 65 5 33917
refl 33913
law 33919
subst 33916 64 59 33918 33920
= 33911 32712
spec 65 17 33917
refl 33910
law 33924
subst 33922 15610 70 33923 33925
subst 33912 33913 77 33921 33926
* 5 113
+ 15598 59
= 33928 33929
spec 73 17 27728
spec 33930 5 33931
subst 33909 33910 77 33927 33932
* 2702 1
* 1 2702
= 33934 33935
spec 66 18 3839
spec 33936 1 33937
subst 33906 33907 77 33933 33938
gen 33939
gen 33940
gen 33941
mp 81 33904 33942
intro 33943
* 17 32837
+ 69 220
= 33945 33946
imp 72 33947
all 33948
* 5 14518
+ 59 33838
= 33950 33951
ind 72
* 17 14520
= 33954 1
= 69 1
+ 59 0
+ 69 0
= 33958 33882
refl 33957
law 33960
subst 33959 0 33838 33853 33961
= 1 33958
add0 59
law 33964
subst 33963 33957 59 33965 33961
subst 33956 33957 33951 33962 33966
= 33954 70
refl 33950
law 33969
subst 33968 14518 1 14524 33970
subst 33955 59 33951 33967 33971
mp 33952 33953 33972
* 112 32850
= 33974 1
* 17 9
* 112 2295
= 33977 1
+ 68 17
* 112 18
+ 33980 112
= 33981 1
+ 71 17
+ 586 148
+ 33984 112
= 33985 1
+ 70 17
+ 69 33987
+ 148 112
+ 586 33989
+ 586 1
= 33990 33991
mulS 17 1
law 33993
subst 32552 220 33987 33994 32554
refl 33988
law 33996
subst 33992 33987 220 33995 33997
+ 33984 1
+ 586 33915
= 33999 34000
+ 23459 5
+ 34002 1
+ 23459 8
= 34003 34004
all 34005
spec 23 69 3839
spec 34006 70 34007
spec 34001 17 34008
subst 33986 33988 33946 33998 34009
= 33981 25497
refl 33979
law 34012
subst 34011 68 71 3839 34013
subst 33982 33983 33946 34010 34014
mulS 17 8
law 34016
subst 33978 33979 33946 34015 34017
= 33974 492
refl 33945
law 34020
subst 34019 32837 9 32853 34021
subst 33975 33976 33946 34018 34022
intro 34023
gen 34024
mp 33949 33973 34025
gen 34026
gen 34027
mp 75 33944 34028
intro 34029
= 221 31658
imp 65 34031
all 34032
= 33832 48
ind 65
= 33838 1
* 0 5
= 1 34037
spec 49 1 3839
refl 48
law 34040
subst 34038 48 0 34039 34041
subst 34036 0 48 34042 33843
mp 34034 34035 34043
= 32632 1
= 33869 1
+ 64 5
= 1 24865
spec 62 1 3839
spec 61 5 34049
refl 31658
law 34051
subst 34048 31658 34047 34050 34052
= 33869 42
refl 33867
law 34055
subst 34054 59 64 3839 34056
subst 34046 34047 31658 34053 34057
subst 34045 33867 31658 34058 33874
intro 34059
gen 34060
mp 34033 34044 34061
gen 34062
mp 67 34030 34063
intro 34064
* 6 193
+ 221 193
= 34066 34067
imp 61 34068
all 34069
+ 33832 0
= 31781 34071
ind 61
= 31785 1
+ 33838 0
= 1 34075
add0 33832
law 34077
refl 34071
law 34079
subst 34076 34071 33832 34078 34080
subst 16923 33832 34071 34081 33846
subst 34074 0 34071 34082 31789
mp 34072 34073 34083
* 168 6
= 34085 1
+ 287 168
= 34087 1
+ 60 6
+ 69 5
+ 34090 168
= 34091 1
+ 60 5
s 34093
+ 34090 17
s 34095
= 34096 1
+ 33867 1
s 34098
+ 33869 5
s 34100
= 34101 1
+ 33867 193
+ 33869 6
= 34104 33067
refl 34103
law 34106
subst 34105 33867 221 33877 34107
= 1 34104
addS 33867 1
law 34110
subst 34109 34103 34099 34111 34107
subst 34102 34103 34067 34108 34112
= 34096 193
+ 34090 1
+ 33882 5
= 34115 34116
+ 678 1
+ 33991 5
= 34118 34119
all 34120
spec 29 59 3839
spec 34121 1 34122
spec 34117 5 34123
refl 34094
law 34125
subst 34114 34093 34098 34124 34126
subst 34097 34099 34067 34113 34127
addS 60 5
law 34129
subst 34092 34094 34067 34128 34130
= 34087 33071
subst 34132 58 60 3839 31905
subst 34088 34089 34067 34131 34133
mulS 6 1
law 34135
subst 34086 31903 34067 34134 34136
intro 34137
gen 34138
mp 34070 34084 34139
gen 34140
mp 63 34065 34141
intro 34142
* 51 193
= 34144 193
imp 56 34145
all 34146
* 51 0
= 34148 0
ind 56
mul0 51
law 34151
mp 34149 34150 34152
* 51 6
= 34154 1
+ 55 51
+ 252 51
= 34157 1
+ 55 0
s 34159
+ 252 0
s 34161
= 34162 1
s 55
= 253 193
refl 34164
law 34166
subst 34165 55 1 3839 34167
= 34162 193
add0 55
law 34170
refl 34160
law 34172
subst 34169 34159 55 34171 34173
subst 34163 34164 193 34168 34174
addS 55 0
law 34176
subst 34158 34160 193 34175 34177
mulS 51 1
law 34179
subst 34155 34156 193 34178 34180
intro 34181
gen 34182
mp 34147 34153 34183
mp 57 34143 34184
intro 34185
= 19084 1
+ 33832 1
+ 33838 5
= 34189 1
= 34189 13
refl 34188
law 34192
subst 34191 33832 0 33843 34193
subst 34190 2 1 33814 34194
mulS 1 0
law 34196
subst 34187 34188 1 34195 34197
gen 34198
mp 54 34186 34199
intro 34200
* 0 193
= 34202 0
imp 49 34203
all 34204
* 0 0
= 34206 0
ind 49
mul0 0
law 34209
mp 34207 34208 34210
* 0 6
= 34212 1
+ 48 0
+ 34037 0
= 34215 1
add0 48
law 34217
subst 34216 48 0 3839 34218
mulS 0 1
law 34220
subst 34213 34214 0 34219 34221
intro 34222
gen 34223
mp 34205 34211 34224
mp 50 34201 34225
intro 34226
= 113 25
imp 34228 10010
= 128 8
imp 34230 32565
all 34231
spec 40 17 3839
spec 34232 5 34233
spec 34229 1 34234
= 135 1
= 33124 1
spec 14 5 14515
subst 34237 13 8 34238 3839
subst 34236 42 8 34239 33160
mp 36 34235 34240
intro 34241
gen 34242
gen 34243
gen 34244
mp 47 34227 34245
intro 34246
+ 17 193
= 34248 32837
imp 34249 37
imp 38 34250
all 34251
= 14520 14518
imp 34253 104
ind 38
subst 33796 14518 1 14524 3839
subst 6319 14520 1 34256 33083
intro 34257
mp 34254 34255 34258
= 33119 9
inj 25 8
law 34261
+ 112 6
= 34263 1
subst 34264 32837 9 32853 3839
= 1 34263
addS 17 1
law 34267
refl 34248
law 34269
subst 34266 34248 33119 34268 34270
subst 33122 34248 9 34265 34271
mp 34260 34262 34272
mp 36 3839 34273
intro 34274
intro 34275
gen 34276
mp 34252 34259 34277
gen 34278
gen 34279
mp 41 34247 34280
intro 34281
+ 112 18
= 34283 1
+ 2702 5
= 34285 1
+ 27638 1
+ 17 112
+ 34288 1
= 34289 28323
spec 27588 17 27589
spec 34290 1 34291
= 34285 13
spec 25498 5 25499
refl 19
law 34295
subst 34293 18 27638 34294 34296
subst 34286 34287 31 34292 34297
= 1 34285
+ 2702 1
= 34300 28322
spec 21184 5 21185
spec 34301 1 34302
subst 34299 19 20 34303 34296
subst 34284 19 31 34298 34304
gen 34305
gen 34306
gen 34307
mp 35 34282 34308
intro 34309
+ 17 13
+ 135 17
= 1 34312
spec 21184 1 21185
spec 27587 5 34314
refl 26
law 34316
subst 34313 26 34311 34315 34317
= 34283 113
refl 20
law 34320
subst 34319 8 13 27866 34321
subst 34284 34311 26 34318 34322
subst 34286 20 26 34323 34303
gen 34324
gen 34325
gen 34326
mp 30 34310 34327
intro 34328
+ 18 193
+ 17 32837
= 34330 34331
imp 21 34332
all 34333
+ 8 0
+ 5 14518
= 34335 34336
ind 21
+ 18 0
= 34339 1
= 18 25
= 1 14520
refl 14518
law 34343
subst 34342 14518 1 14524 34344
subst 34341 1 14518 34345 18665
add0 8
law 34347
subst 34340 8 34336 34346 34348
mp 34337 34338 34349
+ 2702 6
= 34351 1
s 19
s 34285
= 34354 1
s 20
s 34283
= 34357 1
+ 17 9
+ 112 2295
= 34360 113
refl 34359
law 34362
subst 34361 9 32837 32856 34363
= 1 34360
addS 17 8
law 34366
subst 34365 34359 34356 34367 34363
subst 34358 34359 34331 34364 34368
= 34354 193
refl 34353
law 34371
subst 34370 19 20 3839 34372
subst 34355 34356 34331 34369 34373
addS 18 1
law 34375
subst 34352 34353 34331 34374 34376
intro 34377
gen 34378
mp 34334 34350 34379
gen 34380
gen 34381
mp 24 34329 34382
intro 34383
= 32837 30098
imp 14 34385
all 34386
= 14518 2
ind 14
= 1 24260
refl 2
law 34391
subst 34390 2 1 33814 34392
subst 32511 1 2 34393 14524
mp 34388 34389 34394
s 13
= 1 30101
spec 11 1 3839
spec 10 5 34398
subst 34397 30098 34396 34399 30146
= 2295 193
refl 9
law 34402
subst 34401 8 13 3839 34403
subst 32849 34396 30098 34400 34404
subst 33079 9 30098 34405 32853
intro 34406
gen 34407
mp 34387 34395 34408
gen 34409
mp 16 34384 34410
intro 34411
+ 6 193
s 32837
= 34413 34414
imp 10 34415
all 34416
+ 193 0
= 34418 14519
ind 10
+ 6 0
= 34421 1
subst 33023 1 14518 34345 14536
add0 193
law 34424
subst 34422 193 14519 34423 34425
mp 34419 34420 34426
+ 168 6
= 34428 1
s 7
s 30104
= 34431 1
s 9
s 2295
= 34434 193
refl 34433
law 34436
subst 34435 9 32837 32856 34437
= 34431 193
refl 34430
law 34440
subst 34439 7 9 3839 34441
subst 34432 34433 34414 34438 34442
addS 6 1
law 34444
subst 34429 34430 34414 34443 34445
intro 34446
gen 34447
mp 34417 34427 34448
gen 34449
mp 12 34412 34450
intro 34451
+ 0 193
= 34453 193
imp 3 34454
all 34455
+ 0 0
= 34457 0
ind 3
mp 34458 34459 18761
+ 0 6
= 34461 1
s 2
s 24260
= 34464 193
refl 34463
law 34466
subst 34465 2 1 3839 34467
addS 0 1
law 34469
subst 34462 34463 193 34468 34470
intro 34471
gen 34472
mp 34456 34460 34473
mp 4 34452 34474"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 12
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 12 result12 bodyOk)))))))))))))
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
