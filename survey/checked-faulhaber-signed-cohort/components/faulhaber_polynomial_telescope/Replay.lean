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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
* 10 0
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 3 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
v n3
s 27
+ 28 1
v n4
s 30
* 31 0
s 32
= 29 33
imp 34 5
all 35
imp 36 5
* 1 33
+ 38 27
= 3 39
imp 40 5
all 41
imp 42 5
imp 43 5
imp 37 44
imp 45 5
s 0
+ 47 1
v n5
= 48 49
imp 50 5
all 51
imp 52 5
s 3
+ 54 1
* 28 30
s 56
= 55 57
imp 58 5
all 59
imp 60 5
* 1 57
+ 62 3
= 49 63
imp 64 5
all 65
imp 66 5
imp 67 5
imp 61 68
imp 69 5
v n7
+ 71 1
v n12
= 72 73
imp 74 5
all 75
imp 76 5
v n6
+ 78 27
v n11
= 79 80
imp 77 81
+ 73 1
= 83 71
imp 84 5
all 85
imp 86 5
= 27 9
imp 87 88
imp 89 5
imp 82 90
imp 91 5
s 71
v n13
* 93 94
s 95
= 29 96
imp 97 5
all 98
imp 99 5
v n14
* 1 96
+ 102 27
= 101 103
imp 104 5
all 105
imp 106 5
imp 107 5
imp 100 108
imp 109 5
s 73
+ 111 1
= 112 71
imp 113 5
all 114
imp 115 5
= 0 9
imp 116 117
v n10
+ 119 27
v n15
= 120 121
s 10
+ 123 1
= 124 13
imp 125 5
all 126
imp 127 5
+ 18 10
= 3 129
imp 130 5
all 131
imp 132 5
imp 133 5
imp 128 134
imp 135 5
v n20
= 55 137
imp 138 5
all 139
imp 140 5
* 54 27
s 142
= 48 143
imp 144 5
all 145
imp 146 5
* 1 143
+ 148 0
= 30 149
imp 150 5
all 151
imp 152 5
imp 153 5
imp 147 154
imp 155 5
* 54 0
s 157
+ 158 1
s 54
* 160 27
s 161
= 159 162
imp 163 5
all 164
imp 165 5
* 1 162
+ 167 157
= 30 168
imp 169 5
all 170
imp 171 5
imp 172 5
imp 166 173
imp 174 5
imp 156 175
imp 141 176
all 177
all 178
s 49
+ 180 1
v n18
s 182
* 183 0
s 184
= 181 185
imp 186 5
all 187
imp 188 5
* 1 185
+ 190 49
= 3 191
imp 192 5
all 193
imp 194 5
imp 195 5
imp 189 196
imp 197 5
imp 198 5
imp 179 199
imp 200 5
imp 201 5
imp 136 202
imp 203 5
imp 204 5
all 205
imp 206 5
imp 207 5
all 208
imp 209 5
= 55 121
imp 211 5
all 212
imp 213 5
imp 214 176
all 215
all 216
+ 31 1
s 94
* 219 0
s 220
= 218 221
imp 222 5
all 223
imp 224 5
* 1 221
+ 226 30
= 3 227
imp 228 5
all 229
imp 230 5
imp 231 5
imp 225 232
imp 233 5
imp 234 5
imp 217 235
imp 236 5
imp 237 5
imp 136 238
imp 239 5
imp 240 5
all 241
imp 242 5
imp 243 5
all 244
imp 245 5
v n8
= 55 247
imp 248 5
all 249
imp 250 5
imp 251 176
all 252
all 253
s 78
* 255 0
s 256
= 29 257
imp 258 5
all 259
imp 260 5
* 1 257
+ 262 27
= 3 263
imp 264 5
all 265
imp 266 5
imp 267 5
imp 261 268
imp 269 5
imp 270 5
imp 254 271
imp 272 5
imp 273 5
imp 136 274
imp 275 5
imp 276 5
all 277
imp 278 5
imp 279 5
all 280
imp 281 5
* 0 1
* 283 49
= 284 3
imp 285 5
imp 282 286
imp 287 5
imp 288 5
imp 246 289
imp 290 5
imp 291 5
imp 210 292
imp 293 5
imp 294 5
imp 122 295
imp 296 5
imp 297 5
all 298
imp 299 5
imp 300 5
all 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
imp 77 309
imp 310 5
imp 118 311
imp 312 5
* 0 9
s 314
+ 315 1
= 316 162
imp 317 5
all 318
imp 319 5
+ 167 314
= 30 321
imp 322 5
all 323
imp 324 5
imp 325 5
imp 320 326
imp 327 5
imp 156 328
imp 251 329
all 330
all 331
imp 332 271
imp 333 5
imp 334 5
imp 136 335
imp 336 5
imp 337 5
all 338
imp 339 5
imp 340 5
all 341
imp 342 5
* 3 0
* 344 1
= 30 345
imp 346 5
imp 343 347
imp 348 5
imp 349 5
imp 313 350
imp 351 5
imp 352 5
imp 110 353
imp 354 5
imp 355 5
imp 92 356
imp 357 5
imp 358 5
all 359
imp 360 5
imp 361 5
all 362
imp 363 5
imp 364 5
all 365
imp 366 5
imp 367 5
all 368
imp 369 5
+ 3 0
s 371
+ 372 1
s 28
* 374 30
s 375
= 373 376
imp 377 5
all 378
imp 379 5
* 1 376
+ 381 371
= 49 382
imp 383 5
all 384
imp 385 5
imp 386 5
imp 380 387
imp 388 5
imp 389 5
imp 370 390
imp 391 5
imp 392 5
imp 70 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 53 401
all 402
imp 403 5
imp 46 404
imp 405 5
imp 406 5
imp 26 407
imp 408 5
imp 409 5
all 410
imp 411 5
imp 412 5
all 413
imp 414 5
= 1 9
imp 415 416
all 417
imp 8 418
all 419
all 420
all 421
all 422
+ 93 1
s 119
s 425
* 426 0
s 427
= 424 428
imp 429 5
all 430
imp 431 5
* 1 428
+ 433 71
= 3 434
imp 435 5
all 436
imp 437 5
imp 438 5
imp 432 439
imp 440 5
s 80
= 48 442
imp 443 5
all 444
imp 445 5
v n17
s 447
= 72 448
imp 449 5
all 450
imp 451 5
v n16
s 453
= 79 454
imp 452 455
+ 448 1
= 457 71
imp 458 5
all 459
imp 460 5
imp 461 88
imp 462 5
imp 456 463
imp 464 5
* 93 137
s 466
= 29 467
imp 468 5
all 469
imp 470 5
v n21
* 1 467
+ 473 27
= 472 474
imp 475 5
all 476
imp 477 5
imp 478 5
imp 471 479
imp 480 5
s 448
+ 482 1
= 483 71
imp 484 5
all 485
imp 486 5
imp 487 117
s 137
= 120 489
v n25
s 491
= 55 492
imp 493 5
all 494
imp 495 5
imp 496 176
all 497
all 498
v n23
s 500
s 501
* 502 0
s 503
= 181 504
imp 505 5
all 506
imp 507 5
* 1 504
+ 509 49
= 3 510
imp 511 5
all 512
imp 513 5
imp 514 5
imp 508 515
imp 516 5
imp 517 5
imp 499 518
imp 519 5
imp 520 5
imp 136 521
imp 522 5
imp 523 5
all 524
imp 525 5
imp 526 5
all 527
imp 528 5
imp 529 292
imp 530 5
imp 531 5
imp 490 532
imp 533 5
imp 534 5
all 535
imp 536 5
imp 537 5
all 538
imp 539 5
imp 540 5
all 541
imp 542 5
imp 543 5
all 544
imp 545 5
imp 452 546
imp 547 5
imp 488 548
imp 549 5
v n19
* 0 551
s 552
+ 553 1
= 554 162
imp 555 5
all 556
imp 557 5
+ 167 552
= 30 559
imp 560 5
all 561
imp 562 5
imp 563 5
imp 558 564
imp 565 5
imp 156 566
imp 251 567
all 568
all 569
imp 570 271
imp 571 5
imp 572 5
imp 136 573
imp 574 5
imp 575 5
all 576
imp 577 5
imp 578 5
all 579
imp 580 5
imp 581 347
imp 582 5
imp 583 5
imp 550 584
imp 585 5
imp 586 5
imp 481 587
imp 588 5
imp 589 5
imp 465 590
imp 591 5
imp 592 5
all 593
imp 594 5
imp 595 5
all 596
imp 597 5
imp 598 5
all 599
imp 600 5
imp 601 5
all 602
imp 603 5
imp 604 390
imp 605 5
imp 606 5
imp 70 607
imp 608 5
imp 609 5
all 610
imp 611 5
imp 612 5
all 613
imp 614 5
imp 446 615
all 616
imp 617 5
imp 441 618
imp 619 5
imp 620 5
imp 26 621
imp 622 5
imp 623 5
all 624
imp 625 5
imp 626 5
all 627
imp 628 5
+ 255 1
= 630 428
imp 631 5
all 632
imp 633 5
+ 433 78
= 3 635
imp 636 5
all 637
imp 638 5
imp 639 5
imp 634 640
imp 641 5
* 93 182
s 643
= 29 644
imp 645 5
all 646
imp 647 5
* 1 644
+ 649 27
= 551 650
imp 651 5
all 652
imp 653 5
imp 654 5
imp 648 655
imp 656 5
imp 657 587
imp 658 5
imp 659 5
imp 465 660
imp 661 5
imp 662 5
all 663
imp 664 5
imp 665 5
all 666
imp 667 5
imp 668 5
all 669
imp 670 5
imp 671 5
all 672
imp 673 5
imp 674 390
imp 675 5
imp 676 5
imp 70 677
imp 678 5
imp 679 5
all 680
imp 681 5
imp 682 5
all 683
imp 684 5
imp 446 685
all 686
imp 687 5
imp 642 688
imp 689 5
imp 690 5
imp 26 691
imp 692 5
imp 693 5
all 694
imp 695 5
imp 696 5
all 697
imp 698 5
= 181 428
imp 700 5
all 701
imp 702 5
+ 433 49
= 3 704
imp 705 5
all 706
imp 707 5
imp 708 5
imp 703 709
imp 710 5
s 551
* 0 712
s 713
+ 714 1
= 715 162
imp 716 5
all 717
imp 718 5
+ 167 713
= 30 720
imp 721 5
all 722
imp 723 5
imp 724 5
imp 719 725
imp 726 5
imp 156 727
imp 251 728
all 729
all 730
imp 731 271
imp 732 5
imp 733 5
imp 136 734
imp 735 5
imp 736 5
all 737
imp 738 5
imp 739 5
all 740
imp 741 5
imp 742 347
imp 743 5
imp 744 5
imp 550 745
imp 746 5
imp 747 5
imp 481 748
imp 749 5
imp 750 5
imp 465 751
imp 752 5
imp 753 5
all 754
imp 755 5
imp 756 5
all 757
imp 758 5
imp 759 5
all 760
imp 761 5
imp 762 5
all 763
imp 764 5
imp 765 390
imp 766 5
imp 767 5
imp 70 768
imp 769 5
imp 770 5
all 771
imp 772 5
imp 773 5
all 774
imp 775 5
imp 446 776
all 777
imp 778 5
imp 711 779
imp 780 5
imp 781 5
imp 26 782
imp 783 5
imp 784 5
all 785
imp 786 5
imp 787 5
all 788
imp 789 5
= 218 428
imp 791 5
all 792
imp 793 5
+ 433 30
= 3 795
imp 796 5
all 797
imp 798 5
imp 799 5
imp 794 800
imp 801 5
imp 657 748
imp 803 5
imp 804 5
imp 465 805
imp 806 5
imp 807 5
all 808
imp 809 5
imp 810 5
all 811
imp 812 5
imp 813 5
all 814
imp 815 5
imp 816 5
all 817
imp 818 5
imp 819 390
imp 820 5
imp 821 5
imp 70 822
imp 823 5
imp 824 5
all 825
imp 826 5
imp 827 5
all 828
imp 829 5
imp 446 830
all 831
imp 832 5
imp 802 833
imp 834 5
imp 835 5
imp 26 836
imp 837 5
imp 838 5
all 839
imp 840 5
imp 841 5
all 842
imp 843 5
= 55 73
imp 845 5
all 846
imp 847 5
* 0 119
s 849
+ 850 1
= 851 162
imp 852 5
all 853
imp 854 5
+ 167 849
= 30 856
imp 857 5
all 858
imp 859 5
imp 860 5
imp 855 861
imp 862 5
imp 156 863
imp 848 864
all 865
all 866
* 425 0
s 868
= 29 869
imp 870 5
all 871
imp 872 5
* 1 869
+ 874 27
= 3 875
imp 876 5
all 877
imp 878 5
imp 879 5
imp 873 880
imp 881 5
imp 882 5
imp 867 883
imp 884 5
imp 885 5
imp 136 886
imp 887 5
imp 888 5
all 889
imp 890 5
imp 891 5
all 892
imp 893 5
+ 3 27
+ 0 30
* 93 78
* 897 1
+ 896 898
= 895 899
imp 894 900
imp 844 901
imp 790 902
imp 699 903
imp 629 904
all 905
all 906
all 907
all 908
all 909
all 910
s 247
s 912
* 913 0
s 914
= 181 915
imp 916 5
all 917
imp 918 5
* 1 915
+ 920 49
= 3 921
imp 922 5
all 923
imp 924 5
imp 925 5
imp 919 926
imp 927 5
v n9
s 929
= 48 930
imp 931 5
all 932
imp 933 5
s 121
= 72 935
imp 936 5
all 937
imp 938 5
s 101
= 79 940
imp 939 941
+ 935 1
= 943 71
imp 944 5
all 945
imp 946 5
imp 947 88
imp 948 5
imp 942 949
imp 950 5
s 935
+ 952 1
= 953 71
imp 954 5
all 955
imp 956 5
imp 957 117
= 120 183
= 55 501
imp 960 5
all 961
imp 962 5
imp 963 176
all 964
all 965
s 472
s 967
* 968 0
s 969
= 181 970
imp 971 5
all 972
imp 973 5
* 1 970
+ 975 49
= 3 976
imp 977 5
all 978
imp 979 5
imp 980 5
imp 974 981
imp 982 5
imp 983 5
imp 966 984
imp 985 5
imp 986 5
imp 136 987
imp 988 5
imp 989 5
all 990
imp 991 5
imp 992 5
all 993
imp 994 5
imp 995 292
imp 996 5
imp 997 5
imp 959 998
imp 999 5
imp 1000 5
all 1001
imp 1002 5
imp 1003 5
all 1004
imp 1005 5
imp 1006 5
all 1007
imp 1008 5
imp 1009 5
all 1010
imp 1011 5
imp 939 1012
imp 1013 5
imp 958 1014
imp 1015 5
* 0 447
s 1017
+ 1018 1
= 1019 162
imp 1020 5
all 1021
imp 1022 5
+ 167 1017
= 30 1024
imp 1025 5
all 1026
imp 1027 5
imp 1028 5
imp 1023 1029
imp 1030 5
imp 156 1031
imp 251 1032
all 1033
all 1034
imp 1035 271
imp 1036 5
imp 1037 5
imp 136 1038
imp 1039 5
imp 1040 5
all 1041
imp 1042 5
imp 1043 5
all 1044
imp 1045 5
imp 1046 347
imp 1047 5
imp 1048 5
imp 1016 1049
imp 1050 5
imp 1051 5
imp 657 1052
imp 1053 5
imp 1054 5
imp 951 1055
imp 1056 5
imp 1057 5
all 1058
imp 1059 5
imp 1060 5
all 1061
imp 1062 5
imp 1063 5
all 1064
imp 1065 5
imp 1066 5
all 1067
imp 1068 5
imp 1069 390
imp 1070 5
imp 1071 5
imp 70 1072
imp 1073 5
imp 1074 5
all 1075
imp 1076 5
imp 1077 5
all 1078
imp 1079 5
imp 934 1080
all 1081
imp 1082 5
imp 928 1083
imp 1084 5
imp 1085 5
imp 26 1086
imp 1087 5
imp 1088 5
all 1089
imp 1090 5
imp 1091 5
all 1092
imp 1093 5
= 218 915
imp 1095 5
all 1096
imp 1097 5
+ 920 30
= 3 1099
imp 1100 5
all 1101
imp 1102 5
imp 1103 5
imp 1098 1104
imp 1105 5
* 93 453
s 1107
= 29 1108
imp 1109 5
all 1110
imp 1111 5
* 1 1108
+ 1113 27
= 447 1114
imp 1115 5
all 1116
imp 1117 5
imp 1118 5
imp 1112 1119
imp 1120 5
imp 1121 1052
imp 1122 5
imp 1123 5
imp 951 1124
imp 1125 5
imp 1126 5
all 1127
imp 1128 5
imp 1129 5
all 1130
imp 1131 5
imp 1132 5
all 1133
imp 1134 5
imp 1135 5
all 1136
imp 1137 5
imp 1138 390
imp 1139 5
imp 1140 5
imp 70 1141
imp 1142 5
imp 1143 5
all 1144
imp 1145 5
imp 1146 5
all 1147
imp 1148 5
imp 934 1149
all 1150
imp 1151 5
imp 1106 1152
imp 1153 5
imp 1154 5
imp 26 1155
imp 1156 5
imp 1157 5
all 1158
imp 1159 5
imp 1160 5
all 1161
imp 1162 5
= 48 71
imp 1164 5
all 1165
imp 1166 5
* 0 71
s 1168
+ 1169 1
= 1170 162
imp 1171 5
all 1172
imp 1173 5
+ 167 1168
= 30 1175
imp 1176 5
all 1177
imp 1178 5
imp 1179 5
imp 1174 1180
imp 1181 5
imp 156 1182
imp 214 1183
all 1184
all 1185
= 29 221
imp 1187 5
all 1188
imp 1189 5
+ 226 27
= 3 1191
imp 1192 5
all 1193
imp 1194 5
imp 1195 5
imp 1190 1196
imp 1197 5
imp 1198 5
imp 1186 1199
imp 1200 5
imp 1201 5
imp 136 1202
imp 1203 5
imp 1204 5
all 1205
imp 1206 5
imp 1207 5
all 1208
imp 1209 5
imp 1210 390
imp 1211 5
imp 1212 5
imp 70 1213
imp 1214 5
imp 1215 5
all 1216
imp 1217 5
imp 1218 5
all 1219
imp 1220 5
imp 1167 1221
all 1222
imp 1223 5
imp 270 1224
imp 1225 5
imp 1226 5
imp 26 1227
imp 1228 5
imp 1229 5
all 1230
imp 1231 5
imp 1232 5
all 1233
imp 1234 5
* 180 30
* 1236 1
+ 0 1237
= 3 1238
imp 1235 1239
imp 1163 1240
imp 1094 1241
all 1242
all 1243
all 1244
all 1245
imp 911 1246
all 1247
all 1248
all 1249
all 1250
all 1251
all 1252
imp 423 1253"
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
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
s 112
+ 247 1
s 127
* 249 5
s 250
= 248 251
imp 252 89
all 253
imp 254 89
* 1 251
+ 256 112
= 17 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
v n5
= 7 265
imp 266 89
all 267
imp 268 89
* 247 127
s 270
= 169 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 17
= 265 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n7
+ 285 1
v n12
= 286 287
imp 288 89
all 289
imp 290 89
v n6
+ 292 112
v n11
= 293 294
imp 291 295
+ 287 1
= 297 285
imp 298 89
all 299
imp 300 89
= 112 0
imp 301 302
imp 303 89
imp 296 304
imp 305 89
s 285
v n13
* 307 308
s 309
= 248 310
imp 311 89
all 312
imp 313 89
v n14
* 1 310
+ 316 112
= 315 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 314 322
imp 323 89
s 287
+ 325 1
= 326 285
imp 327 89
all 328
imp 329 89
= 5 0
imp 330 331
v n10
+ 333 112
v n15
= 334 335
s 51
+ 337 1
= 338 233
imp 339 89
all 340
imp 341 89
+ 238 51
= 17 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 342 348
imp 349 89
v n20
= 169 351
imp 352 89
all 353
imp 354 89
* 168 112
s 356
= 7 357
imp 358 89
all 359
imp 360 89
* 1 357
+ 362 5
= 127 363
imp 364 89
all 365
imp 366 89
imp 367 89
imp 361 368
imp 369 89
* 168 5
s 371
+ 372 1
s 168
* 374 112
s 375
= 373 376
imp 377 89
all 378
imp 379 89
* 1 376
+ 381 371
= 127 382
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 370 389
imp 355 390
all 391
all 392
s 265
+ 394 1
v n18
s 396
* 397 5
s 398
= 395 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 265
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 412 89
imp 393 413
imp 414 89
imp 415 89
imp 350 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
= 169 335
imp 425 89
all 426
imp 427 89
imp 428 390
all 429
all 430
+ 249 1
s 308
* 433 5
s 434
= 432 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 127
= 17 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 448 89
imp 431 449
imp 450 89
imp 451 89
imp 350 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
v n8
= 169 461
imp 462 89
all 463
imp 464 89
imp 465 390
all 466
all 467
s 292
* 469 5
s 470
= 248 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 350 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
* 59 265
= 497 17
imp 498 89
imp 496 499
imp 500 89
imp 501 89
imp 460 502
imp 503 89
imp 504 89
imp 424 505
imp 506 89
imp 507 89
imp 336 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
imp 519 89
all 520
imp 521 89
imp 291 522
imp 523 89
imp 332 524
imp 525 89
* 5 0
s 527
+ 528 1
= 529 376
imp 530 89
all 531
imp 532 89
+ 381 527
= 127 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 533 539
imp 540 89
imp 370 541
imp 465 542
all 543
all 544
imp 545 485
imp 546 89
imp 547 89
imp 350 548
imp 549 89
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
= 127 82
imp 557 89
imp 556 558
imp 559 89
imp 560 89
imp 526 561
imp 562 89
imp 563 89
imp 324 564
imp 565 89
imp 566 89
imp 306 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 575 89
all 576
imp 577 89
imp 578 89
all 579
imp 580 89
s 18
+ 582 1
s 247
* 584 127
s 585
= 583 586
imp 587 89
all 588
imp 589 89
* 1 586
+ 591 18
= 265 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 590 597
imp 598 89
imp 599 89
imp 581 600
imp 601 89
imp 602 89
imp 284 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 269 611
all 612
imp 613 89
imp 264 614
imp 615 89
imp 616 89
imp 246 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 191
all 626
imp 204 627
all 628
all 629
all 630
all 631
imp 632 632
= 7 17
imp 634 89
all 635
imp 636 89
imp 200 637
all 638
all 639
= 432 394
imp 641 89
all 642
imp 643 89
+ 250 112
= 645 265
* 249 1
+ 647 17
= 648 265
imp 649 204
imp 646 650
imp 644 651
all 652
all 653
all 654
all 655
all 656
all 657
= 169 247
imp 659 89
all 660
imp 661 89
* 247 1
+ 663 17
= 664 127
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 247
imp 672 89
all 673
imp 674 89
+ 663 5
= 676 127
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
* 357 1
+ 690 5
= 691 127
imp 692 89
all 693
imp 694 89
imp 695 89
imp 361 696
imp 697 89
imp 370 698
all 699
all 700
all 701
all 702
= 7 271
imp 704 89
all 705
imp 706 89
+ 276 5
= 265 708
imp 709 89
all 710
imp 711 89
imp 712 89
imp 707 713
imp 714 89
imp 715 104
imp 284 716
all 717
all 718
all 719
all 720
all 721
= 248 233
imp 723 89
all 724
imp 725 89
+ 238 112
= 17 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
= 7 0
imp 735 89
all 736
imp 737 89
= 169 294
imp 739 89
all 740
imp 741 89
* 5 285
s 743
+ 744 1
= 745 376
imp 746 89
all 747
imp 748 89
+ 381 743
= 127 750
imp 751 89
all 752
imp 753 89
imp 754 89
imp 749 755
imp 756 89
imp 370 757
imp 742 758
all 759
all 760
v n9
s 762
* 763 5
s 764
= 248 765
imp 766 89
all 767
imp 768 89
* 1 765
+ 770 112
= 17 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
imp 778 89
imp 761 779
imp 780 89
imp 781 89
imp 350 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 600
imp 791 89
imp 792 89
imp 284 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 738 801
all 802
imp 803 89
imp 734 804
imp 805 89
imp 806 89
imp 246 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 815 191
all 816
all 817
s 249
* 819 5
s 820
= 248 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 112
= 17 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
= 7 394
imp 835 89
all 836
imp 837 89
= 169 287
imp 839 89
all 840
imp 841 89
imp 842 758
all 843
all 844
s 333
* 846 5
s 847
= 248 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 112
= 17 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
imp 861 89
imp 845 862
imp 863 89
imp 864 89
imp 350 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 873 600
imp 874 89
imp 875 89
imp 284 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 838 884
all 885
imp 886 89
imp 834 887
imp 888 89
imp 889 89
imp 246 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
= 432 471
imp 899 89
all 900
imp 901 89
+ 476 127
= 17 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 902 908
imp 909 89
= 7 285
imp 911 89
all 912
imp 913 89
= 169 315
imp 915 89
all 916
imp 917 89
imp 918 758
all 919
all 920
* 325 5
s 922
= 248 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 112
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 936 89
imp 921 937
imp 938 89
imp 939 89
imp 350 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 600
imp 949 89
imp 950 89
imp 284 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 914 959
all 960
imp 961 89
imp 910 962
imp 963 89
imp 964 89
imp 246 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 89
all 971
imp 972 89
= 169 762
imp 974 89
all 975
imp 976 89
* 5 461
s 978
+ 979 1
= 980 376
imp 981 89
all 982
imp 983 89
+ 381 978
= 127 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 984 990
imp 991 89
imp 370 992
imp 977 993
all 994
all 995
* 307 5
s 997
= 248 998
imp 999 89
all 1000
imp 1001 89
* 1 998
+ 1003 112
= 17 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
imp 1011 89
imp 996 1012
imp 1013 89
imp 1014 89
imp 350 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
= 17 8
imp 1024 89
imp 1023 1025
imp 1026 89
imp 1027 89
imp 973 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 898 1036
all 1037
all 1038
all 1039
= 231 6
imp 1041 89
all 1042
imp 1043 89
all 1044
= 286 294
imp 1046 89
all 1047
imp 1048 89
= 293 333
imp 1049 1050
+ 294 1
= 1052 285
imp 1053 89
all 1054
imp 1055 89
imp 1056 302
imp 1057 89
imp 1051 1058
imp 1059 89
* 307 287
s 1061
= 248 1062
imp 1063 89
all 1064
imp 1065 89
* 1 1062
+ 1067 112
= 308 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1066 1073
imp 1074 89
s 294
+ 1076 1
= 1077 285
imp 1078 89
all 1079
imp 1080 89
imp 1081 331
= 334 315
v n19
= 169 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 390
all 1089
all 1090
v n17
s 1092
* 1093 5
s 1094
= 395 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 265
= 17 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
imp 1108 89
imp 1091 1109
imp 1110 89
imp 1111 89
imp 350 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 505
imp 1121 89
imp 1122 89
imp 1083 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1049 1137
imp 1138 89
imp 1082 1139
imp 1140 89
* 5 315
s 1142
+ 1143 1
= 1144 376
imp 1145 89
all 1146
imp 1147 89
+ 381 1142
= 127 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1148 1154
imp 1155 89
imp 370 1156
imp 465 1157
all 1158
all 1159
imp 1160 485
imp 1161 89
imp 1162 89
imp 350 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 558
imp 1172 89
imp 1173 89
imp 1141 1174
imp 1175 89
imp 1176 89
imp 1075 1177
imp 1178 89
imp 1179 89
imp 1060 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 600
imp 1195 89
imp 1196 89
imp 284 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 738 1205
all 1206
imp 1207 89
imp 246 1208
imp 1209 89
imp 1210 89
imp 246 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
all 1219
all 1220
all 1221
all 1222
= 25 112
imp 1224 89
all 1225
imp 1226 89
imp 1227 201
imp 117 191
imp 1229 89
imp 1228 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
all 1235
all 1236
= 676 17
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 675 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
all 1247
all 1248
imp 698 370
all 1250
all 1251
all 1252
all 1253
imp 370 89
all 1255
imp 1256 89
all 1257
all 1258
all 1259
= 0 0
imp 186 1261
+ 127 112
= 1263 265
= 169 333
imp 1265 89
all 1266
imp 1267 89
imp 1268 390
all 1269
all 1270
s 461
* 1272 5
s 1273
= 395 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 265
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 89
imp 1271 1288
imp 1289 89
imp 1290 89
imp 350 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 977 390
all 1300
all 1301
= 432 998
imp 1303 89
all 1304
imp 1305 89
+ 1003 127
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 1302 1315
imp 1316 89
imp 1317 89
imp 350 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
* 59 0
= 1327 17
imp 1328 89
imp 496 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 1334 89
imp 1299 1335
imp 1336 89
imp 1337 89
imp 1264 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 204 1352
imp 1353 89
imp 1262 1354
imp 1355 89
imp 186 1356
all 1357
all 1358
= 169 0
imp 1360 89
all 1361
imp 1362 89
imp 1363 390
all 1364
all 1365
imp 350 89
imp 1366 1367
imp 1368 89
imp 1369 89
imp 350 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 231 17
imp 1379 89
all 1380
imp 1381 89
= 231 5
imp 1383 89
all 1384
imp 1385 89
= 231 69
imp 1387 89
all 1388
imp 1389 89
imp 1386 1390
imp 1382 1391
all 1392
all 1393
* 112 1
= 1395 17
imp 1396 89
all 1397
imp 1398 89
= 1395 69
imp 1400 89
all 1401
imp 1402 89
imp 1399 1403
all 1404
all 1405
all 1406
imp 173 108
all 1408
all 1409
= 25 69
imp 1411 89
all 1412
imp 1413 89
imp 1386 1414
all 1415
all 1416
= 8 112
imp 1418 89
all 1419
imp 1420 89
= 59 17
imp 1422 89
all 1423
imp 1424 89
imp 1421 1425
imp 1386 1426
all 1427
imp 121 89
imp 1428 1429
imp 1430 89
imp 1431 89
imp 1386 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
all 1437
all 1438
imp 1386 197
all 1440
* 5 5
* 5 1442
s 1443
= 58 1444
imp 1445 89
all 1446
imp 1447 89
imp 1386 1448
all 1449
* 112 17
* 1451 59
* 148 70
= 1452 1453
all 1454
all 1455
all 1456
all 1457
= 231 127
imp 1459 89
all 1460
imp 1461 89
= 8 127
imp 1463 89
all 1464
imp 1465 89
= 59 265
imp 1467 89
all 1468
imp 1469 89
imp 1466 1470
imp 1386 1471
all 1472
* 168 265
s 1474
* 1475 5
* 247 265
s 1477
* 1478 1
s 1479
= 1476 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 637 1487
imp 1227 1488
imp 1473 1489
imp 1462 1490
all 1491
all 1492
all 1493
all 1494
s 70
* 5 1496
+ 1497 1
* 17 1498
s 1499
s 69
* 1501 1496
= 1500 1502
all 1503
all 1504
all 1505
= 59 112
imp 1507 89
all 1508
imp 1509 89
imp 204 1510
imp 1386 1511
all 1512
= 7 112
imp 1514 89
all 1515
imp 1516 89
* 6 127
s 1518
* 1519 1
* 271 17
s 1521
= 1520 1522
imp 1523 89
all 1524
imp 1525 89
imp 1517 1526
all 1527
imp 1528 89
all 1529
imp 1530 89
imp 1513 1531
imp 1382 1532
all 1533
all 1534
s 663
+ 1451 5
* 1536 1537
+ 17 1538
* 1 1537
+ 1540 17
* 1541 247
+ 1542 5
= 1539 1543
all 1544
all 1545
all 1546
all 1547
* 271 1
= 1549 5
imp 1550 89
all 1551
imp 1552 89
+ 265 5
= 1554 277
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 275 1559
imp 1560 89
imp 1553 1561
imp 284 1562
all 1563
all 1564
all 1565
all 1566
all 1567
= 231 112
imp 1569 89
all 1570
imp 1571 89
= 59 127
imp 1573 89
all 1574
imp 1575 89
imp 1421 1576
imp 1386 1577
all 1578
= 5 277
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 275 1584
imp 1585 89
= 169 265
imp 1587 89
all 1588
imp 1589 89
* 168 292
s 1591
= 7 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 5
= 285 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
= 112 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1596 1610
imp 1611 89
imp 1605 1612
imp 1590 1613
all 1614
all 1615
imp 1616 89
imp 1586 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1421 1622
imp 1579 1623
imp 1572 1624
all 1625
all 1626
all 1627
all 1628
imp 370 1466
all 1630
all 1631
all 1632
all 1633
= 128 5
imp 1635 89
all 1636
imp 1637 89
* 168 127
s 1639
= 7 1640
imp 1641 89
all 1642
imp 1643 89
* 1 1640
+ 1645 5
= 112 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1644 1651
imp 1652 89
imp 1605 1653
imp 1590 1654
all 1655
all 1656
imp 1657 89
all 1658
imp 1659 89
imp 1638 1660
imp 1428 1661
imp 1386 1662
all 1663
all 1664
all 1665
all 1666
= 169 292
imp 1668 89
all 1669
imp 1670 89
* 168 285
s 1672
= 7 1673
imp 1674 89
all 1675
imp 1676 89
* 1 1673
+ 1678 5
= 461 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1677 1684
imp 1685 89
imp 1686 370
imp 1671 1687
all 1688
all 1689
imp 1690 89
imp 264 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
all 1699
all 1700
all 1701
all 1702
* 168 461
s 1704
= 7 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 5
= 762 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
imp 1718 1605
imp 1590 1719
all 1720
all 1721
= 169 112
imp 1723 89
all 1724
imp 1725 89
= 265 1646
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1644 1731
imp 1732 89
imp 1733 1605
imp 1726 1734
imp 1722 1735
all 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
imp 1671 390
all 1744
all 1745
imp 264 89
imp 1746 1747
imp 1748 89
imp 1749 89
imp 350 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
= 169 469
imp 1759 89
all 1760
imp 1761 89
imp 1762 390
all 1763
all 1764
* 249 112
s 1766
+ 1767 1
= 1768 821
imp 1769 89
all 1770
imp 1771 89
+ 826 1766
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1779 89
imp 1780 89
imp 1765 1781
imp 1782 89
imp 1783 89
imp 350 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1758 1792
all 1793
all 1794
imp 1758 89
all 1796
imp 1797 89
all 1798
+ 265 112
= 1800 292
imp 742 390
all 1802
all 1803
= 395 765
imp 1805 89
all 1806
imp 1807 89
+ 770 265
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 89
imp 1804 1817
imp 1818 89
imp 1819 89
imp 350 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
= 432 1274
imp 1829 89
all 1830
imp 1831 89
+ 1279 127
= 17 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1832 1838
imp 1839 89
imp 1840 89
imp 1271 1841
imp 1842 89
imp 1843 89
imp 350 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
* 59 127
= 1853 17
+ 307 1
= 1855 292
imp 1856 89
all 1857
imp 1858 89
= 127 0
imp 1859 1860
+ 292 1
= 1862 285
imp 1863 89
all 1864
imp 1865 89
+ 762 112
= 1867 333
= 395 435
imp 1869 89
all 1870
imp 1871 89
+ 440 265
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 89
imp 431 1881
imp 1882 89
imp 1883 89
imp 350 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 918 390
all 1893
all 1894
= 432 923
imp 1896 89
all 1897
imp 1898 89
+ 928 127
= 17 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1906 89
imp 1907 89
imp 1895 1908
imp 1909 89
imp 1910 89
imp 350 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
* 59 461
= 1920 17
imp 1921 89
imp 496 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 1927 89
imp 1892 1928
imp 1929 89
imp 1930 89
imp 1868 1931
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
imp 1866 1945
imp 1946 89
imp 1861 1947
imp 1948 89
imp 1854 1949
imp 496 1950
imp 1852 1951
imp 1828 1952
imp 1801 1953
all 1954
all 1955
all 1956
all 1957
all 1958
all 1959
all 1960
= 51 0
imp 738 1962
+ 0 112
= 1964 127
= 395 998
imp 1966 89
all 1967
imp 1968 89
+ 1003 265
= 17 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1969 1975
imp 1976 89
imp 1977 89
imp 1302 1978
imp 1979 89
imp 1980 89
imp 350 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
= 432 233
imp 1990 89
all 1991
imp 1992 89
+ 238 127
= 17 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1993 1999
imp 2000 89
imp 2001 89
imp 1366 2002
imp 2003 89
imp 2004 89
imp 350 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
* 59 51
= 2014 17
imp 2015 89
imp 496 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
imp 2021 89
imp 1989 2022
imp 2023 89
imp 2024 89
imp 1965 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 97 2039
imp 2040 89
imp 1963 2041
imp 2042 89
all 2043
imp 186 89
imp 2045 204
all 2046
all 2047
imp 734 89
imp 1366 2049
imp 2050 89
imp 2051 89
imp 350 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
= 1 51
imp 2060 2061
all 2062
imp 834 89
imp 1765 2064
imp 2065 89
imp 2066 89
imp 350 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 169 285
imp 2076 89
all 2077
imp 2078 89
imp 2079 390
all 2080
all 2081
* 394 5
s 2083
= 248 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 112
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
imp 2097 89
imp 2082 2098
imp 2099 89
imp 2100 89
imp 350 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
* 168 1
= 5 2110
imp 2111 89
imp 2109 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2075 2117
all 2118
all 2119
= 432 2084
imp 2121 89
all 2122
imp 2123 89
+ 2089 127
= 17 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2124 2130
imp 2131 89
imp 2132 89
imp 2082 2133
imp 2134 89
imp 2135 89
imp 350 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2109 104
imp 2144 2145
all 2146
all 2147
all 2148
imp 496 1854
imp 1852 2150
imp 1828 2151
imp 1801 2152
imp 1949 2153
all 2154
all 2155
all 2156
all 2157
all 2158
all 2159
all 2160
+ 247 17
= 2162 127
= 395 127
imp 2164 89
all 2165
imp 2166 89
imp 2167 331
= 128 265
imp 2169 89
all 2170
imp 2171 89
+ 285 112
= 2173 461
= 169 308
imp 2175 89
all 2176
imp 2177 89
imp 2178 390
all 2179
all 2180
* 1076 5
s 2182
= 395 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 265
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
imp 2196 89
imp 2181 2197
imp 2198 89
imp 2199 89
imp 350 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 842 390
all 2209
all 2210
= 432 848
imp 2212 89
all 2213
imp 2214 89
+ 853 127
= 17 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2215 2221
imp 2222 89
imp 2223 89
imp 2211 2224
imp 2225 89
imp 2226 89
imp 350 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 502
imp 2236 89
imp 2237 89
imp 2208 2238
imp 2239 89
imp 2240 89
imp 2174 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2172 2255
imp 2256 89
imp 2168 2257
imp 2258 89
= 395 249
imp 2260 89
all 2261
imp 2262 89
imp 2263 191
= 432 265
imp 2265 89
all 2266
imp 2267 89
+ 307 112
= 2269 461
= 169 325
imp 2271 89
all 2272
imp 2273 89
imp 2274 390
all 2275
all 2276
s 846
* 2278 5
s 2279
= 432 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 127
= 17 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
imp 2293 89
imp 2277 2294
imp 2295 89
imp 2296 89
imp 350 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 1854 89
imp 496 2306
imp 2307 89
imp 2308 89
imp 2305 2309
imp 2310 89
imp 2311 89
imp 2208 2312
imp 2313 89
imp 2314 89
imp 2270 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2268 2329
imp 2330 89
imp 2264 2331
imp 2332 89
s 394
+ 2334 1
= 2335 249
imp 2336 89
all 2337
imp 2338 89
imp 2339 216
= 2269 1272
= 169 433
imp 2342 89
all 2343
imp 2344 89
imp 2345 390
all 2346
all 2347
s 1076
* 2349 5
s 2350
= 395 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 265
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
imp 2364 89
imp 2348 2365
imp 2366 89
imp 2367 89
imp 350 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
+ 265 127
* 59 2377
= 2378 17
imp 2379 89
imp 496 2380
imp 2381 89
imp 2382 89
imp 2305 2383
imp 2384 89
imp 2385 89
imp 2376 2386
imp 2387 89
imp 2388 89
imp 2341 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 644 2403
imp 2404 89
imp 2340 2405
imp 2406 89
imp 2333 2407
imp 2259 2408
imp 2163 2409
all 2410
all 2411
all 2412
all 2413
all 2414
imp 1758 1386
all 2416
all 2417
= 248 17
imp 2419 89
all 2420
imp 2421 89
imp 2422 191
imp 1852 2309
imp 2424 89
imp 2425 89
imp 1828 2426
imp 2427 89
imp 2428 89
imp 1801 2429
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
imp 2440 89
all 2441
imp 2442 89
imp 1227 2443
imp 2444 89
imp 2423 2445
imp 2446 89
imp 2447 191
imp 2422 2448
all 2449
all 2450
all 2451
= 432 112
imp 2453 89
all 2454
imp 2455 89
imp 2456 331
= 113 127
imp 2458 89
all 2459
imp 2460 89
= 293 285
= 395 848
imp 2463 89
all 2464
imp 2465 89
+ 853 265
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2466 2472
imp 2473 89
imp 2474 89
imp 2211 2475
imp 2476 89
imp 2477 89
imp 350 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
= 432 765
imp 2487 89
all 2488
imp 2489 89
+ 770 127
= 17 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 2498 89
imp 1804 2499
imp 2500 89
imp 2501 89
imp 350 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 502
imp 2511 89
imp 2512 89
imp 2486 2513
imp 2514 89
imp 2515 89
imp 2462 2516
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
imp 2527 89
all 2528
imp 2529 89
imp 2461 2530
imp 2531 89
imp 2457 2532
imp 2533 89
imp 2456 191
imp 2510 2309
imp 2536 89
imp 2537 89
imp 2486 2538
imp 2539 89
imp 2540 89
imp 2462 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2461 2555
imp 2556 89
imp 2535 2557
imp 2558 89
imp 2559 104
imp 2534 2560
all 2561
all 2562
all 2563
all 2564
imp 180 1962
= 1263 127
imp 1326 2019
imp 2568 89
imp 2569 89
imp 1989 2570
imp 2571 89
imp 2572 89
imp 2567 2573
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
imp 2584 89
all 2585
imp 2586 89
imp 92 2587
imp 2588 89
imp 2566 2589
imp 2590 89
all 2591
= 432 247
imp 2593 89
all 2594
imp 2595 89
imp 2596 191
= 248 127
imp 2598 89
all 2599
imp 2600 89
+ 469 112
= 2602 285
= 169 1076
imp 2604 89
all 2605
imp 2606 89
imp 2607 390
all 2608
all 2609
s 763
* 2611 5
s 2612
= 432 2613
imp 2614 89
all 2615
imp 2616 89
* 1 2613
+ 2618 127
= 17 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2617 2624
imp 2625 89
imp 2626 89
imp 2610 2627
imp 2628 89
imp 2629 89
imp 350 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 2309
imp 2639 89
imp 2640 89
imp 2486 2641
imp 2642 89
imp 2643 89
imp 2603 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2601 2658
imp 2659 89
imp 2597 2660
imp 2661 89
+ 819 1
= 2663 247
imp 2664 89
all 2665
imp 2666 89
imp 2667 216
= 248 249
imp 2669 89
all 2670
imp 2671 89
= 2602 307
= 395 2280
imp 2674 89
all 2675
imp 2676 89
+ 2285 265
= 17 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2677 2683
imp 2684 89
imp 2685 89
imp 2277 2686
imp 2687 89
imp 2688 89
imp 350 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2638 2383
imp 2698 89
imp 2699 89
imp 2697 2700
imp 2701 89
imp 2702 89
imp 2673 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2672 2717
imp 2718 89
imp 2668 2719
imp 2720 89
imp 2662 2721
imp 2534 2722
all 2723
all 2724
all 2725
all 2726
imp 2447 89
all 2728
imp 2729 89
all 2730
all 2731
* 5 265
s 2733
+ 2734 1
= 2735 376
imp 2736 89
all 2737
imp 2738 89
+ 381 2733
= 127 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2739 2745
imp 2746 89
imp 370 2747
imp 1363 2748
all 2749
all 2750
imp 2751 1367
imp 2752 89
imp 2753 89
imp 350 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
all 2762
imp 1671 758
all 2764
all 2765
imp 2766 1747
imp 2767 89
imp 2768 89
imp 350 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 1762 758
all 2778
all 2779
* 112 265
s 2781
+ 2782 1
= 2783 821
imp 2784 89
all 2785
imp 2786 89
+ 826 2781
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2787 2793
imp 2794 89
imp 2795 89
imp 2780 2796
imp 2797 89
imp 2798 89
imp 350 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2777 2807
all 2808
all 2809
all 2810
imp 2777 89
all 2812
imp 2813 89
all 2814
all 2815
= 1862 461
imp 2817 89
all 2818
imp 2819 89
= 1800 285
imp 2820 2821
+ 461 1
= 2823 292
imp 2824 89
all 2825
imp 2826 89
imp 2827 302
imp 2828 89
imp 2822 2829
imp 2830 89
* 469 762
s 2832
= 248 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 112
= 333 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
+ 1272 1
= 2847 292
imp 2848 89
all 2849
imp 2850 89
imp 2851 331
= 1867 294
v n16
= 169 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 390
all 2859
all 2860
s 315
* 2862 5
s 2863
= 395 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 265
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
imp 2877 89
imp 2861 2878
imp 2879 89
imp 2880 89
imp 350 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 1919 502
imp 2890 89
imp 2891 89
imp 2889 2892
imp 2893 89
imp 2894 89
imp 2853 2895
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
imp 2906 89
all 2907
imp 2908 89
imp 2820 2909
imp 2910 89
imp 2852 2911
imp 2912 89
* 5 294
s 2914
+ 2915 1
= 2916 376
imp 2917 89
all 2918
imp 2919 89
+ 381 2914
= 127 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
imp 370 2928
imp 465 2929
all 2930
all 2931
imp 2932 485
imp 2933 89
imp 2934 89
imp 350 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 558
imp 2944 89
imp 2945 89
imp 2913 2946
imp 2947 89
imp 2948 89
imp 2846 2949
imp 2950 89
imp 2951 89
imp 2831 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
all 2969
all 2970
all 2971
all 2972
all 2973
= 7 292
imp 2975 89
all 2976
imp 2977 89
= 286 315
imp 2979 89
all 2980
imp 2981 89
= 293 308
imp 2982 2983
+ 315 1
= 2985 285
imp 2986 89
all 2987
imp 2988 89
imp 2989 302
imp 2990 89
imp 2984 2991
imp 2992 89
* 307 335
s 2994
= 248 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 112
= 2854 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
+ 2862 1
= 3009 285
imp 3010 89
all 3011
imp 3012 89
imp 3013 331
= 334 1092
v n22
= 169 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 390
all 3021
all 3022
s 351
* 3024 5
s 3025
= 395 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 265
= 17 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
imp 3039 89
imp 3023 3040
imp 3041 89
imp 3042 89
imp 350 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 505
imp 3052 89
imp 3053 89
imp 3015 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 2982 3068
imp 3069 89
imp 3014 3070
imp 3071 89
* 5 1092
s 3073
+ 3074 1
= 3075 376
imp 3076 89
all 3077
imp 3078 89
+ 381 3073
= 127 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3079 3085
imp 3086 89
imp 370 3087
imp 465 3088
all 3089
all 3090
imp 3091 485
imp 3092 89
imp 3093 89
imp 350 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 558
imp 3103 89
imp 3104 89
imp 3072 3105
imp 3106 89
imp 3107 89
imp 3008 3108
imp 3109 89
imp 3110 89
imp 2993 3111
imp 3112 89
imp 3113 89
all 3114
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
imp 3125 600
imp 3126 89
imp 3127 89
imp 284 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 2978 3136
all 3137
imp 3138 89
imp 2132 3139
imp 3140 89
imp 3141 89
imp 246 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
= 286 762
imp 3151 89
all 3152
imp 3153 89
= 293 461
imp 3154 3155
+ 762 1
= 3157 285
imp 3158 89
all 3159
imp 3160 89
imp 3161 302
imp 3162 89
imp 3156 3163
imp 3164 89
* 307 333
s 3166
= 248 3167
imp 3168 89
all 3169
imp 3170 89
* 1 3167
+ 3172 112
= 294 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3171 3178
imp 3179 89
+ 763 1
= 3181 285
imp 3182 89
all 3183
imp 3184 89
imp 3185 331
= 334 287
= 169 1092
imp 3188 89
all 3189
imp 3190 89
imp 3191 390
all 3192
all 3193
s 335
* 3195 5
s 3196
= 395 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 265
= 17 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
imp 3210 89
imp 3194 3211
imp 3212 89
imp 3213 89
imp 350 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 505
imp 3223 89
imp 3224 89
imp 3187 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3154 3239
imp 3240 89
imp 3186 3241
imp 3242 89
* 5 287
s 3244
+ 3245 1
= 3246 376
imp 3247 89
all 3248
imp 3249 89
+ 381 3244
= 127 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3250 3256
imp 3257 89
imp 370 3258
imp 465 3259
all 3260
all 3261
imp 3262 485
imp 3263 89
imp 3264 89
imp 350 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 558
imp 3274 89
imp 3275 89
imp 3243 3276
imp 3277 89
imp 3278 89
imp 3180 3279
imp 3280 89
imp 3281 89
imp 3165 3282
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
imp 3293 89
all 3294
imp 3295 89
s 1263
+ 3297 1
* 2334 5
s 3299
= 3298 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 1263
= 17 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
= 7 469
imp 3314 89
all 3315
imp 3316 89
imp 3317 3136
all 3318
imp 3319 89
imp 3313 3320
imp 3321 89
imp 3322 89
imp 246 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3296 3331
imp 3150 3332
all 3333
all 3334
all 3335
all 3336
all 3337
all 3338
all 3339
= 286 308
imp 3341 89
all 3342
imp 3343 89
= 293 287
imp 3344 3345
+ 308 1
= 3347 285
imp 3348 89
all 3349
imp 3350 89
imp 3351 302
imp 3352 89
imp 3346 3353
imp 3354 89
* 307 315
s 3356
= 248 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 112
= 335 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
+ 433 1
= 3371 285
imp 3372 89
all 3373
imp 3374 89
imp 3375 331
= 334 2854
v n21
= 169 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 390
all 3383
all 3384
s 1084
* 3386 5
s 3387
= 395 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 265
= 17 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
imp 3401 89
imp 3385 3402
imp 3403 89
imp 3404 89
imp 350 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 505
imp 3414 89
imp 3415 89
imp 3377 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3344 3430
imp 3431 89
imp 3376 3432
imp 3433 89
* 5 2854
s 3435
+ 3436 1
= 3437 376
imp 3438 89
all 3439
imp 3440 89
+ 381 3435
= 127 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 370 3449
imp 465 3450
all 3451
all 3452
imp 3453 485
imp 3454 89
imp 3455 89
imp 350 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 558
imp 3465 89
imp 3466 89
imp 3434 3467
imp 3468 89
imp 3469 89
imp 3370 3470
imp 3471 89
imp 3472 89
imp 3355 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 600
imp 3488 89
imp 3489 89
imp 284 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 269 3498
all 3499
imp 3500 89
imp 264 3501
imp 3502 89
imp 3503 89
imp 246 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
all 3515
all 3516
all 3517
all 3518
all 3519
s 1272
* 3521 5
s 3522
= 395 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 265
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
= 7 763
imp 3537 89
all 3538
imp 3539 89
= 286 3195
imp 3541 89
all 3542
imp 3543 89
= 293 2862
imp 3544 3545
+ 3195 1
= 3547 285
imp 3548 89
all 3549
imp 3550 89
imp 3551 302
imp 3552 89
imp 3546 3553
imp 3554 89
* 307 396
s 3556
= 248 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 112
= 1084 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
s 3195
+ 3571 1
= 3572 285
imp 3573 89
all 3574
imp 3575 89
imp 3576 331
= 334 397
v n23
s 3579
= 169 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 390
all 3585
all 3586
s 3378
s 3588
* 3589 5
s 3590
= 395 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 265
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
imp 3604 89
imp 3587 3605
imp 3606 89
imp 3607 89
imp 350 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 505
imp 3617 89
imp 3618 89
imp 3578 3619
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
imp 3544 3633
imp 3634 89
imp 3577 3635
imp 3636 89
imp 3637 3105
imp 3638 89
imp 3639 89
imp 3570 3640
imp 3641 89
imp 3642 89
imp 3555 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 600
imp 3658 89
imp 3659 89
imp 284 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3540 3668
all 3669
imp 3670 89
imp 3536 3671
imp 3672 89
imp 3673 89
imp 246 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
= 432 3523
imp 3683 89
all 3684
imp 3685 89
+ 3528 127
= 17 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3686 3692
imp 3693 89
* 307 2854
s 3695
= 248 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 112
= 1092 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
imp 3709 3640
imp 3710 89
imp 3711 89
imp 3555 3712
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
imp 3723 89
all 3724
imp 3725 89
imp 3726 600
imp 3727 89
imp 3728 89
imp 284 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3540 3737
all 3738
imp 3739 89
imp 3694 3740
imp 3741 89
imp 3742 89
imp 246 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 428 758
all 3752
all 3753
= 248 435
imp 3755 89
all 3756
imp 3757 89
+ 440 112
= 17 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 89
imp 3754 3767
imp 3768 89
imp 3769 89
imp 350 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 600
imp 3779 89
imp 3780 89
imp 284 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 914 3789
all 3790
imp 3791 89
imp 484 3792
imp 3793 89
imp 3794 89
imp 246 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
* 394 127
* 3804 1
+ 5 3805
= 17 3806
imp 3803 3807
imp 3751 3808
imp 3682 3809
all 3810
all 3811
all 3812
* 5 1093
s 3814
+ 3815 1
= 3816 376
imp 3817 89
all 3818
imp 3819 89
+ 381 3814
= 127 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3820 3826
imp 3827 89
imp 370 3828
imp 465 3829
all 3830
all 3831
imp 3832 485
imp 3833 89
imp 3834 89
imp 350 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 558
imp 3844 89
imp 3845 89
imp 3637 3846
imp 3847 89
imp 3848 89
imp 3570 3849
imp 3850 89
imp 3851 89
imp 3555 3852
imp 3853 89
imp 3854 89
all 3855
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
imp 3866 600
imp 3867 89
imp 3868 89
imp 284 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3540 3877
all 3878
imp 3879 89
imp 3536 3880
imp 3881 89
imp 3882 89
imp 246 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3709 3849
imp 3892 89
imp 3893 89
imp 3555 3894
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
imp 3908 600
imp 3909 89
imp 3910 89
imp 284 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3540 3919
all 3920
imp 3921 89
imp 3694 3922
imp 3923 89
imp 3924 89
imp 246 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
s 469
* 3934 5
s 3935
= 248 3936
imp 3937 89
all 3938
imp 3939 89
* 1 3936
+ 3941 112
= 17 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3940 3947
imp 3948 89
= 7 307
imp 3950 89
all 3951
imp 3952 89
imp 3953 3789
all 3954
imp 3955 89
imp 3949 3956
imp 3957 89
imp 3958 89
imp 246 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 3807
imp 3933 3968
imp 3891 3969
all 3970
all 3971
all 3972
imp 3813 3973
all 3974
s 307
* 3976 5
s 3977
= 395 3978
imp 3979 89
all 3980
imp 3981 89
* 1 3978
+ 3983 265
= 17 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3982 3989
imp 3990 89
= 7 1272
imp 3992 89
all 3993
imp 3994 89
= 286 2862
imp 3996 89
all 3997
imp 3998 89
= 293 433
imp 3999 4000
imp 3013 302
imp 4002 89
imp 4001 4003
imp 4004 89
* 307 1092
s 4006
= 248 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 112
= 396 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
s 2862
+ 4021 1
= 4022 285
imp 4023 89
all 4024
imp 4025 89
imp 4026 331
= 334 1093
s 3016
= 169 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 390
all 4034
all 4035
s 3024
* 4037 5
s 4038
= 395 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 265
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 4052 89
imp 4036 4053
imp 4054 89
imp 4055 89
imp 350 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 505
imp 4065 89
imp 4066 89
imp 4028 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 3999 4081
imp 4082 89
imp 4027 4083
imp 4084 89
imp 4085 561
imp 4086 89
imp 4087 89
imp 4020 4088
imp 4089 89
imp 4090 89
imp 4005 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 600
imp 4106 89
imp 4107 89
imp 284 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 3995 4116
all 4117
imp 4118 89
imp 3991 4119
imp 4120 89
imp 4121 89
imp 246 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
= 432 3978
imp 4131 89
all 4132
imp 4133 89
+ 3983 127
= 17 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4134 4140
imp 4141 89
imp 3008 4088
imp 4143 89
imp 4144 89
imp 4005 4145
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
imp 4156 89
all 4157
imp 4158 89
imp 4159 600
imp 4160 89
imp 4161 89
imp 284 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 3995 4170
all 4171
imp 4172 89
imp 4142 4173
imp 4174 89
imp 4175 89
imp 246 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 738 959
all 4185
imp 4186 89
imp 734 4187
imp 4188 89
imp 4189 89
imp 246 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
* 1766 1
+ 5 4199
= 17 4200
imp 4198 4201
imp 4184 4202
imp 4130 4203
all 4204
all 4205
all 4206
ind 3813
= 112 1
* 3804 5
+ 1 4210
= 0 4211
= 1 17
= 248 3523
imp 4214 89
all 4215
imp 4216 89
+ 3528 112
= 17 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
imp 3637 561
imp 4226 89
imp 4227 89
imp 3709 4228
imp 4229 89
imp 4230 89
imp 3555 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 600
imp 4246 89
imp 4247 89
imp 284 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 3540 4256
all 4257
imp 4258 89
imp 4225 4259
imp 4260 89
imp 4261 89
imp 246 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 191
= 395 394
imp 4272 89
all 4273
imp 4274 89
= 8 469
imp 4276 89
all 4277
imp 4278 89
s 2854
= 286 4280
imp 4281 89
all 4282
imp 4283 89
= 293 3195
imp 4284 4285
+ 4280 1
= 4287 285
imp 4288 89
all 4289
imp 4290 89
imp 4291 302
imp 4292 89
imp 4286 4293
imp 4294 89
s 4280
+ 4296 1
= 4297 285
imp 4298 89
all 4299
imp 4300 89
imp 4301 331
= 334 3386
v n24
s 4304
= 169 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 390
all 4310
all 4311
s 4029
* 4313 5
s 4314
= 395 4315
imp 4316 89
all 4317
imp 4318 89
* 1 4315
+ 4320 265
= 17 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4319 4326
imp 4327 89
imp 4328 89
imp 4312 4329
imp 4330 89
imp 4331 89
imp 350 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 505
imp 4341 89
imp 4342 89
imp 4303 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4284 4357
imp 4358 89
imp 4302 4359
imp 4360 89
imp 4361 561
imp 4362 89
imp 4363 89
imp 4020 4364
imp 4365 89
imp 4366 89
imp 4295 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 600
imp 4382 89
imp 4383 89
imp 284 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 269 4392
all 4393
imp 4394 89
imp 264 4395
imp 4396 89
imp 4397 89
imp 246 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 191
all 4407
imp 4279 4408
imp 3570 564
imp 4410 89
imp 4411 89
imp 306 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 600
imp 4427 89
imp 4428 89
imp 284 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 269 4437
all 4438
imp 4439 89
imp 264 4440
imp 4441 89
imp 4442 89
imp 246 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 191
all 4452
imp 204 4453
all 4454
= 351 317
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 314 4460
imp 4461 89
imp 4462 564
imp 4463 89
imp 4464 89
imp 306 4465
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
imp 4476 89
all 4477
imp 4478 89
imp 4479 600
imp 4480 89
imp 4481 89
imp 284 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 269 4490
all 4491
imp 4492 89
imp 264 4493
imp 4494 89
imp 4495 89
imp 246 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 191
all 4505
imp 204 4506
all 4507
all 4508
hyp
mp 632 4510 4510
spec 631 292 4511
spec 4509 265 4512
spec 4455 249 4513
spec 4409 249 4514
spec 92 249 4510
mp 4275 4515 4516
spec 4271 5 4517
mp 4184 4518 4510
refl 5
law 4520
subst 4213 5 0 4519 4521
+ 0 3805
= 0 4523
= 1 5
imp 738 3789
all 4526
imp 4527 89
imp 734 4528
imp 4529 89
imp 4530 89
imp 246 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 191
spec 817 127 4510
spec 4540 1 4541
mp 4198 4542 4510
refl 1
law 4544
subst 4525 1 0 4543 4545
* 3804 0
+ 0 4547
= 1 4548
* 1766 0
+ 0 4550
= 4548 1
+ 0 0
add0 0
law 4554
= 4548 2
= 4547 1
* 112 127
+ 112 4558
* 4559 0
mul0 4559
law 4561
* 1 0
= 4547 4563
= 3804 1
+ 51 127
* 4566 112
+ 51 265
* 4568 127
= 4569 1
* 51 112
* 127 112
+ 4571 4572
* 51 127
* 265 127
+ 4574 4575
= 4576 1
+ 112 4572
+ 127 4575
= 4579 128
* 265 1
* 1 265
= 4581 4582
spec 66 127 4510
spec 4583 112 4584
refl 4578
law 4586
subst 4580 4572 4558 4585 4587
+ 1 4575
= 4576 4589
spec 56 112 4510
refl 4573
law 4592
subst 4590 4571 112 4591 4593
subst 4577 4578 4559 4588 4594
* 4568 1
+ 55 4581
= 4596 4597
+ 51 5
* 4599 1
+ 55 59
= 4600 4601
all 4602
spec 80 51 4510
spec 4603 127 4604
spec 4598 112 4605
subst 4570 4573 4559 4595 4606
* 1 127
= 3804 4608
= 394 1
+ 127 51
+ 265 1
+ 1 265
= 4612 4613
spec 15 127 4510
spec 4614 51 4615
+ 265 51
= 1 4617
= 4617 1
+ 127 0
s 4620
+ 265 0
s 4622
= 4623 193
add0 127
law 4625
refl 4621
law 4627
subst 4624 4620 127 4626 4628
addS 127 0
law 4630
subst 4619 4621 249 4629 4631
refl 4611
law 4633
subst 4618 4611 249 4632 4634
subst 4610 4611 4566 4616 4635
refl 1766
law 4637
subst 4609 249 4566 4636 4638
subst 4565 4567 4559 4607 4639
refl 4550
law 4641
subst 4564 1766 4559 4640 4642
subst 4557 4560 0 4562 4643
refl 4551
law 4645
subst 4556 4550 0 4644 4646
subst 4552 4553 0 4555 4647
subst 4549 4551 0 4648 4646
subst 4524 0 1 4546 4649
subst 4212 0 5 4522 4650
imp 3570 4228
imp 4652 89
imp 4653 89
imp 3555 4654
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
imp 4665 89
all 4666
imp 4667 89
imp 4668 600
imp 4669 89
imp 4670 89
imp 284 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 3540 4679
all 4680
imp 4681 89
imp 4225 4682
imp 4683 89
imp 4684 89
imp 246 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 191
* 307 1084
s 4695
= 248 4696
imp 4697 89
all 4698
imp 4699 89
* 1 4696
+ 4701 112
= 351 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4700 4707
imp 4708 89
imp 4709 4364
imp 4710 89
imp 4711 89
imp 4295 4712
imp 4713 89
imp 4714 89
all 4715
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
imp 4726 600
imp 4727 89
imp 4728 89
imp 284 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 269 4737
all 4738
imp 4739 89
imp 264 4740
imp 4741 89
imp 4742 89
imp 246 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 191
all 4752
imp 4279 4753
* 307 351
s 4755
= 248 4756
imp 4757 89
all 4758
imp 4759 89
* 1 4756
+ 4761 112
= 3378 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4760 4767
imp 4768 89
imp 4769 564
imp 4770 89
imp 4771 89
imp 306 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 600
imp 4787 89
imp 4788 89
imp 284 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 269 4797
all 4798
imp 4799 89
imp 264 4800
imp 4801 89
imp 4802 89
imp 246 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 191
all 4812
imp 204 4813
all 4814
= 3016 317
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 314 4820
imp 4821 89
imp 4822 564
imp 4823 89
imp 4824 89
imp 306 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 600
imp 4840 89
imp 4841 89
imp 284 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 269 4850
all 4851
imp 4852 89
imp 264 4853
imp 4854 89
imp 4855 89
imp 246 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 191
all 4865
imp 204 4866
all 4867
all 4868
spec 631 461 4511
spec 4869 285 4870
spec 4815 249 4871
spec 4754 249 4872
mp 4275 4873 4516
spec 4694 17 4874
mp 4130 4875 4510
subst 4209 0 4200 4651 4876
intro 4877
intro 4878
intro 4879
gen 4880
gen 4881
gen 4882
mp 4207 4208 4883
= 7 762
imp 4885 89
all 4886
imp 4887 89
imp 3191 758
all 4889
all 4890
= 248 3197
imp 4892 89
all 4893
imp 4894 89
+ 3202 112
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
imp 4891 4904
imp 4905 89
imp 4906 89
imp 350 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 600
imp 4916 89
imp 4917 89
imp 284 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4888 4926
all 4927
imp 4928 89
imp 1840 4929
imp 4930 89
imp 4931 89
imp 246 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
* 5 333
s 4941
+ 4942 1
= 4943 376
imp 4944 89
all 4945
imp 4946 89
+ 381 4941
= 127 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4947 4953
imp 4954 89
imp 370 4955
imp 842 4956
all 4957
all 4958
imp 4959 862
imp 4960 89
imp 4961 89
imp 350 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 1025
imp 4971 89
imp 4972 89
imp 4940 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
= 248 3978
imp 4981 89
all 4982
imp 4983 89
+ 3983 112
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
imp 2858 758
all 4993
all 4994
= 248 2864
imp 4996 89
all 4997
imp 4998 89
+ 2869 112
= 17 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4999 5005
imp 5006 89
imp 5007 89
imp 4995 5008
imp 5009 89
imp 5010 89
imp 350 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 600
imp 5020 89
imp 5021 89
imp 284 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 3995 5030
all 5031
imp 5032 89
imp 4992 5033
imp 5034 89
imp 5035 89
imp 246 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
= 7 333
imp 5045 89
all 5046
imp 5047 89
= 169 396
imp 5049 89
all 5050
imp 5051 89
imp 5052 758
all 5053
all 5054
* 4280 5
s 5056
= 248 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 112
= 17 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
imp 5070 89
imp 5055 5071
imp 5072 89
imp 5073 89
imp 350 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 600
imp 5083 89
imp 5084 89
imp 284 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5048 5093
all 5094
imp 5095 89
imp 2498 5096
imp 5097 89
imp 5098 89
imp 246 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 2178 2929
all 5108
all 5109
= 248 2183
imp 5111 89
all 5112
imp 5113 89
+ 2188 112
= 17 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 5122 89
imp 5110 5123
imp 5124 89
imp 5125 89
imp 350 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 1025
imp 5135 89
imp 5136 89
imp 5107 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5044 5145
imp 838 4926
all 5147
imp 5148 89
imp 834 5149
imp 5150 89
imp 5151 89
imp 246 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 1088 758
all 5161
all 5162
= 248 1095
imp 5164 89
all 5165
imp 5166 89
+ 1100 112
= 17 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5167 5173
imp 5174 89
imp 5175 89
imp 5163 5176
imp 5177 89
imp 5178 89
imp 350 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 600
imp 5188 89
imp 5189 89
imp 284 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 914 5198
all 5199
imp 5200 89
imp 910 5201
imp 5202 89
imp 5203 89
imp 246 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 918 993
all 5213
all 5214
imp 5215 937
imp 5216 89
imp 5217 89
imp 350 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 1025
imp 5227 89
imp 5228 89
imp 5212 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5160 5237
all 5238
spec 1039 265 4510
spec 5239 112 5240
spec 5146 1 5241
mp 3967 5242 4510
* 469 265
* 5244 5
+ 17 5245
= 112 5246
* 307 292
* 5248 17
+ 112 5249
= 127 5250
= 248 2351
imp 5252 89
all 5253
imp 5254 89
+ 2356 112
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
= 7 325
imp 5264 89
all 5265
imp 5266 89
= 286 397
imp 5268 89
all 5269
imp 5270 89
= 293 1093
imp 5271 5272
+ 397 1
= 5274 285
imp 5275 89
all 5276
imp 5277 89
imp 5278 302
imp 5279 89
imp 5273 5280
imp 5281 89
* 307 3378
s 5283
= 248 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 112
= 3016 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
s 397
+ 5298 1
= 5299 285
imp 5300 89
all 5301
imp 5302 89
imp 5303 331
= 334 3588
v n26
s 5306
= 169 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 390
all 5312
all 5313
s 4305
* 5315 5
s 5316
= 395 5317
imp 5318 89
all 5319
imp 5320 89
* 1 5317
+ 5322 265
= 17 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5321 5328
imp 5329 89
imp 5330 89
imp 5314 5331
imp 5332 89
imp 5333 89
imp 350 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 505
imp 5343 89
imp 5344 89
imp 5305 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5271 5359
imp 5360 89
imp 5304 5361
imp 5362 89
* 5 351
s 5364
+ 5365 1
= 5366 376
imp 5367 89
all 5368
imp 5369 89
+ 381 5364
= 127 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
imp 370 5378
imp 465 5379
all 5380
all 5381
imp 5382 485
imp 5383 89
imp 5384 89
imp 350 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 558
imp 5394 89
imp 5395 89
imp 5363 5396
imp 5397 89
imp 5398 89
imp 5297 5399
imp 5400 89
imp 5401 89
imp 5282 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 600
imp 5417 89
imp 5418 89
imp 284 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5267 5427
all 5428
imp 5429 89
imp 5263 5430
imp 5431 89
imp 5432 89
imp 246 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
= 286 3386
imp 5444 89
all 5445
imp 5446 89
= 293 397
imp 5447 5448
+ 3386 1
= 5450 285
imp 5451 89
all 5452
imp 5453 89
imp 5454 302
imp 5455 89
imp 5449 5456
imp 5457 89
* 307 3016
s 5459
= 248 5460
imp 5461 89
all 5462
imp 5463 89
* 1 5460
+ 5465 112
= 3579 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
s 3386
+ 5474 1
= 5475 285
imp 5476 89
all 5477
imp 5478 89
imp 5479 331
= 334 4029
v n27
s 5482
= 169 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 390
all 5488
all 5489
v n25
s 5491
s 5492
* 5493 5
s 5494
= 395 5495
imp 5496 89
all 5497
imp 5498 89
* 1 5495
+ 5500 265
= 17 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5499 5506
imp 5507 89
imp 5508 89
imp 5490 5509
imp 5510 89
imp 5511 89
imp 350 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 505
imp 5521 89
imp 5522 89
imp 5481 5523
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
imp 5447 5537
imp 5538 89
imp 5480 5539
imp 5540 89
* 5 3378
s 5542
+ 5543 1
= 5544 376
imp 5545 89
all 5546
imp 5547 89
+ 381 5542
= 127 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 370 5556
imp 465 5557
all 5558
all 5559
imp 5560 485
imp 5561 89
imp 5562 89
imp 350 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 558
imp 5572 89
imp 5573 89
imp 5541 5574
imp 5575 89
imp 5576 89
imp 5473 5577
imp 5578 89
imp 5579 89
imp 5458 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 600
imp 5595 89
imp 5596 89
imp 284 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 269 5605
all 5606
imp 5607 89
imp 264 5608
imp 5609 89
imp 5610 89
imp 246 5611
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
= 286 3024
imp 5623 89
all 5624
imp 5625 89
= 293 3386
imp 5626 5627
+ 3024 1
= 5629 285
imp 5630 89
all 5631
imp 5632 89
imp 5633 302
imp 5634 89
imp 5628 5635
imp 5636 89
* 307 3579
s 5638
= 248 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 112
= 4304 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
+ 4037 1
= 5653 285
imp 5654 89
all 5655
imp 5656 89
imp 5657 331
= 334 3580
v n28
s 5660
= 169 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 390
all 5666
all 5667
s 5307
* 5669 5
s 5670
= 395 5671
imp 5672 89
all 5673
imp 5674 89
* 1 5671
+ 5676 265
= 17 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5675 5682
imp 5683 89
imp 5684 89
imp 5668 5685
imp 5686 89
imp 5687 89
imp 350 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 505
imp 5697 89
imp 5698 89
imp 5659 5699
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
imp 5658 5715
imp 5716 89
imp 5717 3467
imp 5718 89
imp 5719 89
imp 5652 5720
imp 5721 89
imp 5722 89
imp 5637 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 600
imp 5738 89
imp 5739 89
imp 284 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 269 5748
all 5749
imp 5750 89
imp 264 5751
imp 5752 89
imp 5753 89
imp 246 5754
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
all 5765
* 307 4304
s 5767
= 248 5768
imp 5769 89
all 5770
imp 5771 89
* 1 5768
+ 5773 112
= 5491 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5772 5779
imp 5780 89
imp 5781 3470
imp 5782 89
imp 5783 89
imp 3355 5784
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
imp 5798 600
imp 5799 89
imp 5800 89
imp 284 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 269 5809
all 5810
imp 5811 89
imp 264 5812
imp 5813 89
imp 5814 89
imp 246 5815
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
all 5826
all 5827
= 5306 3363
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 3361 5833
imp 5834 89
imp 5835 3470
imp 5836 89
imp 5837 89
imp 3355 5838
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
imp 5849 89
all 5850
imp 5851 89
imp 5852 600
imp 5853 89
imp 5854 89
imp 284 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 269 5863
all 5864
imp 5865 89
imp 264 5866
imp 5867 89
imp 5868 89
imp 246 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
all 5880
all 5881
all 5882
spec 3519 294 4510
spec 5883 333 5884
spec 5828 307 5885
spec 5766 265 5886
spec 5622 307 5887
* 1272 285
* 5889 112
+ 127 5890
= 265 5891
s 325
* 5893 5
s 5894
= 248 5895
imp 5896 89
all 5897
imp 5898 89
* 1 5895
+ 5900 112
= 17 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
= 7 433
imp 5909 89
all 5910
imp 5911 89
imp 4769 5577
imp 5913 89
imp 5914 89
imp 5458 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 600
imp 5930 89
imp 5931 89
imp 284 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5912 5940
all 5941
imp 5942 89
imp 5908 5943
imp 5944 89
imp 5945 89
imp 246 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
* 5 3016
s 5957
+ 5958 1
= 5959 376
imp 5960 89
all 5961
imp 5962 89
+ 381 5957
= 127 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
imp 370 5971
imp 465 5972
all 5973
all 5974
imp 5975 485
imp 5976 89
imp 5977 89
imp 350 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 558
imp 5987 89
imp 5988 89
imp 5717 5989
imp 5990 89
imp 5991 89
imp 5297 5992
imp 5993 89
imp 5994 89
imp 5637 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 600
imp 6010 89
imp 6011 89
imp 284 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 269 6020
all 6021
imp 6022 89
imp 264 6023
imp 6024 89
imp 6025 89
imp 246 6026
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
= 286 3588
imp 6038 89
all 6039
imp 6040 89
= 293 3024
imp 6041 6042
+ 3588 1
= 6044 285
imp 6045 89
all 6046
imp 6047 89
imp 6048 302
imp 6049 89
imp 6043 6050
imp 6051 89
+ 3589 1
= 6053 285
imp 6054 89
all 6055
imp 6056 89
imp 6057 331
= 334 4305
v n29
s 6060
= 169 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 390
all 6066
all 6067
s 5483
* 6069 5
s 6070
= 395 6071
imp 6072 89
all 6073
imp 6074 89
* 1 6071
+ 6076 265
= 17 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6075 6082
imp 6083 89
imp 6084 89
imp 6068 6085
imp 6086 89
imp 6087 89
imp 350 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 505
imp 6097 89
imp 6098 89
imp 6059 6099
imp 6100 89
imp 6101 89
all 6102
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
imp 6041 6113
imp 6114 89
imp 6058 6115
imp 6116 89
imp 6117 3467
imp 6118 89
imp 6119 89
imp 5473 6120
imp 6121 89
imp 6122 89
imp 6052 6123
imp 6124 89
imp 6125 89
all 6126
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
imp 6137 600
imp 6138 89
imp 6139 89
imp 284 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 269 6148
all 6149
imp 6150 89
imp 264 6151
imp 6152 89
imp 6153 89
imp 246 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
all 6165
imp 5652 3470
imp 6167 89
imp 6168 89
imp 3355 6169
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
imp 6180 89
all 6181
imp 6182 89
imp 6183 600
imp 6184 89
imp 6185 89
imp 284 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 269 6194
all 6195
imp 6196 89
imp 264 6197
imp 6198 89
imp 6199 89
imp 246 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
all 6211
all 6212
= 5491 3363
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 3361 6218
imp 6219 89
imp 6220 3470
imp 6221 89
imp 6222 89
imp 3355 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 600
imp 6238 89
imp 6239 89
imp 284 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 269 6248
all 6249
imp 6250 89
imp 264 6251
imp 6252 89
imp 6253 89
imp 246 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
all 6265
all 6266
all 6267
spec 3519 333 4510
spec 6268 762 6269
spec 6213 1272 6270
spec 6166 292 6271
spec 6037 1272 6272
* 763 461
* 6274 127
+ 265 6275
= 292 6276
+ 6276 1
= 1862 6278
* 846 762
* 6280 265
+ 292 6281
+ 6282 1
= 286 6283
= 285 6282
imp 6284 6285
= 2823 8
= 461 5
imp 6287 6288
all 6289
spec 40 292 4510
spec 6290 6276 6291
spec 6286 1 6292
+ 285 5
= 6294 1
* 6274 17
+ 1554 6296
+ 292 17
* 6280 112
+ 6298 6299
= 6300 1
* 6274 112
+ 1 6302
+ 265 6303
+ 6304 6296
* 6280 127
+ 5 6306
+ 292 6307
+ 6308 6299
= 6309 1
+ 112 17
* 6274 6311
+ 265 6312
+ 6313 1
* 6280 1
+ 292 6315
+ 6316 5
+ 6282 5
= 6317 6318
= 1 1263
= 1 265
refl 127
law 6322
subst 6321 127 6311 4510 6323
refl 6311
law 6325
subst 6320 6311 127 6324 6326
refl 6278
law 6328
subst 6319 127 6311 6327 6329
* 17 461
* 461 762
* 17 6332
* 112 461
* 112 6332
+ 6335 265
+ 6334 6336
+ 6333 6337
+ 6331 6338
+ 1 6339
* 6280 1263
+ 292 6341
+ 6342 5
= 1 6343
= 6343 1
+ 6339 1
* 112 762
* 762 333
* 112 6348
* 127 762
* 127 6348
+ 6351 292
+ 6350 6352
+ 6349 6353
+ 6347 6354
+ 6355 5
= 6356 1
+ 1 6338
+ 6331 6358
+ 6347 8
+ 6347 1
+ 5 6361
= 6360 6362
* 127 333
+ 6364 8
+ 6364 1
+ 5 6366
= 6365 6367
all 6368
spec 34 6331 4510
spec 6369 1 6370
spec 6363 6338 6371
+ 6338 1
+ 6331 6373
+ 6354 5
+ 6347 6375
= 6376 6361
= 6375 1
+ 1 6337
+ 6333 6379
+ 6349 8
+ 6349 1
+ 5 6382
= 6381 6383
* 333 294
* 127 6385
+ 6386 8
+ 6386 1
+ 5 6388
= 6387 6389
all 6390
spec 34 6333 4510
spec 6391 1 6392
spec 6384 6337 6393
+ 6337 1
+ 6333 6395
+ 6353 5
+ 6349 6397
= 6398 6382
= 6397 1
+ 1 6336
+ 6334 6401
+ 6350 8
+ 6350 1
+ 5 6404
= 6403 6405
* 265 333
+ 6407 8
+ 6407 1
+ 5 6409
= 6408 6410
all 6411
spec 34 6334 4510
spec 6412 1 6413
spec 6406 6336 6414
+ 6336 1
+ 6334 6416
+ 6352 5
+ 6350 6418
= 6419 6404
= 6418 1
+ 6335 4613
+ 6351 8
+ 6351 1
+ 5 6424
= 6423 6425
* 265 6385
+ 6427 8
+ 6427 1
+ 5 6429
= 6428 6430
all 6431
spec 34 6335 4510
spec 6432 1 6433
spec 6426 265 6434
+ 6335 4612
+ 292 5
+ 6351 6437
= 6438 6424
+ 1 292
= 1862 6440
spec 15 265 4510
spec 6441 1 6442
refl 6436
law 6444
subst 6439 4612 4613 6443 6445
+ 6352 1
+ 6351 1862
= 6447 6448
+ 6427 5
+ 6450 1
= 6451 6428
all 6452
spec 23 6335 4510
spec 6453 265 6454
spec 6449 1 6455
subst 6421 6436 6422 6446 6456
subst 6421 6422 6401 6435 6457
refl 6417
law 6459
subst 6420 6416 6401 6458 6460
+ 6353 1
+ 6350 6447
= 6462 6463
+ 6407 5
+ 6465 1
= 6466 6408
all 6467
spec 23 6334 4510
spec 6468 6336 6469
spec 6464 1 6470
subst 6400 6417 6402 6461 6471
subst 6400 6402 6379 6415 6472
refl 6396
law 6474
subst 6399 6395 6379 6473 6475
+ 6354 1
+ 6349 6462
= 6477 6478
+ 6386 5
+ 6480 1
= 6481 6387
all 6482
spec 23 6333 4510
spec 6483 6337 6484
spec 6479 1 6485
subst 6378 6396 6380 6476 6486
subst 6378 6380 6358 6394 6487
refl 6374
law 6489
subst 6377 6373 6358 6488 6490
+ 6355 1
+ 6347 6477
= 6492 6493
+ 6364 5
+ 6495 1
= 6496 6365
all 6497
spec 23 6331 4510
spec 6498 6338 6499
spec 6494 1 6500
subst 6357 6374 6359 6491 6501
subst 6357 6359 6340 6372 6502
= 6343 13
= 6342 1
+ 6334 6335
+ 6333 6506
+ 6331 6507
+ 265 6508
+ 6350 6351
+ 6349 6510
+ 6347 6511
+ 292 6512
= 6513 1
+ 265 6507
+ 6331 6515
+ 292 6511
+ 6347 6517
= 6518 6361
= 6517 1
+ 265 6506
+ 6333 6521
+ 292 6510
+ 6349 6523
= 6524 6382
= 6523 1
+ 265 6335
+ 6334 6527
+ 292 6351
+ 6350 6529
= 6530 6404
spec 6441 6335 6442
refl 6528
law 6533
subst 6531 6527 6336 6532 6534
+ 292 6404
+ 6350 1862
= 6536 6537
+ 285 8
+ 5 286
= 6539 6540
all 6541
spec 34 265 4510
spec 6542 6334 6543
spec 6538 6335 6544
subst 6526 6528 6337 6535 6545
refl 6522
law 6547
subst 6525 6521 6337 6546 6548
+ 292 6382
+ 6349 1862
= 6550 6551
spec 6542 6333 6543
spec 6552 6506 6553
subst 6520 6522 6338 6549 6554
refl 6516
law 6556
subst 6519 6515 6338 6555 6557
+ 292 6361
+ 6347 1862
= 6559 6560
spec 6542 6331 6543
spec 6561 6507 6562
subst 6514 6516 6339 6558 6563
= 6342 1862
= 6341 1
+ 461 6332
+ 17 112
* 6567 6568
+ 762 6348
+ 112 127
* 6570 6571
= 6572 1
+ 6331 6334
+ 6333 6335
+ 6574 6575
+ 6347 6350
+ 6349 6351
+ 6577 6578
= 6579 1
+ 6334 6575
+ 6331 6581
+ 6350 6578
+ 6347 6583
= 6584 6361
+ 6350 6382
+ 6349 6404
= 6586 6587
spec 6412 6333 6413
spec 6588 6335 6589
refl 6582
law 6591
subst 6585 6581 6507 6590 6592
+ 6577 1
+ 6347 6404
= 6594 6595
spec 6498 6334 6499
spec 6596 6575 6597
subst 6580 6582 6508 6593 6598
* 461 6568
* 6332 6568
+ 6600 6601
* 762 6571
* 6348 6571
+ 6603 6604
= 6605 1
+ 6574 6601
+ 6577 6604
= 6608 6594
= 6604 1
* 6332 17
* 6332 112
+ 6611 6612
* 6348 112
* 6348 127
+ 6614 6615
= 6616 1
+ 6333 6612
+ 6349 6615
= 6619 6382
= 6615 1
* 461 6347
* 762 6364
= 6623 1
* 6334 762
* 6350 1
* 762 1
* 127 6627
= 6626 6628
* 265 5
* 6630 1
* 265 59
= 6631 6632
all 6633
spec 86 112 4510
spec 6634 461 6635
spec 6629 762 6636
* 461 112
* 6638 762
* 762 127
* 6640 333
* 1 333
= 6641 6642
* 1 762
= 6627 6644
spec 66 461 4510
spec 6645 112 6646
refl 6639
law 6648
subst 6643 6638 6334 6647 6649
= 1 6641
* 6640 1
* 127 1
* 762 6653
= 6652 6654
* 333 5
* 6656 1
* 333 59
= 6657 6658
all 6659
spec 86 461 4510
spec 6660 112 6661
spec 6655 762 6662
subst 6651 6639 6622 6663 6649
subst 6624 6639 6625 6650 6664
subst 6624 6625 6335 6637 6665
* 762 112
* 461 6667
* 333 127
* 762 6669
= 6670 6627
* 333 1
= 6672 6642
spec 66 762 4510
spec 6673 112 6674
refl 6668
law 6676
subst 6671 6667 6347 6675 6677
* 6348 1
* 762 6672
= 6679 6680
spec 6660 762 6661
spec 6681 112 6682
subst 6621 6668 6622 6678 6683
subst 6621 6622 6335 6666 6684
refl 6618
law 6686
subst 6620 6612 6335 6685 6687
+ 1 6615
= 6616 6689
= 6614 1
* 17 762
* 461 6692
* 112 333
* 762 6694
= 6695 1
* 6331 762
* 6347 1
* 112 6627
= 6698 6699
* 127 5
* 6701 1
* 127 59
= 6702 6703
all 6704
spec 86 17 4510
spec 6705 461 6706
spec 6700 762 6707
* 461 17
* 6709 762
* 6667 333
= 6711 6642
spec 6645 17 6646
refl 6710
law 6714
subst 6712 6709 6331 6713 6715
= 1 6711
* 6667 1
* 762 1395
= 6718 6719
spec 6660 17 6661
spec 6720 762 6721
subst 6717 6710 6693 6722 6715
subst 6696 6710 6697 6716 6723
subst 6696 6697 6333 6708 6724
* 762 17
* 461 6726
* 333 112
* 762 6728
= 6729 6627
spec 6673 17 6674
refl 6727
law 6732
subst 6730 6726 6692 6731 6733
spec 6681 17 6682
subst 6691 6727 6693 6734 6735
subst 6691 6693 6333 6725 6736
refl 6613
law 6738
subst 6690 6611 6333 6737 6739
subst 6617 6618 6575 6688 6740
* 6348 113
+ 6614 6679
= 6742 6743
* 6385 8
* 6385 5
* 6385 1
+ 6746 6747
= 6745 6748
all 6749
spec 74 6332 4510
spec 6750 17 6751
spec 6744 112 6752
subst 6610 6613 6575 6741 6753
refl 6607
law 6755
subst 6609 6601 6575 6754 6756
+ 1 6604
= 6605 6758
= 6603 1
+ 6709 6638
+ 6667 6640
= 6762 1
+ 6331 6638
+ 6347 6640
= 6765 6361
refl 6764
law 6767
subst 6766 6638 6334 6647 6768
+ 1 6640
= 6762 6770
refl 6761
law 6772
subst 6771 6709 6331 6713 6773
subst 6763 6764 6574 6769 6774
* 762 113
+ 6667 6627
= 6776 6777
* 333 8
+ 6656 6672
= 6779 6780
all 6781
spec 74 461 4510
spec 6782 17 6783
spec 6778 112 6784
subst 6760 6761 6574 6775 6785
refl 6602
law 6787
subst 6759 6600 6574 6786 6788
subst 6606 6607 6576 6757 6789
* 6570 1
+ 6627 6679
= 6791 6792
+ 333 5
* 6794 1
+ 6672 59
= 6795 6796
all 6797
spec 80 461 4510
spec 6798 6332 6799
spec 6793 6568 6800
subst 6573 6602 6576 6790 6801
subst 6573 6576 6508 6599 6802
* 6567 6311
* 6570 1263
= 6805 6791
+ 1 127
= 128 6807
spec 15 112 4510
spec 6808 17 6809
refl 6804
law 6811
subst 6806 6311 6568 6810 6812
* 1 1263
= 6341 6814
= 6280 1
+ 51 762
* 6817 461
+ 51 333
* 6819 762
= 6820 1
* 51 461
* 762 461
+ 6822 6823
* 51 762
* 333 762
+ 6825 6826
= 6827 1
+ 461 6823
+ 762 6826
= 6830 3157
spec 6673 461 6674
refl 6829
law 6833
subst 6831 6823 6332 6832 6834
+ 1 6826
= 6827 6836
spec 56 461 4510
refl 6824
law 6839
subst 6837 6822 461 6838 6840
subst 6828 6829 6567 6835 6841
* 6819 1
+ 55 6672
= 6843 6844
spec 4603 762 4604
spec 6845 461 6846
subst 6821 6824 6567 6842 6847
= 6280 6644
= 846 1
+ 762 51
+ 333 1
+ 1 333
= 6852 6853
spec 15 762 4510
spec 6854 51 6855
+ 333 51
= 1 6857
= 6857 1
+ 762 0
s 6860
+ 333 0
s 6862
= 6863 193
add0 762
law 6865
refl 6861
law 6867
subst 6864 6860 762 6866 6868
addS 762 0
law 6870
subst 6859 6861 763 6869 6871
refl 6851
law 6873
subst 6858 6851 763 6872 6874
subst 6850 6851 6817 6856 6875
refl 6274
law 6877
subst 6849 763 6817 6876 6878
subst 6816 6818 6567 6848 6879
refl 6312
law 6881
subst 6815 6274 6567 6880 6882
subst 6566 6804 6569 6813 6883
subst 6566 6569 6508 6803 6884
refl 6313
law 6886
subst 6565 6312 6508 6885 6887
subst 6505 6509 6339 6564 6888
refl 6314
law 6890
subst 6504 6313 6339 6889 6891
subst 6345 6346 6340 6503 6892
subst 6344 6314 6340 6893 6891
+ 6331 6333
+ 6379 6895
+ 5 6353
+ 6347 6349
+ 6897 6898
= 6899 1
+ 6337 6895
+ 1 6901
+ 6353 6898
+ 5 6903
= 6904 8
= 6903 1
+ 6333 6336
+ 6331 6907
+ 6334 6908
+ 6349 6352
+ 6347 6910
+ 6350 6911
= 6912 1
+ 6334 6907
+ 6331 6914
+ 6350 6910
+ 6347 6916
= 6917 6361
spec 6588 6336 6589
refl 6915
law 6920
subst 6918 6914 6338 6919 6921
+ 6350 6361
= 6923 6595
spec 6412 6331 6413
spec 6924 6907 6925
subst 6913 6915 6339 6922 6926
+ 6336 6895
+ 6334 6928
+ 6352 6898
+ 6350 6930
= 6931 6404
= 6930 1
+ 6333 265
+ 6331 6934
+ 6335 6935
+ 6349 292
+ 6347 6937
+ 6351 6938
= 6939 1
+ 6335 6934
+ 6331 6941
+ 6351 6937
+ 6347 6943
= 6944 6361
+ 6351 6382
+ 6349 6424
= 6946 6947
spec 6432 6333 6433
spec 6948 265 6949
refl 6942
law 6951
subst 6945 6941 6907 6950 6952
+ 6351 6361
+ 6347 6424
= 6954 6955
spec 6432 6331 6433
spec 6956 6934 6957
subst 6940 6942 6908 6953 6958
+ 265 6895
+ 6335 6960
+ 292 6898
+ 6351 6962
= 6963 6424
= 6962 1
+ 265 6333
+ 6331 6966
+ 292 6349
+ 6347 6968
= 6969 6361
spec 6441 6333 6442
refl 6967
law 6972
subst 6970 6966 6934 6971 6973
spec 6561 6333 6562
subst 6965 6967 6935 6974 6975
refl 6961
law 6977
subst 6964 6960 6935 6976 6978
spec 6449 6895 6455
subst 6933 6961 6936 6979 6980
subst 6933 6936 6908 6959 6981
refl 6929
law 6983
subst 6932 6928 6908 6982 6984
spec 6464 6895 6470
subst 6906 6929 6909 6985 6986
subst 6906 6909 6339 6927 6987
refl 6902
law 6989
subst 6905 6901 6339 6988 6990
+ 6897 1
+ 5 6462
= 6992 6993
spec 23 1 4510
spec 22 6337 6995
spec 6994 6895 6996
subst 6900 6902 6340 6991 6997
+ 6379 6296
+ 6897 6299
= 7000 6992
= 6299 1
* 6567 17
* 6570 112
= 7004 1
+ 6709 6611
+ 6667 6614
= 7007 1
+ 6331 6611
+ 6347 6614
= 7010 6361
refl 7009
law 7012
subst 7011 6611 6333 6737 7013
+ 1 6614
= 7007 7015
refl 7006
law 7017
subst 7016 6709 6331 6713 7018
subst 7008 7009 6895 7014 7019
spec 6793 17 6800
subst 7005 7006 6895 7020 7021
* 1 112
= 6299 7023
refl 6296
law 7025
subst 7024 6274 6567 6880 7026
subst 7002 7003 6895 7022 7027
refl 6999
law 7029
subst 7001 6296 6895 7028 7030
+ 1 6299
= 6309 7032
= 6308 1
+ 1 6506
+ 265 7035
+ 5 6510
+ 292 7037
= 7038 1
+ 1 6521
+ 5 6523
= 7041 8
refl 7040
law 7043
subst 7042 6521 6337 6546 7044
+ 292 8
+ 5 1862
= 7046 7047
spec 6542 1 6543
spec 7048 6506 7049
subst 7039 7040 6379 7045 7050
= 6308 1862
= 6307 8
= 6306 1
* 6567 112
* 6570 127
= 7056 1
+ 6638 6612
+ 6640 6615
= 7059 1
+ 6334 6612
+ 6350 6615
= 7062 6404
refl 7061
law 7064
subst 7063 6612 6335 6685 7065
= 7059 6689
refl 7058
law 7068
subst 7067 6638 6334 6647 7069
subst 7060 7061 6506 7066 7070
spec 6793 112 6800
subst 7057 7058 6506 7071 7072
= 6306 4608
refl 6302
law 7075
subst 7074 6274 6567 6880 7076
subst 7054 7055 6506 7073 7077
refl 6303
law 7079
subst 7053 6302 6506 7078 7080
refl 6304
law 7082
subst 7052 6303 7035 7081 7083
subst 7034 7036 6379 7051 7084
refl 6305
law 7086
subst 7033 6304 6379 7085 7087
subst 6310 6999 6896 7031 7088
subst 6310 6896 6340 6998 7089
subst 6310 6340 6314 6894 7090
subst 6310 6314 6278 6330 7091
+ 1862 6299
= 7093 6309
+ 469 1
= 7095 848
imp 7096 89
all 7097
imp 7098 89
+ 853 292
= 17 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7099 7105
imp 7106 89
= 7 294
imp 7108 89
all 7109
imp 7110 89
imp 7111 5198
all 7112
imp 7113 89
imp 7107 7114
imp 7115 89
imp 7116 89
imp 246 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
= 432 5895
imp 7126 89
all 7127
imp 7128 89
+ 5900 127
= 17 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
imp 5912 5605
all 7138
imp 7139 89
imp 7137 7140
imp 7141 89
imp 7142 89
imp 246 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
s 433
* 7152 5
s 7153
= 395 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 265
= 17 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
= 7 2862
imp 7168 89
all 7169
imp 7170 89
imp 5652 5992
imp 7172 89
imp 7173 89
imp 5637 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 600
imp 7189 89
imp 7190 89
imp 284 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7171 7199
all 7200
imp 7201 89
imp 7167 7202
imp 7203 89
imp 7204 89
imp 246 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
= 432 7154
imp 7214 89
all 7215
imp 7216 89
+ 7159 127
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7217 7223
imp 7224 89
imp 7171 6020
all 7226
imp 7227 89
imp 7225 7228
imp 7229 89
imp 7230 89
imp 246 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
= 7 287
imp 7240 89
all 7241
imp 7242 89
imp 355 758
all 7244
all 7245
= 248 399
imp 7247 89
all 7248
imp 7249 89
+ 404 112
= 17 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7250 7256
imp 7257 89
imp 7258 89
imp 7246 7259
imp 7260 89
imp 7261 89
imp 350 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 600
imp 7271 89
imp 7272 89
imp 284 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7243 7281
all 7282
imp 7283 89
imp 5122 7284
imp 7285 89
imp 7286 89
imp 246 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
+ 5 6315
= 17 7296
imp 7295 7297
imp 7239 7298
imp 7213 7299
* 4021 5
s 7301
= 7095 7302
imp 7303 89
all 7304
imp 7305 89
* 1 7302
+ 7307 292
= 17 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7306 7313
imp 7314 89
= 7 3195
imp 7316 89
all 7317
imp 7318 89
* 5 3579
s 7320
+ 7321 1
= 7322 376
imp 7323 89
all 7324
imp 7325 89
+ 381 7320
= 127 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 370 7334
imp 465 7335
all 7336
all 7337
imp 7338 485
imp 7339 89
imp 7340 89
imp 350 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 558
imp 7350 89
imp 7351 89
imp 6117 7352
imp 7353 89
imp 7354 89
imp 5781 7355
imp 7356 89
imp 7357 89
imp 6052 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 600
imp 7373 89
imp 7374 89
imp 284 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7319 7383
all 7384
imp 7385 89
imp 7315 7386
imp 7387 89
imp 7388 89
imp 246 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
= 432 7302
imp 7398 89
all 7399
imp 7400 89
+ 7307 127
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
imp 5473 7355
imp 7410 89
imp 7411 89
imp 6052 7412
imp 7413 89
imp 7414 89
all 7415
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
imp 7426 600
imp 7427 89
imp 7428 89
imp 284 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7319 7437
all 7438
imp 7439 89
imp 7409 7440
imp 7441 89
imp 7442 89
imp 246 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
= 7 308
imp 7452 89
all 7453
imp 7454 89
imp 3382 758
all 7456
all 7457
= 248 3388
imp 7459 89
all 7460
imp 7461 89
+ 3393 112
= 17 7463
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 7462 7468
imp 7469 89
imp 7470 89
imp 7458 7471
imp 7472 89
imp 7473 89
imp 350 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 600
imp 7483 89
imp 7484 89
imp 284 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7455 7493
all 7494
imp 7495 89
imp 936 7496
imp 7497 89
imp 7498 89
imp 246 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
* 1076 333
* 7508 1
+ 5 7509
= 112 7510
imp 7507 7511
imp 7451 7512
imp 7397 7513
all 7514
* 3571 5
s 7516
= 395 7517
imp 7518 89
all 7519
imp 7520 89
* 1 7517
+ 7522 265
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7521 7528
imp 7529 89
= 7 4280
imp 7531 89
all 7532
imp 7533 89
= 286 4029
imp 7535 89
all 7536
imp 7537 89
= 293 3588
imp 7538 7539
+ 4029 1
= 7541 285
imp 7542 89
all 7543
imp 7544 89
imp 7545 302
imp 7546 89
imp 7540 7547
imp 7548 89
* 307 5491
s 7550
= 248 7551
imp 7552 89
all 7553
imp 7554 89
* 1 7551
+ 7556 112
= 5306 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7555 7562
imp 7563 89
+ 4313 1
= 7565 285
imp 7566 89
all 7567
imp 7568 89
imp 7569 331
= 334 5492
v n30
s 7572
= 169 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 390
all 7578
all 7579
s 5661
* 7581 5
s 7582
= 395 7583
imp 7584 89
all 7585
imp 7586 89
* 1 7583
+ 7588 265
= 17 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7587 7594
imp 7595 89
imp 7596 89
imp 7580 7597
imp 7598 89
imp 7599 89
imp 350 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 505
imp 7609 89
imp 7610 89
imp 7571 7611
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
imp 7622 89
all 7623
imp 7624 89
imp 7538 7625
imp 7626 89
imp 7570 7627
imp 7628 89
* 5 4304
s 7630
+ 7631 1
= 7632 376
imp 7633 89
all 7634
imp 7635 89
+ 381 7630
= 127 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7636 7642
imp 7643 89
imp 370 7644
imp 465 7645
all 7646
all 7647
imp 7648 485
imp 7649 89
imp 7650 89
imp 350 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 558
imp 7660 89
imp 7661 89
imp 7629 7662
imp 7663 89
imp 7664 89
imp 7564 7665
imp 7666 89
imp 7667 89
imp 7549 7668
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
imp 7679 89
all 7680
imp 7681 89
imp 7682 600
imp 7683 89
imp 7684 89
imp 284 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7534 7693
all 7694
imp 7695 89
imp 7530 7696
imp 7697 89
imp 7698 89
imp 246 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
= 432 7517
imp 7708 89
all 7709
imp 7710 89
+ 7522 127
= 17 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7711 7717
imp 7718 89
imp 5652 7665
imp 7720 89
imp 7721 89
imp 7549 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 600
imp 7737 89
imp 7738 89
imp 284 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7534 7747
all 7748
imp 7749 89
imp 7719 7750
imp 7751 89
imp 7752 89
imp 246 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
= 7 315
imp 7762 89
all 7763
imp 7764 89
imp 3020 758
all 7766
all 7767
= 248 3026
imp 7769 89
all 7770
imp 7771 89
+ 3031 112
= 17 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7772 7778
imp 7779 89
imp 7780 89
imp 7768 7781
imp 7782 89
imp 7783 89
imp 350 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 600
imp 7793 89
imp 7794 89
imp 284 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7765 7803
all 7804
imp 7805 89
imp 3766 7806
imp 7807 89
imp 7808 89
imp 246 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
* 325 294
* 7818 1
+ 5 7819
= 17 7820
imp 7817 7821
imp 7761 7822
imp 7707 7823
all 7824
all 7825
spec 7826 5 4510
spec 7515 1 7827
spec 7300 112 7828
mp 7151 7829 4510
mp 5954 7830 4510
mp 7125 7831 4510
subst 4213 5 6303 7832 4521
subst 7094 6303 5 7833 7087
subst 6301 6305 6278 7092 7834
imp 918 3259
all 7836
all 7837
= 395 923
imp 7839 89
all 7840
imp 7841 89
+ 928 265
= 17 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7842 7848
imp 7849 89
imp 7850 89
imp 7838 7851
imp 7852 89
imp 7853 89
imp 350 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
= 2847 5895
imp 7863 89
all 7864
imp 7865 89
+ 5900 461
= 17 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7866 7872
imp 7873 89
* 5 3588
s 7875
+ 7876 1
= 7877 376
imp 7878 89
all 7879
imp 7880 89
+ 381 7875
= 127 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
imp 370 7889
imp 465 7890
all 7891
all 7892
imp 7893 485
imp 7894 89
imp 7895 89
imp 350 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 558
imp 7905 89
imp 7906 89
imp 5541 7907
imp 7908 89
imp 7909 89
imp 4769 7910
imp 7911 89
imp 7912 89
imp 5458 7913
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
imp 7924 89
all 7925
imp 7926 89
imp 7927 600
imp 7928 89
imp 7929 89
imp 284 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 5912 7938
all 7939
imp 7940 89
imp 7874 7941
imp 7942 89
imp 7943 89
imp 246 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
= 3181 5895
imp 7953 89
all 7954
imp 7955 89
+ 5900 762
= 17 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7956 7962
imp 7963 89
imp 5473 7910
imp 7965 89
imp 7966 89
imp 5458 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 600
imp 7982 89
imp 7983 89
imp 284 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 5912 7992
all 7993
imp 7994 89
imp 7964 7995
imp 7996 89
imp 7997 89
imp 246 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
+ 846 1
= 8007 7154
imp 8008 89
all 8009
imp 8010 89
+ 7159 333
= 17 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 8011 8017
imp 8018 89
* 5 4029
s 8020
+ 8021 1
= 8022 376
imp 8023 89
all 8024
imp 8025 89
+ 381 8020
= 127 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 8026 8032
imp 8033 89
imp 370 8034
imp 465 8035
all 8036
all 8037
imp 8038 485
imp 8039 89
imp 8040 89
imp 350 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 558
imp 8050 89
imp 8051 89
imp 5717 8052
imp 8053 89
imp 8054 89
imp 5652 8055
imp 8056 89
imp 8057 89
imp 5637 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 600
imp 8073 89
imp 8074 89
imp 284 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 7171 8083
all 8084
imp 8085 89
imp 8019 8086
imp 8087 89
imp 8088 89
imp 246 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
= 3181 7154
imp 8098 89
all 8099
imp 8100 89
+ 7159 762
= 17 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8101 8107
imp 8108 89
imp 5297 8055
imp 8110 89
imp 8111 89
imp 5637 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 600
imp 8127 89
imp 8128 89
imp 284 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 7171 8137
all 8138
imp 8139 89
imp 8109 8140
imp 8141 89
imp 8142 89
imp 246 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
* 5 308
s 8152
+ 8153 1
= 8154 376
imp 8155 89
all 8156
imp 8157 89
+ 381 8152
= 127 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8158 8164
imp 8165 89
imp 370 8166
imp 428 8167
all 8168
all 8169
imp 8170 3767
imp 8171 89
imp 8172 89
imp 350 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
+ 6298 6315
= 6294 8182
imp 8181 8183
imp 8151 8184
imp 8097 8185
imp 7239 8186
imp 7213 8187
= 395 7302
imp 8189 89
all 8190
imp 8191 89
+ 7307 265
= 17 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8192 8198
imp 8199 89
imp 8200 7440
imp 8201 89
imp 8202 89
imp 246 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
= 1077 7302
imp 8212 89
all 8213
imp 8214 89
+ 7307 294
= 17 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8215 8221
imp 8222 89
* 5 3580
s 8224
+ 8225 1
= 8226 376
imp 8227 89
all 8228
imp 8229 89
+ 381 8224
= 127 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8230 8236
imp 8237 89
imp 370 8238
imp 465 8239
all 8240
all 8241
imp 8242 485
imp 8243 89
imp 8244 89
imp 350 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 558
imp 8254 89
imp 8255 89
imp 6117 8256
imp 8257 89
imp 8258 89
imp 5781 8259
imp 8260 89
imp 8261 89
imp 6052 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 600
imp 8277 89
imp 8278 89
imp 284 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 7319 8287
all 8288
imp 8289 89
imp 8223 8290
imp 8291 89
imp 8292 89
imp 246 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 5473 8259
imp 8302 89
imp 8303 89
imp 6052 8304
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
imp 8318 600
imp 8319 89
imp 8320 89
imp 284 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 7319 8329
all 8330
imp 8331 89
imp 7409 8332
imp 8333 89
imp 8334 89
imp 246 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 2858 1157
all 8344
all 8345
imp 8346 5008
imp 8347 89
imp 8348 89
imp 350 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
+ 461 17
+ 5 112
+ 8359 7509
= 8358 8360
imp 8357 8361
imp 8343 8362
imp 8301 8363
imp 8211 8364
imp 7397 8365
all 8366
= 1855 7517
imp 8368 89
all 8369
imp 8370 89
+ 7522 285
= 17 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8371 8377
imp 8378 89
imp 8379 7696
imp 8380 89
imp 8381 89
imp 246 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
= 7095 7517
imp 8391 89
all 8392
imp 8393 89
+ 7522 292
= 17 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8402 7750
imp 8403 89
imp 8404 89
imp 246 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
* 5 4305
s 8414
+ 8415 1
= 8416 376
imp 8417 89
all 8418
imp 8419 89
+ 381 8414
= 127 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 8420 8426
imp 8427 89
imp 370 8428
imp 465 8429
all 8430
all 8431
imp 8432 485
imp 8433 89
imp 8434 89
imp 350 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 558
imp 8444 89
imp 8445 89
imp 7629 8446
imp 8447 89
imp 8448 89
imp 7564 8449
imp 8450 89
imp 8451 89
imp 7549 8452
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
imp 8463 89
all 8464
imp 8465 89
imp 8466 600
imp 8467 89
imp 8468 89
imp 284 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 7534 8477
all 8478
imp 8479 89
imp 7530 8480
imp 8481 89
imp 8482 89
imp 246 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 5652 8449
imp 8492 89
imp 8493 89
imp 7549 8494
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
imp 8505 89
all 8506
imp 8507 89
imp 8508 600
imp 8509 89
imp 8510 89
imp 284 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 7534 8519
all 8520
imp 8521 89
imp 7719 8522
imp 8523 89
imp 8524 89
imp 246 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
* 5 335
s 8534
+ 8535 1
= 8536 376
imp 8537 89
all 8538
imp 8539 89
+ 381 8534
= 127 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8540 8546
imp 8547 89
imp 370 8548
imp 3191 8549
all 8550
all 8551
imp 8552 4904
imp 8553 89
imp 8554 89
imp 350 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
+ 5 127
+ 8564 7819
= 6568 8565
imp 8563 8566
imp 8533 8567
imp 8491 8568
imp 8413 8569
imp 8390 8570
all 8571
all 8572
* 4296 5
s 8574
= 2847 8575
imp 8576 89
all 8577
imp 8578 89
* 1 8575
+ 8580 461
= 17 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8579 8586
imp 8587 89
= 7 1093
imp 8589 89
all 8590
imp 8591 89
= 286 3580
imp 8593 89
all 8594
imp 8595 89
= 293 4029
imp 8596 8597
+ 3580 1
= 8599 285
imp 8600 89
all 8601
imp 8602 89
imp 8603 302
imp 8604 89
imp 8598 8605
imp 8606 89
* 307 5306
s 8608
= 248 8609
imp 8610 89
all 8611
imp 8612 89
* 1 8609
+ 8614 112
= 5482 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
s 3580
+ 8623 1
= 8624 285
imp 8625 89
all 8626
imp 8627 89
imp 8628 331
= 334 5307
v n31
s 8631
= 169 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 390
all 8637
all 8638
s 6061
* 8640 5
s 8641
= 395 8642
imp 8643 89
all 8644
imp 8645 89
* 1 8642
+ 8647 265
= 17 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8646 8653
imp 8654 89
imp 8655 89
imp 8639 8656
imp 8657 89
imp 8658 89
imp 350 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 505
imp 8668 89
imp 8669 89
imp 8630 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8596 8684
imp 8685 89
imp 8629 8686
imp 8687 89
* 5 5491
s 8689
+ 8690 1
= 8691 376
imp 8692 89
all 8693
imp 8694 89
+ 381 8689
= 127 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 8695 8701
imp 8702 89
imp 370 8703
imp 465 8704
all 8705
all 8706
imp 8707 485
imp 8708 89
imp 8709 89
imp 350 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 8718 558
imp 8719 89
imp 8720 89
imp 8688 8721
imp 8722 89
imp 8723 89
imp 8622 8724
imp 8725 89
imp 8726 89
imp 8607 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 600
imp 8742 89
imp 8743 89
imp 284 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8592 8752
all 8753
imp 8754 89
imp 8588 8755
imp 8756 89
imp 8757 89
imp 246 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
= 7095 8575
imp 8767 89
all 8768
imp 8769 89
+ 8580 292
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8770 8776
imp 8777 89
imp 5781 8724
imp 8779 89
imp 8780 89
imp 8607 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 600
imp 8796 89
imp 8797 89
imp 284 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8592 8806
all 8807
imp 8808 89
imp 8778 8809
imp 8810 89
imp 8811 89
imp 246 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
= 395 8575
imp 8821 89
all 8822
imp 8823 89
+ 8580 265
= 17 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8824 8830
imp 8831 89
* 5 5492
s 8833
+ 8834 1
= 8835 376
imp 8836 89
all 8837
imp 8838 89
+ 381 8833
= 127 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8839 8845
imp 8846 89
imp 370 8847
imp 465 8848
all 8849
all 8850
imp 8851 485
imp 8852 89
imp 8853 89
imp 350 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 558
imp 8863 89
imp 8864 89
imp 8688 8865
imp 8866 89
imp 8867 89
imp 8622 8868
imp 8869 89
imp 8870 89
imp 8607 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 600
imp 8886 89
imp 8887 89
imp 284 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8592 8896
all 8897
imp 8898 89
imp 8832 8899
imp 8900 89
imp 8901 89
imp 246 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
= 432 8575
imp 8911 89
all 8912
imp 8913 89
+ 8580 127
= 17 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8914 8920
imp 8921 89
imp 5781 8868
imp 8923 89
imp 8924 89
imp 8607 8925
imp 8926 89
imp 8927 89
all 8928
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
imp 8939 600
imp 8940 89
imp 8941 89
imp 284 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8592 8950
all 8951
imp 8952 89
imp 8922 8953
imp 8954 89
imp 8955 89
imp 246 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 5052 3450
all 8965
all 8966
imp 8967 5071
imp 8968 89
imp 8969 89
imp 350 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
+ 5 265
* 433 287
* 8980 1
+ 8979 8981
= 6568 8982
imp 8978 8983
imp 8964 8984
imp 8910 8985
imp 8820 8986
imp 8766 8987
all 8988
all 8989
all 8990
s 1093
* 8992 5
s 8993
= 1855 8994
imp 8995 89
all 8996
imp 8997 89
* 1 8994
+ 8999 285
= 17 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8998 9005
imp 9006 89
= 7 397
imp 9008 89
all 9009
imp 9010 89
= 286 4305
imp 9012 89
all 9013
imp 9014 89
= 293 3580
imp 9015 9016
+ 4305 1
= 9018 285
imp 9019 89
all 9020
imp 9021 89
imp 9022 302
imp 9023 89
imp 9017 9024
imp 9025 89
* 307 5482
s 9027
= 248 9028
imp 9029 89
all 9030
imp 9031 89
* 1 9028
+ 9033 112
= 5660 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9032 9039
imp 9040 89
+ 5315 1
= 9042 285
imp 9043 89
all 9044
imp 9045 89
imp 9046 331
= 334 5483
v n32
s 9049
= 169 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 390
all 9055
all 9056
s 7573
* 9058 5
s 9059
= 395 9060
imp 9061 89
all 9062
imp 9063 89
* 1 9060
+ 9065 265
= 17 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9064 9071
imp 9072 89
imp 9073 89
imp 9057 9074
imp 9075 89
imp 9076 89
imp 350 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 505
imp 9086 89
imp 9087 89
imp 9048 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9015 9102
imp 9103 89
imp 9047 9104
imp 9105 89
* 5 5306
s 9107
+ 9108 1
= 9109 376
imp 9110 89
all 9111
imp 9112 89
+ 381 9107
= 127 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9113 9119
imp 9120 89
imp 370 9121
imp 465 9122
all 9123
all 9124
imp 9125 485
imp 9126 89
imp 9127 89
imp 350 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 558
imp 9137 89
imp 9138 89
imp 9106 9139
imp 9140 89
imp 9141 89
imp 9041 9142
imp 9143 89
imp 9144 89
imp 9026 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 600
imp 9160 89
imp 9161 89
imp 284 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9011 9170
all 9171
imp 9172 89
imp 9007 9173
imp 9174 89
imp 9175 89
imp 246 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
= 7095 8994
imp 9185 89
all 9186
imp 9187 89
+ 8999 292
= 17 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9188 9194
imp 9195 89
imp 7564 9142
imp 9197 89
imp 9198 89
imp 9026 9199
imp 9200 89
imp 9201 89
all 9202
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
imp 9213 600
imp 9214 89
imp 9215 89
imp 284 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9011 9224
all 9225
imp 9226 89
imp 9196 9227
imp 9228 89
imp 9229 89
imp 246 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
= 395 8994
imp 9239 89
all 9240
imp 9241 89
+ 8999 265
= 17 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9242 9248
imp 9249 89
* 5 5307
s 9251
+ 9252 1
= 9253 376
imp 9254 89
all 9255
imp 9256 89
+ 381 9251
= 127 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9257 9263
imp 9264 89
imp 370 9265
imp 465 9266
all 9267
all 9268
imp 9269 485
imp 9270 89
imp 9271 89
imp 350 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 558
imp 9281 89
imp 9282 89
imp 9106 9283
imp 9284 89
imp 9285 89
imp 9041 9286
imp 9287 89
imp 9288 89
imp 9026 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 600
imp 9304 89
imp 9305 89
imp 284 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9011 9314
all 9315
imp 9316 89
imp 9250 9317
imp 9318 89
imp 9319 89
imp 246 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
= 432 8994
imp 9329 89
all 9330
imp 9331 89
+ 8999 127
= 17 9333
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9332 9338
imp 9339 89
imp 7564 9286
imp 9341 89
imp 9342 89
imp 9026 9343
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
imp 9357 600
imp 9358 89
imp 9359 89
imp 284 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9011 9368
all 9369
imp 9370 89
imp 9340 9371
imp 9372 89
imp 9373 89
imp 246 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 1088 3088
all 9383
all 9384
imp 9385 5176
imp 9386 89
imp 9387 89
imp 350 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
* 2862 308
* 9397 1
+ 8564 9398
= 6568 9399
imp 9396 9400
imp 9382 9401
imp 9328 9402
imp 9238 9403
imp 9184 9404
all 9405
all 9406
all 9407
all 9408
* 5298 5
s 9410
= 1855 9411
imp 9412 89
all 9413
imp 9414 89
* 1 9411
+ 9416 285
= 17 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9415 9422
imp 9423 89
= 7 3386
imp 9425 89
all 9426
imp 9427 89
= 286 5492
imp 9429 89
all 9430
imp 9431 89
= 293 4305
imp 9432 9433
+ 5492 1
= 9435 285
imp 9436 89
all 9437
imp 9438 89
imp 9439 302
imp 9440 89
imp 9434 9441
imp 9442 89
* 307 5660
s 9444
= 248 9445
imp 9446 89
all 9447
imp 9448 89
* 1 9445
+ 9450 112
= 6060 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9449 9456
imp 9457 89
+ 5493 1
= 9459 285
imp 9460 89
all 9461
imp 9462 89
imp 9463 331
= 334 5661
v n33
s 9466
= 169 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 390
all 9472
all 9473
s 8632
* 9475 5
s 9476
= 395 9477
imp 9478 89
all 9479
imp 9480 89
* 1 9477
+ 9482 265
= 17 9483
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9481 9488
imp 9489 89
imp 9490 89
imp 9474 9491
imp 9492 89
imp 9493 89
imp 350 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 505
imp 9503 89
imp 9504 89
imp 9465 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9432 9519
imp 9520 89
imp 9464 9521
imp 9522 89
* 5 1084
s 9524
+ 9525 1
= 9526 376
imp 9527 89
all 9528
imp 9529 89
+ 381 9524
= 127 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9530 9536
imp 9537 89
imp 370 9538
imp 465 9539
all 9540
all 9541
imp 9542 485
imp 9543 89
imp 9544 89
imp 350 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 558
imp 9554 89
imp 9555 89
imp 9523 9556
imp 9557 89
imp 9558 89
imp 9458 9559
imp 9560 89
imp 9561 89
imp 9443 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9576 600
imp 9577 89
imp 9578 89
imp 284 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9428 9587
all 9588
imp 9589 89
imp 9424 9590
imp 9591 89
imp 9592 89
imp 246 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
= 7095 9411
imp 9602 89
all 9603
imp 9604 89
+ 9416 292
= 17 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9605 9611
imp 9612 89
imp 8622 9559
imp 9614 89
imp 9615 89
imp 9443 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 600
imp 9631 89
imp 9632 89
imp 284 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9428 9641
all 9642
imp 9643 89
imp 9613 9644
imp 9645 89
imp 9646 89
imp 246 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
= 395 9411
imp 9656 89
all 9657
imp 9658 89
+ 9416 265
= 17 9660
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
imp 9659 9665
imp 9666 89
* 5 3386
s 9668
+ 9669 1
= 9670 376
imp 9671 89
all 9672
imp 9673 89
+ 381 9668
= 127 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9674 9680
imp 9681 89
imp 370 9682
imp 465 9683
all 9684
all 9685
imp 9686 485
imp 9687 89
imp 9688 89
imp 350 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 558
imp 9698 89
imp 9699 89
imp 9523 9700
imp 9701 89
imp 9702 89
imp 9458 9703
imp 9704 89
imp 9705 89
imp 9443 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 600
imp 9721 89
imp 9722 89
imp 284 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9428 9731
all 9732
imp 9733 89
imp 9667 9734
imp 9735 89
imp 9736 89
imp 246 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
= 432 9411
imp 9746 89
all 9747
imp 9748 89
+ 9416 127
= 17 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9749 9755
imp 9756 89
imp 8622 9703
imp 9758 89
imp 9759 89
imp 9443 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 600
imp 9775 89
imp 9776 89
imp 284 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9428 9785
all 9786
imp 9787 89
imp 9757 9788
imp 9789 89
imp 9790 89
imp 246 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 355 4956
all 9800
all 9801
imp 9802 7259
imp 9803 89
imp 9804 89
imp 350 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
* 3195 315
* 9814 1
+ 8564 9815
= 6568 9816
imp 9813 9817
imp 9799 9818
imp 9745 9819
imp 9655 9820
imp 9601 9821
all 9822
all 9823
all 9824
all 9825
all 9826
spec 9827 285 4510
spec 9409 5 9828
spec 8991 1 9829
spec 8573 292 9830
spec 8367 265 9831
spec 8188 17 9832
mp 7151 9833 4510
mp 5954 9834 4510
mp 8006 9835 4510
mp 7952 9836 4510
mp 7862 9837 4510
subst 6295 6297 6278 7835 9838
mp 6279 6293 9839
mp 6277 4510 9840
intro 9841
gen 9842
mp 5956 6273 9843
intro 9844
dne 9845
mp 5892 4510 9846
intro 9847
gen 9848
mp 5443 5888 9849
intro 9850
dne 9851
intro 9852
mp 1024 4510 4510
intro 9854
intro 9855
mp 4971 4510 9856
intro 9857
dne 9858
mp 1024 9853 9859
intro 9860
mp 4970 4510 4510
intro 9862
intro 9863
mp 4971 4510 9864
intro 9865
dne 9866
mp 4970 9861 9867
intro 9868
mp 4972 4510 4510
intro 9870
intro 9871
mp 4974 4510 9872
intro 9873
dne 9874
mp 4972 9869 9875
intro 9876
mp 4940 4510 4510
intro 9878
intro 9879
mp 4974 4510 9880
intro 9881
dne 9882
mp 4940 9877 9883
intro 9884
mp 4975 9885 4510
mp 5251 4510 9886
intro 9887
gen 9888
mp 4977 4510 9889
intro 9890
dne 9891
mp 5247 4510 9892
intro 9893
gen 9894
mp 4980 5243 9895
intro 9896
dne 9897
intro 9898
intro 9899
intro 9900
gen 9901
gen 9902
gen 9903
intro 9904
gen 9905
mp 3975 4884 9906
intro 9907
gen 9908
gen 9909
gen 9910
gen 9911
gen 9912
gen 9913
intro 9914
intro 9915
imp 838 3498
all 9917
imp 9918 89
imp 834 9919
imp 9920 89
imp 9921 89
imp 246 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 3515 9933
all 9934
imp 465 8549
all 9936
all 9937
imp 9938 485
imp 9939 89
imp 9940 89
imp 350 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 558
imp 9950 89
imp 9951 89
imp 526 9952
imp 9953 89
imp 9954 89
imp 324 9955
imp 9956 89
imp 9957 89
imp 306 9958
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
imp 9969 89
all 9970
imp 9971 89
imp 9972 600
imp 9973 89
imp 9974 89
imp 284 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 738 9983
all 9984
imp 9985 89
imp 734 9986
imp 9987 89
imp 9988 89
imp 246 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
ind 3515
spec 9998 0 4510
imp 526 1174
imp 10003 89
imp 10004 89
imp 324 10005
imp 10006 89
imp 10007 89
imp 306 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 10022 600
imp 10023 89
imp 10024 89
imp 284 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 738 10033
all 10034
imp 10035 89
imp 246 10036
imp 10037 89
imp 10038 89
imp 246 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 3370 1177
imp 10048 89
imp 10049 89
imp 1060 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 600
imp 10065 89
imp 10066 89
imp 284 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 738 10075
all 10076
imp 10077 89
imp 246 10078
imp 10079 89
imp 10080 89
imp 246 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
all 10089
= 2854 1068
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 1066 10095
imp 10096 89
imp 10097 1177
imp 10098 89
imp 10099 89
imp 1060 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 600
imp 10115 89
imp 10116 89
imp 284 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 738 10125
all 10126
imp 10127 89
imp 246 10128
imp 10129 89
imp 10130 89
imp 246 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
all 10139
all 10140
spec 1222 112 4510
spec 10141 17 10142
spec 10090 5 10143
spec 10047 1 10144
mp 1219 10002 10145
intro 10146
mp 10000 10001 10147
= 248 3300
imp 10149 89
all 10150
imp 10151 89
+ 3305 112
= 17 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10152 10158
imp 10159 89
imp 10160 3320
imp 10161 89
imp 10162 89
imp 246 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 3296 89
all 10175
= 1862 333
imp 10177 89
all 10178
imp 10179 89
= 1800 762
imp 10180 10181
= 6852 292
imp 10183 89
all 10184
imp 10185 89
imp 10186 302
imp 10187 89
imp 10182 10188
imp 10189 89
* 469 294
s 10191
= 248 10192
imp 10193 89
all 10194
imp 10195 89
* 1 10192
+ 10197 112
= 287 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 10196 10203
imp 10204 89
= 8007 292
imp 10206 89
all 10207
imp 10208 89
imp 10209 331
= 1867 308
imp 5052 390
all 10212
all 10213
= 395 5057
imp 10215 89
all 10216
imp 10217 89
+ 5062 265
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10218 10224
imp 10225 89
imp 10226 89
imp 10214 10227
imp 10228 89
imp 10229 89
imp 350 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 2892
imp 10239 89
imp 10240 89
imp 10211 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10180 10255
imp 10256 89
imp 10210 10257
imp 10258 89
imp 465 8167
all 10260
all 10261
imp 10262 485
imp 10263 89
imp 10264 89
imp 350 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 558
imp 10274 89
imp 10275 89
imp 10259 10276
imp 10277 89
imp 10278 89
imp 10205 10279
imp 10280 89
imp 10281 89
imp 10190 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
= 1862 294
imp 10300 89
all 10301
imp 10302 89
= 1800 333
imp 10303 10304
= 1052 292
imp 10306 89
all 10307
imp 10308 89
imp 10309 302
imp 10310 89
imp 10305 10311
imp 10312 89
* 469 287
s 10314
= 248 10315
imp 10316 89
all 10317
imp 10318 89
* 1 10315
+ 10320 112
= 308 10321
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
imp 10319 10326
imp 10327 89
= 1077 292
imp 10329 89
all 10330
imp 10331 89
imp 10332 331
= 1867 315
imp 1120 2892
imp 10335 89
imp 10336 89
imp 10334 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10303 10351
imp 10352 89
imp 10333 10353
imp 10354 89
imp 10355 2946
imp 10356 89
imp 10357 89
imp 10328 10358
imp 10359 89
imp 10360 89
imp 10313 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
all 10378
* 469 308
s 10380
= 248 10381
imp 10382 89
all 10383
imp 10384 89
* 1 10381
+ 10386 112
= 315 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10385 10392
imp 10393 89
imp 10394 2949
imp 10395 89
imp 10396 89
imp 2831 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
all 10414
all 10415
= 335 2839
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 2837 10421
imp 10422 89
imp 10423 2949
imp 10424 89
imp 10425 89
imp 2831 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
all 10443
all 10444
all 10445
spec 2973 265 4510
spec 10446 127 10447
spec 10416 112 10448
spec 10379 17 10449
spec 10299 5 10450
= 286 335
imp 10452 89
all 10453
imp 10454 89
= 293 315
imp 10455 10456
+ 335 1
= 10458 285
imp 10459 89
all 10460
imp 10461 89
imp 10462 302
imp 10463 89
imp 10457 10464
imp 10465 89
imp 3551 331
= 334 396
= 169 3579
imp 10469 89
all 10470
imp 10471 89
imp 10472 390
all 10473
all 10474
* 3588 5
s 10476
= 395 10477
imp 10478 89
all 10479
imp 10480 89
* 1 10477
+ 10482 265
= 17 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10481 10488
imp 10489 89
imp 10490 89
imp 10475 10491
imp 10492 89
imp 10493 89
imp 350 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 505
imp 10503 89
imp 10504 89
imp 10468 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10455 10519
imp 10520 89
imp 10467 10521
imp 10522 89
* 5 396
s 10524
+ 10525 1
= 10526 376
imp 10527 89
all 10528
imp 10529 89
+ 381 10524
= 127 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10530 10536
imp 10537 89
imp 370 10538
imp 465 10539
all 10540
all 10541
imp 10542 485
imp 10543 89
imp 10544 89
imp 350 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 558
imp 10554 89
imp 10555 89
imp 10523 10556
imp 10557 89
imp 10558 89
imp 3709 10559
imp 10560 89
imp 10561 89
imp 10466 10562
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
imp 10573 89
all 10574
imp 10575 89
imp 10576 600
imp 10577 89
imp 10578 89
imp 284 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 3953 10587
all 10588
imp 10589 89
imp 3949 10590
imp 10591 89
imp 10592 89
imp 246 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
spec 10602 8 4510
= 395 471
imp 10606 89
all 10607
imp 10608 89
+ 476 265
= 17 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10609 10615
imp 10616 89
imp 914 10587
all 10618
imp 10619 89
imp 10617 10620
imp 10621 89
imp 10622 89
imp 246 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
= 2823 333
imp 10632 89
all 10633
imp 10634 89
= 2173 762
imp 10635 10636
= 6852 461
imp 10638 89
all 10639
imp 10640 89
imp 10641 302
imp 10642 89
imp 10637 10643
imp 10644 89
* 1272 294
s 10646
= 248 10647
imp 10648 89
all 10649
imp 10650 89
* 1 10647
+ 10652 112
= 287 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 10651 10658
imp 10659 89
= 8007 461
imp 10661 89
all 10662
imp 10663 89
imp 10664 331
+ 294 112
= 10666 308
= 432 2864
imp 10668 89
all 10669
imp 10670 89
+ 2869 127
= 17 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 10671 10677
imp 10678 89
imp 10679 89
imp 2861 10680
imp 10681 89
imp 10682 89
imp 350 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 502
imp 10692 89
imp 10693 89
imp 10238 10694
imp 10695 89
imp 10696 89
imp 10667 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10635 10711
imp 10712 89
imp 10665 10713
imp 10714 89
imp 10715 10276
imp 10716 89
imp 10717 89
imp 10660 10718
imp 10719 89
imp 10720 89
imp 10645 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
s 1800
+ 10736 1
= 10737 3936
imp 10738 89
all 10739
imp 10740 89
+ 3941 1800
= 17 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10741 10747
imp 10748 89
imp 10749 10590
imp 10750 89
imp 10751 89
imp 246 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10735 10760
imp 10631 10761
= 7 461
imp 10763 89
all 10764
imp 10765 89
= 286 2854
imp 10767 89
all 10768
imp 10769 89
= 293 335
imp 10770 10771
+ 2854 1
= 10773 285
imp 10774 89
all 10775
imp 10776 89
imp 10777 302
imp 10778 89
imp 10772 10779
imp 10780 89
imp 4291 331
= 334 1084
= 169 4304
imp 10784 89
all 10785
imp 10786 89
imp 10787 390
all 10788
all 10789
* 4029 5
s 10791
= 395 10792
imp 10793 89
all 10794
imp 10795 89
* 1 10792
+ 10797 265
= 17 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 10796 10803
imp 10804 89
imp 10805 89
imp 10790 10806
imp 10807 89
imp 10808 89
imp 350 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 505
imp 10818 89
imp 10819 89
imp 10783 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10770 10834
imp 10835 89
imp 10782 10836
imp 10837 89
imp 10838 9556
imp 10839 89
imp 10840 89
imp 4020 10841
imp 10842 89
imp 10843 89
imp 10781 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 600
imp 10859 89
imp 10860 89
imp 284 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10766 10869
all 10870
imp 10871 89
imp 1314 10872
imp 10873 89
imp 10874 89
imp 246 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
= 3157 294
imp 10884 89
all 10885
imp 10886 89
+ 461 112
= 10888 333
imp 10887 10889
= 1052 762
imp 10891 89
all 10892
imp 10893 89
imp 10894 302
imp 10895 89
imp 10890 10896
imp 10897 89
* 763 287
s 10899
= 248 10900
imp 10901 89
all 10902
imp 10903 89
* 1 10900
+ 10905 112
= 308 10906
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 10904 10911
imp 10912 89
= 1077 762
imp 10914 89
all 10915
imp 10916 89
imp 10917 331
+ 287 112
= 10919 315
= 432 3197
imp 10921 89
all 10922
imp 10923 89
+ 3202 127
= 17 10925
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
imp 10924 10930
imp 10931 89
imp 10932 89
imp 3194 10933
imp 10934 89
imp 10935 89
imp 350 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10944 502
imp 10945 89
imp 10946 89
imp 1120 10947
imp 10948 89
imp 10949 89
imp 10920 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10887 10964
imp 10965 89
imp 10918 10966
imp 10967 89
imp 10968 1174
imp 10969 89
imp 10970 89
imp 10913 10971
imp 10972 89
imp 10973 89
imp 10898 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
= 3298 3978
imp 10989 89
all 10990
imp 10991 89
+ 3983 1263
= 17 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10992 10998
imp 10999 89
imp 3995 10869
all 11001
imp 11002 89
imp 11000 11003
imp 11004 89
imp 11005 89
imp 246 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 10988 11014
imp 10883 11015
all 11016
= 286 1092
imp 11018 89
all 11019
imp 11020 89
= 293 2854
imp 11021 11022
+ 1092 1
= 11024 285
imp 11025 89
all 11026
imp 11027 89
imp 11028 302
imp 11029 89
imp 11023 11030
imp 11031 89
+ 1093 1
= 11033 285
imp 11034 89
all 11035
imp 11036 89
imp 11037 331
= 334 351
= 169 5491
imp 11040 89
all 11041
imp 11042 89
imp 11043 390
all 11044
all 11045
* 3580 5
s 11047
= 395 11048
imp 11049 89
all 11050
imp 11051 89
* 1 11048
+ 11053 265
= 17 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11052 11059
imp 11060 89
imp 11061 89
imp 11046 11062
imp 11063 89
imp 11064 89
imp 350 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 505
imp 11074 89
imp 11075 89
imp 11039 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11021 11090
imp 11091 89
imp 11038 11092
imp 11093 89
imp 11094 5396
imp 11095 89
imp 11096 89
imp 3570 11097
imp 11098 89
imp 11099 89
imp 11032 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 600
imp 11115 89
imp 11116 89
imp 284 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 2978 11125
all 11126
imp 11127 89
imp 2132 11128
imp 11129 89
imp 11130 89
imp 246 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 3317 11125
all 11140
imp 11141 89
imp 3313 11142
imp 11143 89
imp 11144 89
imp 246 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 9972 11153
imp 11139 11154
all 11155
all 11156
= 286 396
imp 11158 89
all 11159
imp 11160 89
= 293 1092
imp 11161 11162
+ 396 1
= 11164 285
imp 11165 89
all 11166
imp 11167 89
imp 11168 302
imp 11169 89
imp 11163 11170
imp 11171 89
imp 5278 331
= 334 3378
= 169 5306
imp 11175 89
all 11176
imp 11177 89
imp 11178 390
all 11179
all 11180
* 4305 5
s 11182
= 395 11183
imp 11184 89
all 11185
imp 11186 89
* 1 11183
+ 11188 265
= 17 11189
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 11187 11194
imp 11195 89
imp 11196 89
imp 11181 11197
imp 11198 89
imp 11199 89
imp 350 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 11208 505
imp 11209 89
imp 11210 89
imp 11174 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11161 11225
imp 11226 89
imp 11173 11227
imp 11228 89
imp 11229 3105
imp 11230 89
imp 11231 89
imp 4709 11232
imp 11233 89
imp 11234 89
imp 11172 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 600
imp 11250 89
imp 11251 89
imp 284 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 2978 11260
all 11261
imp 11262 89
imp 2132 11263
imp 11264 89
imp 11265 89
imp 246 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 3434 3276
imp 11275 89
imp 11276 89
imp 3370 11277
imp 11278 89
imp 11279 89
imp 3355 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 3317 11260
all 11295
imp 11296 89
imp 3313 11297
imp 11298 89
imp 11299 89
imp 246 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11294 11308
imp 11274 11309
all 11310
all 11311
all 11312
imp 4769 3108
imp 11314 89
imp 11315 89
imp 2993 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 600
imp 11331 89
imp 11332 89
imp 284 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 2978 11341
all 11342
imp 11343 89
imp 2132 11344
imp 11345 89
imp 11346 89
imp 246 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 3008 3279
imp 11356 89
imp 11357 89
imp 3165 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 3317 11341
all 11373
imp 11374 89
imp 3313 11375
imp 11376 89
imp 11377 89
imp 246 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11372 11386
imp 11355 11387
all 11388
all 11389
all 11390
all 11391
= 3016 3001
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 2999 11397
imp 11398 89
imp 11399 3108
imp 11400 89
imp 11401 89
imp 2993 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 600
imp 11417 89
imp 11418 89
imp 284 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 2978 11427
all 11428
imp 11429 89
imp 2132 11430
imp 11431 89
imp 11432 89
imp 246 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
= 1092 3173
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 3171 11446
imp 11447 89
imp 11448 3279
imp 11449 89
imp 11450 89
imp 3165 11451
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
imp 3317 11427
all 11466
imp 11467 89
imp 3313 11468
imp 11469 89
imp 11470 89
imp 246 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11465 11479
imp 11441 11480
all 11481
all 11482
all 11483
all 11484
all 11485
spec 3339 292 4510
spec 11486 265 11487
spec 11392 127 11488
spec 11313 112 11489
spec 11157 17 11490
spec 11017 5 11491
spec 10762 1 11492
mp 3150 11493 4510
mp 3296 11494 4510
mp 3331 10605 11495
intro 11496
mp 10604 4510 11497
intro 11498
gen 11499
mp 10176 10451 11500
intro 11501
dne 11502
mp 10174 4510 11503
intro 11504
gen 11505
mp 3514 4510 11506
intro 11507
dne 11508
intro 11509
gen 11510
mp 9935 10148 11511
gen 11512
gen 11513
gen 11514
gen 11515
mp 3520 9916 11516
intro 11517
s 2377
+ 11519 1
= 11520 3936
imp 11521 89
all 11522
imp 11523 89
+ 3941 2377
= 17 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11524 11530
imp 11531 89
imp 11532 10590
imp 11533 89
imp 11534 89
imp 246 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
+ 292 265
s 11544
+ 11545 1
= 11546 3978
imp 11547 89
all 11548
imp 11549 89
+ 3983 11544
= 17 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 11550 11556
imp 11557 89
imp 11558 11003
imp 11559 89
imp 11560 89
imp 246 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
= 169 763
imp 11570 89
all 11571
imp 11572 89
= 7 1475
imp 11574 89
all 11575
imp 11576 89
* 1 1475
+ 11578 5
= 292 11579
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
imp 11577 11584
imp 11585 89
imp 11586 370
imp 11573 11587
all 11588
all 11589
imp 11590 89
imp 11558 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
all 11597
= 169 846
imp 11599 89
all 11600
imp 11601 89
imp 1605 370
imp 11602 11603
all 11604
all 11605
imp 11606 89
imp 4225 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
= 762 1679
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 1677 11620
imp 11621 89
imp 11622 370
imp 1671 11623
all 11624
all 11625
imp 11626 89
imp 264 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
all 11635
all 11636
spec 1702 5 4510
spec 11637 1 11638
spec 1700 249 11639
spec 11615 6311 11640
+ 285 292
s 11642
+ 11643 1
= 11644 3523
imp 11645 89
all 11646
imp 11647 89
+ 3528 11642
= 17 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 11648 11654
imp 11655 89
imp 3540 11125
all 11657
imp 11658 89
imp 11656 11659
imp 11660 89
imp 11661 89
imp 246 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
+ 461 285
s 11671
+ 11672 1
= 11673 2613
imp 11674 89
all 11675
imp 11676 89
+ 2618 11671
= 17 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11677 11683
imp 11684 89
= 7 846
imp 11686 89
all 11687
imp 11688 89
imp 11229 5574
imp 11690 89
imp 11691 89
imp 4709 11692
imp 11693 89
imp 11694 89
imp 11172 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11709 600
imp 11710 89
imp 11711 89
imp 284 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11689 11720
all 11721
imp 11722 89
imp 11685 11723
imp 11724 89
imp 11725 89
imp 246 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
= 112 239
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 237 11739
imp 11740 89
= 112 11649
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11648 11746
imp 11747 89
= 292 277
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 275 11753
imp 11754 89
= 292 592
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 590 11760
imp 11761 89
imp 11762 89
imp 11114 11763
imp 11764 89
imp 11765 89
imp 11755 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 3540 11774
all 11775
imp 11776 89
imp 11748 11777
imp 11778 89
imp 11779 89
imp 11741 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
spec 11732 5 4510
spec 11783 1 4510
s 4571
= 231 11788
imp 11789 89
all 11790
imp 11791 89
* 1 11788
+ 11793 0
= 127 11794
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 11792 11799
imp 11800 89
= 231 307
imp 11802 89
all 11803
imp 11804 89
= 231 1272
imp 11806 89
all 11807
imp 11808 89
s 4574
= 7 11810
imp 11811 89
all 11812
imp 11813 89
* 1 11810
+ 11815 5
= 265 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11814 11821
imp 11822 89
* 51 17
s 11824
= 7 11825
imp 11826 89
all 11827
imp 11828 89
* 1 11825
+ 11830 5
= 112 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 11829 11836
imp 11837 89
imp 11823 11838
imp 11809 11839
spec 11589 0 4510
spec 11840 0 11841
spec 1044 292 4510
mp 11805 11842 11843
mp 11801 11844 4510
mp 246 4510 11845
mp 11558 4510 4510
= 1 285
imp 11848 89
* 247 292
s 11850
= 169 11851
imp 11852 89
all 11853
imp 11854 89
* 1 11851
+ 11856 17
= 285 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11855 11862
imp 11863 89
* 584 292
s 11865
= 583 11866
imp 11867 89
all 11868
imp 11869 89
* 1 11866
+ 11871 18
= 285 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11870 11877
imp 11878 89
imp 11879 89
imp 10858 11880
imp 11881 89
imp 11882 89
imp 11864 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
* 247 285
s 11891
= 169 11892
imp 11893 89
all 11894
imp 11895 89
* 1 11892
+ 11897 17
= 461 11898
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 11896 11903
imp 11904 89
* 584 285
s 11906
= 583 11907
imp 11908 89
all 11909
imp 11910 89
* 1 11907
+ 11912 18
= 461 11913
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 11911 11918
imp 11919 89
imp 11920 89
imp 11114 11921
imp 11922 89
imp 11923 89
imp 11905 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 4888 11932
spec 11933 1 4510
mp 10766 11934 4510
* 249 265
s 11936
= 169 11937
imp 11938 89
all 11939
imp 11940 89
* 1 11937
+ 11942 17
= 292 11943
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11941 11948
imp 11949 89
= 2823 1092
imp 11951 89
all 11952
imp 11953 89
= 2173 2854
imp 11954 11955
= 11024 461
imp 11957 89
all 11958
imp 11959 89
imp 11960 302
imp 11961 89
imp 11956 11962
imp 11963 89
* 1272 396
s 11965
= 248 11966
imp 11967 89
all 11968
imp 11969 89
* 1 11966
+ 11971 112
= 1084 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11970 11977
imp 11978 89
= 11033 461
imp 11980 89
all 11981
imp 11982 89
imp 11983 331
= 10666 351
imp 11073 10694
imp 11986 89
imp 11987 89
imp 11985 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 11954 12002
imp 12003 89
imp 11984 12004
imp 12005 89
imp 12006 5396
imp 12007 89
imp 12008 89
imp 11979 12009
imp 12010 89
imp 12011 89
imp 11964 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
* 819 265
s 12027
= 583 12028
imp 12029 89
all 12030
imp 12031 89
* 1 12028
+ 12033 18
= 292 12034
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 12032 12039
imp 12040 89
imp 12041 89
imp 12026 12042
imp 12043 89
imp 12044 89
imp 11950 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
* 394 292
s 12054
= 169 12055
imp 12056 89
all 12057
imp 12058 89
* 1 12055
+ 12060 17
= 285 12061
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
imp 12059 12066
imp 12067 89
= 3157 396
imp 12069 89
all 12070
imp 12071 89
= 10888 1092
imp 12072 12073
= 11164 762
imp 12075 89
all 12076
imp 12077 89
imp 12078 302
imp 12079 89
imp 12074 12080
imp 12081 89
* 763 1084
s 12083
= 248 12084
imp 12085 89
all 12086
imp 12087 89
* 1 12084
+ 12089 112
= 351 12090
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 12088 12095
imp 12096 89
= 5274 762
imp 12098 89
all 12099
imp 12100 89
imp 12101 331
= 10919 3378
imp 11208 10947
imp 12104 89
imp 12105 89
imp 12103 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12072 12120
imp 12121 89
imp 12102 12122
imp 12123 89
imp 12124 5574
imp 12125 89
imp 12126 89
imp 12097 12127
imp 12128 89
imp 12129 89
imp 12082 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
* 2334 292
s 12145
= 583 12146
imp 12147 89
all 12148
imp 12149 89
* 1 12146
+ 12151 18
= 285 12152
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 12150 12157
imp 12158 89
imp 12159 89
imp 12144 12160
imp 12161 89
imp 12162 89
imp 12068 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
= 248 11937
imp 12172 89
all 12173
imp 12174 89
+ 11942 112
= 292 12176
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 12175 12181
imp 12182 89
s 135
+ 12184 1
= 12185 12028
imp 12186 89
all 12187
imp 12188 89
+ 12033 135
= 292 12190
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 12189 12195
imp 12196 89
imp 12197 89
imp 12026 12198
imp 12199 89
imp 12200 89
imp 12183 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
spec 12169 5 4510
spec 12204 1 4510
= 248 846
imp 12209 89
all 12210
imp 12211 89
= 432 1076
imp 12213 89
all 12214
imp 12215 89
* 249 285
s 12217
= 7 12218
imp 12219 89
all 12220
imp 12221 89
* 1 12218
+ 12223 5
= 461 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12222 12229
imp 12230 89
= 7 11937
imp 12232 89
all 12233
imp 12234 89
+ 11942 5
= 292 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 12235 12241
imp 12242 89
imp 12231 12243
imp 12216 12244
imp 2274 1719
all 12246
spec 12247 17 4510
spec 12245 5 12248
mp 12212 12249 4510
mp 11864 12250 4510
mp 284 4510 12251
mp 10858 4510 4510
+ 584 1
= 12254 846
imp 12255 89
all 12256
imp 12257 89
= 2663 1076
imp 12259 89
all 12260
imp 12261 89
* 819 285
s 12263
= 7 12264
imp 12265 89
all 12266
imp 12267 89
* 1 12264
+ 12269 5
= 461 12270
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 12268 12275
imp 12276 89
= 7 12028
imp 12278 89
all 12279
imp 12280 89
+ 12033 5
= 292 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12281 12287
imp 12288 89
imp 12277 12289
imp 12262 12290
spec 12247 168 4510
spec 12291 8 12292
= 248 333
imp 12294 89
all 12295
imp 12296 89
= 432 5
imp 12298 89
all 12299
imp 12300 89
= 2663 6
imp 12302 89
all 12303
imp 12304 89
imp 12301 12305
spec 175 168 4510
spec 12306 762 12307
mp 12297 12308 4510
mp 12258 12293 12309
mp 11879 12310 4510
mp 599 12253 12311
intro 12312
mp 10860 12252 12313
intro 12314
mp 10863 12208 12315
intro 12316
mp 12206 12207 12317
intro 12318
intro 12319
mp 11879 4510 4510
intro 12321
intro 12322
mp 11881 4510 12323
intro 12324
dne 12325
mp 11879 12320 12326
intro 12327
intro 12253
intro 12329
mp 11881 4510 12330
intro 12331
dne 12332
mp 10858 12328 12333
intro 12334
mp 11882 4510 4510
intro 12336
intro 12337
mp 11884 4510 12338
intro 12339
dne 12340
mp 11882 12335 12341
intro 12342
mp 11864 4510 4510
intro 12344
intro 12345
mp 11884 4510 12346
intro 12347
dne 12348
mp 11864 12343 12349
intro 12350
mp 11885 12351 4510
mp 12171 4510 12352
intro 12353
gen 12354
mp 11887 4510 12355
intro 12356
dne 12357
mp 12053 4510 12358
intro 12359
gen 12360
mp 11890 11935 12361
intro 12362
dne 12363
intro 12364
= 8 461
imp 12366 89
all 12367
imp 12368 89
spec 210 1 4510
spec 209 285 12370
spec 1409 1 4510
spec 1408 285 12372
mp 3995 12373 4510
mp 12369 12371 12374
mp 11849 12375 4510
mp 10766 12365 12376
mp 10869 4510 12377
intro 12378
= 169 1478
imp 12380 89
all 12381
imp 12382 89
* 1 1478
+ 12384 17
= 292 12385
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
imp 12383 12390
imp 12391 89
* 584 265
s 12393
= 583 12394
imp 12395 89
all 12396
imp 12397 89
* 1 12394
+ 12399 18
= 292 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12398 12405
imp 12406 89
imp 12407 89
imp 11114 12408
imp 12409 89
imp 12410 89
imp 12392 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
subst 4525 1 285 4510 4545
* 763 112
s 12421
= 2847 12422
imp 12423 89
all 12424
imp 12425 89
* 1 12422
+ 12427 461
= 127 12428
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 12426 12433
imp 12434 89
= 3347 335
imp 12436 89
all 12437
imp 12438 89
imp 12439 10920
= 10458 308
imp 12441 89
all 12442
imp 12443 89
imp 12444 302
imp 12445 89
imp 12440 12446
imp 12447 89
* 433 2854
s 12449
= 248 12450
imp 12451 89
all 12452
imp 12453 89
* 1 12450
+ 12455 112
= 1092 12456
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
imp 12454 12461
imp 12462 89
= 3547 308
imp 12464 89
all 12465
imp 12466 89
imp 12467 331
+ 2854 112
= 12469 396
= 432 3388
imp 12471 89
all 12472
imp 12473 89
+ 3393 127
= 17 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12474 12480
imp 12481 89
imp 12482 89
imp 3385 12483
imp 12484 89
imp 12485 89
imp 350 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 502
imp 12495 89
imp 12496 89
imp 10502 12497
imp 12498 89
imp 12499 89
imp 12470 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12439 12514
imp 12515 89
imp 12468 12516
imp 12517 89
imp 12518 10556
imp 12519 89
imp 12520 89
imp 12463 12521
imp 12522 89
imp 12523 89
imp 12448 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
+ 461 5
s 12539
+ 12540 1
* 2611 112
s 12542
= 12541 12543
imp 12544 89
all 12545
imp 12546 89
* 1 12543
+ 12548 12539
= 127 12549
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
imp 12547 12554
imp 12555 89
imp 12556 89
imp 12538 12557
imp 12558 89
imp 12559 89
imp 12435 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
* 846 127
s 12566
= 169 12567
imp 12568 89
all 12569
imp 12570 89
* 1 12567
+ 12572 17
= 265 12573
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 12571 12578
imp 12579 89
= 2985 2854
imp 12581 89
all 12582
imp 12583 89
+ 308 112
= 12585 335
imp 12584 12586
= 10773 315
imp 12588 89
all 12589
imp 12590 89
imp 12591 302
imp 12592 89
imp 12587 12593
imp 12594 89
* 2862 1092
s 12596
= 248 12597
imp 12598 89
all 12599
imp 12600 89
* 1 12597
+ 12602 112
= 396 12603
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 12601 12608
imp 12609 89
= 4287 315
imp 12611 89
all 12612
imp 12613 89
imp 12614 331
+ 1092 112
= 12616 1084
= 432 3026
imp 12618 89
all 12619
imp 12620 89
+ 3031 127
= 17 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12621 12627
imp 12628 89
imp 12629 89
imp 3023 12630
imp 12631 89
imp 12632 89
imp 350 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 502
imp 12642 89
imp 12643 89
imp 10817 12644
imp 12645 89
imp 12646 89
imp 12617 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12584 12661
imp 12662 89
imp 12615 12663
imp 12664 89
imp 12665 9556
imp 12666 89
imp 12667 89
imp 12610 12668
imp 12669 89
imp 12670 89
imp 12595 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
* 2278 127
s 12686
= 583 12687
imp 12688 89
all 12689
imp 12690 89
* 1 12687
+ 12692 18
= 265 12693
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
imp 12691 12698
imp 12699 89
imp 12700 89
imp 12685 12701
imp 12702 89
imp 12703 89
imp 12580 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
spec 12710 292 4510
* 1272 17
s 12712
= 1855 12713
imp 12714 89
all 12715
imp 12716 89
* 1 12713
+ 12718 285
= 112 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12717 12724
imp 12725 89
= 297 315
imp 12727 89
all 12728
imp 12729 89
imp 12730 10667
= 2985 287
imp 12732 89
all 12733
imp 12734 89
imp 12735 302
imp 12736 89
imp 12731 12737
imp 12738 89
* 325 335
s 12740
= 248 12741
imp 12742 89
all 12743
imp 12744 89
* 1 12741
+ 12746 112
= 2854 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12745 12752
imp 12753 89
= 3009 287
imp 12755 89
all 12756
imp 12757 89
imp 12758 331
+ 335 112
= 12760 1092
= 432 399
imp 12762 89
all 12763
imp 12764 89
+ 404 127
= 17 12766
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12765 12771
imp 12772 89
imp 12773 89
imp 393 12774
imp 12775 89
imp 12776 89
imp 350 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 502
imp 12786 89
imp 12787 89
imp 3051 12788
imp 12789 89
imp 12790 89
imp 12761 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12730 12805
imp 12806 89
imp 12759 12807
imp 12808 89
= 762 82
imp 12810 89
imp 3102 12811
imp 12812 89
imp 12813 89
imp 12809 12814
imp 12815 89
imp 12816 89
imp 12754 12817
imp 12818 89
imp 12819 89
imp 12739 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
* 3521 17
s 12835
= 11644 12836
imp 12837 89
all 12838
imp 12839 89
* 1 12836
+ 12841 11642
= 112 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12840 12847
imp 12848 89
imp 12849 89
imp 12834 12850
imp 12851 89
imp 12852 89
imp 12726 12853
imp 12854 89
spec 12563 265 4510
* 1272 127
s 12857
= 1855 12858
imp 12859 89
all 12860
imp 12861 89
* 1 12858
+ 12863 285
= 265 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12862 12869
imp 12870 89
= 2847 1272
imp 12872 89
all 12873
imp 12874 89
= 3181 763
imp 12876 89
all 12877
imp 12878 89
* 763 265
s 12880
= 7 12881
imp 12882 89
all 12883
imp 12884 89
* 1 12881
+ 12886 5
= 292 12887
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12885 12892
imp 12893 89
= 7 12422
imp 12895 89
all 12896
imp 12897 89
+ 12427 5
= 127 12899
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 12898 12904
imp 12905 89
imp 12894 12906
imp 12879 12907
imp 1605 1733
imp 11602 12909
all 12910
spec 12911 285 4510
spec 12908 292 12912
spec 92 307 4510
mp 12875 12913 12914
mp 12871 12915 4510
mp 12726 4510 12916
mp 12834 4510 4510
mp 12849 12918 4510
intro 12919
mp 12852 12917 12920
intro 12921
mp 12855 12856 12922
intro 12923
mp 12565 12711 12924
intro 12925
subst 12419 285 1 12420 12926
mp 10869 4510 12927
intro 12928
mp 11849 12379 12929
intro 12930
dne 12931
intro 12932
gen 12933
mp 11002 11847 12934
intro 12935
mp 11560 11846 12936
intro 12937
mp 11563 11787 12938
intro 12939
mp 11785 11786 12940
intro 12941
intro 12942
mp 11590 4510 4510
intro 12944
intro 12945
mp 11592 4510 12946
intro 12947
dne 12948
mp 11590 12943 12949
intro 12950
intro 11847
intro 12952
mp 11592 4510 12953
intro 12954
dne 12955
mp 11558 12951 12956
intro 12957
mp 11593 12958 4510
mp 11734 4510 12959
intro 12960
gen 12961
mp 11595 4510 12962
intro 12963
dne 12964
mp 11670 4510 12965
intro 12966
gen 12967
mp 11598 11641 12968
intro 12969
dne 12970
intro 12971
mp 3138 4510 4510
intro 12973
intro 12974
mp 3140 4510 12975
intro 12976
dne 12977
mp 3138 12972 12978
intro 12979
mp 2132 4510 4510
intro 12981
intro 12982
mp 3140 4510 12983
intro 12984
dne 12985
mp 2132 12980 12986
intro 12987
mp 3141 4510 4510
intro 12989
intro 12990
mp 3143 4510 12991
intro 12992
dne 12993
mp 3141 12988 12994
intro 12995
mp 246 4510 4510
intro 12997
intro 12998
mp 3143 4510 12999
intro 13000
dne 13001
mp 246 12996 13002
intro 13003
mp 3144 13004 4510
mp 11569 4510 13005
intro 13006
gen 13007
mp 3146 4510 13008
intro 13009
dne 13010
mp 11543 4510 13011
intro 13012
gen 13013
mp 3149 4510 13014
intro 13015
dne 13016
intro 13017
intro 13018
gen 13019
gen 13020
gen 13021
gen 13022
gen 13023
gen 13024
gen 13025
mp 3340 11518 13026
intro 13027
= 25 127
imp 13029 89
all 13030
imp 13031 89
imp 13032 1418
= 128 17
imp 13034 89
all 13035
imp 13036 89
imp 13037 191
imp 13038 89
imp 13033 13039
imp 13040 89
imp 13041 89
all 13042
= 25 265
imp 13044 89
all 13045
imp 13046 89
imp 13047 1463
= 4612 17
imp 13049 89
all 13050
imp 13051 89
imp 13052 191
imp 13053 89
imp 13048 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
spec 1236 17 4510
spec 13059 1 13060
imp 10176 89
= 7 11851
imp 13063 89
all 13064
imp 13065 89
+ 11856 5
= 285 13067
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 13066 13072
imp 13073 89
imp 13074 89
all 13075
imp 1686 89
all 13077
imp 13078 89
= 762 363
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 361 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
all 13089
spec 1259 265 4510
spec 13090 127 13091
spec 13079 5 13092
imp 10735 89
all 13094
imp 13095 89
= 7095 127
imp 13097 89
all 13098
imp 13099 89
imp 13100 191
= 128 292
imp 13102 89
all 13103
imp 13104 89
imp 1895 7851
imp 13106 89
imp 13107 89
imp 350 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 2235 2309
imp 13117 89
imp 13118 89
imp 13116 13119
imp 13120 89
imp 13121 89
imp 10636 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13105 13136
imp 13137 89
imp 13101 13138
imp 13139 89
imp 13140 89
all 13141
= 1855 17
imp 13143 89
all 13144
imp 13145 89
imp 13146 191
= 25 285
imp 13148 89
all 13149
imp 13150 89
imp 1892 2426
imp 13152 89
imp 13153 89
imp 10304 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13151 13168
imp 13169 89
imp 13147 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
spec 2731 127 4510
spec 13175 17 13176
imp 10988 89
all 13178
imp 13179 89
imp 465 4956
all 13181
all 13182
imp 13183 485
imp 13184 89
imp 13185 89
imp 350 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
all 13195
imp 1671 2929
all 13197
all 13198
imp 13199 1747
imp 13200 89
imp 13201 89
imp 350 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
spec 2815 127 4510
spec 13213 17 13214
= 6852 287
imp 13216 89
all 13217
imp 13218 89
imp 13219 2853
= 297 333
imp 13221 89
all 13222
imp 13223 89
imp 13224 302
imp 13225 89
imp 13220 13226
imp 13227 89
* 846 308
s 13229
= 248 13230
imp 13231 89
all 13232
imp 13233 89
* 1 13230
+ 13235 112
= 315 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 13234 13241
imp 13242 89
= 326 333
imp 13244 89
all 13245
imp 13246 89
imp 13247 331
= 432 5057
imp 13249 89
all 13250
imp 13251 89
+ 5062 127
= 17 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13252 13258
imp 13259 89
imp 13260 89
imp 10214 13261
imp 13262 89
imp 13263 89
imp 350 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 502
imp 13273 89
imp 13274 89
imp 424 13275
imp 13276 89
imp 13277 89
imp 12586 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
imp 13219 13292
imp 13293 89
imp 13248 13294
imp 13295 89
imp 13296 9952
imp 13297 89
imp 13298 89
imp 13243 13299
imp 13300 89
imp 13301 89
imp 13228 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
* 292 265
* 13320 127
= 13321 82
imp 13322 89
imp 1171 13323
imp 13324 89
imp 13325 89
imp 10968 13326
imp 13327 89
imp 13328 89
imp 10913 13329
imp 13330 89
imp 13331 89
imp 10898 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
spec 13317 82 4510
= 11642 762
imp 10635 13348
= 292 0
imp 10641 13350
imp 13351 89
imp 13349 13352
imp 13353 89
imp 742 8167
all 13355
all 13356
imp 13357 779
imp 13358 89
imp 13359 89
imp 350 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
* 4575 112
= 13369 82
imp 13370 89
imp 13368 13371
imp 13372 89
imp 13373 89
imp 10715 13374
imp 13375 89
imp 13376 89
imp 10660 13377
imp 13378 89
imp 13379 89
imp 13354 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
spec 13344 112 4510
= 11544 461
imp 3154 13393
= 265 0
imp 3161 13395
imp 13396 89
imp 13394 13397
imp 13398 89
= 395 3167
imp 13400 89
all 13401
imp 13402 89
+ 3172 265
= 294 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13403 13409
imp 13410 89
imp 1268 3259
all 13412
all 13413
= 248 1274
imp 13415 89
all 13416
imp 13417 89
+ 1279 112
= 17 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13418 13424
imp 13425 89
imp 13426 89
imp 13414 13427
imp 13428 89
imp 13429 89
imp 350 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
* 4572 17
= 13439 6702
imp 13440 89
imp 13438 13441
imp 13442 89
imp 13443 89
imp 3243 13444
imp 13445 89
imp 13446 89
imp 13411 13447
imp 13448 89
imp 13449 89
imp 13399 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
spec 13389 17 4510
= 2377 285
imp 2820 13460
imp 2827 1860
imp 13462 89
imp 13461 13463
imp 13464 89
= 432 2833
imp 13466 89
all 13467
imp 13468 89
+ 2838 127
= 333 13470
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 13469 13475
imp 13476 89
= 17 0
imp 2851 13478
* 59 292
= 13480 17
imp 13481 89
imp 496 13482
imp 13483 89
imp 13484 89
imp 1919 13485
imp 13486 89
imp 13487 89
imp 2889 13488
imp 13489 89
imp 13490 89
imp 2853 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 2820 13505
imp 13506 89
imp 13479 13507
imp 13508 89
imp 977 2929
all 13510
all 13511
imp 13512 1012
imp 13513 89
imp 13514 89
imp 350 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
* 1451 5
* 1451 1
= 13524 13525
imp 13526 89
imp 13523 13527
imp 13528 89
imp 13529 89
imp 13509 13530
imp 13531 89
imp 13532 89
imp 13477 13533
imp 13534 89
imp 13535 89
imp 13465 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
spec 13456 5 4510
= 4612 285
imp 13543 89
all 13544
imp 13545 89
= 1263 292
imp 13546 13547
= 286 265
imp 13549 89
all 13550
imp 13551 89
imp 13552 302
imp 13553 89
imp 13548 13554
imp 13555 89
* 394 461
s 13557
= 248 13558
imp 13559 89
all 13560
imp 13561 89
* 1 13558
+ 13563 112
= 762 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13562 13569
imp 13570 89
= 1855 265
imp 13572 89
all 13573
imp 13574 89
imp 13575 331
= 432 2183
imp 13577 89
all 13578
imp 13579 89
+ 2188 127
= 17 13581
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
imp 13580 13586
imp 13587 89
imp 13588 89
imp 2181 13589
imp 13590 89
imp 13591 89
imp 350 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 502
imp 13601 89
imp 13602 89
imp 1892 13603
imp 13604 89
imp 13605 89
imp 10889 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13546 13620
imp 13621 89
imp 13576 13622
imp 13623 89
= 82 82
imp 13625 89
imp 13194 13626
imp 13627 89
imp 13628 89
imp 13624 13629
imp 13630 89
imp 13631 89
imp 13571 13632
imp 13633 89
imp 13634 89
imp 13556 13635
imp 13636 89
spec 13539 1 4510
mp 13556 4510 4510
mp 13571 4510 4510
mp 13624 4510 4510
mp 13194 4510 4510
refl 82
law 13643
mp 13625 13642 13644
intro 13645
mp 13628 13641 13646
intro 13647
mp 13631 13640 13648
intro 13649
mp 13634 13639 13650
intro 13651
mp 13637 13638 13652
intro 13653
mp 13541 13542 13654
intro 13655
mp 13458 13459 13656
intro 13657
mp 13391 13392 13658
intro 13659
mp 13346 13347 13660
intro 13661
mp 13319 4510 13662
intro 13663
gen 13664
mp 13196 13215 13665
intro 13666
dne 13667
mp 13180 4510 13668
intro 13669
gen 13670
mp 13142 13177 13671
intro 13672
dne 13673
mp 13096 4510 13674
intro 13675
gen 13676
mp 13076 13093 13677
intro 13678
dne 13679
mp 13062 4510 13680
intro 13681
gen 13682
mp 13043 13061 13683
intro 13684
dne 13685
gen 13686
gen 13687
gen 13688
gen 13689
gen 13690
mp 2974 13028 13691
intro 13692
imp 2780 2064
imp 13694 89
imp 13695 89
imp 350 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 2814 13707
all 13708
* 5 292
s 13710
+ 13711 1
= 13712 376
imp 13713 89
all 13714
imp 13715 89
+ 381 13710
= 127 13717
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13716 13722
imp 13723 89
imp 370 13724
imp 1363 13725
all 13726
all 13727
imp 13728 2049
imp 13729 89
imp 13730 89
imp 350 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
ind 2814
spec 13740 51 4510
spec 2762 1 4510
mp 2762 13744 13745
intro 13746
mp 13742 13743 13747
= 169 307
imp 13749 89
all 13750
imp 13751 89
imp 13752 993
all 13753
all 13754
imp 10160 89
imp 13755 13756
imp 13757 89
imp 13758 89
imp 350 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
* 1 17
spec 13768 13771 4510
imp 2079 993
all 13773
all 13774
imp 13775 2098
imp 13776 89
imp 13777 89
imp 350 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
* 112 292
s 13787
+ 13788 1
= 13789 3300
imp 13790 89
all 13791
imp 13792 89
+ 3305 13787
= 17 13794
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 13793 13799
imp 13800 89
imp 13801 89
imp 13755 13802
imp 13803 89
imp 13804 89
imp 350 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13786 13813
* 5 762
s 13815
+ 13816 1
= 13817 376
imp 13818 89
all 13819
imp 13820 89
+ 381 13815
= 127 13822
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
imp 13821 13827
imp 13828 89
imp 370 13829
imp 1671 13830
all 13831
all 13832
imp 13833 1747
imp 13834 89
imp 13835 89
imp 350 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 1762 13830
all 13845
all 13846
* 112 285
s 13848
+ 13849 1
= 13850 821
imp 13851 89
all 13852
imp 13853 89
+ 826 13848
= 17 13855
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 13854 13860
imp 13861 89
imp 13862 89
imp 13847 13863
imp 13864 89
imp 13865 89
imp 350 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13844 13874
all 13875
spec 2810 17 4510
spec 13876 5 13877
spec 13814 1 13878
mp 2777 13879 4510
mp 2807 13772 13880
intro 13881
mp 13770 4510 13882
intro 13883
gen 13884
mp 2813 4510 13885
intro 13886
dne 13887
intro 13888
gen 13889
mp 13709 13748 13890
gen 13891
mp 2816 13693 13892
intro 13893
* 127 292
s 13895
+ 13896 1
= 13897 3300
imp 13898 89
all 13899
imp 13900 89
+ 3305 13895
= 17 13902
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 13901 13907
imp 13908 89
imp 13909 89
imp 13755 13910
imp 13911 89
imp 13912 89
imp 350 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
= 169 1272
imp 13922 89
all 13923
imp 13924 89
imp 13925 13830
all 13926
all 13927
* 265 285
s 13929
+ 13930 1
= 13931 3936
imp 13932 89
all 13933
imp 13934 89
+ 3941 13929
= 17 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
imp 13943 89
imp 13928 13944
imp 13945 89
imp 13946 89
imp 350 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13925 11587
all 13956
all 13957
imp 13958 89
imp 13943 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 11573 11603
all 13967
all 13968
imp 13969 89
imp 4992 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
* 17 127
spec 1700 247 11639
spec 13978 13979 13980
imp 11573 4956
all 13982
all 13983
* 292 461
s 13985
+ 13986 1
= 13987 3978
imp 13988 89
all 13989
imp 13990 89
+ 3983 13985
= 17 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
imp 13991 13997
imp 13998 89
imp 13999 89
imp 13984 14000
imp 14001 89
imp 14002 89
imp 350 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 11602 2929
all 14012
all 14013
* 285 762
s 14015
+ 14016 1
= 14017 3523
imp 14018 89
all 14019
imp 14020 89
+ 3528 14015
= 17 14022
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 14021 14027
imp 14028 89
imp 14029 89
imp 14014 14030
imp 14031 89
imp 14032 89
imp 350 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
= 112 343
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 342 14046
imp 14047 89
= 265 363
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 361 14053
imp 14054 89
= 265 4948
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 4947 14060
imp 14061 89
imp 14055 14062
imp 11573 14063
all 14064
all 14065
= 112 13992
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 13991 14071
imp 14072 89
imp 14073 89
imp 14066 14074
imp 14075 89
imp 14076 89
imp 14048 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
spec 14039 5 4510
spec 14080 1 4510
= 338 11788
imp 14085 89
all 14086
imp 14087 89
+ 11793 51
= 127 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14088 14094
imp 14095 89
= 231 469
imp 14097 89
all 14098
imp 14099 89
imp 11805 11839
spec 13957 0 4510
spec 14101 51 14102
spec 1044 265 4510
mp 14100 14103 14104
mp 14096 14105 4510
mp 350 4510 14106
= 5 285
imp 14108 89
* 374 265
s 14110
= 13817 14111
imp 14112 89
all 14113
imp 14114 89
* 1 14111
+ 14116 13815
= 292 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14115 14122
imp 14123 89
+ 374 1
= 14125 1272
imp 14126 89
all 14127
imp 14128 89
= 12254 763
imp 14130 89
all 14131
imp 14132 89
= 7 11866
imp 14134 89
all 14135
imp 14136 89
+ 11871 5
= 285 14138
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
imp 14137 14143
imp 14144 89
= 7 586
imp 14146 89
all 14147
imp 14148 89
+ 591 5
= 265 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 14149 14155
imp 14156 89
imp 14145 14157
imp 14133 14158
* 1 461
imp 1686 11586
imp 11602 14161
all 14162
spec 14163 6 4510
spec 14159 14160 14164
= 248 5
imp 14166 89
all 14167
imp 14168 89
= 12254 6
imp 14170 89
all 14171
imp 14172 89
imp 14169 14173
spec 175 6 4510
spec 14174 285 14175
mp 465 14176 4510
mp 14129 14165 14177
= 248 762
imp 14179 89
all 14180
imp 14181 89
= 4943 11866
imp 14183 89
all 14184
imp 14185 89
+ 11871 4941
= 285 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 14186 14192
imp 14193 89
imp 13074 14194
imp 14182 14195
* 374 285
s 14197
= 2916 14198
imp 14199 89
all 14200
imp 14201 89
* 1 14198
+ 14203 2914
= 461 14204
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 14202 14209
imp 14210 89
imp 1686 14211
imp 1268 14212
all 14213
spec 14214 5 4510
spec 14196 1 14215
mp 465 14216 4510
all 14163
imp 2607 1719
all 14219
all 14220
= 248 763
imp 14222 89
all 14223
imp 14224 89
imp 715 13074
imp 14225 14226
imp 14221 14227
* 168 762
s 14229
= 7 14230
imp 14231 89
all 14232
imp 14233 89
* 1 14230
+ 14235 5
= 333 14236
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 14234 14241
imp 14242 89
imp 14243 1686
imp 2274 14244
all 14245
all 14246
imp 11586 1686
imp 11602 14248
imp 14247 14249
all 14250
* 168 333
s 14252
= 7 14253
imp 14254 89
all 14255
imp 14256 89
* 1 14253
+ 14258 5
= 294 14259
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 14257 14264
imp 14265 89
imp 14266 1718
imp 1590 14267
all 14268
all 14269
imp 1605 1718
imp 1726 14271
imp 14270 14272
all 14273
all 14274
* 168 294
s 14276
= 7 14277
imp 14278 89
all 14279
imp 14280 89
* 1 14277
+ 14282 5
= 287 14283
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
imp 14281 14288
imp 14289 89
= 333 1598
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
imp 1596 14295
imp 14296 89
imp 14290 14297
imp 1590 14298
all 14299
all 14300
= 461 1646
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
imp 1644 14306
imp 14307 89
imp 14308 14243
imp 1726 14309
imp 14301 14310
all 14311
all 14312
all 14313
* 168 287
s 14315
= 7 14316
imp 14317 89
all 14318
imp 14319 89
* 1 14316
+ 14321 5
= 308 14322
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 14320 14327
imp 14328 89
imp 14329 1605
imp 1590 14330
all 14331
all 14332
imp 1733 14266
imp 1726 14334
imp 14333 14335
all 14336
all 14337
all 14338
all 14339
= 315 1711
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 1709 14345
imp 14346 89
imp 14347 1605
imp 1590 14348
all 14349
all 14350
= 287 1598
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
imp 1596 14356
imp 14357 89
imp 1733 14358
imp 1726 14359
imp 14351 14360
all 14361
all 14362
all 14363
all 14364
all 14365
spec 1742 265 4510
spec 14366 127 14367
spec 14340 112 14368
spec 14314 17 14369
spec 14275 307 14370
spec 14251 5 14371
spec 14228 1 14372
mp 14218 14373 4510
mp 13925 14374 4510
mp 370 14375 4510
mp 11586 14217 14376
mp 14124 14178 14377
intro 14378
= 25 461
imp 14380 89
all 14381
imp 14382 89
= 17 1
imp 14384 89
imp 14385 14169
imp 121 14386
spec 210 5 4510
spec 14387 285 14388
= 248 6
imp 14390 89
all 14391
imp 14392 89
imp 14393 121
spec 1409 5 4510
spec 14394 285 14395
mp 13925 14396 4510
mp 14383 14389 14397
mp 14109 14398 4510
mp 465 14379 14399
mp 13829 4510 14400
intro 14401
* 17 333
s 14403
+ 14404 1
s 6
* 14406 127
s 14407
= 14405 14408
imp 14409 89
all 14410
imp 14411 89
* 1 14408
+ 14413 14403
= 265 14414
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 14412 14419
imp 14420 89
subst 4213 5 285 4510 4521
* 2611 127
s 14423
= 4943 14424
imp 14425 89
all 14426
imp 14427 89
* 1 14424
+ 14429 4941
= 265 14430
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 14428 14435
imp 14436 89
* 1272 112
s 14438
= 7 14439
imp 14440 89
all 14441
imp 14442 89
* 1 14439
+ 14444 5
= 127 14445
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
imp 14443 14450
imp 14451 89
= 1855 14439
imp 14453 89
all 14454
imp 14455 89
+ 14444 285
= 127 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14456 14462
imp 14463 89
* 763 127
s 14465
= 2847 14466
imp 14467 89
all 14468
imp 14469 89
* 1 14466
+ 14471 461
= 265 14472
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14470 14477
imp 14478 89
= 7 14466
imp 14480 89
all 14481
imp 14482 89
+ 14471 5
= 265 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 14483 14489
imp 14490 89
= 285 1
imp 14491 14492
imp 14479 14493
* 846 265
s 14495
= 169 14496
imp 14497 89
all 14498
imp 14499 89
* 1 14496
+ 14501 17
= 292 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 14500 14507
imp 14508 89
= 7 14496
imp 14510 89
all 14511
imp 14512 89
+ 14501 5
= 292 14514
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 14513 14519
imp 14520 89
imp 14521 104
imp 14509 14522
all 14523
imp 13074 104
imp 11864 14525
all 14526
all 14527
= 461 277
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 275 14533
imp 14534 89
= 461 708
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 707 14540
imp 14541 89
imp 14542 104
imp 14535 14543
all 14544
all 14545
all 14546
spec 721 112 4510
spec 14547 17 14548
spec 14528 285 14549
spec 14524 292 14550
spec 14494 1 14551
* 1272 265
s 14553
= 1855 14554
imp 14555 89
all 14556
imp 14557 89
* 1 14554
+ 14559 285
= 292 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 14558 14565
imp 14566 89
* 763 292
s 14568
= 7 14569
imp 14570 89
all 14571
imp 14572 89
* 1 14569
+ 14574 5
= 285 14575
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
imp 14573 14580
imp 14581 89
imp 14582 14491
imp 12879 14583
spec 14163 285 4510
spec 14584 292 14585
mp 12875 14586 12914
mp 14567 14587 4510
mp 14464 14552 14588
= 169 1519
imp 14590 89
all 14591
imp 14592 89
* 1 1519
+ 14594 17
= 265 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 14593 14600
imp 14601 89
subst 14602 5 285 4510 4510
mp 14452 14589 14603
subst 14437 292 1 14604 4510
subst 14421 285 5 14422 14605
mp 13829 4510 14606
intro 14607
mp 14109 14402 14608
intro 14609
dne 14610
intro 14611
intro 14612
gen 14613
gen 14614
mp 13928 4510 14615
mp 13943 14616 4510
intro 14617
mp 13946 14107 14618
intro 14619
mp 13949 14084 14620
intro 14621
mp 14082 14083 14622
intro 14623
intro 14624
mp 13958 4510 4510
intro 14626
intro 14627
mp 13960 4510 14628
intro 14629
dne 14630
mp 13958 14625 14631
intro 14632
mp 13943 4510 4510
intro 14634
intro 14635
mp 13960 4510 14636
intro 14637
dne 14638
mp 13943 14633 14639
intro 14640
mp 13961 14641 4510
mp 14041 4510 14642
intro 14643
gen 14644
mp 13963 4510 14645
intro 14646
dne 14647
mp 14011 4510 14648
intro 14649
gen 14650
mp 13966 13981 14651
intro 14652
dne 14653
intro 14654
mp 264 4510 4510
intro 14656
intro 14657
mp 2767 4510 14658
intro 14659
dne 14660
mp 264 14655 14661
intro 14662
mp 2766 4510 4510
intro 14664
intro 14665
mp 2767 4510 14666
intro 14667
dne 14668
mp 2766 14663 14669
intro 14670
mp 2768 4510 4510
intro 14672
intro 14673
mp 2770 4510 14674
intro 14675
dne 14676
mp 2768 14671 14677
intro 14678
mp 350 4510 4510
intro 14680
intro 14681
mp 2770 4510 14682
intro 14683
dne 14684
mp 350 14679 14685
intro 14686
mp 2771 14687 4510
mp 13955 4510 14688
intro 14689
gen 14690
mp 2773 4510 14691
intro 14692
dne 14693
mp 13921 4510 14694
intro 14695
gen 14696
mp 2776 4510 14697
intro 14698
dne 14699
intro 14700
gen 14701
gen 14702
gen 14703
mp 2811 13894 14704
intro 14705
= 51 343
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 342 14711
imp 14712 89
= 51 363
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 361 14718
imp 14719 89
* 5 127
s 14721
+ 14722 1
= 14723 376
imp 14724 89
all 14725
imp 14726 89
+ 381 14721
= 51 14728
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 14727 14733
imp 14734 89
imp 14720 14735
imp 1363 14736
all 14737
all 14738
imp 14713 89
imp 14739 14740
imp 14741 89
imp 14742 89
imp 14713 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
spec 2760 51 4510
* 51 51
s 14750
= 338 14751
imp 14752 89
all 14753
imp 14754 89
* 1 14751
+ 14756 51
= 51 14757
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 14755 14762
imp 14763 89
* 168 51
s 14765
= 7 14766
imp 14767 89
all 14768
imp 14769 89
* 1 14766
+ 14771 5
= 51 14772
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 14770 14777
imp 14778 89
* 5 112
s 14780
+ 14781 1
* 374 51
s 14783
= 14782 14784
imp 14785 89
all 14786
imp 14787 89
* 1 14784
+ 14789 14780
= 51 14790
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 14788 14795
imp 14796 89
imp 14779 14797
imp 1363 14798
all 14799
all 14800
imp 14764 89
imp 14801 14802
imp 14803 89
imp 14804 89
imp 14764 14805
imp 14806 89
spec 14746 51 4510
+ 337 0
= 14809 14751
spec 14753 0 4510
= 14809 1
+ 51 51
= 1 14751
= 14751 1
= 1 14813
= 14813 1
+ 51 0
s 14818
= 14819 193
add0 51
law 14821
refl 14819
law 14823
subst 14820 14818 51 14822 14824
addS 51 0
law 14826
subst 14817 14819 337 14825 14827
refl 14813
law 14829
subst 14816 14813 337 14828 14830
= 14751 193
spec 56 51 4510
refl 14751
law 14834
subst 14832 14750 51 14833 14835
subst 14815 337 14813 14831 14836
subst 14814 14751 14813 14837 14835
+ 14813 0
add0 14813
law 14840
+ 1 0
= 14809 14842
refl 14809
law 14844
subst 14843 337 14813 14831 14845
subst 14812 14839 14813 14841 14846
subst 14812 14813 14751 14838 14847
mp 14810 14811 14848
intro 14849
mp 14755 4510 14850
* 0 14751
+ 14852 51
= 51 14853
spec 14759 0 4510
= 1 14853
= 14853 1
+ 0 51
spec 3 51 4510
+ 1 51
= 14853 14860
= 14852 1
* 0 14813
spec 49 14813 4510
= 14852 48
refl 14852
law 14866
subst 14865 14751 14813 14837 14867
subst 14862 14863 0 14864 14868
refl 14853
law 14870
subst 14861 14852 0 14869 14871
subst 14857 14858 51 14859 14872
subst 14856 14853 51 14873 14871
mp 14854 14855 14874
intro 14875
mp 14761 14851 14876
intro 14877
mp 14764 4510 14878
= 169 17
imp 14880 89
all 14881
imp 14882 89
spec 181 5 4510
= 2 17
imp 14885 89
all 14886
imp 14887 89
= 248 0
imp 14889 89
all 14890
imp 14891 89
imp 97 14169
imp 14892 14893
= 432 17
imp 14895 89
all 14896
imp 14897 89
imp 108 12301
imp 14898 14899
all 14900
spec 125 6 4510
spec 14901 0 14902
spec 14894 5 14903
mp 1363 14904 4510
spec 97 5 4510
mp 14888 14905 14906
mp 14883 14884 14907
intro 14908
dne 14909
intro 14910
intro 14911
gen 14912
gen 14913
mp 14801 4510 14914
mp 14764 14915 14878
intro 14916
mp 14804 14879 14917
intro 14918
mp 14807 14808 14919
intro 14920
mp 14748 14749 14921
intro 14922
gen 14923
mp 2763 14706 14924
intro 14925
= 12254 17
imp 14927 89
all 14928
imp 14929 89
imp 14930 191
= 25 247
imp 14932 89
all 14933
imp 14934 89
= 1800 469
= 395 2613
imp 14937 89
all 14938
imp 14939 89
+ 2618 265
= 17 14941
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 14940 14946
imp 14947 89
imp 14948 89
imp 2610 14949
imp 14950 89
imp 14951 89
imp 350 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 2426
imp 14961 89
imp 14962 89
imp 14936 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14935 14977
imp 14978 89
imp 14931 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
all 14984
imp 2731 14985
all 14986
imp 1382 191
= 25 0
imp 14989 89
all 14990
imp 14991 89
= 1800 0
= 395 233
imp 14994 89
all 14995
imp 14996 89
+ 238 265
= 17 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 14997 15003
imp 15004 89
imp 15005 89
imp 1366 15006
imp 15007 89
imp 15008 89
imp 350 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 2426
imp 15018 89
imp 15019 89
imp 14993 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
imp 14992 15034
imp 15035 89
imp 14988 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
all 15041
ind 2731
imp 1386 1261
imp 216 89
all 15045
imp 15046 89
= 1263 0
imp 15017 1335
imp 15049 89
imp 15050 89
imp 15048 15051
imp 15052 89
imp 15053 89
all 15054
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
imp 15047 15065
imp 15066 89
imp 15044 15067
imp 15068 89
spec 15039 0 4510
imp 1386 15069
spec 1358 0 4510
spec 15071 1 15072
= 0 1
imp 15074 89
imp 15075 1386
imp 97 15076
spec 210 0 4510
spec 15077 1 15078
spec 97 1 4510
mp 97 15079 15080
refl 0
law 15082
subst 191 0 1 4510 15083
mp 191 4510 15084
intro 15085
mp 15075 15081 15086
mp 1386 15073 15087
mp 15069 15070 15088
intro 15089
mp 15041 4510 15090
intro 15091
imp 1386 1962
imp 15017 2570
imp 15094 89
imp 15095 89
imp 15048 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15047 15110
imp 15111 89
imp 15093 15112
imp 15113 89
spec 15039 51 4510
subst 4525 1 0 4510 4545
spec 2043 0 4510
subst 15114 0 1 15116 15117
mp 15114 15115 15118
intro 15119
mp 15041 4510 15120
intro 15121
mp 192 15092 15122
intro 15123
dne 15124
gen 15125
mp 15042 15043 15126
spec 198 1 4510
mp 192 15128 4510
= 2663 112
imp 15130 89
all 15131
imp 15132 89
imp 15133 191
= 113 249
imp 15135 89
all 15136
imp 15137 89
= 293 307
imp 2697 2538
imp 15140 89
imp 15141 89
imp 15139 15142
imp 15143 89
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15138 15156
imp 15157 89
imp 15134 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 14898 191
imp 2486 2426
imp 15165 89
imp 15166 89
imp 2821 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 13032 15181
imp 15182 89
imp 15164 15183
imp 15184 89
imp 15185 89
all 15186
= 395 17
imp 15188 89
all 15189
imp 15190 89
imp 15191 191
= 1800 461
imp 2208 2426
imp 15194 89
imp 15195 89
imp 15193 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 13047 15210
imp 15211 89
imp 15192 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
spec 15217 1 4510
= 2335 127
imp 15219 89
all 15220
imp 15221 89
imp 15222 191
= 128 394
imp 15224 89
all 15225
imp 15226 89
= 2173 1272
imp 2376 13119
imp 15229 89
imp 15230 89
imp 15228 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15227 15245
imp 15246 89
imp 15223 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
= 395 247
imp 15253 89
all 15254
imp 15255 89
imp 15256 191
= 248 265
imp 15258 89
all 15259
imp 15260 89
= 2602 461
imp 2208 2641
imp 15263 89
imp 15264 89
imp 15262 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 15261 15279
imp 15280 89
imp 15257 15281
imp 15282 89
imp 15283 89
all 15284
= 7095 17
imp 15286 89
all 15287
imp 15288 89
imp 15289 191
= 25 292
imp 15291 89
all 15292
imp 15293 89
imp 13116 2426
imp 15295 89
imp 15296 89
imp 10181 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15294 15311
imp 15312 89
imp 15290 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
spec 15318 6 4510
+ 3934 1
= 15320 265
imp 15321 89
all 15322
imp 15323 89
imp 15324 191
= 4612 469
imp 15326 89
all 15327
imp 15328 89
= 10888 763
= 169 2862
imp 15331 89
all 15332
imp 15333 89
imp 15334 390
all 15335
all 15336
= 395 5895
imp 15338 89
all 15339
imp 15340 89
+ 5900 265
= 17 15342
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 15341 15347
imp 15348 89
imp 15349 89
imp 15337 15350
imp 15351 89
imp 15352 89
imp 350 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 13600 2309
imp 15362 89
imp 15363 89
imp 15361 15364
imp 15365 89
imp 15366 89
imp 15330 15367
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
imp 15378 89
all 15379
imp 15380 89
imp 15329 15381
imp 15382 89
imp 15325 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 15222 216
imp 2235 2383
imp 15390 89
imp 15391 89
imp 2376 15392
imp 15393 89
imp 15394 89
imp 15228 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15227 15409
imp 15410 89
imp 15389 15411
imp 15412 89
spec 15386 8 4510
= 15320 5
imp 15415 89
all 15416
imp 15417 89
= 18 0
imp 15418 15419
= 1263 763
* 59 11544
= 15422 17
imp 15423 89
imp 496 15424
imp 15425 89
imp 15426 89
imp 1326 15427
imp 15428 89
imp 15429 89
imp 15361 15430
imp 15431 89
imp 15432 89
imp 15421 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 4279 15447
imp 15448 89
imp 15420 15449
imp 15450 89
= 1 127
refl 112
law 15453
subst 15452 112 168 4510 15454
= 395 112
imp 15456 89
all 15457
imp 15458 89
imp 15459 331
= 113 265
imp 15461 89
all 15462
imp 15463 89
imp 2208 2513
imp 15465 89
imp 15466 89
imp 3155 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 15464 15481
imp 15482 89
imp 15460 15483
imp 15484 89
imp 13100 13478
imp 2235 13485
imp 15487 89
imp 15488 89
imp 13116 15489
imp 15490 89
imp 15491 89
imp 10636 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 13105 15506
imp 15507 89
imp 15486 15508
imp 15509 89
= 7095 249
imp 15511 89
all 15512
imp 15513 89
imp 15514 191
= 432 292
imp 15516 89
all 15517
imp 15518 89
= 2269 762
imp 13116 2312
imp 15521 89
imp 15522 89
imp 15520 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15519 15537
imp 15538 89
imp 15515 15539
imp 15540 89
= 15320 249
imp 15542 89
all 15543
imp 15544 89
imp 15545 14989
= 432 469
imp 15547 89
all 15548
imp 15549 89
= 2269 763
+ 292 127
* 59 15552
= 15553 17
imp 15554 89
imp 496 15555
imp 15556 89
imp 15557 89
imp 2305 15558
imp 15559 89
imp 15560 89
imp 15361 15561
imp 15562 89
imp 15563 89
imp 15551 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15550 15578
imp 15579 89
imp 15546 15580
imp 15581 89
imp 15541 15582
imp 15510 15583
= 1855 394
imp 15585 89
all 15586
imp 15587 89
imp 15588 191
= 395 285
imp 15590 89
all 15591
imp 15592 89
+ 1272 112
= 15594 333
= 432 2351
imp 15596 89
all 15597
imp 15598 89
+ 2356 127
= 17 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 15599 15605
imp 15606 89
imp 15607 89
imp 2348 15608
imp 15609 89
imp 15610 89
imp 350 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
imp 15619 2309
imp 15620 89
imp 15621 89
imp 1892 15622
imp 15623 89
imp 15624 89
imp 15595 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15593 15639
imp 15640 89
imp 15589 15641
imp 15642 89
+ 3976 1
= 15644 394
imp 15645 89
all 15646
imp 15647 89
imp 15648 216
= 395 307
imp 15650 89
all 15651
imp 15652 89
= 15594 846
= 169 3195
imp 15655 89
all 15656
imp 15657 89
imp 15658 390
all 15659
all 15660
imp 7167 89
imp 15661 15662
imp 15663 89
imp 15664 89
imp 350 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15619 2383
imp 15674 89
imp 15675 89
imp 15673 15676
imp 15677 89
imp 15678 89
imp 15654 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
imp 15653 15693
imp 15694 89
imp 15649 15695
imp 15696 89
imp 15643 15697
imp 13624 15698
all 15699
= 2847 112
imp 15701 89
all 15702
imp 15703 89
imp 15704 331
= 113 461
imp 15706 89
all 15707
imp 15708 89
imp 2889 2513
imp 15710 89
imp 15711 89
imp 295 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15709 15726
imp 15727 89
imp 15705 15728
imp 15729 89
= 2847 247
imp 15731 89
all 15732
imp 15733 89
imp 15734 191
= 248 461
imp 15736 89
all 15737
imp 15738 89
= 2602 294
imp 2889 2641
imp 15741 89
imp 15742 89
imp 15740 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15739 15757
imp 15758 89
imp 15735 15759
imp 15760 89
+ 3521 1
= 15762 247
imp 15763 89
all 15764
imp 15765 89
imp 15766 216
= 248 1272
imp 15768 89
all 15769
imp 15770 89
= 2602 1076
= 169 4280
imp 15773 89
all 15774
imp 15775 89
imp 15776 390
all 15777
all 15778
imp 8200 89
imp 15779 15780
imp 15781 89
imp 15782 89
imp 350 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 15791 2700
imp 15792 89
imp 15793 89
imp 15772 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 15771 15808
imp 15809 89
imp 15767 15810
imp 15811 89
imp 15761 15812
imp 15730 15813
all 15814
all 15815
spec 2726 127 4510
spec 15816 17 15817
spec 15700 5 15818
spec 15584 1 15819
mp 15485 15820 4510
mp 15283 15821 4510
subst 15451 168 112 15455 15822
mp 15413 15414 15823
intro 15824
mp 15388 4510 15825
intro 15826
gen 15827
mp 15285 15319 15828
intro 15829
dne 15830
mp 15252 4510 15831
intro 15832
gen 15833
mp 15187 15218 15834
intro 15835
dne 15836
mp 15163 4510 15837
intro 15838
gen 15839
mp 196 15129 15840
intro 15841
dne 15842
mp 14984 4510 15843
intro 15844
= 14125 5
imp 15846 89
all 15847
imp 15848 89
imp 15849 1962
= 8 168
imp 15851 89
all 15852
imp 15853 89
= 1263 394
imp 11602 390
all 15856
all 15857
imp 3536 89
imp 15858 15859
imp 15860 89
imp 15861 89
imp 350 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
all 15868
imp 15869 89
imp 15870 2570
imp 15871 89
imp 15872 89
imp 15855 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15854 15887
imp 15888 89
imp 15850 15889
imp 15890 89
spec 14982 51 4510
= 12254 5
imp 15893 89
all 15894
imp 15895 89
imp 15896 1962
= 8 247
imp 15898 89
all 15899
imp 15900 89
= 1263 469
imp 14960 2570
imp 15903 89
imp 15904 89
imp 15902 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 15901 15919
imp 15920 89
imp 15897 15921
imp 15922 89
spec 2043 6 4510
subst 15923 0 1 15116 15924
mp 15891 15892 15925
intro 15926
mp 14984 4510 15927
intro 15928
mp 192 15845 15929
intro 15930
dne 15931
gen 15932
intro 15933
gen 15934
mp 14987 15127 15935
mp 2732 14926 15936
intro 15937
imp 2456 89
= 112 17
imp 15940 89
= 17 112
imp 15942 89
imp 4209 89
imp 15944 12301
imp 1638 15945
spec 210 17 4510
spec 15946 112 15947
= 395 5
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
= 8 265
imp 15954 89
all 15955
imp 15956 89
imp 15953 15957
spec 2047 112 4510
spec 15958 17 15959
mp 15939 15960 4510
mp 2461 15948 15961
= 1 112
refl 17
law 15964
subst 15963 17 112 4510 15965
mp 15940 4510 15966
intro 15967
mp 15943 15962 15968
imp 2339 15419
imp 2305 15427
imp 15971 89
imp 15972 89
imp 2376 15973
imp 15974 89
imp 15975 89
imp 2341 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 644 15990
imp 15991 89
imp 15970 15992
imp 15993 89
imp 2263 331
imp 2305 502
imp 15996 89
imp 15997 89
imp 2208 15998
imp 15999 89
imp 16000 89
imp 2270 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 2268 16015
imp 16016 89
imp 15995 16017
imp 16018 89
imp 2167 13478
imp 2208 15489
imp 16021 89
imp 16022 89
imp 2174 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 2172 16037
imp 16038 89
imp 16020 16039
imp 16040 89
+ 249 5
= 16042 265
= 7095 265
imp 16044 89
all 16045
imp 16046 89
imp 16047 302
= 4612 292
imp 16049 89
all 16050
imp 16051 89
= 10888 762
* 59 285
= 16054 17
imp 16055 89
imp 496 16056
imp 16057 89
imp 16058 89
imp 13600 16059
imp 16060 89
imp 16061 89
imp 13116 16062
imp 16063 89
imp 16064 89
imp 16053 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16052 16079
imp 16080 89
imp 16048 16081
imp 16082 89
= 7095 394
imp 16084 89
all 16085
imp 16086 89
imp 16087 191
= 395 292
imp 16089 89
all 16090
imp 16091 89
= 15594 762
imp 13116 15622
imp 16094 89
imp 16095 89
imp 16093 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16092 16110
imp 16111 89
imp 16088 16112
imp 16113 89
= 15320 394
imp 16115 89
all 16116
imp 16117 89
= 113 0
imp 16118 16119
= 395 469
imp 16121 89
all 16122
imp 16123 89
= 15594 763
+ 285 127
* 59 16126
= 16127 17
imp 16128 89
imp 496 16129
imp 16130 89
imp 16131 89
imp 15619 16132
imp 16133 89
imp 16134 89
imp 15361 16135
imp 16136 89
imp 16137 89
imp 16125 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 16124 16152
imp 16153 89
imp 16120 16154
imp 16155 89
imp 16114 16156
imp 16083 16157
imp 16043 16158
+ 394 17
= 16160 292
imp 1859 331
imp 1892 2892
imp 16163 89
imp 16164 89
imp 1868 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 1866 16179
imp 16180 89
imp 16162 16181
imp 16182 89
= 1855 469
imp 16184 89
all 16185
imp 16186 89
imp 16187 191
= 7095 285
imp 16189 89
all 16190
imp 16191 89
+ 763 112
= 16193 333
imp 7137 89
imp 15337 16195
imp 16196 89
imp 16197 89
imp 350 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 16206 2309
imp 16207 89
imp 16208 89
imp 1892 16209
imp 16210 89
imp 16211 89
imp 16194 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16192 16226
imp 16227 89
imp 16188 16228
imp 16229 89
= 15644 469
imp 16231 89
all 16232
imp 16233 89
imp 16234 216
= 7095 307
imp 16236 89
all 16237
imp 16238 89
= 16193 846
imp 16206 2383
imp 16241 89
imp 16242 89
imp 15673 16243
imp 16244 89
imp 16245 89
imp 16240 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16239 16260
imp 16261 89
imp 16235 16262
imp 16263 89
imp 16230 16264
imp 16183 16265
imp 16161 16266
all 16267
+ 469 17
= 16269 285
= 2847 285
imp 16271 89
all 16272
imp 16273 89
imp 16274 331
= 286 461
imp 16276 89
all 16277
imp 16278 89
= 334 294
imp 2889 505
imp 16281 89
imp 16282 89
imp 16280 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16279 16297
imp 16298 89
imp 16275 16299
imp 16300 89
= 2847 307
imp 16302 89
all 16303
imp 16304 89
imp 16305 191
= 1855 461
imp 16307 89
all 16308
imp 16309 89
+ 846 112
= 16311 294
imp 7225 89
imp 15661 16313
imp 16314 89
imp 16315 89
imp 350 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 2309
imp 16325 89
imp 16326 89
imp 2889 16327
imp 16328 89
imp 16329 89
imp 16312 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16310 16344
imp 16345 89
imp 16306 16346
imp 16347 89
= 15762 307
imp 16349 89
all 16350
imp 16351 89
imp 16352 216
= 1855 1272
imp 16354 89
all 16355
imp 16356 89
= 16311 1076
imp 16324 2383
imp 16359 89
imp 16360 89
imp 15791 16361
imp 16362 89
imp 16363 89
imp 16358 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16357 16378
imp 16379 89
imp 16353 16380
imp 16381 89
imp 16348 16382
imp 16301 16383
imp 16270 16384
all 16385
all 16386
= 2162 461
= 3181 127
imp 16389 89
all 16390
imp 16391 89
imp 16392 331
= 128 762
imp 16394 89
all 16395
imp 16396 89
= 2173 287
imp 3222 2238
imp 16399 89
imp 16400 89
imp 16398 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 16397 16415
imp 16416 89
imp 16393 16417
imp 16418 89
= 3181 249
imp 16420 89
all 16421
imp 16422 89
imp 16423 191
= 432 762
imp 16425 89
all 16426
imp 16427 89
= 2269 287
imp 3222 2312
imp 16430 89
imp 16431 89
imp 16429 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 16428 16446
imp 16447 89
imp 16424 16448
imp 16449 89
+ 2611 1
= 16451 249
imp 16452 89
all 16453
imp 16454 89
imp 16455 216
= 432 763
imp 16457 89
all 16458
imp 16459 89
= 2269 325
= 169 1093
imp 16462 89
all 16463
imp 16464 89
imp 16465 390
all 16466
all 16467
imp 7530 89
imp 16468 16469
imp 16470 89
imp 16471 89
imp 350 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16480 2386
imp 16481 89
imp 16482 89
imp 16461 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
imp 16460 16497
imp 16498 89
imp 16456 16499
imp 16500 89
imp 16450 16501
imp 16419 16502
imp 16388 16503
all 16504
all 16505
all 16506
spec 2414 127 4510
spec 16507 112 16508
spec 16387 1 16509
spec 16268 17 16510
spec 16159 5 16511
mp 2598 16512 4510
mp 16041 16513 4510
mp 16019 16514 4510
mp 15994 4510 16515
intro 16516
gen 16517
mp 2600 15969 16518
intro 16519
dne 16520
mp 2721 4510 16521
intro 16522
imp 2339 191
imp 2376 2312
imp 16525 89
imp 16526 89
imp 2341 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
all 16536
imp 16537 89
imp 16538 89
all 16539
imp 16540 89
imp 644 16541
imp 16542 89
imp 16524 16543
imp 16544 89
= 1 18
= 13 51
= 248 112
imp 16548 89
all 16549
imp 16550 89
imp 16551 1962
= 113 112
imp 16553 89
all 16554
imp 16555 89
= 293 292
imp 2510 2019
imp 16558 89
imp 16559 89
imp 1828 16560
imp 16561 89
imp 16562 89
imp 16557 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 16556 16577
imp 16578 89
imp 16552 16579
imp 16580 89
imp 16551 331
imp 1828 2513
imp 16583 89
imp 16584 89
imp 16557 16585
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
imp 16596 89
all 16597
imp 16598 89
imp 16556 16599
imp 16600 89
imp 16582 16601
imp 16602 89
= 432 127
imp 16604 89
all 16605
imp 16606 89
imp 16607 13478
= 128 127
imp 16609 89
all 16610
imp 16611 89
= 2173 285
imp 2486 15489
imp 16614 89
imp 16615 89
imp 16613 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16612 16630
imp 16631 89
imp 16608 16632
imp 16633 89
imp 16607 191
imp 2486 13119
imp 16636 89
imp 16637 89
imp 16613 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16612 16652
imp 16653 89
imp 16635 16654
imp 16655 89
imp 16656 14384
imp 16634 16657
= 395 265
imp 16659 89
all 16660
imp 16661 89
imp 16662 331
= 4612 265
imp 16664 89
all 16665
imp 16666 89
= 10888 461
imp 2208 13603
imp 16669 89
imp 16670 89
imp 16668 16671
imp 16672 89
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 16667 16685
imp 16686 89
imp 16663 16687
imp 16688 89
imp 16662 191
imp 2208 15364
imp 16691 89
imp 16692 89
imp 16668 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16667 16707
imp 16708 89
imp 16690 16709
imp 16710 89
imp 16711 104
imp 16689 16712
all 16713
= 7095 112
imp 16715 89
all 16716
imp 16717 89
imp 16718 331
= 113 292
imp 16720 89
all 16721
imp 16722 89
= 293 762
imp 13116 2513
imp 16725 89
imp 16726 89
imp 16724 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
all 16739
imp 16740 89
imp 16723 16741
imp 16742 89
imp 16719 16743
imp 16744 89
imp 16718 191
imp 13116 2538
imp 16747 89
imp 16748 89
imp 16724 16749
imp 16750 89
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
all 16761
imp 16762 89
imp 16723 16763
imp 16764 89
imp 16746 16765
imp 16766 89
imp 16767 104
imp 16745 16768
all 16769
all 16770
spec 2564 17 4510
spec 16771 17 16772
spec 16714 5 16773
spec 16658 51 16774
= 7 127
imp 16776 89
all 16777
imp 16778 89
imp 16779 13478
= 2173 127
imp 1989 15489
imp 16782 89
imp 16783 89
imp 16781 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 1638 16798
imp 16799 89
imp 16780 16800
imp 16801 89
subst 16802 112 17 4510 4510
mp 16603 16775 16803
spec 2591 17 4510
mp 16581 16804 16805
subst 4213 5 51 16806 4521
= 231 51
imp 2333 191
imp 2263 16809
imp 15315 191
imp 15289 16811
all 16812
spec 2451 112 4510
spec 16813 168 16814
spec 16810 1 16815
= 7 249
imp 16817 89
all 16818
imp 16819 89
subst 15452 112 17 4510 15454
spec 92 168 4510
subst 16820 17 112 16821 16822
mp 2596 16816 16823
mp 2662 16824 4510
subst 4525 1 0 16825 4545
subst 16808 0 1 16826 14822
subst 16547 51 5 16807 16827
refl 8
law 16829
subst 16546 8 51 16828 16830
imp 16820 1962
= 2269 127
imp 2305 2019
imp 16834 89
imp 16835 89
imp 1989 16836
imp 16837 89
imp 16838 89
imp 16833 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
imp 12301 16853
imp 16854 89
imp 16832 16855
imp 16856 89
= 247 193
refl 168
law 16859
subst 16858 17 112 16821 16860
spec 2591 168 4510
subst 16857 168 247 16861 16862
subst 16545 51 8 16831 16863
mp 2721 4510 16864
intro 16865
mp 15941 16523 16866
intro 16867
dne 16868
mp 2721 4510 16869
intro 16870
= 13 0
imp 2167 191
imp 2208 13119
imp 16874 89
imp 16875 89
imp 2174 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 2172 16890
imp 16891 89
imp 16873 16892
imp 16893 89
imp 16894 191
imp 2167 16895
spec 16813 17 16814
spec 16896 5 16897
mp 2456 16898 4510
mp 2534 16899 4510
subst 4213 5 0 16900 4521
= 2 0
= 113 247
imp 16903 89
all 16904
imp 16905 89
imp 1638 15952
imp 2167 16907
= 7095 5
imp 16909 89
all 16910
imp 16911 89
imp 108 16912
imp 15289 16913
all 16914
spec 125 247 4510
spec 16915 17 16916
spec 16908 168 16917
mp 2456 16918 4510
spec 102 17 4510
mp 16906 16919 16920
mp 2596 16816 16921
mp 2662 16922 4510
subst 4525 1 0 16923 4545
subst 16902 0 1 16924 4555
subst 16872 0 5 16901 16925
subst 16546 8 0 16926 16830
= 2335 5
imp 16928 89
all 16929
imp 16930 89
imp 16931 1261
= 8 394
imp 16933 89
all 16934
imp 16935 89
= 1263 1272
imp 2376 1335
imp 16938 89
imp 16939 89
imp 16937 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 16936 16954
imp 16955 89
imp 16932 16956
imp 16957 89
imp 16931 16958
spec 1358 247 4510
spec 16959 168 16960
= 2335 6
imp 16962 89
all 16963
imp 16964 89
imp 15952 16965
spec 175 247 4510
spec 16966 17 16967
mp 2456 16968 4510
mp 2667 16961 16969
subst 16545 0 8 16927 16970
mp 2721 4510 16971
intro 16972
mp 15939 16871 16973
intro 16974
dne 16975
intro 16976
intro 16977
gen 16978
gen 16979
gen 16980
gen 16981
mp 2727 15938 16982
intro 16983
spec 1798 1 4510
imp 14883 1962
= 25 17
imp 16987 89
all 16988
imp 16989 89
= 1800 265
imp 1852 2019
imp 16992 89
imp 16993 89
imp 1299 16994
imp 16995 89
imp 16996 89
imp 16991 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 16990 17011
imp 17012 89
imp 16986 17013
imp 17014 89
* 52 51
= 17016 1
+ 5 0
= 17018 5
+ 17 0
= 17020 17
= 2014 5
imp 17022 16581
imp 2060 17023
imp 2144 17024
imp 2144 17025
imp 17021 17026
+ 112 0
= 17028 112
imp 10617 89
imp 468 17030
imp 17031 89
imp 17032 89
imp 350 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 910 89
imp 468 17042
imp 17043 89
imp 17044 89
imp 350 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 16607 1962
imp 2235 2019
imp 17055 89
imp 17056 89
imp 2486 17057
imp 17058 89
imp 17059 89
imp 16613 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 16612 17074
imp 17075 89
imp 17054 17076
imp 17077 89
imp 2015 17078
imp 2060 17079
imp 17053 17080
imp 17041 17081
imp 17029 17082
all 17083
= 4620 127
imp 16662 1962
imp 13600 2019
imp 17087 89
imp 17088 89
imp 2208 17089
imp 17090 89
imp 17091 89
imp 16668 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
imp 16667 17106
imp 17107 89
imp 17086 17108
imp 17109 89
imp 2015 17110
imp 2060 17111
imp 1326 17112
imp 1989 17113
imp 17085 17114
all 17115
all 17116
= 7095 292
imp 17118 89
all 17119
imp 17120 89
imp 17121 1962
= 1862 292
imp 17123 89
all 17124
imp 17125 89
= 1867 762
imp 1919 2019
imp 17128 89
imp 17129 89
imp 13116 17130
imp 17131 89
imp 17132 89
imp 17127 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 17126 17147
imp 17148 89
imp 17122 17149
imp 17150 89
imp 2015 17151
imp 496 17152
imp 1852 17153
imp 1299 17154
imp 16991 17155
all 17156
all 17157
all 17158
= 1855 285
imp 17160 89
all 17161
imp 17162 89
imp 17163 1860
= 286 285
imp 17165 89
all 17166
imp 17167 89
= 334 333
imp 460 1925
imp 17170 89
imp 17171 89
imp 1892 17172
imp 17173 89
imp 17174 89
imp 17169 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
imp 17168 17189
imp 17190 89
imp 17164 17191
imp 17192 89
imp 1854 17193
imp 496 17194
imp 2510 17195
imp 1828 17196
imp 16557 17197
all 17198
all 17199
all 17200
all 17201
imp 2851 1860
imp 2889 1928
imp 17204 89
imp 17205 89
imp 2853 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 2820 17220
imp 17221 89
imp 17203 17222
imp 17223 89
imp 1854 17224
imp 496 17225
imp 1852 17226
imp 2486 17227
imp 2821 17228
all 17229
all 17230
all 17231
all 17232
all 17233
spec 1960 5 4510
spec 17234 5 17235
spec 17202 51 17236
spec 17159 0 17237
spec 17117 1 17238
spec 17084 1 17239
spec 17027 51 17240
add0 5
law 17242
mp 17019 17241 17243
mp 1758 17244 4510
mp 1758 17245 4510
mp 1378 17246 4510
* 5 51
* 17248 51
= 17249 1
spec 53 1 4510
= 17249 52
refl 17016
law 17253
subst 17252 52 1 17251 17254
subst 17250 52 1 17251 17255
mp 17017 17247 17256
mp 17015 4510 17257
intro 17258
gen 17259
mp 1797 16985 17260
intro 17261
dne 17262
gen 17263
mp 2592 16984 17264
intro 17265
imp 1271 13427
imp 17267 89
imp 17268 89
imp 350 17269
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
all 17278
spec 1798 127 4510
= 127 112
imp 496 89
all 17282
spec 1798 17 4510
= 265 127
= 69 193
imp 17286 89
all 17287
= 59 0
imp 17289 89
spec 198 59 4510
= 0 59
imp 1386 15075
spec 189 0 4510
spec 17293 59 17294
= 231 148
imp 17296 89
all 17297
imp 17298 89
imp 1386 17299
imp 1572 17300
spec 1393 5 4510
spec 17301 1 17302
imp 2211 862
imp 17304 89
imp 17305 89
imp 350 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 17314 1386
spec 2417 292 4510
spec 17315 5 17316
mp 2510 17317 4510
mp 1382 17303 17318
imp 1302 1012
imp 17320 89
imp 17321 89
imp 350 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 17330 1386
spec 2417 112 4510
spec 17331 1 17332
mp 496 17333 4510
mp 1386 17319 17334
mp 1390 17295 17335
= 1 69
refl 59
law 17338
subst 17337 59 0 4510 17339
mp 17292 17336 17340
intro 17341
mp 17290 17291 17342
= 292 265
* 292 193
* 265 193
= 17345 17346
* 285 193
= 17348 17345
= 285 292
imp 17349 17350
* 461 193
= 17352 221
imp 17353 6288
all 17354
spec 229 292 4510
spec 17355 265 17356
spec 17351 1 17357
* 285 1
* 292 1
= 17359 17360
* 285 1451
= 17362 1
* 69 292
* 265 69
* 1451 285
= 17366 1
= 127 1
* 69 265
* 1451 292
= 17370 1
* 17 265
* 5 17372
* 292 1451
= 1 17374
= 17374 1
* 5 17
* 265 17377
* 17 112
* 292 17379
= 17380 1
* 265 17
* 5 17382
* 292 112
* 17 17384
= 17385 70
* 1 292
= 17360 17387
spec 66 265 4510
spec 17388 17 17389
refl 17383
law 17391
subst 17386 17382 17372 17390 17392
* 2733 17
* 17 292
* 17395 1
* 17 17360
= 17396 17397
* 148 1
* 112 59
= 17399 17400
all 17401
spec 86 5 4510
spec 17402 265 17403
spec 17398 17 17404
* 6630 17
* 292 17
* 17407 112
= 17408 7023
spec 17388 5 17389
refl 17406
law 17411
subst 17409 6630 2733 17410 17412
= 1 17408
* 17407 1
* 292 70
= 17415 17416
* 285 5
* 17418 1
* 285 59
= 17419 17420
all 17421
spec 86 265 4510
spec 17422 5 17423
spec 17417 17 17424
subst 17414 17406 17378 17425 17412
subst 17381 17406 17394 17413 17426
subst 17381 17394 17383 17405 17427
subst 17381 17383 17373 17393 17428
= 17374 17360
= 1395 7023
spec 66 17 4510
spec 17431 5 17432
refl 17365
law 17434
subst 17430 69 17377 17433 17435
subst 17376 17378 17373 17429 17436
subst 17375 17365 17373 17437 17435
* 17377 265
* 17379 1
* 17 1395
= 17440 17441
spec 17402 17 17403
spec 17442 265 17443
= 17370 17387
refl 17369
law 17446
subst 17445 69 17377 17433 17447
subst 17371 17439 17373 17444 17448
subst 17371 17373 17365 17438 17449
= 1 17370
= 7095 2183
imp 17452 89
all 17453
imp 17454 89
+ 2188 292
= 17 17456
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
imp 17455 17461
imp 17462 89
imp 17463 89
imp 2181 17464
imp 17465 89
imp 17466 89
imp 350 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
all 17473
imp 17474 89
= 16126 461
= 3181 461
imp 17477 89
all 17478
imp 17479 89
imp 17480 13395
= 2823 762
imp 17482 89
all 17483
imp 17484 89
= 10666 287
* 59 762
= 17487 17
imp 17488 89
imp 496 17489
imp 17490 89
imp 17491 89
imp 10691 17492
imp 17493 89
imp 17494 89
imp 3222 17495
imp 17496 89
imp 17497 89
imp 17486 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17485 17512
imp 17513 89
imp 17481 17514
imp 17515 89
= 8007 762
imp 17517 89
all 17518
imp 17519 89
imp 17520 13350
= 3157 333
imp 17522 89
all 17523
imp 17524 89
= 10919 308
* 59 333
= 17527 17
imp 17528 89
imp 496 17529
imp 17530 89
imp 17531 89
imp 10944 17532
imp 17533 89
imp 17534 89
imp 10238 17535
imp 17536 89
imp 17537 89
imp 17526 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17525 17552
imp 17553 89
imp 17521 17554
imp 17555 89
+ 461 265
= 17557 762
= 1855 923
imp 17559 89
all 17560
imp 17561 89
+ 928 285
= 17 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17562 17568
imp 17569 89
imp 17570 89
imp 1895 17571
imp 17572 89
imp 17573 89
imp 350 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
* 1395 292
= 17583 127
imp 17277 17584
imp 17475 17585
imp 17582 17586
imp 17558 17587
imp 17556 17588
= 1077 333
imp 17590 89
all 17591
imp 17592 89
= 285 0
imp 17593 17594
= 6852 294
imp 17596 89
all 17597
imp 17598 89
= 12585 315
* 59 294
= 17601 17
imp 17602 89
imp 496 17603
imp 17604 89
imp 17605 89
imp 13272 17606
imp 17607 89
imp 17608 89
imp 1120 17609
imp 17610 89
imp 17611 89
imp 17600 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 17599 17626
imp 17627 89
imp 17595 17628
imp 17629 89
+ 762 292
= 17631 333
= 2847 435
imp 17633 89
all 17634
imp 17635 89
+ 440 461
= 17 17637
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
imp 17636 17642
imp 17643 89
imp 17644 89
imp 431 17645
imp 17646 89
imp 17647 89
imp 350 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
imp 1804 779
imp 17657 89
imp 17658 89
imp 350 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
all 17665
imp 17666 89
= 16054 265
imp 17667 17668
imp 1919 17669
imp 17656 17670
imp 17632 17671
imp 17630 17672
all 17673
= 326 294
imp 17675 89
all 17676
imp 17677 89
= 461 0
imp 17678 17679
= 1052 287
imp 17681 89
all 17682
imp 17683 89
+ 315 112
= 17685 335
= 432 1095
imp 17687 89
all 17688
imp 17689 89
+ 1100 127
= 17 17691
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 17690 17696
imp 17697 89
imp 17698 89
imp 1091 17699
imp 17700 89
imp 17701 89
imp 350 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
all 17708
imp 17709 89
* 59 287
= 17711 17
imp 17712 89
imp 496 17713
imp 17714 89
imp 17715 89
imp 17710 17716
imp 17717 89
imp 17718 89
imp 424 17719
imp 17720 89
imp 17721 89
imp 17686 17722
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
imp 17733 89
all 17734
imp 17735 89
imp 17684 17736
imp 17737 89
imp 17680 17738
imp 17739 89
+ 333 285
= 17741 294
imp 17314 1921
imp 460 17743
imp 2889 17744
imp 17742 17745
imp 17740 17746
all 17747
all 17748
= 3371 287
imp 17750 89
all 17751
imp 17752 89
= 762 0
imp 17753 17754
= 297 308
imp 17756 89
all 17757
imp 17758 89
= 12760 2854
* 59 308
= 17761 17
imp 17762 89
imp 496 17763
imp 17764 89
imp 17765 89
imp 12785 17766
imp 17767 89
imp 17768 89
imp 3413 17769
imp 17770 89
imp 17771 89
imp 17760 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 17759 17786
imp 17787 89
imp 17755 17788
imp 17789 89
imp 496 17488
imp 10691 17791
imp 3222 17792
imp 17486 17793
imp 17790 17794
all 17795
all 17796
all 17797
= 3009 308
imp 17799 89
all 17800
imp 17801 89
imp 17802 1860
= 3347 315
imp 17804 89
all 17805
imp 17806 89
= 12469 1092
imp 12494 1925
imp 17809 89
imp 17810 89
imp 3051 17811
imp 17812 89
imp 17813 89
imp 17808 17814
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
imp 17825 89
all 17826
imp 17827 89
imp 17807 17828
imp 17829 89
imp 17803 17830
imp 17831 89
imp 10944 2150
imp 10238 17833
imp 17526 17834
imp 17832 17835
all 17836
all 17837
all 17838
all 17839
= 3547 292
imp 17841 89
all 17842
imp 17843 89
imp 17844 1860
= 1862 335
imp 17846 89
all 17847
imp 17848 89
= 1867 396
imp 10502 1928
imp 17851 89
imp 17852 89
imp 17850 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
imp 17849 17867
imp 17868 89
imp 17845 17869
imp 17870 89
= 1800 315
imp 1120 2151
imp 17872 17873
imp 17871 17874
all 17875
all 17876
all 17877
all 17878
all 17879
spec 2160 461 4510
spec 17880 285 17881
spec 17840 265 17882
spec 17798 127 17883
spec 17749 112 17884
spec 17674 17 17885
spec 17589 5 17886
mp 17516 17887 4510
mp 17476 17888 4510
mp 17475 17889 4510
mp 2486 17890 4510
mp 1326 17891 4510
subst 17451 17369 112 17892 17447
subst 17368 17369 17365 17450 17893
imp 17480 13350
imp 10691 17532
imp 17896 89
imp 17897 89
imp 3222 17898
imp 17899 89
imp 17900 89
imp 17486 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 17485 17915
imp 17916 89
imp 17895 17917
imp 17918 89
imp 17520 17594
imp 10944 17606
imp 17921 89
imp 17922 89
imp 10238 17923
imp 17924 89
imp 17925 89
imp 17526 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17525 17940
imp 17941 89
imp 17920 17942
imp 17943 89
* 1395 285
= 17945 127
imp 17277 17946
imp 17475 17947
imp 17582 17948
imp 17558 17949
imp 17944 17950
imp 17593 17679
imp 13272 17716
imp 17953 89
imp 17954 89
imp 1120 17955
imp 17956 89
imp 17957 89
imp 17600 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17599 17972
imp 17973 89
imp 17952 17974
imp 17975 89
= 1920 265
imp 17667 17977
imp 1919 17978
imp 17656 17979
imp 17632 17980
imp 17976 17981
all 17982
imp 17678 17754
imp 17710 17766
imp 17985 89
imp 17986 89
imp 424 17987
imp 17988 89
imp 17989 89
imp 17686 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 17684 18004
imp 18005 89
imp 17984 18006
imp 18007 89
imp 17314 17488
imp 460 18009
imp 2889 18010
imp 17742 18011
imp 18008 18012
all 18013
all 18014
= 333 0
imp 17753 18016
* 59 315
= 18018 17
imp 18019 89
imp 496 18020
imp 18021 89
imp 18022 89
imp 12785 18023
imp 18024 89
imp 18025 89
imp 3413 18026
imp 18027 89
imp 18028 89
imp 17760 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 17759 18043
imp 18044 89
imp 18017 18045
imp 18046 89
imp 496 17528
imp 10691 18048
imp 3222 18049
imp 17486 18050
imp 18047 18051
all 18052
all 18053
all 18054
spec 17840 292 17882
spec 18055 127 18056
spec 18015 112 18057
spec 17983 17 18058
spec 17951 5 18059
mp 17919 18060 4510
mp 17476 18061 4510
mp 17475 18062 4510
mp 2486 18063 4510
mp 1326 18064 4510
subst 17367 112 17365 17894 18065
* 5 17395
= 1 17366
* 17377 292
spec 17442 292 17443
* 1 285
= 17366 18071
refl 17364
law 18073
subst 18072 69 17377 17433 18074
subst 17367 18069 18067 18070 18075
subst 18068 17364 18067 18076 18074
* 292 17377
* 285 17379
= 18079 1
* 5 17407
* 285 112
* 17 18082
= 18083 70
= 17359 18071
spec 66 292 4510
spec 18085 17 18086
refl 18081
law 18088
subst 18084 17407 17395 18087 18089
* 13710 17
* 17 285
* 18092 1
* 17 17359
= 18093 18094
spec 17402 292 17403
spec 18095 17 18096
* 292 5
* 18098 17
* 285 17
* 18100 112
= 18101 7023
spec 18085 5 18086
refl 18099
law 18104
subst 18102 18098 13710 18103 18105
= 1 18101
* 18100 1
* 285 70
= 18108 18109
* 461 5
* 18111 1
* 461 59
= 18112 18113
all 18114
spec 86 292 4510
spec 18115 5 18116
spec 18110 17 18117
subst 18107 18099 18078 18118 18105
subst 18080 18099 18091 18106 18119
subst 18080 18091 18081 18097 18120
subst 18080 18081 18067 18090 18121
= 17362 17359
* 292 69
refl 18124
law 18125
subst 18123 69 17377 17433 18126
subst 17363 18078 18067 18122 18127
subst 17363 18067 17364 18077 18128
subst 17363 17364 17365 18066 18129
subst 17361 69 193 4510 18130
mp 17347 17358 18131
mp 17344 4510 18132
intro 18133
gen 18134
mp 17288 17343 18135
intro 18136
dne 18137
mp 17285 4510 18138
intro 18139
gen 18140
mp 17283 17284 18141
intro 18142
dne 18143
mp 17281 4510 18144
intro 18145
gen 18146
mp 17279 17280 18147
intro 18148
dne 18149
mp 15940 4510 18150
intro 18151
gen 18152
mp 17279 17280 18153
intro 18154
dne 18155
mp 37 4510 18156
intro 18157
gen 18158
mp 2460 15961 18159
intro 18160
dne 18161
mp 104 4510 18162
intro 18163
spec 16896 1 16897
mp 2456 18165 4510
mp 2559 18166 4510
subst 4525 1 0 18167 4545
subst 14384 0 1 18168 16900
mp 104 4510 18169
intro 18170
mp 15939 18164 18171
intro 18172
dne 18173
intro 18174
intro 18175
gen 18176
gen 18177
gen 18178
gen 18179
mp 2565 17266 18180
intro 18181
mp 2423 4510 4510
intro 18183
intro 18184
mp 2446 4510 18185
intro 18186
dne 18187
mp 2422 18188 4510
intro 18189
intro 18190
gen 18191
gen 18192
gen 18193
mp 2452 18182 18194
intro 18195
imp 2075 1386
all 18197
imp 2417 18198
all 18199
imp 2060 1386
all 18201
ind 2417
spec 2062 1 4510
mp 2060 18204 4510
subst 4525 1 51 18205 4545
spec 1044 0 4510
subst 1386 51 1 18206 18207
intro 18208
gen 18209
mp 18202 18203 18210
imp 13752 390
all 18212
all 18213
imp 18214 13756
imp 18215 89
imp 18216 89
imp 350 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
= 5 663
imp 18226 89
imp 496 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 18225 18232
spec 2119 5 4510
spec 18233 1 18234
mp 2075 18235 4510
subst 4213 5 2110 4510 4521
= 231 247
imp 18238 89
all 18239
imp 18240 89
= 231 249
imp 18242 89
all 18243
imp 18244 89
= 231 250
imp 18246 89
all 18247
imp 18248 89
imp 1386 18249
imp 18245 18250
spec 1393 168 4510
spec 18251 1 18252
spec 1044 17 4510
mp 18241 18253 18254
imp 496 1386
spec 18256 1 4510
mp 2109 18257 4510
mp 1386 18255 18258
subst 1386 2110 5 18237 18259
intro 18260
mp 2111 4510 4510
intro 18262
intro 18263
mp 2113 4510 18264
intro 18265
dne 18266
mp 2111 18261 18267
intro 18268
mp 2109 4510 4510
intro 18270
intro 18271
mp 2113 4510 18272
intro 18273
dne 18274
mp 2109 18269 18275
intro 18276
mp 2114 18277 4510
mp 1382 4510 18278
intro 18279
gen 18280
mp 2116 18236 18281
intro 18282
dne 18283
intro 18284
gen 18285
intro 18286
gen 18287
mp 18200 18211 18288
mp 2418 18196 18289
intro 18290
imp 16118 15419
imp 15619 15427
imp 18293 89
imp 18294 89
imp 15361 18295
imp 18296 89
imp 18297 89
imp 16125 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 16124 18312
imp 18313 89
imp 18292 18314
imp 18315 89
= 6311 0
imp 16234 18317
* 59 11642
= 18319 17
imp 18320 89
imp 496 18321
imp 18322 89
imp 18323 89
imp 16206 18324
imp 18325 89
imp 18326 89
imp 15673 18327
imp 18328 89
imp 18329 89
imp 16240 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 16239 18344
imp 18345 89
imp 18318 18346
imp 18347 89
imp 16352 15048
* 59 11671
= 18350 17
imp 18351 89
imp 496 18352
imp 18353 89
imp 18354 89
imp 16324 18355
imp 18356 89
imp 18357 89
imp 15791 18358
imp 18359 89
imp 18360 89
imp 16358 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 16357 18375
imp 18376 89
imp 18349 18377
imp 18378 89
* 394 1
* 470 18380
* 18381 1263
* 307 17
= 18382 18383
+ 14439 1
= 18385 3523
imp 18386 89
all 18387
imp 18388 89
+ 3528 14438
= 17 18390
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 18389 18395
imp 18396 89
imp 18397 89
imp 15858 18398
imp 18399 89
imp 18400 89
imp 350 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
+ 14466 1
= 18410 2613
imp 18411 89
all 18412
imp 18413 89
+ 2618 14465
= 17 18415
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
imp 18414 18420
imp 18421 89
imp 18422 89
imp 2610 18423
imp 18424 89
imp 18425 89
imp 350 18426
imp 18427 89
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
+ 14496 1
= 18435 2280
imp 18436 89
all 18437
imp 18438 89
+ 2285 14495
= 17 18440
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
imp 18439 18445
imp 18446 89
imp 18447 89
imp 2277 18448
imp 18449 89
imp 18450 89
imp 350 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
+ 469 394
= 18460 307
+ 307 469
= 18462 1272
* 1076 292
s 18464
+ 18465 1
= 18466 2351
imp 18467 89
all 18468
imp 18469 89
+ 2356 18464
= 17 18471
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 18470 18476
imp 18477 89
imp 18478 89
imp 2348 18479
imp 18480 89
imp 18481 89
imp 350 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
= 248 2613
imp 18491 89
all 18492
imp 18493 89
+ 2618 112
= 17 18495
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 18494 18500
imp 18501 89
imp 18502 89
imp 2610 18503
imp 18504 89
imp 18505 89
imp 350 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
* 18383 1
* 18515 2377
= 18516 14438
= 16451 1272
imp 18518 89
all 18519
imp 18520 89
= 2377 0
imp 18521 18522
= 2847 763
imp 18524 89
all 18525
imp 18526 89
+ 1076 112
= 18528 325
imp 7409 89
imp 15779 18530
imp 18531 89
imp 18532 89
imp 350 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
+ 762 461
* 59 18542
= 18543 17
imp 18544 89
imp 496 18545
imp 18546 89
imp 18547 89
imp 18541 18548
imp 18549 89
imp 18550 89
imp 16480 18551
imp 18552 89
imp 18553 89
imp 18529 18554
imp 18555 89
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18527 18568
imp 18569 89
imp 18523 18570
imp 18571 89
imp 18517 18572
imp 18514 18573
imp 18459 18574
imp 18490 18575
imp 18463 18576
+ 1272 307
= 18578 763
* 325 285
s 18580
+ 18581 1
= 18582 5895
imp 18583 89
all 18584
imp 18585 89
+ 5900 18580
= 17 18587
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
imp 18586 18592
imp 18593 89
imp 18594 89
imp 15337 18595
imp 18596 89
imp 18597 89
imp 350 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
= 248 2280
imp 18607 89
all 18608
imp 18609 89
+ 2285 112
= 17 18611
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
imp 18610 18616
imp 18617 89
imp 18618 89
imp 2277 18619
imp 18620 89
imp 18621 89
imp 350 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
= 15422 14465
+ 2278 1
= 18632 763
imp 18633 89
all 18634
imp 18635 89
= 11544 0
imp 18636 18637
= 3181 846
imp 18639 89
all 18640
imp 18641 89
+ 325 112
= 18643 433
= 169 397
imp 18645 89
all 18646
imp 18647 89
imp 18648 390
all 18649
all 18650
imp 8832 89
imp 18651 18652
imp 18653 89
imp 18654 89
imp 350 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 7719 89
imp 16468 18664
imp 18665 89
imp 18666 89
imp 350 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
+ 333 762
* 59 18676
= 18677 17
imp 18678 89
imp 496 18679
imp 18680 89
imp 18681 89
imp 18675 18682
imp 18683 89
imp 18684 89
imp 18663 18685
imp 18686 89
imp 18687 89
imp 18644 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 18642 18702
imp 18703 89
imp 18638 18704
imp 18705 89
imp 18631 18706
imp 18630 18707
imp 15619 18708
imp 18606 18709
imp 18579 18710
all 18711
+ 763 1272
= 18713 846
imp 5263 89
imp 2348 18715
imp 18716 89
imp 18717 89
imp 350 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
+ 2349 1
= 18727 846
imp 18728 89
all 18729
imp 18730 89
= 11642 0
imp 18731 18732
= 8007 1076
imp 18734 89
all 18735
imp 18736 89
+ 433 112
= 18738 2862
= 169 3386
imp 18740 89
all 18741
imp 18742 89
imp 18743 390
all 18744
all 18745
imp 9250 89
imp 18746 18747
imp 18748 89
imp 18749 89
imp 350 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 8922 89
imp 18651 18759
imp 18760 89
imp 18761 89
imp 350 18762
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
+ 294 333
* 59 18771
= 18772 17
imp 18773 89
imp 496 18774
imp 18775 89
imp 18776 89
imp 18770 18777
imp 18778 89
imp 18779 89
imp 18758 18780
imp 18781 89
imp 18782 89
imp 18739 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 18737 18797
imp 18798 89
imp 18733 18799
imp 18800 89
imp 18320 18801
imp 18726 18802
imp 16206 18803
imp 15673 18804
imp 18714 18805
all 18806
all 18807
+ 5893 1
= 18809 1076
imp 18810 89
all 18811
imp 18812 89
= 11671 0
imp 18813 18814
= 1077 325
imp 18816 89
all 18817
imp 18818 89
+ 2862 112
= 18820 3195
= 169 3024
imp 18822 89
all 18823
imp 18824 89
imp 18825 390
all 18826
all 18827
imp 9667 89
imp 18828 18829
imp 18830 89
imp 18831 89
imp 350 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
imp 9340 89
imp 18746 18841
imp 18842 89
imp 18843 89
imp 350 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
+ 287 294
* 59 18853
= 18854 17
imp 18855 89
imp 496 18856
imp 18857 89
imp 18858 89
imp 18852 18859
imp 18860 89
imp 18861 89
imp 18840 18862
imp 18863 89
imp 18864 89
imp 18821 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
imp 18819 18879
imp 18880 89
imp 18815 18881
imp 18882 89
imp 18351 18883
imp 496 18884
imp 16324 18885
imp 15791 18886
imp 16358 18887
all 18888
all 18889
all 18890
+ 7152 1
= 18892 325
imp 18893 89
all 18894
imp 18895 89
imp 18896 1860
= 326 433
imp 18898 89
all 18899
imp 18900 89
+ 3195 112
= 18902 4280
= 169 3588
imp 18904 89
all 18905
imp 18906 89
imp 18907 390
all 18908
all 18909
* 5474 5
s 18911
= 395 18912
imp 18913 89
all 18914
imp 18915 89
* 1 18912
+ 18917 265
= 17 18918
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 18916 18923
imp 18924 89
imp 18925 89
imp 18910 18926
imp 18927 89
imp 18928 89
imp 350 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
imp 9757 89
imp 18828 18938
imp 18939 89
imp 18940 89
imp 350 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 18949 1925
imp 18950 89
imp 18951 89
imp 18937 18952
imp 18953 89
imp 18954 89
imp 18903 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18901 18969
imp 18970 89
imp 18897 18971
imp 18972 89
imp 1854 18973
imp 496 18974
imp 18541 18975
imp 16480 18976
imp 18529 18977
all 18978
all 18979
all 18980
all 18981
= 1800 433
= 4022 292
imp 18984 89
all 18985
imp 18986 89
imp 18987 1860
= 1862 2862
imp 18989 89
all 18990
imp 18991 89
= 1867 1093
imp 4064 1928
imp 18994 89
imp 18995 89
imp 18993 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
imp 18992 19010
imp 19011 89
imp 18988 19012
imp 19013 89
imp 1854 19014
imp 496 19015
imp 1852 19016
imp 18663 19017
imp 18983 19018
all 19019
all 19020
all 19021
all 19022
all 19023
spec 1960 307 4510
spec 19024 469 19025
spec 18982 1263 19026
spec 18891 394 19027
spec 18808 18383 19028
spec 18712 470 19029
spec 18577 18380 19030
= 18462 1
+ 469 265
s 19033
+ 307 292
s 19035
= 19036 193
refl 19034
law 19038
subst 19037 19033 285 4510 19039
+ 265 292
+ 51 19041
+ 51 19042
= 1 19036
= 19036 1
+ 19042 51
+ 292 285
+ 51 19047
+ 19048 51
= 19049 1
+ 19041 51
+ 51 19051
+ 19047 51
+ 51 19053
= 19054 231
= 19053 1
+ 51 292
+ 265 19057
+ 292 231
+ 51 1862
= 19059 19060
spec 6542 51 6543
spec 19061 292 19062
+ 292 51
+ 265 19064
+ 285 51
+ 292 19066
= 19067 1862
+ 1 285
= 286 19069
spec 15 292 4510
spec 19070 51 19071
refl 19065
law 19073
subst 19068 19064 19057 19072 19074
+ 19047 1
+ 292 286
= 19076 19077
+ 6294 1
= 19079 6539
all 19080
spec 23 265 4510
spec 19081 292 19082
spec 19078 51 19083
subst 19056 19065 19058 19075 19084
subst 19056 19058 19042 19063 19085
refl 19052
law 19087
subst 19055 19051 19042 19086 19088
+ 19048 1
+ 51 19076
= 19090 19091
+ 4599 1
+ 51 8
= 19093 19094
all 19095
spec 23 51 4510
spec 19096 19041 19097
spec 19092 51 19098
subst 19050 19052 19043 19089 19099
s 19042
= 1 19049
+ 19042 0
s 19103
+ 19048 0
s 19105
= 19106 193
add0 19042
law 19108
refl 19104
law 19110
subst 19107 19103 19042 19109 19111
addS 19042 0
law 19113
subst 19050 19104 19101 19112 19114
refl 19046
law 19116
subst 19102 19046 19101 19115 19117
= 19035 1
+ 19057 265
+ 51 285
+ 19121 292
= 19122 1
+ 51 11544
+ 51 11642
= 19125 231
spec 19070 265 19071
refl 19124
law 19128
subst 19126 11544 19041 19127 19129
+ 19121 1
+ 51 286
= 19131 19132
spec 19096 292 19097
spec 19133 265 19134
subst 19123 19124 19042 19130 19135
= 19035 6440
= 307 1
= 1 19066
= 19066 1
+ 292 0
s 19141
+ 285 0
s 19143
= 19144 193
add0 292
law 19146
refl 19142
law 19148
subst 19145 19141 292 19147 19149
addS 292 0
law 19151
subst 19140 19142 469 19150 19152
refl 19064
law 19154
subst 19139 19064 469 19153 19155
subst 19138 19064 19057 19072 19156
refl 19033
law 19158
subst 19137 469 19057 19157 19159
subst 19119 19120 19042 19136 19160
subst 19037 19033 19042 19161 19039
subst 19045 19101 19046 19118 19162
subst 19045 19046 19043 19100 19163
subst 19044 19034 19043 19164 19039
+ 19057 4568
+ 19121 19057
= 19167 1
+ 292 4568
+ 51 19169
+ 285 19057
+ 51 19171
= 19172 231
= 19171 1
+ 285 231
= 19175 19132
+ 461 8
+ 5 2823
= 19177 19178
all 19179
spec 34 292 4510
spec 19180 51 19181
spec 19176 265 19182
subst 19174 19124 19042 19130 19183
refl 19170
law 19185
subst 19173 19169 19042 19184 19186
spec 19133 4568 19134
subst 19168 19170 19043 19187 19188
+ 19057 394
+ 19121 469
= 19191 19131
= 469 1
spec 6441 51 6442
= 1 19064
= 19064 1
= 19142 193
add0 265
law 19198
refl 4623
law 19200
subst 19197 4622 265 19199 19201
addS 265 0
law 19203
subst 19196 4623 394 19202 19204
refl 4617
law 19206
subst 19195 4617 394 19205 19207
subst 19193 4617 4568 19194 19208
refl 19190
law 19210
subst 19192 394 4568 19209 19211
+ 1 469
= 18462 19213
refl 18460
law 19215
subst 19214 469 19057 19157 19216
subst 19032 19190 19166 19212 19217
subst 19032 19166 19043 19189 19218
subst 19032 19043 19034 19165 19219
subst 19032 19034 307 19040 19220
mp 18461 19031 19221
imp 2181 5123
imp 19223 89
imp 19224 89
imp 350 19225
imp 19226 89
imp 19227 89
all 19228
imp 19229 89
imp 19230 89
all 19231
imp 19232 89
* 1076 112
s 19234
+ 19235 1
= 19236 2351
imp 19237 89
all 19238
imp 19239 89
+ 2356 19234
= 17 19241
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
imp 19240 19246
imp 19247 89
imp 19248 89
imp 2348 19249
imp 19250 89
imp 19251 89
imp 350 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
imp 19233 19260
spec 1794 285 4510
spec 19261 17 19262
mp 2486 19263 4510
mp 18459 19222 19264
* 846 112
s 19266
+ 19267 1
= 19268 2280
imp 19269 89
all 19270
imp 19271 89
+ 2285 19266
= 17 19273
imp 19274 89
all 19275
imp 19276 89
imp 19277 89
imp 19272 19278
imp 19279 89
imp 19280 89
imp 2277 19281
imp 19282 89
imp 19283 89
imp 350 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
all 19290
imp 19291 89
imp 17314 19292
spec 1794 292 4510
spec 19293 5 19294
mp 2510 19295 4510
mp 18434 19265 19296
+ 12422 1
= 19298 2613
imp 19299 89
all 19300
imp 19301 89
+ 2618 12421
= 17 19303
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
imp 19302 19308
imp 19309 89
imp 19310 89
imp 2610 19311
imp 19312 89
imp 19313 89
imp 350 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 17667 19322
spec 1794 265 4510
spec 19323 1 19324
mp 17277 19325 4510
mp 18409 19297 19326
* 18383 470
* 19328 2377
= 19329 1
* 5 18380
* 19331 127
* 469 19332
* 470 1
* 19334 112
* 394 19335
+ 19333 19336
* 17 470
* 19338 265
* 307 19339
* 18383 5
* 19341 127
* 469 19342
+ 19340 19343
= 19344 1
* 469 17
* 394 17
+ 19346 19347
* 307 112
* 469 112
+ 19349 19350
* 193 112
= 19351 19352
= 1 461
= 1 19035
subst 19355 19033 285 4510 19159
refl 285
law 19357
subst 19354 285 19033 19356 19358
= 19351 1
+ 17372 17395
+ 17 19361
+ 17 19362
* 19034 17
* 19036 112
= 1 19365
= 19365 1
* 19043 17
+ 51 19048
* 19369 112
= 19370 1
* 19042 17
+ 11824 19372
* 19048 112
+ 4571 19374
= 19375 1
+ 17 19372
+ 112 19374
= 19378 113
= 19374 1
* 19041 17
+ 11824 19381
* 19047 112
+ 4571 19383
= 19384 1
+ 17 19381
+ 112 19383
= 19387 113
= 19383 1
+ 17382 17407
+ 17384 18082
= 19391 1
+ 17372 17407
+ 13787 18082
+ 13787 1
= 19394 19395
refl 19393
law 19397
subst 19396 17407 17395 18087 19398
+ 1 18082
= 19391 19400
refl 19390
law 19402
subst 19401 17382 17372 17390 19403
subst 19392 19393 19361 19399 19404
* 19047 1
+ 17360 17359
= 19406 19407
* 6294 1
+ 17359 59
= 19409 19410
all 19411
spec 80 265 4510
spec 19412 292 19413
spec 19408 17 19414
subst 19389 19390 19361 19405 19415
refl 19386
law 19417
subst 19388 19381 19361 19416 19418
+ 1 19383
= 19384 19420
spec 56 17 4510
refl 19382
law 19423
subst 19421 11824 17 19422 19424
subst 19385 19386 19362 19419 19425
* 19048 1
+ 55 19406
= 19427 19428
spec 4603 19041 4604
spec 19429 17 19430
subst 19380 19382 19362 19426 19431
refl 19377
law 19433
subst 19379 19372 19362 19432 19434
+ 1 19374
= 19375 19436
refl 19373
law 19438
subst 19437 11824 17 19422 19439
subst 19376 19377 19363 19435 19440
* 19369 1
+ 55 19427
= 19442 19443
spec 4603 19042 4604
spec 19444 17 19445
subst 19371 19373 19363 19441 19446
= 19365 7023
refl 19364
law 19449
subst 19448 19034 19043 19164 19450
subst 19367 19368 19363 19447 19451
subst 19366 19364 19363 19452 19450
+ 17 17395
+ 17 17372
+ 19454 19455
+ 112 13848
+ 112 13787
+ 19457 19458
= 19459 1
+ 17395 19455
+ 17 19461
+ 13848 19458
+ 112 19463
= 19464 113
= 19463 1
+ 17395 17372
+ 17 19467
+ 13848 13787
+ 112 19469
= 19470 113
+ 13848 1
+ 1 13848
= 19472 19473
spec 15 17395 4510
spec 19474 17372 19475
refl 19468
law 19477
subst 19471 19467 19361 19476 19478
+ 13848 113
+ 112 19472
= 19480 19481
* 127 461
+ 19483 8
+ 19483 1
+ 5 19485
= 19484 19486
all 19487
spec 34 17395 4510
spec 19488 17 19489
spec 19482 17372 19490
subst 19466 19468 19362 19479 19491
refl 19462
law 19493
subst 19465 19461 19362 19492 19494
+ 19457 1
= 19496 19481
+ 127 5
+ 19498 1
+ 127 8
= 19499 19500
all 19501
spec 23 17 4510
spec 19502 17395 19503
spec 19497 19455 19504
subst 19460 19462 19363 19495 19505
+ 19454 19347
+ 19457 19350
= 19508 19496
= 19350 1
* 4568 17
* 19057 112
= 19512 1
+ 11824 17382
+ 4571 17384
= 19515 1
+ 17 17382
+ 112 17384
= 19518 113
refl 19517
law 19520
subst 19519 17382 17372 17390 19521
+ 1 17384
= 19515 19523
refl 19514
law 19525
subst 19524 11824 17 19422 19526
subst 19516 19517 19455 19522 19527
* 19057 1
+ 55 17360
= 19529 19530
spec 4603 265 4604
spec 19531 17 19532
subst 19513 19514 19455 19528 19533
= 19350 7023
refl 19347
law 19536
subst 19535 394 4568 19209 19537
subst 19510 19511 19455 19534 19538
refl 19507
law 19540
subst 19509 19347 19455 19539 19541
+ 1 19350
= 19351 19543
= 19349 1
* 19057 17
* 19121 112
= 19547 1
+ 11824 17407
+ 4571 18082
= 19550 1
+ 17 17407
+ 112 18082
= 19553 113
refl 19552
law 19555
subst 19554 17407 17395 18087 19556
= 19550 19400
refl 19549
law 19559
subst 19558 11824 17 19422 19560
subst 19551 19552 19454 19557 19561
* 19121 1
+ 55 17359
= 19563 19564
spec 4603 292 4604
spec 19565 17 19566
subst 19548 19549 19454 19562 19567
= 19349 7023
refl 19346
law 19570
subst 19569 469 19057 19157 19571
subst 19545 19546 19454 19568 19572
refl 19348
law 19574
subst 19544 19346 19454 19573 19575
subst 19360 19507 19456 19542 19576
subst 19360 19456 19363 19506 19577
subst 19360 19363 19364 19453 19578
subst 19353 19033 285 19359 19579
* 307 1
+ 19581 19343
= 19582 19351
= 1 19339
+ 292 394
= 19585 285
imp 16274 1860
imp 2889 17172
imp 19588 89
imp 19589 89
imp 16280 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 16279 19604
imp 19605 89
imp 19587 19606
imp 19607 89
+ 285 469
= 19609 461
* 70 265
= 19611 112
imp 18514 19612
imp 2486 19613
imp 17475 19614
imp 19610 19615
imp 17516 19616
+ 461 307
= 19618 762
= 13480 127
imp 18630 19620
imp 13600 19621
imp 17582 19622
imp 19619 19623
imp 17556 19624
all 19625
+ 762 1272
= 19627 333
imp 18726 16055
imp 1919 19629
imp 1892 19630
imp 19628 19631
imp 17630 19632
all 19633
all 19634
imp 496 1921
imp 460 19636
imp 2889 19637
imp 16280 19638
imp 17740 19639
all 19640
all 19641
all 19642
imp 17753 1860
imp 12785 1925
imp 19645 89
imp 19646 89
imp 3413 19647
imp 19648 89
imp 19649 89
imp 17760 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
imp 17759 19664
imp 19665 89
imp 19644 19666
imp 19667 89
imp 10691 2150
imp 3222 19669
imp 17486 19670
imp 19668 19671
all 19672
all 19673
all 19674
all 19675
= 3009 292
imp 19677 89
all 19678
imp 19679 89
imp 19680 1860
= 1862 315
imp 19682 89
all 19683
imp 19684 89
= 1867 1092
imp 3051 1928
imp 19687 89
imp 19688 89
imp 19686 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 19685 19703
imp 19704 89
imp 19681 19705
imp 19706 89
= 1800 308
imp 10238 2151
imp 19708 19709
imp 19707 19710
all 19711
all 19712
all 19713
all 19714
all 19715
spec 2160 285 4510
spec 19716 292 19717
spec 19676 127 19718
spec 19643 394 19719
spec 19635 17 19720
spec 19626 5 19721
spec 19617 18380 19722
mp 19608 19723 4510
= 19609 1
subst 19355 19033 19042 19161 19159
= 19609 286
refl 19585
law 19728
subst 19727 394 4568 19209 19729
subst 19725 19169 19042 19184 19730
subst 19725 19042 19033 19726 19731
subst 19725 19033 285 4510 19732
mp 19586 19724 19733
mp 2486 19734 4510
mp 2510 19735 4510
mp 18409 19736 19326
refl 19332
law 19738
subst 19584 19332 17 19737 19739
* 469 1
+ 19349 19741
= 19742 19351
= 1 19342
= 19033 285
imp 16305 302
imp 16324 16059
imp 19747 89
imp 19748 89
imp 2889 19749
imp 19750 89
imp 19751 89
imp 16312 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
all 19764
imp 19765 89
imp 16310 19766
imp 19767 89
imp 19746 19768
imp 19769 89
= 3181 1272
imp 19771 89
all 19772
imp 19773 89
imp 19774 1860
= 2847 762
imp 19776 89
all 19777
imp 19778 89
= 18528 287
imp 18541 1925
imp 19781 89
imp 19782 89
imp 3222 19783
imp 19784 89
imp 19785 89
imp 19780 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
all 19798
imp 19799 89
imp 19779 19800
imp 19801 89
imp 19775 19802
imp 19803 89
= 19035 461
* 18515 127
= 19806 112
imp 17667 19807
imp 18459 19808
imp 17475 19809
imp 19805 19810
imp 19804 19811
= 8007 763
imp 19813 89
all 19814
imp 19815 89
imp 19816 13395
= 3181 333
imp 19818 89
all 19819
imp 19820 89
= 18643 308
imp 18675 17492
imp 19823 89
imp 19824 89
imp 10238 19825
imp 19826 89
imp 19827 89
imp 19822 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19821 19842
imp 19843 89
imp 19817 19844
imp 19845 89
+ 1272 285
= 19847 762
= 497 127
imp 17314 19849
imp 15619 19850
imp 17582 19851
imp 19848 19852
imp 19846 19853
all 19854
= 1077 846
imp 19856 89
all 19857
imp 19858 89
imp 19859 13350
= 8007 294
imp 19861 89
all 19862
imp 19863 89
= 18738 315
imp 18770 17532
imp 19866 89
imp 19867 89
imp 1120 19868
imp 19869 89
imp 19870 89
imp 19865 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
all 19883
imp 19884 89
imp 19864 19885
imp 19886 89
imp 19860 19887
imp 19888 89
+ 763 461
= 19890 333
imp 19233 13481
imp 16206 19892
imp 1892 19893
imp 19891 19894
imp 19889 19895
all 19896
all 19897
= 326 1076
imp 19899 89
all 19900
imp 19901 89
imp 19902 17594
= 1077 287
imp 19904 89
all 19905
imp 19906 89
= 18820 335
imp 18852 17606
imp 19909 89
imp 19910 89
imp 424 19911
imp 19912 89
imp 19913 89
imp 19908 19914
imp 19915 89
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 19907 19928
imp 19929 89
imp 19903 19930
imp 19931 89
imp 496 16055
imp 16324 19933
imp 2889 19934
imp 16312 19935
imp 19932 19936
all 19937
all 19938
all 19939
= 3371 325
imp 19941 89
all 19942
imp 19943 89
imp 19944 1860
= 326 308
imp 19946 89
all 19947
imp 19948 89
= 18902 2854
imp 3413 18952
imp 19951 89
imp 19952 89
imp 19950 19953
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
imp 19964 89
all 19965
imp 19966 89
imp 19949 19967
imp 19968 89
imp 19945 19969
imp 19970 89
imp 18541 2150
imp 3222 19972
imp 19780 19973
imp 19971 19974
all 19975
all 19976
all 19977
all 19978
spec 19716 469 19717
spec 19979 112 19980
spec 19940 265 19981
spec 19898 17 19982
spec 19855 470 19983
spec 19812 1 19984
mp 19770 19985 4510
mp 19745 19986 4510
mp 2486 19987 4510
mp 18434 19988 19296
mp 17277 19989 4510
refl 19335
law 19991
subst 19744 19335 17 19990 19992
subst 19743 17 19335 19993 19575
subst 19583 17 19332 19740 19994
subst 19345 19348 18383 19580 19995
* 1 14780
* 5 2781
* 1 19998
* 265 292
* 112 20000
* 5 20001
* 1 20002
* 5 13787
* 1 20004
* 1 14721
* 127 265
* 5 20007
* 1 20008
* 127 20000
* 5 20010
* 1 20011
* 5 13895
* 1 20013
+ 20012 20014
+ 20009 20015
+ 20006 20016
+ 20005 20017
+ 20003 20018
+ 19999 20019
+ 19997 20020
= 1 19344
+ 20003 20005
+ 19999 20023
+ 19997 20024
+ 20017 20025
* 17 20000
* 5 20027
* 292 285
* 265 20029
* 17 20030
* 5 20031
* 17 13929
* 5 20033
+ 20032 20034
+ 20028 20035
+ 17373 20036
* 5 13979
* 17 13895
* 5 20039
* 127 20029
* 17 20041
* 5 20042
* 127 285
* 17 20044
* 5 20045
+ 20043 20046
+ 20040 20047
+ 20038 20048
+ 20037 20049
= 20050 1
+ 20005 20016
+ 20003 20052
+ 19999 20053
+ 19997 20054
+ 20006 20055
+ 20046 20036
+ 20043 20057
+ 20040 20058
+ 20038 20059
+ 17373 20060
= 20061 1
+ 20006 20054
+ 19997 20063
+ 17373 20059
+ 20038 20065
+ 20038 1
= 20066 20067
= 20065 1
+ 20006 20053
+ 19999 20070
+ 17373 20058
+ 20040 20072
+ 20040 1
= 20073 20074
= 20072 1
+ 20006 20052
+ 20003 20077
+ 17373 20057
+ 20043 20079
+ 20043 1
= 20080 20081
+ 20046 1
+ 17373 20083
+ 17373 1
+ 20046 20085
= 20084 20086
* 17 13787
+ 20088 8
+ 20088 1
+ 5 20090
= 20089 20091
all 20092
spec 34 20006 4510
spec 20093 20005 20094
spec 20087 20016 20095
refl 20078
law 20097
subst 20082 20077 20018 20096 20098
+ 17373 20081
+ 20043 20085
= 20100 20101
spec 20093 20003 20094
spec 20102 20052 20103
subst 20076 20078 20019 20099 20104
refl 20071
law 20106
subst 20075 20070 20019 20105 20107
+ 17373 20074
+ 20040 20085
= 20109 20110
spec 20093 19999 20094
spec 20111 20053 20112
subst 20069 20071 20020 20108 20113
refl 20064
law 20115
subst 20068 20063 20020 20114 20116
+ 17373 20067
+ 20038 20085
= 20118 20119
spec 20093 19997 20094
spec 20120 20054 20121
subst 20062 20064 20021 20117 20122
+ 20016 20025
+ 20006 20124
+ 20036 20049
+ 17373 20126
= 20127 20085
= 20126 1
+ 20005 20015
+ 20003 20130
+ 19999 20131
+ 19997 20132
+ 20009 20133
+ 20046 20035
+ 20043 20135
+ 20040 20136
+ 20038 20137
+ 20028 20138
= 20139 1
+ 20009 20132
+ 19997 20141
+ 20028 20137
+ 20038 20143
= 20144 20067
= 20143 1
+ 20009 20131
+ 19999 20147
+ 20028 20136
+ 20040 20149
= 20150 20074
= 20149 1
+ 20009 20130
+ 20003 20153
+ 20028 20135
+ 20043 20155
= 20156 20081
+ 20028 20083
+ 20028 1
+ 20046 20159
= 20158 20160
* 112 20029
* 17 20162
+ 20163 8
+ 20163 1
+ 5 20165
= 20164 20166
all 20167
spec 34 20009 4510
spec 20168 20005 20169
spec 20161 20015 20170
refl 20154
law 20172
subst 20157 20153 20052 20171 20173
+ 20028 20081
+ 20043 20159
= 20175 20176
spec 20168 20003 20169
spec 20177 20130 20178
subst 20152 20154 20053 20174 20179
refl 20148
law 20181
subst 20151 20147 20053 20180 20182
+ 20028 20074
+ 20040 20159
= 20184 20185
spec 20168 19999 20169
spec 20186 20131 20187
subst 20146 20148 20054 20183 20188
refl 20142
law 20190
subst 20145 20141 20054 20189 20191
+ 20028 20067
+ 20038 20159
= 20193 20194
spec 20168 19997 20169
spec 20195 20132 20196
subst 20140 20142 20055 20192 20197
+ 20015 20025
+ 20009 20199
+ 20035 20049
+ 20028 20201
= 20202 20159
= 20201 1
+ 20005 20014
+ 20003 20205
+ 19999 20206
+ 19997 20207
+ 20012 20208
+ 20046 20034
+ 20043 20210
+ 20040 20211
+ 20038 20212
+ 20032 20213
= 20214 1
+ 20012 20207
+ 19997 20216
+ 20032 20212
+ 20038 20218
= 20219 20067
= 20218 1
+ 20012 20206
+ 19999 20222
+ 20032 20211
+ 20040 20224
= 20225 20074
= 20224 1
+ 20012 20205
+ 20003 20228
+ 20032 20210
+ 20043 20230
= 20231 20081
+ 20032 20083
+ 20032 1
+ 20046 20234
= 20233 20235
* 285 461
* 292 20237
* 112 20238
* 17 20239
+ 20240 8
+ 20240 1
+ 5 20242
= 20241 20243
all 20244
spec 34 20012 4510
spec 20245 20005 20246
spec 20236 20014 20247
refl 20229
law 20249
subst 20232 20228 20130 20248 20250
+ 20032 20081
+ 20043 20234
= 20252 20253
spec 20245 20003 20246
spec 20254 20205 20255
subst 20227 20229 20131 20251 20256
refl 20223
law 20258
subst 20226 20222 20131 20257 20259
+ 20032 20074
+ 20040 20234
= 20261 20262
spec 20245 19999 20246
spec 20263 20206 20264
subst 20221 20223 20132 20260 20265
refl 20217
law 20267
subst 20220 20216 20132 20266 20268
+ 20032 20067
+ 20038 20234
= 20270 20271
spec 20245 19997 20246
spec 20272 20207 20273
subst 20215 20217 20133 20269 20274
+ 20014 20025
+ 20012 20276
+ 20034 20049
+ 20032 20278
= 20279 20234
= 20278 1
+ 20014 20024
+ 19997 20282
+ 20034 20048
+ 20038 20284
= 20285 20067
= 20284 1
+ 20014 20023
+ 19999 20288
+ 20034 20047
+ 20040 20290
= 20291 20074
= 20290 1
+ 20014 20005
+ 20003 20294
+ 20034 20046
+ 20043 20296
= 20297 20081
+ 20034 1
+ 1 20034
= 20299 20300
spec 15 20014 4510
spec 20301 20005 20302
refl 20295
law 20304
subst 20298 20294 20205 20303 20305
+ 20034 20081
+ 20043 20299
= 20307 20308
* 112 13985
* 17 20310
+ 20311 8
+ 20311 1
+ 5 20313
= 20312 20314
all 20315
spec 34 20014 4510
spec 20316 20003 20317
spec 20309 20005 20318
subst 20293 20295 20206 20306 20319
refl 20289
law 20321
subst 20292 20288 20206 20320 20322
+ 20034 20074
+ 20040 20299
= 20324 20325
spec 20316 19999 20317
spec 20326 20023 20327
subst 20287 20289 20207 20323 20328
refl 20283
law 20330
subst 20286 20282 20207 20329 20331
+ 20034 20067
+ 20038 20299
= 20333 20334
spec 20316 19997 20317
spec 20335 20024 20336
subst 20281 20283 20208 20332 20337
refl 20277
law 20339
subst 20280 20276 20208 20338 20340
+ 20035 1
+ 20032 20299
= 20342 20343
+ 20240 5
+ 20345 1
= 20346 20241
all 20347
spec 23 20012 4510
spec 20348 20014 20349
spec 20344 20025 20350
subst 20204 20277 20209 20341 20351
subst 20204 20209 20133 20275 20352
refl 20200
law 20354
subst 20203 20199 20133 20353 20355
+ 20036 1
+ 20028 20342
= 20357 20358
+ 20163 5
+ 20360 1
= 20361 20164
all 20362
spec 23 20009 4510
spec 20363 20015 20364
spec 20359 20025 20365
subst 20129 20200 20134 20356 20366
subst 20129 20134 20055 20198 20367
refl 20125
law 20369
subst 20128 20124 20055 20368 20370
+ 20037 1
+ 17373 20357
= 20372 20373
+ 20088 5
+ 20375 1
= 20376 20089
all 20377
spec 23 20006 4510
spec 20378 20016 20379
spec 20374 20025 20380
subst 20051 20125 20056 20371 20381
subst 20051 20056 20021 20123 20382
+ 20017 19336
+ 20037 19343
= 20385 20372
= 19343 1
+ 19997 20005
* 4568 20388
+ 20038 20046
* 19057 20390
= 20391 1
+ 19999 20003
+ 20388 20393
+ 20040 20043
+ 20390 20395
= 20396 1
+ 20005 20393
+ 19997 20398
+ 20046 20395
+ 20038 20400
= 20401 20067
= 20400 1
+ 20005 20003
+ 19999 20404
+ 20046 20043
+ 20040 20406
= 20407 20074
+ 1 20046
= 20083 20409
spec 15 20005 4510
spec 20410 20003 20411
refl 20405
law 20413
subst 20408 20404 20023 20412 20414
+ 20046 20074
+ 20040 20083
= 20416 20417
* 265 461
* 112 20419
* 17 20420
+ 20421 8
+ 20421 1
+ 5 20423
= 20422 20424
all 20425
spec 34 20005 4510
spec 20426 19999 20427
spec 20418 20003 20428
subst 20403 20405 20024 20415 20429
refl 20399
law 20431
subst 20402 20398 20024 20430 20432
+ 20390 1
+ 20038 20083
= 20434 20435
* 17 2781
+ 20437 5
+ 20438 1
+ 20437 8
= 20439 20440
all 20441
spec 23 19997 4510
spec 20442 20005 20443
spec 20436 20393 20444
subst 20397 20399 20025 20433 20445
* 51 20388
* 265 20388
+ 20447 20448
* 51 20390
* 292 20390
+ 20450 20451
= 20452 1
+ 20388 20448
+ 20390 20451
= 20455 20434
= 20451 1
* 265 19997
* 265 20005
+ 20458 20459
* 292 20038
* 292 20046
+ 20461 20462
= 20463 1
+ 19999 20459
+ 20040 20462
= 20466 20074
= 20462 1
* 265 20004
* 1 20469
* 292 20045
* 5 20471
= 20472 59
= 20471 1
* 265 13787
* 5 20475
* 292 20044
* 17 20477
= 20478 70
= 20477 1
* 2781 292
* 13895 1
* 127 17360
= 20482 20483
spec 6634 265 6635
spec 20484 292 20485
* 265 112
* 20487 292
* 292 127
* 20489 285
= 20490 18071
spec 17388 112 17389
refl 20488
law 20493
subst 20491 20487 2781 20492 20494
= 1 20490
* 20489 1
* 292 6653
= 20497 20498
spec 17422 112 17423
spec 20499 292 20500
subst 20496 20488 20475 20501 20494
subst 20480 20488 20481 20495 20502
subst 20480 20481 20001 20486 20503
refl 20476
law 20505
subst 20479 20475 20001 20504 20506
* 2733 13787
spec 17398 13787 17404
* 6630 13787
* 17407 20044
* 1 20044
= 20511 20512
refl 20510
law 20514
subst 20513 6630 2733 17410 20515
= 1 20511
spec 17417 13787 17424
subst 20517 20510 20469 20518 20515
subst 20474 20510 20508 20516 20519
subst 20474 20508 20476 20509 20520
subst 20474 20476 20002 20507 20521
refl 20470
law 20523
subst 20473 20469 20002 20522 20524
* 4582 20004
* 13710 1
* 5 17360
= 20527 20528
spec 86 1 4510
spec 85 265 20530
spec 20529 20004 20531
* 4581 20004
* 18098 20045
* 1 20045
= 20534 20535
spec 17388 1 17389
refl 20533
law 20538
subst 20536 4581 4582 20537 20539
= 1 20534
* 18098 1
* 292 59
= 20542 20543
spec 17422 1 17423
spec 20544 20004 20545
subst 20541 20533 20459 20546 20539
subst 20468 20533 20526 20540 20547
subst 20468 20526 20470 20532 20548
subst 20468 20470 20003 20525 20549
refl 20465
law 20551
subst 20467 20459 20003 20550 20552
+ 1 20462
= 20463 20554
= 20461 1
* 265 14780
* 1 20557
* 292 13979
* 5 20559
= 20560 59
= 20559 1
* 5 20487
* 17 20489
= 20564 70
refl 20563
law 20566
subst 20565 20487 2781 20492 20567
* 2733 112
spec 17398 112 17404
* 6630 112
* 17407 127
= 20572 4608
refl 20571
law 20574
subst 20573 6630 2733 17410 20575
= 1 20572
spec 17417 112 17424
subst 20577 20571 20557 20578 20575
subst 20562 20571 20569 20576 20579
subst 20562 20569 20563 20570 20580
subst 20562 20563 19998 20568 20581
refl 20558
law 20583
subst 20561 20557 19998 20582 20584
* 4582 14780
spec 20529 14780 20531
* 4581 14780
* 18098 13979
* 1 13979
= 20589 20590
refl 20588
law 20592
subst 20591 4581 4582 20537 20593
= 1 20589
spec 20544 14780 20545
subst 20595 20588 20458 20596 20593
subst 20556 20588 20586 20594 20597
subst 20556 20586 20558 20587 20598
subst 20556 20558 19999 20585 20599
refl 20460
law 20601
subst 20555 20458 19999 20600 20602
subst 20464 20465 20393 20553 20603
* 292 20067
+ 20461 17360
= 20605 20606
* 285 8
+ 17418 17359
= 20608 20609
all 20610
spec 74 265 4510
spec 20611 19997 20612
spec 20607 20005 20613
subst 20457 20460 20393 20604 20614
refl 20454
law 20616
subst 20456 20448 20393 20615 20617
+ 1 20451
= 20452 20619
= 20450 1
* 51 19997
* 51 20005
+ 20622 20623
* 51 20038
* 51 20046
+ 20625 20626
= 20627 1
+ 19997 20623
+ 20038 20626
= 20630 20067
spec 56 20005 4510
refl 20629
law 20633
subst 20631 20623 20005 20632 20634
+ 1 20626
= 20627 20636
spec 56 19997 4510
refl 20624
law 20639
subst 20637 20622 19997 20638 20640
subst 20628 20629 20388 20635 20641
* 51 20067
+ 20625 55
= 20643 20644
* 51 8
+ 232 55
= 20646 20647
all 20648
spec 74 51 4510
spec 20649 19997 20650
spec 20645 20005 20651
subst 20621 20624 20388 20642 20652
refl 20449
law 20654
subst 20620 20447 20388 20653 20655
subst 20453 20454 20394 20618 20656
spec 19531 20388 19532
subst 20392 20449 20394 20657 20658
subst 20392 20394 20025 20446 20659
* 4568 19335
* 19057 19342
= 20662 19529
= 19342 1
* 1 13710
+ 64 20665
* 20666 112
* 5 18092
+ 17377 20668
* 20669 127
= 20670 1
* 64 112
* 20665 112
+ 20672 20673
* 17377 127
* 20668 127
+ 20675 20676
= 20677 1
+ 19997 20673
+ 20038 20676
= 20680 20067
= 20676 1
* 13710 112
* 1 20683
* 18092 127
* 5 20685
= 20686 59
= 20685 1
* 5 17384
* 285 127
* 17 20690
= 20691 70
spec 18085 112 18086
refl 20689
law 20694
subst 20692 17384 13787 20693 20695
spec 18095 112 18096
subst 20688 20689 20004 20696 20697
refl 20684
law 20699
subst 20687 20683 20004 20698 20700
* 20668 1
* 5 18093
= 20702 20703
spec 85 13710 20530
spec 20704 112 20705
subst 20682 20684 20005 20701 20706
refl 20679
law 20708
subst 20681 20673 20005 20707 20709
+ 1 20676
= 20677 20711
* 17377 1
* 5 70
= 20713 20714
spec 85 5 20530
spec 20715 112 20716
refl 20674
law 20718
subst 20712 20672 19997 20717 20719
subst 20678 20679 20388 20710 20720
* 20669 1
+ 20713 20702
= 20722 20723
+ 17379 5
* 20725 1
+ 17440 59
= 20726 20727
all 20728
spec 80 64 4510
spec 20729 20665 20730
spec 20724 112 20731
subst 20671 20674 20388 20721 20732
= 19342 4608
= 19341 1
+ 5 13710
* 20736 1
+ 17 18092
* 20738 5
= 20739 1
+ 59 20527
* 18092 5
+ 69 20742
= 20743 1
+ 64 20527
+ 17377 20742
+ 17377 1
= 20746 20747
= 20742 1
* 5 17387
* 17 743
= 20751 1
* 64 292
spec 20715 292 20716
* 69 285
= 20755 18071
= 70 13771
spec 66 5 4510
spec 20757 1 20758
refl 13480
law 20760
subst 20756 59 64 20759 20761
= 1 20755
spec 17402 1 17403
spec 84 292 20764
subst 20763 13480 20750 20765 20761
subst 20752 13480 20753 20762 20766
subst 20752 20753 20665 20754 20767
* 17 17418
= 20769 70
spec 18085 1 18086
refl 20528
law 20772
subst 20770 17360 17387 20771 20773
spec 18095 1 18096
subst 20749 20528 20750 20774 20775
subst 20749 20750 20665 20768 20776
refl 20745
law 20778
subst 20748 20527 20665 20777 20779
+ 1 20742
= 20743 20781
refl 20741
law 20783
subst 20782 59 64 20759 20784
subst 20744 20745 20666 20780 20785
* 20738 1
+ 70 18093
= 20787 20788
* 135 1
+ 1395 59
= 20790 20791
all 20792
spec 80 5 4510
spec 20793 13710 20794
spec 20789 1 20795
subst 20740 20741 20666 20786 20796
= 19341 64
= 18383 1
* 19057 5
* 19121 17
= 20801 1
+ 232 18098
+ 11824 18100
= 20804 1
+ 5 18098
+ 17 18100
= 20807 25
refl 20806
law 20809
subst 20808 18098 13710 18103 20810
+ 1 18100
= 20804 20812
spec 56 5 4510
refl 20803
law 20815
subst 20813 232 5 20814 20816
subst 20805 20806 20736 20811 20817
spec 19565 5 19566
subst 20802 20803 20736 20818 20819
= 18383 13771
refl 470
law 20822
subst 20821 469 19057 19157 20823
subst 20799 20800 20736 20820 20824
refl 19334
law 20826
subst 20798 470 20736 20825 20827
subst 20735 20737 20666 20797 20828
subst 20734 19334 20666 20829 19992
subst 20664 20667 20388 20733 20830
refl 20661
law 20832
subst 20663 19335 20388 20831 20833
* 1 19342
= 19343 20835
refl 19336
law 20837
subst 20836 394 4568 19209 20838
subst 20387 20661 20389 20834 20839
subst 20387 20389 20025 20660 20840
refl 20384
law 20842
subst 20386 19336 20025 20841 20843
+ 1 19343
= 19344 20845
= 19340 1
+ 20006 20009
* 19057 20848
+ 17373 20028
* 19121 20850
= 20851 1
+ 20848 20015
+ 20850 1
+ 17373 20159
= 20854 20855
spec 20378 20009 20379
spec 20856 20015 20857
* 51 20848
* 292 20848
+ 20859 20860
* 51 20850
* 285 20850
+ 20862 20863
= 20864 1
+ 20848 20860
+ 20850 20863
= 20867 20854
= 20863 1
+ 20014 20012
spec 20301 20012 20302
* 292 20006
* 292 20009
+ 20872 20873
* 285 17373
* 285 20028
+ 20875 20876
= 20877 1
+ 20014 20873
+ 20034 20876
= 20880 20299
= 20876 1
* 292 20008
* 1 20883
* 285 20027
* 5 20885
= 20886 59
= 20885 1
* 292 20007
* 5 20889
* 285 20000
* 17 20891
= 20892 70
= 20891 1
* 127 13320
* 285 292
* 265 20896
= 20897 4581
spec 18085 265 18086
refl 20895
law 20900
subst 20898 13320 20000 20899 20901
* 13895 265
* 13929 1
* 265 17359
= 20904 20905
all 20544
spec 86 127 4510
spec 20907 292 20908
spec 20906 265 20909
* 20489 265
* 285 265
* 20912 292
= 20913 17387
spec 18085 127 18086
refl 20911
law 20916
subst 20914 20489 13895 20915 20917
= 1 20913
* 20912 1
* 285 4581
= 20920 20921
spec 18115 127 18116
spec 20922 265 20923
subst 20919 20911 20889 20924 20917
subst 20894 20911 20903 20918 20925
subst 20894 20903 20895 20910 20926
subst 20894 20895 20010 20902 20927
refl 20890
law 20929
subst 20893 20889 20010 20928 20930
* 13710 20007
spec 18095 20007 18096
* 18098 20007
* 18100 20000
* 1 20000
= 20935 20936
refl 20934
law 20938
subst 20937 18098 13710 18103 20939
= 1 20935
spec 18110 20007 18117
subst 20941 20934 20883 20942 20939
subst 20888 20934 20932 20940 20943
subst 20888 20932 20890 20933 20944
subst 20888 20890 20011 20931 20945
refl 20884
law 20947
subst 20887 20883 20011 20946 20948
* 17387 20008
* 743 1
* 5 17359
= 20951 20952
spec 85 292 20530
spec 20953 20008 20954
* 17360 20008
* 17418 20027
* 1 20027
= 20957 20958
refl 20956
law 20960
subst 20959 17360 17387 20771 20961
= 1 20957
spec 18115 1 18116
spec 17421 20008 20964
subst 20963 20956 20873 20965 20961
subst 20882 20956 20950 20962 20966
subst 20882 20950 20884 20955 20967
subst 20882 20884 20012 20949 20968
refl 20879
law 20970
subst 20881 20873 20012 20969 20971
+ 1 20876
= 20877 20973
= 20875 1
* 292 14721
* 1 20976
* 285 17372
* 5 20978
= 20979 59
= 20978 1
* 5 20489
* 17 20912
= 20983 70
refl 20982
law 20985
subst 20984 20489 13895 20915 20986
* 13710 127
spec 18095 127 18096
* 18098 127
* 18100 265
= 20991 4582
refl 20990
law 20993
subst 20992 18098 13710 18103 20994
= 1 20991
spec 18110 127 18117
subst 20996 20990 20976 20997 20994
subst 20981 20990 20988 20995 20998
subst 20981 20988 20982 20989 20999
subst 20981 20982 20013 20987 21000
refl 20977
law 21002
subst 20980 20976 20013 21001 21003
* 17387 14721
spec 20953 14721 20954
* 17360 14721
* 17418 17372
* 1 17372
= 21008 21009
refl 21007
law 21011
subst 21010 17360 17387 20771 21012
= 1 21008
spec 17421 14721 20964
subst 21014 21007 20872 21015 21012
subst 20975 21007 21005 21013 21016
subst 20975 21005 20977 21006 21017
subst 20975 20977 20014 21004 21018
refl 20874
law 21020
subst 20974 20872 20014 21019 21021
subst 20878 20879 20870 20972 21022
* 285 20085
+ 20875 17359
= 21024 21025
* 461 8
* 461 1
+ 18111 21028
= 21027 21029
all 21030
spec 74 292 4510
spec 21031 20006 21032
spec 21026 20009 21033
subst 20869 20874 20870 21023 21034
subst 20869 20870 20015 20871 21035
refl 20866
law 21037
subst 20868 20860 20015 21036 21038
+ 1 20863
= 20864 21040
= 20862 1
* 51 20006
* 51 20009
+ 21043 21044
* 51 17373
* 51 20028
+ 21046 21047
= 21048 1
+ 20006 21044
+ 17373 21047
= 21051 20085
spec 56 20009 4510
refl 21050
law 21054
subst 21052 21044 20009 21053 21055
+ 1 21047
= 21048 21057
spec 56 20006 4510
refl 21045
law 21060
subst 21058 21043 20006 21059 21061
subst 21049 21050 20848 21056 21062
* 51 20085
+ 21046 55
= 21064 21065
spec 20649 20006 20650
spec 21066 20009 21067
subst 21042 21045 20848 21063 21068
refl 20861
law 21070
subst 21041 20859 20848 21069 21071
subst 20865 20866 20853 21039 21072
spec 19565 20848 19566
subst 20852 20861 20853 21073 21074
subst 20852 20853 20017 20858 21075
* 19057 19332
* 19121 19339
= 21078 19563
= 19339 1
* 1 2733
+ 64 21081
* 21082 127
+ 17377 18067
* 21084 265
= 21085 1
* 64 127
* 21081 127
+ 21087 21088
* 18067 265
+ 17439 21090
= 21091 1
+ 20006 21088
+ 17373 21090
= 21094 20085
= 21090 1
* 2733 127
* 1 21097
* 17395 265
* 5 21099
= 21100 59
= 21099 1
* 5 4575
* 17 13320
= 21104 70
spec 17388 127 17389
refl 21103
law 21107
subst 21105 4575 20007 21106 21108
spec 17398 127 17404
subst 21102 21103 20008 21109 21110
refl 21098
law 21112
subst 21101 21097 20008 21111 21113
* 18067 1
* 5 17396
= 21115 21116
spec 85 2733 20530
spec 21117 127 21118
subst 21096 21098 20009 21114 21119
refl 21093
law 21121
subst 21095 21088 20009 21120 21122
+ 1 21090
= 21091 21124
spec 20715 127 20716
refl 21089
law 21127
subst 21125 21087 20006 21126 21128
subst 21092 21093 20848 21123 21129
* 21084 1
+ 20713 21115
= 21131 21132
spec 20729 21081 20730
spec 21133 127 21134
subst 21086 21089 20848 21130 21135
= 19339 4582
= 19338 1
+ 1 4582
* 5 21139
* 17 20736
= 21141 1
* 5 4582
+ 59 21143
* 17 13710
+ 69 21145
= 21146 1
+ 64 21143
+ 17377 21145
= 21149 20747
= 21145 1
* 64 265
spec 20715 265 20716
= 17364 17387
refl 497
law 21155
subst 21154 59 64 20759 21156
= 1 17364
spec 84 265 20764
subst 21158 497 21143 21159 21156
subst 21151 497 21152 21157 21160
subst 21151 21152 21081 21153 21161
refl 21148
law 21163
subst 21150 21143 21081 21162 21164
+ 1 21145
= 21146 21166
refl 21144
law 21168
subst 21167 59 64 20759 21169
subst 21147 21148 21082 21165 21170
* 112 8
+ 148 1395
= 21172 21173
all 21174
spec 74 5 4510
spec 21175 1 21176
spec 72 4582 21177
subst 21142 21144 21082 21171 21178
= 19338 70
= 470 1
= 20800 1
= 20803 1
+ 1 4581
= 20806 8
refl 21184
law 21186
subst 21185 4581 4582 20537 21187
+ 1 18098
= 20803 21189
spec 56 1 4510
refl 4597
law 21192
subst 21190 55 1 21191 21193
subst 21183 21184 21139 21188 21194
spec 19531 1 19532
subst 21182 4597 21139 21195 21196
= 470 64
refl 18380
law 21199
subst 21198 394 4568 19209 21200
subst 21181 4596 21139 21197 21201
refl 19331
law 21203
subst 21180 18380 21139 21202 21204
subst 21138 21140 21082 21179 21205
subst 21137 19331 21082 21206 19739
subst 21080 21083 20848 21136 21207
refl 21077
law 21209
subst 21079 19332 20848 21208 21210
* 1 19339
= 19340 21212
refl 19333
law 21214
subst 21213 469 19057 19157 21215
subst 20847 21077 20849 21211 21216
subst 20847 20849 20017 21076 21217
refl 19337
law 21219
subst 20846 19333 20017 21218 21220
subst 19345 20384 20026 20844 21221
subst 19345 20026 20021 20383 21222
subst 20022 19337 20021 21223 21220
* 5 20000
* 1 21225
+ 21226 20665
+ 21081 21227
+ 64 21228
* 21229 6571
* 17 20029
* 5 21231
+ 21232 20668
+ 18067 21233
+ 17377 21234
+ 127 265
* 21235 21236
= 21237 1
+ 19997 20006
+ 21239 20054
+ 20038 17373
+ 21241 20059
= 21242 1
+ 21241 1
= 21244 20119
spec 20442 20006 20443
spec 21245 20054 21246
subst 21243 20064 20021 20117 21247
* 64 6571
* 21228 6571
+ 21249 21250
* 17377 21236
* 21234 21236
+ 21252 21253
= 21254 1
+ 21239 21250
+ 21241 21253
= 21257 21244
= 21253 1
+ 19999 20009
+ 21260 20131
+ 20040 20028
+ 21262 20136
= 21263 1
+ 21262 1
= 21265 20185
* 112 13929
* 17 21267
+ 21268 5
+ 21269 1
+ 21268 8
= 21270 21271
all 21272
spec 23 19999 4510
spec 21273 20009 21274
spec 21266 20131 21275
subst 21264 20148 20054 20183 21276
* 21081 6571
* 21227 6571
+ 21278 21279
* 18067 21236
* 21233 21236
+ 21281 21282
= 21283 1
+ 21260 21279
+ 21262 21282
= 21286 21265
= 21282 1
+ 20003 20012
+ 21289 20205
+ 20043 20032
+ 21291 20210
= 21292 1
+ 21291 1
= 21294 20253
* 265 20237
* 112 21296
* 17 21297
+ 21298 5
+ 21299 1
+ 21298 8
= 21300 21301
all 21302
spec 23 20003 4510
spec 21303 20012 21304
spec 21295 20205 21305
subst 21293 20229 20131 20251 21306
* 21226 6571
* 20665 6571
+ 21308 21309
* 21232 21236
* 20668 21236
+ 21311 21312
= 21313 1
+ 21289 21309
+ 21291 21312
= 21316 21294
= 21312 1
* 20665 127
+ 20673 21319
* 20668 265
+ 20676 21321
= 21322 1
+ 20005 21319
+ 20046 21321
= 21325 20083
= 21321 1
* 1 20988
* 18092 265
* 5 21329
= 21330 59
= 21329 1
subst 21332 20982 20013 20987 20989
refl 21328
law 21334
subst 21331 20988 20013 21333 21335
spec 20704 127 20705
subst 21327 21328 20014 21336 21337
refl 21324
law 21339
subst 21326 21319 20014 21338 21340
+ 1 21321
= 21322 21342
refl 21320
law 21344
subst 21343 20673 20005 20707 21345
subst 21323 21324 20205 21341 21346
* 20668 128
+ 20676 20702
= 21348 21349
* 17 6334
* 21351 8
* 21351 5
* 21351 1
+ 21353 21354
= 21352 21355
all 21356
spec 74 20665 4510
spec 21357 112 21358
spec 21350 127 21359
subst 21318 21320 20205 21347 21360
refl 21315
law 21362
subst 21317 21309 20205 21361 21363
+ 1 21312
= 21313 21365
= 21311 1
* 21226 112
* 21226 127
+ 21368 21369
* 21232 127
* 21232 265
+ 21371 21372
= 21373 1
+ 20003 21369
+ 20043 21372
= 21376 20081
= 21372 1
* 21225 127
* 1 21379
* 21231 265
* 5 21381
= 21382 59
= 21381 1
* 20000 127
* 5 21385
* 20029 265
* 17 21387
= 21388 70
= 21387 1
* 265 13895
* 292 13929
= 21392 1
* 20007 292
* 20000 1
* 265 17360
= 21395 21396
spec 20907 265 20908
spec 21397 292 21398
* 4575 292
* 13320 285
= 21401 18071
refl 21400
law 21403
subst 21402 4575 20007 21106 21404
= 1 21401
* 13320 1
* 292 4581
= 21407 21408
spec 17422 127 17423
spec 21409 292 21410
subst 21406 21400 21391 21411 21404
subst 21393 21400 21394 21405 21412
subst 21393 21394 20010 21399 21413
* 265 20489
* 292 20912
= 21416 17360
refl 21415
law 21418
subst 21417 20489 13895 20915 21419
* 20029 1
* 292 17359
= 21421 21422
spec 17422 292 17423
spec 21423 127 21424
subst 21390 21415 21391 21420 21425
subst 21390 21391 20010 21414 21426
refl 21386
law 21428
subst 21389 21385 20010 21427 21429
* 21231 1
* 17 21421
= 21431 21432
spec 17402 20000 17403
spec 21433 127 21434
subst 21384 21386 20011 21430 21435
refl 21380
law 21437
subst 21383 21379 20011 21436 21438
* 21232 1
* 5 21431
= 21440 21441
spec 85 21225 20530
spec 21442 127 21443
subst 21378 21380 20012 21439 21444
refl 21375
law 21446
subst 21377 21369 20012 21445 21447
+ 1 21372
= 21373 21449
= 21371 1
* 21225 112
* 1 21452
* 21231 127
* 5 21454
= 21455 59
= 21454 1
* 20000 112
* 5 21458
* 20029 127
* 17 21460
= 21461 70
= 21460 1
* 265 17384
* 292 20690
= 21465 17360
refl 21464
law 21467
subst 21466 17384 13787 20693 21468
spec 21423 112 21424
subst 21463 21464 20475 21469 21470
subst 21463 20475 20001 20504 21471
refl 21459
law 21473
subst 21462 21458 20001 21472 21474
spec 21433 112 21434
subst 21457 21459 20002 21475 21476
refl 21453
law 21478
subst 21456 21452 20002 21477 21479
spec 21442 112 21443
subst 21451 21453 20003 21480 21481
refl 21370
law 21483
subst 21450 21368 20003 21482 21484
subst 21374 21375 21289 21448 21485
* 21232 128
+ 21371 21440
= 21487 21488
* 112 20237
* 17 21490
* 21491 8
* 21491 5
* 21491 1
+ 21493 21494
= 21492 21495
all 21496
spec 74 21226 4510
spec 21497 112 21498
spec 21489 127 21499
subst 21367 21370 21289 21486 21500
refl 21310
law 21502
subst 21366 21308 21289 21501 21503
subst 21314 21315 21290 21364 21504
* 21233 1
+ 21440 20702
= 21506 21507
+ 21491 5
* 21509 1
+ 21494 59
= 21510 21511
all 21512
spec 80 21226 4510
spec 21513 20665 21514
spec 21508 6571 21515
subst 21288 21310 21290 21505 21516
subst 21288 21290 20131 21307 21517
refl 21285
law 21519
subst 21287 21279 20131 21518 21520
+ 1 21282
= 21283 21522
= 21281 1
* 21081 112
+ 21525 21088
* 18067 127
+ 21527 21090
= 21528 1
+ 19999 21088
+ 20040 21090
= 21531 20074
refl 21530
law 21533
subst 21532 21088 20009 21120 21534
= 21528 21124
= 21527 1
* 1 20569
* 17395 127
* 5 21539
= 21540 59
= 21539 1
subst 21542 20563 19998 20568 20570
refl 21538
law 21544
subst 21541 20569 19998 21543 21545
spec 21117 112 21118
subst 21537 21538 19999 21546 21547
refl 21526
law 21549
subst 21536 21525 19999 21548 21550
subst 21529 21530 21260 21535 21551
* 18067 128
+ 21527 21115
= 21553 21554
* 17 13848
* 21556 8
* 21556 5
* 21556 1
+ 21558 21559
= 21557 21560
all 21561
spec 74 21081 4510
spec 21562 112 21563
spec 21555 127 21564
subst 21524 21526 21260 21552 21565
refl 21280
law 21567
subst 21523 21278 21260 21566 21568
subst 21284 21285 21261 21521 21569
* 21234 1
+ 21115 21506
= 21571 21572
+ 21556 5
* 21574 1
+ 21559 59
= 21575 21576
all 21577
spec 80 21081 4510
spec 21578 21227 21579
spec 21573 6571 21580
subst 21259 21280 21261 21570 21581
subst 21259 21261 20054 21277 21582
refl 21256
law 21584
subst 21258 21250 20054 21583 21585
+ 1 21253
= 21254 21587
= 21252 1
+ 20672 21087
+ 20675 17439
= 21591 1
+ 19997 21087
+ 20038 17439
= 21594 20067
refl 21593
law 21596
subst 21595 21087 20006 21126 21597
+ 1 17439
= 21591 21599
refl 21590
law 21601
subst 21600 20672 19997 20717 21602
subst 21592 21593 21239 21598 21603
* 17377 128
+ 20675 20713
= 21605 21606
* 17379 8
* 17379 5
+ 21609 17440
= 21608 21610
all 21611
spec 74 64 4510
spec 21612 112 21613
spec 21607 127 21614
subst 21589 21590 21239 21604 21615
refl 21251
law 21617
subst 21588 21249 21239 21616 21618
subst 21255 21256 21240 21586 21619
* 21235 1
+ 20713 21571
= 21621 21622
spec 20729 21228 20730
spec 21623 6571 21624
subst 21238 21251 21240 21620 21625
subst 21238 21240 20021 21248 21626
* 21229 1263
* 21235 2377
= 21629 21621
spec 4614 112 4615
refl 21628
law 21632
subst 21630 1263 6571 21631 21633
* 1 2377
= 19329 21635
= 19328 1
* 20736 21139
* 20738 20736
= 21639 1
+ 21082 21227
+ 21084 1
+ 18067 1
+ 17377 21643
= 21642 21644
+ 20725 1
+ 17379 8
= 21646 21647
all 21648
spec 23 64 4510
spec 21649 21081 21650
spec 21645 21227 21651
* 13710 21139
+ 21140 21653
* 18092 20736
+ 21141 21655
= 21656 1
+ 21082 21653
+ 21084 21655
= 21659 21642
= 21655 1
+ 20665 21226
+ 20668 1
+ 1 20668
= 21663 21664
spec 15 20665 4510
spec 21665 21226 21666
* 13710 4582
+ 20527 21668
* 18092 13710
+ 20742 21670
= 21671 1
+ 20665 21668
+ 20668 21670
= 21674 21663
= 21670 1
* 5 20936
* 5 20029
* 17 21678
= 21679 1
* 64 20000
spec 20715 20000 20716
* 59 20000
* 69 20029
* 1 20029
= 21684 21685
refl 21683
law 21687
subst 21686 59 64 20759 21688
= 1 21684
spec 84 20000 20764
subst 21690 21683 21677 21691 21688
subst 21680 21683 21681 21689 21692
subst 21680 21681 21226 21682 21693
* 292 4582
* 5 21695
* 285 13710
* 17 21697
= 21698 70
= 21697 1
* 1 13320
* 5 20896
= 21702 59
refl 21701
law 21704
subst 21703 13320 20000 20899 21705
* 17387 265
spec 20953 265 20954
* 17360 265
* 17418 292
= 21710 17387
refl 21709
law 21712
subst 21711 17360 17387 20771 21713
= 1 21710
spec 17421 265 20964
subst 21715 21709 21695 21716 21713
subst 21700 21709 21707 21714 21717
subst 21700 21707 21701 21708 21718
subst 21700 21701 20936 21706 21719
refl 21696
law 21721
subst 21699 21695 20936 21720 21722
spec 18095 4582 18096
subst 21676 21696 21677 21723 21724
subst 21676 21677 21226 21694 21725
refl 21673
law 21727
subst 21675 21668 21226 21726 21728
+ 1 21670
= 21671 21730
refl 21669
law 21732
subst 21731 20527 20665 20777 21733
subst 21672 21673 21662 21729 21734
* 18092 8
+ 20742 18093
= 21736 21737
* 6334 8
* 6334 5
* 6334 1
+ 21740 21741
= 21739 21742
all 21743
spec 74 13710 4510
spec 21744 1 21745
spec 21738 4582 21746
subst 21661 21669 21662 21735 21747
subst 21661 21662 21227 21667 21748
refl 21658
law 21750
subst 21660 21653 21227 21749 21751
+ 1 21655
= 21656 21753
refl 21654
law 21755
subst 21754 21140 21082 21179 21756
subst 21657 21658 21641 21752 21757
spec 20789 21139 20795
subst 21640 21654 21641 21758 21759
subst 21640 21641 21229 21652 21760
* 20736 18380
* 20738 470
= 21763 20787
refl 21762
law 21765
subst 21764 18380 21139 21202 21766
* 1 470
= 19328 21768
refl 18381
law 21770
subst 21769 470 20736 20825 21771
subst 21637 21762 21638 21767 21772
subst 21637 21638 21229 21761 21773
refl 18382
law 21775
subst 21636 18381 21229 21774 21776
subst 19330 21628 21230 21634 21777
subst 19330 21230 20021 21627 21778
subst 19330 20021 19337 21224 21779
subst 19330 19337 18383 19996 21780
mp 18384 19327 21781
mp 18379 4510 21782
intro 21783
gen 21784
mp 17279 17280 21785
intro 21786
dne 21787
mp 18348 4510 21788
intro 21789
gen 21790
mp 17279 17280 21791
intro 21792
dne 21793
mp 18316 4510 21794
intro 21795
gen 21796
mp 17279 17280 21797
intro 21798
dne 21799
intro 21800
intro 21801
intro 21802
gen 21803
gen 21804
gen 21805
gen 21806
gen 21807
mp 2415 18291 21808
intro 21809
mp 1946 4510 4510
intro 21811
intro 21812
mp 1948 4510 21813
intro 21814
dne 21815
spec 1864 112 4510
mp 1801 21817 4510
intro 21818
mp 1866 21816 21819
= 17369 112
= 17370 127
* 4572 285
= 21823 265
* 4575 461
= 21825 292
* 13320 762
= 21827 1
= 3181 435
imp 21829 89
all 21830
imp 21831 89
+ 440 762
= 17 21833
imp 21834 89
all 21835
imp 21836 89
imp 21837 89
imp 21832 21838
imp 21839 89
imp 21840 89
imp 431 21841
imp 21842 89
imp 21843 89
imp 350 21844
imp 21845 89
imp 21846 89
all 21847
imp 21848 89
imp 21849 89
all 21850
imp 21851 89
= 8007 2864
imp 21853 89
all 21854
imp 21855 89
+ 2869 333
= 17 21857
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
imp 21856 21862
imp 21863 89
imp 21864 89
imp 2861 21865
imp 21866 89
imp 21867 89
imp 350 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 2861 5008
imp 21877 89
imp 21878 89
imp 350 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
all 21885
imp 21886 89
imp 21887 14492
imp 21876 21888
imp 3194 4904
imp 21890 89
imp 21891 89
imp 350 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
all 21898
imp 21899 89
imp 21900 104
imp 10944 21901
all 21902
spec 2148 333 4510
spec 21903 292 21904
spec 21889 17 21905
mp 21852 21906 4510
mp 1892 21907 4510
refl 292
law 21909
subst 11848 292 17 21908 21910
* 4582 762
= 21912 112
= 1 292
= 2847 923
imp 21915 89
all 21916
imp 21917 89
+ 928 461
= 17 21919
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
imp 21918 21924
imp 21925 89
imp 21926 89
imp 1895 21927
imp 21928 89
imp 21929 89
imp 350 21930
imp 21931 89
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
imp 431 3767
imp 21939 89
imp 21940 89
imp 350 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 21946 89
all 21947
imp 21948 89
= 292 1
imp 21949 21950
imp 21852 21951
imp 21887 104
imp 10691 21953
all 21954
spec 2148 762 4510
spec 21955 265 21956
spec 21952 5 21957
mp 21938 21958 4510
mp 1919 21959 4510
refl 265
law 21961
subst 21914 265 5 21960 21962
* 70 762
= 21964 112
= 1855 848
imp 21966 89
all 21967
imp 21968 89
+ 853 285
= 17 21970
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
imp 21969 21975
imp 21976 89
imp 21977 89
imp 2211 21978
imp 21979 89
imp 21980 89
imp 350 21981
imp 21982 89
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
= 2847 2183
imp 21990 89
all 21991
imp 21992 89
+ 2188 461
= 17 21994
imp 21995 89
all 21996
imp 21997 89
imp 21998 89
imp 21993 21999
imp 22000 89
imp 22001 89
imp 2181 22002
imp 22003 89
imp 22004 89
imp 350 22005
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
= 265 1
imp 19233 22014
imp 22013 22015
imp 1895 937
imp 22017 89
imp 22018 89
imp 350 22019
imp 22020 89
imp 22021 89
all 22022
imp 22023 89
imp 22024 89
all 22025
imp 22026 89
imp 22027 104
imp 1919 22028
all 22029
spec 2148 285 4510
spec 22030 127 22031
spec 22016 1 22032
mp 21989 22033 4510
imp 1590 390
all 22035
all 22036
* 247 5
s 22038
= 432 22039
imp 22040 89
all 22041
imp 22042 89
* 1 22039
+ 22044 127
= 17 22045
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 22043 22050
imp 22051 89
imp 22052 89
imp 22037 22053
imp 22054 89
imp 22055 89
imp 350 22056
imp 22057 89
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
all 22062
imp 22063 89
+ 762 285
= 1867 22065
+ 1 461
= 6807 22067
= 127 461
imp 22068 22069
= 4613 13
= 265 5
imp 22071 22072
all 22073
spec 46 112 4510
spec 22074 285 22075
spec 22070 762 22076
+ 333 127
= 22078 1
+ 333 461
= 1 22080
refl 22065
law 22082
subst 22081 22065 333 4510 22083
subst 22079 333 22065 22084 4510
mp 22066 22077 22085
subst 22064 112 285 22086 4510
mp 17314 22034 22087
subst 6321 127 1 22088 6323
subst 21965 1 127 22089 4510
subst 21913 5 265 21963 22090
subst 21828 17 292 21911 22091
intro 22092
mp 1921 4510 4510
intro 22094
intro 22095
mp 1923 4510 22096
intro 22097
dne 22098
mp 1921 22093 22099
intro 22100
mp 496 4510 4510
intro 22102
intro 22103
mp 1923 4510 22104
intro 22105
dne 22106
mp 496 22101 22107
intro 22108
mp 1924 4510 4510
intro 22110
intro 22111
mp 1926 4510 22112
intro 22113
dne 22114
mp 1924 22109 22115
intro 22116
mp 1919 4510 4510
intro 22118
intro 22119
mp 1926 4510 22120
intro 22121
dne 22122
mp 1919 22117 22123
intro 22124
mp 1927 4510 4510
intro 22126
intro 22127
mp 1929 4510 22128
intro 22129
dne 22130
mp 1927 22125 22131
intro 22132
mp 1892 4510 4510
intro 22134
intro 22135
mp 1929 4510 22136
intro 22137
dne 22138
mp 1892 22133 22139
intro 22140
mp 1930 4510 4510
intro 22142
intro 22143
mp 1932 4510 22144
intro 22145
dne 22146
mp 1930 22141 22147
intro 22148
mp 1868 4510 4510
intro 22150
intro 22151
mp 1932 4510 22152
intro 22153
dne 22154
mp 1868 22149 22155
intro 22156
mp 1933 22157 4510
mp 21826 4510 22158
intro 22159
gen 22160
mp 1935 4510 22161
intro 22162
dne 22163
mp 21824 4510 22164
intro 22165
gen 22166
mp 1938 4510 22167
intro 22168
dne 22169
mp 21822 4510 22170
intro 22171
gen 22172
mp 1941 4510 22173
intro 22174
dne 22175
mp 21821 4510 22176
intro 22177
gen 22178
mp 1944 21820 22179
intro 22180
dne 22181
intro 22182
intro 22183
intro 22184
intro 22185
intro 22186
gen 22187
gen 22188
gen 22189
gen 22190
gen 22191
gen 22192
gen 22193
mp 2161 21810 22194
intro 22195
= 432 3300
imp 22197 89
all 22198
imp 22199 89
+ 3305 127
= 17 22201
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
imp 22200 22206
imp 22207 89
imp 22208 89
imp 18214 22209
imp 22210 89
imp 22211 89
imp 350 22212
imp 22213 89
imp 22214 89
all 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 18225 104
imp 22220 22221
all 22222
all 22223
imp 2148 22224
all 22225
imp 2060 104
imp 2013 22227
all 22228
all 22229
ind 2148
spec 2062 5 4510
mp 2013 22232 4510
subst 14384 51 1 18206 22233
intro 22234
intro 22235
gen 22236
gen 22237
mp 22230 22231 22238
= 17 663
imp 22240 89
imp 496 22241
imp 22242 89
imp 22243 89
all 22244
imp 13925 390
all 22246
all 22247
imp 3949 89
imp 22248 22249
imp 22250 89
imp 22251 89
imp 350 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
= 5 647
imp 22261 89
imp 17330 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
imp 22260 22267
spec 2119 17 4510
spec 22268 5 22269
mp 22220 22270 4510
= 17 647
imp 22272 89
imp 17330 22273
imp 22274 89
imp 22275 89
all 22276
= 432 3936
imp 22278 89
all 22279
imp 22280 89
+ 3941 127
= 17 22282
imp 22283 89
all 22284
imp 22285 89
imp 22286 89
imp 22281 22287
imp 22288 89
imp 22289 89
imp 22248 22290
imp 22291 89
imp 22292 89
imp 350 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 22298 89
all 22299
imp 22300 89
imp 11573 390
all 22302
all 22303
imp 4992 89
imp 22304 22305
imp 22306 89
imp 22307 89
imp 350 22308
imp 22309 89
imp 22310 89
all 22311
imp 22312 89
imp 22313 89
all 22314
imp 22315 89
= 5 18380
imp 22317 89
imp 17277 22318
imp 22319 89
imp 22320 89
all 22321
imp 22322 89
imp 22316 22323
spec 2119 112 4510
spec 22324 5 22325
mp 22301 22326 4510
= 19347 1
mp 22272 4510 4510
intro 22329
intro 22330
mp 22274 4510 22331
intro 22332
dne 22333
subst 15963 17 647 22334 15965
= 19347 18380
imp 17277 14384
imp 1299 22337
imp 17667 104
imp 2510 22339
all 22340
spec 22341 5 4510
spec 22338 1 22342
= 112 250
imp 22344 89
imp 1326 22345
mp 1326 4510 4510
intro 22347
intro 22348
mp 22346 4510 22349
intro 22350
dne 22351
mp 1326 22343 22352
mp 17330 4510 4510
intro 22354
intro 22355
mp 22274 4510 22356
intro 22357
dne 22358
mp 17330 22353 22359
refl 250
law 22361
subst 22336 5 1 22360 22362
subst 22328 647 17 22335 22363
mp 22344 4510 4510
intro 22365
intro 22366
mp 22346 4510 22367
intro 22368
dne 22369
subst 17368 250 17 22364 22370
mp 15940 4510 22371
intro 22372
gen 22373
mp 22277 22327 22374
intro 22375
dne 22376
mp 37 4510 22377
intro 22378
gen 22379
mp 22245 22271 22380
intro 22381
dne 22382
intro 22383
intro 22384
gen 22385
gen 22386
intro 22387
gen 22388
mp 22226 22239 22389
mp 2149 22196 22390
intro 22391
imp 22245 89
= 112 647
imp 22394 89
imp 17330 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
s 19347
= 7 22401
imp 22402 89
all 22403
imp 22404 89
* 1 22401
+ 22406 5
= 112 22407
imp 22408 89
all 22409
imp 22410 89
imp 22411 89
imp 22405 22412
imp 22413 89
imp 22414 89
all 22415
imp 14055 89
all 22417
imp 22418 89
all 22419
spec 1259 5 4510
spec 22420 1 22421
spec 1257 112 22422
= 127 18380
imp 22424 89
imp 17277 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
spec 22428 1 4510
= 127 343
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
imp 342 22436
imp 22437 89
= 292 363
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
imp 361 22443
imp 22444 89
= 292 382
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
imp 380 22450
imp 22451 89
imp 22445 22452
imp 465 22453
all 22454
all 22455
= 169 471
imp 22457 89
all 22458
imp 22459 89
+ 476 17
= 127 22461
imp 22462 89
all 22463
imp 22464 89
imp 22465 89
imp 22460 22466
imp 22467 89
imp 22468 89
imp 22456 22469
imp 22470 89
imp 22471 89
imp 22438 22472
imp 22473 89
imp 22474 89
all 22475
imp 22476 89
spec 17328 17 4510
= 338 11825
imp 22479 89
all 22480
imp 22481 89
+ 11830 51
= 112 22483
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
imp 22482 22488
imp 22489 89
* 374 127
s 22491
= 373 22492
imp 22493 89
all 22494
imp 22495 89
* 1 22492
+ 22497 371
= 265 22498
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 22496 22503
imp 22504 89
imp 1733 22505
imp 2079 22506
all 22507
all 22508
imp 22509 22415
imp 22510 89
imp 22511 89
imp 22490 22512
imp 22513 89
spec 22475 5 4510
mp 22490 4510 4510
= 7 1478
imp 22517 89
all 22518
imp 22519 89
+ 12384 5
= 292 22521
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 22520 22526
imp 22527 89
+ 22039 1
= 22529 12394
imp 22530 89
all 22531
imp 22532 89
+ 12399 22038
= 292 22534
imp 22535 89
all 22536
imp 22537 89
imp 22538 89
imp 22533 22539
imp 22540 89
imp 22528 22541
imp 15771 22542
* 374 292
s 22544
= 373 22545
imp 22546 89
all 22547
imp 22548 89
* 1 22545
+ 22550 371
= 285 22551
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
imp 22549 22556
imp 22557 89
imp 1605 22558
imp 11573 22559
all 22560
spec 22561 5 4510
spec 22543 1 22562
= 286 307
imp 22564 89
all 22565
imp 22566 89
= 2823 5
imp 22568 89
all 22569
imp 22570 89
imp 22571 14169
imp 15739 22572
spec 14901 292 14902
spec 22573 469 22574
mp 2079 22575 4510
spec 102 292 4510
mp 22567 22576 22577
mp 13752 22563 22578
mp 1733 22579 4510
intro 22580
intro 22581
gen 22582
gen 22583
mp 22509 4510 22584
mp 22414 22585 4510
intro 22586
mp 22511 22516 22587
intro 22588
mp 22514 22515 22589
intro 22590
mp 22477 22478 22591
intro 22592
mp 17330 4510 22593
+ 2084 1
* 2334 17
s 22596
= 22595 22597
imp 22598 89
all 22599
imp 22600 89
* 1 22597
+ 22602 2083
= 112 22603
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
imp 22601 22608
imp 22609 89
= 432 22597
imp 22611 89
all 22612
imp 22613 89
+ 22602 127
= 112 22615
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
imp 22614 22620
imp 22621 89
* 3934 112
s 22623
= 395 22624
imp 22625 89
all 22626
imp 22627 89
* 1 22624
+ 22629 265
= 127 22630
imp 22631 89
all 22632
imp 22633 89
imp 22634 89
imp 22628 22635
imp 22636 89
= 7 22624
imp 22638 89
all 22639
imp 22640 89
+ 22629 5
= 127 22642
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
imp 22641 22647
imp 22648 89
imp 22649 17368
imp 22637 22650
* 3976 127
s 22652
= 169 22653
imp 22654 89
all 22655
imp 22656 89
* 1 22653
+ 22658 17
= 265 22659
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
imp 22657 22664
imp 22665 89
= 7 22653
imp 22667 89
all 22668
imp 22669 89
+ 22658 5
= 265 22671
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
imp 22670 22676
imp 22677 89
imp 22678 104
imp 22666 22679
all 22680
imp 22528 104
imp 12392 22682
all 22683
all 22684
= 285 277
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
imp 275 22690
imp 22691 89
= 285 708
imp 22693 89
all 22694
imp 22695 89
imp 22696 89
imp 707 22697
imp 22698 89
imp 22699 104
imp 22692 22700
all 22701
all 22702
all 22703
spec 721 17 4510
spec 22704 5 22705
spec 22685 249 22706
spec 22681 112 22707
spec 22651 647 22708
mp 22622 22709 4510
= 7095 469
imp 22711 89
all 22712
imp 22713 89
s 19350
= 7 22715
imp 22716 89
all 22717
imp 22718 89
* 1 22715
+ 22720 5
= 127 22721
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
imp 22719 22726
imp 22727 89
+ 471 1
= 22729 22624
imp 22730 89
all 22731
imp 22732 89
+ 22629 470
= 127 22734
imp 22735 89
all 22736
imp 22737 89
imp 22738 89
imp 22733 22739
imp 22740 89
imp 22728 22741
imp 22714 22742
imp 13752 22506
all 22744
spec 22745 127 4510
spec 22743 1 22746
mp 4275 22747 4516
mp 22414 22748 4510
mp 22610 22710 22749
mp 22394 22594 22750
intro 22751
mp 22397 22431 22752
intro 22753
mp 22430 4510 22754
intro 22755
gen 22756
mp 22416 22423 22757
intro 22758
dne 22759
intro 22760
mp 834 4510 4510
intro 22762
intro 22763
mp 2065 4510 22764
intro 22765
dne 22766
mp 834 22761 22767
intro 22768
mp 1765 4510 4510
intro 22770
intro 22771
mp 2065 4510 22772
intro 22773
dne 22774
mp 1765 22769 22775
intro 22776
mp 2066 4510 4510
intro 22778
intro 22779
mp 2068 4510 22780
intro 22781
dne 22782
mp 2066 22777 22783
intro 22784
mp 2068 4510 14682
intro 22786
dne 22787
mp 350 22785 22788
intro 22789
mp 2069 22790 4510
mp 22400 4510 22791
intro 22792
gen 22793
mp 2071 4510 22794
intro 22795
dne 22796
mp 22393 4510 22797
intro 22798
gen 22799
mp 2074 4510 22800
intro 22801
dne 22802
intro 22803
gen 22804
gen 22805
mp 2120 22392 22806
intro 22807
= 5 51
= 17 51
= 432 11825
imp 22811 89
all 22812
imp 22813 89
+ 11830 127
= 112 22815
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
imp 22814 22820
imp 22821 89
imp 11838 4209
imp 22822 22823
= 169 11788
imp 22825 89
all 22826
imp 22827 89
+ 11793 17
= 127 22829
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
imp 22828 22834
imp 22835 89
= 7 11788
imp 22837 89
all 22838
imp 22839 89
+ 11793 5
= 127 22841
imp 22842 89
all 22843
imp 22844 89
imp 22845 89
imp 22840 22846
imp 22847 89
imp 22848 104
imp 22836 22849
all 22850
= 292 708
imp 22852 89
all 22853
imp 22854 89
imp 22855 89
imp 707 22856
imp 22857 89
imp 22858 104
imp 11755 22859
all 22860
all 22861
all 22862
spec 721 5 4510
spec 22863 1 22864
spec 719 0 22865
spec 22851 17 22866
spec 22824 51 22867
mp 734 22868 4510
mp 350 22869 4510
intro 22870
mp 734 4510 4510
intro 22872
intro 22873
mp 2050 4510 22874
intro 22875
dne 22876
mp 734 22871 22877
intro 22878
mp 1366 4510 4510
intro 22880
intro 22881
mp 2050 4510 22882
intro 22883
dne 22884
mp 1366 22879 22885
intro 22886
mp 2051 4510 4510
intro 22888
intro 22889
mp 2053 4510 22890
intro 22891
dne 22892
mp 2051 22887 22893
intro 22894
mp 2053 4510 14682
intro 22896
dne 22897
mp 350 22895 22898
intro 22899
mp 2054 22900 4510
mp 22810 4510 22901
intro 22902
gen 22903
mp 2056 4510 22904
intro 22905
dne 22906
mp 22809 4510 22907
intro 22908
gen 22909
mp 2059 4510 22910
intro 22911
dne 22912
intro 22913
gen 22914
mp 2063 22808 22915
intro 22916
imp 204 89
spec 639 1 4510
spec 638 5 22919
mp 22918 22920 4510
mp 186 4510 22921
intro 22922
dne 22923
intro 22924
gen 22925
gen 22926
mp 2048 22917 22927
intro 22928
imp 1363 1962
= 1964 265
imp 1299 2022
imp 22932 89
imp 22933 89
imp 22931 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
all 22943
imp 22944 89
imp 22945 89
all 22946
imp 22947 89
imp 14888 22948
imp 22949 89
imp 22930 22950
imp 22951 89
* 55 51
= 22953 1
+ 0 5
= 22955 5
+ 0 17
= 22957 17
= 22953 5
imp 14892 1962
= 2 112
imp 22961 89
all 22962
imp 22963 89
= 1964 292
imp 1828 2022
imp 22966 89
imp 22967 89
imp 22965 22968
imp 22969 89
imp 22970 89
all 22971
imp 22972 89
imp 22973 89
all 22974
imp 22975 89
imp 22976 89
all 22977
imp 22978 89
imp 22979 89
all 22980
imp 22981 89
imp 22964 22982
imp 22983 89
imp 22960 22984
imp 22985 89
imp 22959 22986
imp 2109 22987
imp 1378 22988
imp 2144 22989
imp 22958 22990
= 1964 112
= 432 0
imp 22993 89
all 22994
imp 22995 89
imp 22996 1962
= 2 127
imp 22998 89
all 22999
imp 23000 89
= 1964 285
imp 2486 2022
imp 23003 89
imp 23004 89
imp 23002 23005
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 23001 23019
imp 23020 89
imp 22997 23021
imp 23022 89
imp 2015 23023
imp 496 23024
imp 2013 23025
imp 17041 23026
imp 22992 23027
all 23028
+ 0 127
= 23030 127
= 395 0
imp 23032 89
all 23033
imp 23034 89
imp 23035 1962
= 2 265
imp 23037 89
all 23038
imp 23039 89
= 1964 461
imp 2208 2022
imp 23042 89
imp 23043 89
imp 23041 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
all 23056
imp 23057 89
imp 23040 23058
imp 23059 89
imp 23036 23060
imp 23061 89
imp 2015 23062
imp 17330 23063
imp 2013 23064
imp 1989 23065
imp 23031 23066
all 23067
all 23068
= 7095 0
imp 23070 89
all 23071
imp 23072 89
imp 23073 1962
= 2 292
imp 23075 89
all 23076
imp 23077 89
= 1964 762
imp 13116 2022
imp 23080 89
imp 23081 89
imp 23079 23082
imp 23083 89
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
all 23088
imp 23089 89
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
all 23094
imp 23095 89
imp 23078 23096
imp 23097 89
imp 23074 23098
imp 23099 89
imp 2015 23100
imp 496 23101
imp 2013 23102
imp 1299 23103
imp 22931 23104
all 23105
all 23106
all 23107
= 1855 0
imp 23109 89
all 23110
imp 23111 89
imp 23112 1860
= 2 285
imp 23114 89
all 23115
imp 23116 89
= 1964 333
imp 2013 1925
imp 23119 89
imp 23120 89
imp 1892 23121
imp 23122 89
imp 23123 89
imp 23118 23124
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
imp 23129 89
all 23130
imp 23131 89
imp 23132 89
all 23133
imp 23134 89
imp 23135 89
all 23136
imp 23137 89
imp 23117 23138
imp 23139 89
imp 23113 23140
imp 23141 89
imp 1854 23142
imp 496 23143
imp 2013 23144
imp 1828 23145
imp 22965 23146
all 23147
all 23148
all 23149
all 23150
spec 17234 0 17235
spec 23151 51 23152
spec 23108 5 23153
spec 23069 1 23154
spec 23029 51 23155
spec 22991 1 23156
spec 3 5 4510
mp 22956 23157 23158
mp 1758 23159 4510
mp 1378 23160 4510
mp 1758 23161 4510
* 232 51
= 23163 1
= 23163 52
refl 22953
law 23166
subst 23165 55 1 21191 23167
subst 23164 52 1 17251 23168
mp 22954 23162 23169
mp 22952 4510 23170
intro 23171
gen 23172
mp 1797 16985 23173
intro 23174
dne 23175
gen 23176
mp 2044 22929 23177
intro 23178
spec 181 292 4510
= 286 5
imp 23181 89
all 23182
imp 23183 89
= 2847 5
imp 23185 89
all 23186
imp 23187 89
imp 23184 23188
imp 16274 23189
= 3181 17
imp 23191 89
all 23192
imp 23193 89
= 3181 5
imp 23195 89
all 23196
imp 23197 89
imp 108 23198
imp 23194 23199
all 23200
spec 125 469 4510
spec 23201 265 23202
spec 23190 292 23203
mp 1859 23204 4510
mp 1866 23205 21819
mp 17163 23180 23206
intro 23207
dne 23208
intro 23209
mp 1861 4510 23210
+ 461 292
= 23212 762
imp 17667 16056
imp 23214 89
imp 23215 89
imp 13600 23216
imp 23217 89
imp 23218 89
imp 13116 23219
imp 23220 89
imp 23221 89
imp 23213 23222
imp 23223 89
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
all 23228
imp 23229 89
imp 23230 89
all 23231
imp 23232 89
spec 1943 112 4510
+ 285 265
= 23235 461
= 1855 2183
imp 23237 89
all 23238
imp 23239 89
+ 2188 285
= 17 23241
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
imp 23240 23246
imp 23247 89
imp 23248 89
imp 2181 23249
imp 23250 89
imp 23251 89
imp 350 23252
imp 23253 89
imp 23254 89
all 23255
imp 23256 89
imp 23257 89
all 23258
imp 23259 89
imp 19620 89
imp 17277 23261
imp 23262 89
imp 23263 89
imp 2235 23264
imp 23265 89
imp 23266 89
imp 23260 23267
imp 23268 89
imp 23269 89
imp 23236 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
spec 23231 17 4510
= 15552 285
imp 7107 89
imp 2211 23281
imp 23282 89
imp 23283 89
imp 350 23284
imp 23285 89
imp 23286 89
all 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
imp 19612 89
imp 17330 23293
imp 23294 89
imp 23295 89
imp 1828 23296
imp 23297 89
imp 23298 89
imp 23292 23299
imp 23300 89
imp 23301 89
imp 23280 23302
imp 23303 89
imp 23304 89
all 23305
imp 23306 89
spec 23276 5 4510
spec 23305 1 4510
mp 1801 4510 4510
mp 1828 4510 4510
mp 1852 4510 4510
mp 1854 22102 4510
intro 23313
mp 2308 23312 23314
intro 23315
mp 2425 23311 23316
intro 23317
mp 2428 23310 23318
intro 23319
mp 2431 23309 23320
intro 23321
mp 23307 23308 23322
intro 23323
mp 23278 23279 23324
intro 23325
mp 23233 23234 23326
intro 23327
intro 23328
mp 1946 23211 23329
intro 23330
intro 23331
intro 23332
intro 23333
intro 23334
intro 23335
gen 23336
gen 23337
gen 23338
gen 23339
gen 23340
gen 23341
gen 23342
mp 1961 23179 23343
intro 23344
imp 2075 89
all 23346
imp 23347 89
imp 1798 23348
all 23349
imp 2060 89
all 23351
imp 23352 89
ind 1798
spec 23351 51 4510
mp 1378 23355 4510
intro 23356
mp 23353 23354 23357
imp 18225 89
all 23359
imp 23360 89
spec 23359 58 4510
* 394 112
s 23363
+ 23364 1
= 23365 3300
imp 23366 89
all 23367
imp 23368 89
+ 3305 23363
= 17 23370
imp 23371 89
all 23372
imp 23373 89
imp 23374 89
imp 23369 23375
imp 23376 89
imp 23377 89
imp 18214 23378
imp 23379 89
imp 23380 89
imp 350 23381
imp 23382 89
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
all 23387
imp 23388 89
imp 2109 23389
spec 1794 5 4510
spec 23390 1 23391
mp 1758 23392 4510
mp 1792 23362 23393
intro 23394
mp 23361 4510 23395
intro 23396
gen 23397
mp 1797 4510 23398
intro 23399
dne 23400
intro 23401
gen 23402
mp 23350 23358 23403
mp 1799 23345 23404
intro 23405
s 3804
+ 23407 1
= 23408 3300
imp 23409 89
all 23410
imp 23411 89
+ 3305 3804
= 17 23413
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
imp 23412 23418
imp 23419 89
imp 23420 89
imp 18214 23421
imp 23422 89
imp 23423 89
imp 350 23424
imp 23425 89
imp 23426 89
all 23427
imp 23428 89
imp 23429 89
all 23430
imp 23431 89
s 5244
+ 23433 1
= 23434 3936
imp 23435 89
all 23436
imp 23437 89
+ 3941 5244
= 17 23439
imp 23440 89
all 23441
imp 23442 89
imp 23443 89
imp 23438 23444
imp 23445 89
imp 23446 89
imp 22248 23447
imp 23448 89
imp 23449 89
imp 350 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
all 23456
imp 23457 89
imp 23446 13959
imp 23459 89
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
all 23464
* 247 17
spec 13978 23466 13980
s 5248
+ 23468 1
= 23469 3978
imp 23470 89
all 23471
imp 23472 89
+ 3983 5248
= 17 23474
imp 23475 89
all 23476
imp 23477 89
imp 23478 89
imp 23473 23479
imp 23480 89
imp 23481 89
imp 22304 23482
imp 23483 89
imp 23484 89
imp 350 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
imp 23490 89
all 23491
imp 23492 89
s 5889
+ 23494 1
= 23495 3523
imp 23496 89
all 23497
imp 23498 89
+ 3528 5889
= 17 23500
imp 23501 89
all 23502
imp 23503 89
imp 23504 89
imp 23499 23505
imp 23506 89
imp 23507 89
imp 15858 23508
imp 23509 89
imp 23510 89
imp 350 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
= 265 382
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
imp 380 23524
imp 23525 89
imp 14055 23526
imp 11573 23527
all 23528
all 23529
= 112 23474
imp 23531 89
all 23532
imp 23533 89
imp 23534 89
imp 23473 23535
imp 23536 89
imp 23537 89
imp 23530 23538
imp 23539 89
imp 23540 89
imp 14048 23541
imp 23542 89
imp 23543 89
all 23544
imp 23545 89
spec 23517 5 4510
spec 23544 1 4510
= 373 14111
imp 23549 89
all 23550
imp 23551 89
+ 14116 371
= 292 23553
imp 23554 89
all 23555
imp 23556 89
imp 23557 89
imp 23552 23558
imp 23559 89
spec 14159 58 14164
mp 14129 23561 14177
= 22529 11866
imp 23563 89
all 23564
imp 23565 89
+ 11871 22038
= 285 23567
imp 23568 89
all 23569
imp 23570 89
imp 23571 89
imp 23566 23572
imp 23573 89
imp 13074 23574
imp 14182 23575
= 373 14198
imp 23577 89
all 23578
imp 23579 89
+ 14203 371
= 461 23581
imp 23582 89
all 23583
imp 23584 89
imp 23585 89
imp 23580 23586
imp 23587 89
imp 1686 23588
imp 1268 23589
all 23590
spec 23591 5 4510
spec 23576 1 23592
mp 465 23593 4510
mp 11586 23594 14376
mp 23560 23562 23595
intro 23596
mp 465 23597 14399
mp 389 4510 23598
intro 23599
* 6 17
s 23601
+ 23602 1
= 23603 14408
imp 23604 89
all 23605
imp 23606 89
+ 14413 23601
= 265 23608
imp 23609 89
all 23610
imp 23611 89
imp 23612 89
imp 23607 23613
imp 23614 89
+ 765 1
= 23616 14424
imp 23617 89
all 23618
imp 23619 89
+ 14429 764
= 265 23621
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
imp 23620 23626
imp 23627 89
subst 23628 292 1 14604 4510
subst 23615 285 5 14422 23629
mp 389 4510 23630
intro 23631
mp 14109 23600 23632
intro 23633
dne 23634
intro 23635
intro 23636
gen 23637
gen 23638
mp 22248 4510 23639
mp 23446 23640 4510
intro 23641
mp 23449 14107 23642
intro 23643
mp 23452 23548 23644
intro 23645
mp 23546 23547 23646
intro 23647
intro 23648
mp 23459 4510 14628
intro 23650
dne 23651
mp 13958 23649 23652
intro 23653
mp 23446 4510 4510
intro 23655
intro 23656
mp 23459 4510 23657
intro 23658
dne 23659
mp 23446 23654 23660
intro 23661
mp 23460 23662 4510
mp 23519 4510 23663
intro 23664
gen 23665
mp 23462 4510 23666
intro 23667
dne 23668
mp 23493 4510 23669
intro 23670
gen 23671
mp 23465 23467 23672
intro 23673
dne 23674
intro 23675
mp 1748 4510 14658
intro 23677
dne 23678
mp 264 23676 23679
intro 23680
mp 1746 4510 4510
intro 23682
intro 23683
mp 1748 4510 23684
intro 23685
dne 23686
mp 1746 23681 23687
intro 23688
mp 1749 4510 4510
intro 23690
intro 23691
mp 1751 4510 23692
intro 23693
dne 23694
mp 1749 23689 23695
intro 23696
mp 1751 4510 14682
intro 23698
dne 23699
mp 350 23697 23700
intro 23701
mp 1752 23702 4510
mp 23458 4510 23703
intro 23704
gen 23705
mp 1754 4510 23706
intro 23707
dne 23708
mp 23432 4510 23709
intro 23710
gen 23711
mp 1757 4510 23712
intro 23713
dne 23714
intro 23715
gen 23716
gen 23717
mp 1795 23406 23718
intro 23719
= 7 11892
imp 23721 89
all 23722
imp 23723 89
+ 11897 5
= 461 23725
imp 23726 89
all 23727
imp 23728 89
imp 23729 89
imp 23724 23730
imp 23731 89
imp 23732 89
all 23733
imp 1718 89
all 23735
imp 23736 89
= 333 363
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
imp 361 23742
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
all 23747
spec 1259 292 4510
spec 23748 265 23749
spec 23737 5 23750
* 249 461
s 23752
= 7 23753
imp 23754 89
all 23755
imp 23756 89
* 1 23753
+ 23758 5
= 762 23759
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
imp 23757 23764
imp 23765 89
* 249 292
s 23767
= 169 23768
imp 23769 89
all 23770
imp 23771 89
* 1 23768
+ 23773 17
= 285 23774
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
imp 23772 23779
imp 23780 89
= 7 23768
imp 23782 89
all 23783
imp 23784 89
+ 23773 5
= 285 23786
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
imp 23785 23791
imp 23792 89
imp 23793 104
imp 23781 23794
* 394 285
s 23796
= 169 23797
imp 23798 89
all 23799
imp 23800 89
* 1 23797
+ 23802 17
= 461 23803
imp 23804 89
all 23805
imp 23806 89
imp 23807 89
imp 23801 23808
imp 23809 89
= 7 23797
imp 23811 89
all 23812
imp 23813 89
+ 23802 5
= 461 23815
imp 23816 89
all 23817
imp 23818 89
imp 23819 89
imp 23814 23820
imp 23821 89
imp 23822 104
imp 23810 23823
all 23824
* 247 461
s 23826
= 169 23827
imp 23828 89
all 23829
imp 23830 89
* 1 23827
+ 23832 17
= 762 23833
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
imp 23831 23838
imp 23839 89
= 7 23827
imp 23841 89
all 23842
imp 23843 89
+ 23832 5
= 762 23845
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
imp 23844 23850
imp 23851 89
imp 23852 104
imp 23840 23853
all 23854
all 23855
= 333 277
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
imp 275 23861
imp 23862 89
= 333 708
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
imp 707 23868
imp 23869 89
imp 23870 104
imp 23863 23871
all 23872
all 23873
all 23874
spec 721 265 4510
spec 23875 127 23876
spec 23856 17 23877
spec 23825 1 23878
spec 23795 5 23879
imp 23766 23793
imp 2268 23881
imp 1671 14244
all 23883
spec 23884 17 4510
spec 23882 1 23885
mp 2601 23886 4510
mp 23732 23887 4510
mp 22528 23880 23888
mp 12392 23889 4510
subst 23766 1 5 23890 4510
mp 11905 4510 23891
intro 23892
gen 23893
mp 23734 23751 23894
intro 23895
dne 23896
intro 23897
intro 23898
intro 23899
gen 23900
gen 23901
gen 23902
gen 23903
gen 23904
gen 23905
gen 23906
mp 1743 23720 23907
intro 23908
imp 1466 1425
imp 1386 23910
all 23911
+ 265 17
+ 23913 1
= 23914 5
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
imp 23912 23919
imp 23920 89
imp 23921 89
imp 1386 23922
imp 23923 89
imp 23924 89
all 23925
+ 293 1
= 23927 5
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
imp 1428 23932
imp 23933 89
imp 23934 89
imp 1386 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
spec 1438 113 4510
spec 23940 5 23941
imp 1718 370
imp 2079 23943
all 23944
all 23945
imp 23946 89
imp 2132 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
imp 1686 1653
imp 1671 23956
all 23957
all 23958
imp 23959 89
all 23960
= 4612 5
imp 23962 89
all 23963
imp 23964 89
imp 15957 1425
imp 1386 23966
all 23967
= 1862 5
imp 23969 89
all 23970
imp 23971 89
imp 1718 1653
imp 2079 23973
all 23974
all 23975
imp 23976 89
all 23977
imp 23978 89
imp 23972 23979
imp 23968 23980
imp 1386 23981
imp 14243 1653
imp 1590 23983
all 23984
all 23985
imp 23986 89
all 23987
imp 23988 89
imp 23184 23989
imp 1428 23990
imp 1386 23991
all 23992
= 294 1598
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
imp 1596 23998
imp 23999 89
imp 24000 1653
imp 1590 24001
all 24002
all 24003
imp 24004 89
all 24005
imp 24006 89
imp 22571 24007
imp 1428 24008
imp 1386 24009
all 24010
all 24011
spec 1666 127 4510
spec 24012 112 24013
spec 23993 17 24014
spec 23982 1 24015
mp 1386 24016 4510
mp 23912 24017 4510
= 4612 23913
imp 24019 89
all 24020
imp 24021 89
= 1862 293
imp 24023 89
all 24024
imp 24025 89
imp 23931 23972
imp 24026 24027
= 286 17
imp 24029 89
all 24030
imp 24031 89
imp 108 23184
imp 24032 24033
all 24034
spec 125 127 4510
spec 24035 19498 24036
spec 24028 1 24037
= 19498 19498
spec 24020 5 4510
refl 19498
law 24041
mp 24039 24040 24042
intro 24043
mp 24022 24038 24044
mp 23918 24045 4510
mp 23965 24018 24046
imp 14243 370
imp 465 24048
all 24049
all 24050
imp 24051 89
imp 10617 24052
imp 24053 89
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
all 24058
imp 24059 89
= 432 23364
imp 24061 89
all 24062
imp 24063 89
* 1 23364
+ 24065 127
= 5 24066
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
imp 24064 24071
imp 24072 89
= 127 11579
imp 24074 89
all 24075
imp 24076 89
imp 24077 89
imp 11577 24078
imp 24079 89
= 112 11579
imp 24081 89
all 24082
imp 24083 89
imp 24084 89
imp 11577 24085
imp 24086 89
imp 24080 24087
imp 2079 24088
all 24089
all 24090
imp 24091 89
imp 24073 24092
imp 24093 89
imp 24094 89
all 24095
imp 15957 1510
imp 1386 24097
all 24098
= 8 292
imp 24100 89
all 24101
imp 24102 89
imp 24103 1576
imp 1386 24104
all 24105
* 469 127
s 24107
= 169 24108
imp 24109 89
all 24110
imp 24111 89
* 1 24108
+ 24113 17
= 5 24114
imp 24115 89
all 24116
imp 24117 89
imp 24118 89
imp 24112 24119
imp 24120 89
= 265 1598
imp 24122 89
all 24123
imp 24124 89
imp 24125 89
imp 1596 24126
imp 24127 89
imp 24128 1612
imp 465 24129
all 24130
all 24131
imp 24132 89
imp 24121 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 1421 24138
imp 24106 24139
imp 1572 24140
imp 1421 1470
imp 1386 24142
all 24143
= 5 12385
imp 24145 89
all 24146
imp 24147 89
imp 24148 89
imp 12383 24149
imp 24150 89
= 292 1679
imp 24152 89
all 24153
imp 24154 89
imp 24155 89
imp 1677 24156
imp 24157 89
= 112 1679
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
imp 1677 24163
imp 24164 89
imp 24158 24165
imp 1590 24166
all 24167
all 24168
imp 24169 89
imp 24151 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
imp 1466 24175
imp 24144 24176
imp 1462 24177
all 24178
spec 1628 1 4510
spec 1627 5 24180
spec 24179 112 24181
spec 24141 17 24182
mp 1382 24183 4510
mp 24099 24184 4510
= 23927 17
imp 24186 89
all 24187
imp 24188 89
= 113 293
imp 24190 89
all 24191
imp 24192 89
= 128 16126
imp 24194 89
all 24195
imp 24196 89
+ 16126 1
= 24198 5
imp 24199 89
all 24200
imp 24201 89
imp 24202 1638
imp 24197 24203
imp 108 23965
imp 13052 24205
all 24206
spec 125 17 4510
spec 24207 23913 24208
spec 24204 5 24209
+ 17 265
= 24211 23913
spec 24191 265 4510
+ 1 112
= 113 24214
spec 15 17 4510
spec 24215 265 24216
mp 24212 24213 24217
intro 24218
mp 24193 24210 24219
mp 24189 24220 4510
mp 117 24185 24221
= 7095 998
imp 24223 89
all 24224
imp 24225 89
+ 1003 292
= 17 24227
imp 24228 89
all 24229
imp 24230 89
imp 24231 89
imp 24226 24232
imp 24233 89
imp 14266 370
imp 977 24235
all 24236
all 24237
imp 24238 89
imp 24234 24239
imp 24240 89
imp 24241 89
all 24242
imp 24243 89
imp 24244 89
all 24245
imp 24246 89
spec 24245 1 4510
imp 1718 24087
imp 2079 24249
all 24250
all 24251
imp 24252 89
imp 24073 24253
imp 24254 89
spec 24055 17 4510
mp 24073 4510 4510
= 265 13067
imp 24258 89
all 24259
imp 24260 89
imp 24261 89
imp 13066 24262
imp 24263 89
= 127 13067
imp 24265 89
all 24266
imp 24267 89
imp 24268 89
imp 13066 24269
imp 24270 89
imp 24264 24271
imp 15739 24272
= 265 1679
imp 24274 89
all 24275
imp 24276 89
imp 24277 89
imp 1677 24278
imp 24279 89
imp 24158 24280
imp 977 24281
all 24282
spec 24283 5 4510
spec 24273 1 24284
mp 2079 24285 4510
* 247 762
s 24287
= 7 24288
imp 24289 89
all 24290
imp 24291 89
* 1 24288
+ 24293 5
= 333 24294
imp 24295 89
all 24296
imp 24297 89
imp 24298 89
imp 24292 24299
imp 24300 89
imp 24301 24264
imp 15739 24302
imp 14266 24158
imp 977 24304
all 24305
spec 24306 5 4510
spec 24303 1 24307
mp 2079 24308 4510
mp 1718 24309 4510
mp 24080 24286 24310
intro 24311
intro 24312
gen 24313
gen 24314
mp 24252 24257 24315
intro 24316
mp 24255 24256 24317
intro 24318
mp 24057 24248 24319
intro 24320
intro 24321
mp 24091 4510 4510
intro 24323
intro 24324
mp 24093 4510 24325
intro 24326
dne 24327
mp 24091 24322 24328
intro 24329
intro 24257
intro 24331
mp 24093 4510 24332
intro 24333
dne 24334
mp 24073 24330 24335
intro 24336
mp 24094 24337 4510
mp 24247 4510 24338
intro 24339
gen 24340
mp 24096 24222 24341
intro 24342
dne 24343
mp 24060 4510 24344
intro 24345
gen 24346
mp 23961 24047 24347
intro 24348
dne 24349
intro 24350
mp 23918 4510 4510
intro 24352
intro 24353
mp 23920 4510 24354
intro 24355
dne 24356
mp 23918 24351 24357
intro 24358
mp 23912 4510 4510
intro 24360
intro 24361
mp 23920 4510 24362
intro 24363
dne 24364
mp 23912 24359 24365
intro 24366
mp 23921 4510 4510
intro 24368
intro 24369
mp 23923 4510 24370
intro 24371
dne 24372
mp 23921 24367 24373
intro 24374
mp 1386 4510 4510
intro 24376
intro 24377
mp 23923 4510 24378
intro 24379
dne 24380
mp 1386 24375 24381
intro 24382
mp 23924 24383 4510
mp 23955 4510 24384
intro 24385
gen 24386
mp 23926 23942 24387
intro 24388
dne 24389
gen 24390
gen 24391
gen 24392
gen 24393
mp 1703 23909 24394
intro 24395
= 169 127
imp 24397 89
all 24398
imp 24399 89
imp 1686 24087
imp 24400 24401
all 24402
all 24403
imp 24404 89
all 24405
imp 24406 89
imp 1421 24407
all 24408
spec 24408 5 4510
spec 92 5 4510
mp 16990 24410 24411
intro 24412
= 169 249
imp 24414 89
all 24415
imp 24416 89
imp 24417 24401
all 24418
all 24419
imp 24420 89
all 24421
imp 24422 89
imp 1517 24423
imp 24408 24424
all 24425
imp 1363 1654
all 24427
all 24428
imp 24429 89
all 24430
imp 24431 89
imp 14888 24432
ind 24408
= 0 363
imp 24435 89
all 24436
imp 24437 89
imp 24438 89
imp 361 24439
imp 24440 89
imp 11586 24441
imp 1363 24442
all 24443
all 24444
spec 24430 0 4510
mp 24445 24446 14914
intro 24447
intro 24448
mp 24433 24434 24449
mp 1421 4510 4510
= 169 394
imp 24452 89
all 24453
imp 24454 89
imp 1718 1612
imp 24455 24456
all 24457
all 24458
imp 24459 89
all 24460
imp 24461 89
imp 14243 24165
imp 1762 24463
all 24464
all 24465
imp 24466 89
all 24467
imp 24468 89
= 5 11943
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
imp 11941 24474
imp 24475 89
imp 24280 24165
imp 1671 24477
all 24478
all 24479
imp 24480 89
imp 24476 24481
imp 24482 89
imp 24483 89
all 24484
= 231 265
imp 24486 89
all 24487
imp 24488 89
= 59 292
imp 24490 89
all 24491
imp 24492 89
imp 15957 24493
imp 1386 24494
all 24495
= 5 12061
imp 24497 89
all 24498
imp 24499 89
imp 24500 89
imp 12059 24501
imp 24502 89
= 292 1711
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
imp 1709 24508
imp 24509 89
= 112 1711
imp 24511 89
all 24512
imp 24513 89
imp 24514 89
imp 1709 24515
imp 24516 89
imp 24510 24517
imp 2079 24518
all 24519
all 24520
imp 24521 89
imp 24503 24522
imp 24523 89
imp 24524 89
all 24525
imp 24526 89
imp 15957 24527
imp 24496 24528
imp 24489 24529
= 231 292
imp 24531 89
all 24532
imp 24533 89
= 59 285
imp 24535 89
all 24536
imp 24537 89
imp 1421 24538
imp 1386 24539
all 24540
= 5 11898
imp 24542 89
all 24543
imp 24544 89
imp 24545 89
imp 11896 24546
imp 24547 89
= 285 14236
imp 24549 89
all 24550
imp 24551 89
imp 24552 89
imp 14234 24553
imp 24554 89
= 112 14236
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
imp 14234 24560
imp 24561 89
imp 24555 24562
imp 1590 24563
all 24564
all 24565
imp 24566 89
imp 24548 24567
imp 24568 89
imp 24569 89
all 24570
imp 24571 89
imp 24103 24572
imp 24541 24573
imp 24534 24574
all 24575
= 461 1598
imp 24577 89
all 24578
imp 24579 89
imp 24580 89
imp 1596 24581
imp 24582 89
imp 24583 1612
imp 1590 24584
all 24585
all 24586
imp 24587 89
imp 1586 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 1421 24593
imp 1579 24594
imp 1572 24595
all 24596
all 24597
spec 1628 5 4510
spec 24598 112 24599
spec 24576 17 24600
spec 24530 1 24601
mp 1462 24602 4510
= 8 285
imp 24604 89
all 24605
imp 24606 89
imp 24607 24493
imp 1386 24608
spec 24609 1 4510
mp 1386 24610 4510
imp 23965 108
imp 13047 24612
spec 125 1 4510
spec 124 112 24614
spec 24613 265 24615
mp 1466 24616 4510
mp 13105 24617 4510
mp 24103 24611 24618
intro 24619
intro 24620
gen 24621
mp 1473 24603 24622
= 286 127
imp 24624 89
all 24625
imp 24626 89
imp 22571 108
imp 14383 24628
spec 124 292 24614
spec 24629 112 24630
imp 12231 12369
= 8 762
imp 24633 89
all 24634
imp 24635 89
imp 1718 24636
all 24637
= 8 333
imp 24639 89
all 24640
imp 24641 89
imp 23744 24642
all 24643
all 24644
spec 1633 292 4510
spec 24645 265 24646
spec 24638 17 24647
spec 24632 1 24648
mp 13074 24649 4510
mp 24607 24631 24650
mp 24627 24651 4510
mp 1466 24623 24652
imp 14266 24517
imp 13752 24654
all 24655
all 24656
imp 24657 89
all 24658
imp 24659 89
spec 24658 1 4510
= 5 265
imp 24662 89
= 248 285
imp 24664 89
all 24665
imp 24666 89
= 292 23845
imp 24668 89
all 24669
imp 24670 89
imp 24671 89
imp 23844 24672
imp 24673 89
= 127 23845
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
imp 23844 24679
imp 24680 89
imp 24674 24681
imp 24667 24682
= 265 14236
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
imp 14234 24688
imp 24689 89
imp 24555 24690
imp 465 24691
all 24692
spec 24693 5 4510
spec 24683 1 24694
mp 1671 24695 4510
* 247 333
s 24697
= 7 24698
imp 24699 89
all 24700
imp 24701 89
* 1 24698
+ 24703 5
= 294 24704
imp 24705 89
all 24706
imp 24707 89
imp 24708 89
imp 24702 24709
imp 24710 89
imp 24711 24674
imp 24667 24712
imp 14290 24555
imp 465 24714
all 24715
spec 24716 5 4510
spec 24713 1 24717
mp 1671 24718 4510
mp 14243 24719 4510
mp 24280 24696 24720
intro 24721
spec 14387 265 14388
spec 14394 265 14395
mp 1762 24724 4510
mp 15294 24723 24725
mp 24663 24726 4510
mp 1671 24722 24727
mp 24165 4510 24728
intro 24729
* 6 461
s 24731
= 169 24732
imp 24733 89
all 24734
imp 24735 89
* 1 24732
+ 24737 17
= 127 24738
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
imp 24736 24743
imp 24744 89
subst 4213 5 265 4510 4521
= 7 2833
imp 24747 89
all 24748
imp 24749 89
+ 2838 5
= 333 24751
imp 24752 89
all 24753
imp 24754 89
imp 24755 89
imp 24750 24756
imp 24757 89
* 307 461
s 24759
= 7 24760
imp 24761 89
all 24762
imp 24763 89
* 1 24760
+ 24765 5
= 127 24766
imp 24767 89
all 24768
imp 24769 89
imp 24770 89
imp 24764 24771
imp 24772 89
= 7 3167
imp 24774 89
all 24775
imp 24776 89
+ 3172 5
= 294 24778
imp 24779 89
all 24780
imp 24781 89
imp 24782 89
imp 24777 24783
imp 24784 89
imp 24785 17368
imp 13411 24786
= 169 10647
imp 24788 89
all 24789
imp 24790 89
+ 10652 17
= 287 24792
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
imp 24791 24797
imp 24798 89
= 7 10647
imp 24800 89
all 24801
imp 24802 89
+ 10652 5
= 287 24804
imp 24805 89
all 24806
imp 24807 89
imp 24808 89
imp 24803 24809
imp 24810 89
imp 24811 104
imp 24799 24812
all 24813
* 247 287
s 24815
= 169 24816
imp 24817 89
all 24818
imp 24819 89
* 1 24816
+ 24821 17
= 308 24822
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
imp 24820 24827
imp 24828 89
= 7 24816
imp 24830 89
all 24831
imp 24832 89
+ 24821 5
= 308 24834
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
imp 24833 24839
imp 24840 89
imp 24841 104
imp 24829 24842
all 24843
all 24844
= 315 277
imp 24846 89
all 24847
imp 24848 89
imp 24849 89
imp 275 24850
imp 24851 89
= 315 708
imp 24853 89
all 24854
imp 24855 89
imp 24856 89
imp 707 24857
imp 24858 89
imp 24859 104
imp 24852 24860
all 24861
all 24862
all 24863
spec 721 762 4510
spec 24864 461 24865
spec 24845 265 24866
spec 24814 112 24867
spec 24787 1 24868
mp 13477 24869 4510
mp 24758 24870 4510
subst 24773 112 1 24871 4510
intro 24872
* 6 333
s 24874
= 169 24875
imp 24876 89
all 24877
imp 24878 89
* 1 24875
+ 24880 17
= 294 24881
imp 24882 89
all 24883
imp 24884 89
imp 24885 89
imp 24879 24886
imp 24887 89
subst 21914 265 5 24746 21962
subst 24888 5 265 24889 4510
mp 24758 24873 24890
subst 24745 265 5 24746 24891
mp 24165 4510 24892
intro 24893
mp 24663 24730 24894
intro 24895
dne 24896
intro 24897
intro 24898
gen 24899
gen 24900
mp 24466 24661 24901
intro 24902
intro 24903
mp 24480 4510 4510
intro 24905
intro 24906
mp 24482 4510 24907
intro 24908
dne 24909
mp 24480 24904 24910
intro 24911
mp 24476 4510 4510
intro 24913
intro 24914
mp 24482 4510 24915
intro 24916
dne 24917
mp 24476 24912 24918
intro 24919
mp 24483 24920 4510
mp 24660 4510 24921
intro 24922
gen 24923
mp 24485 24653 24924
intro 24925
dne 24926
mp 24469 4510 24927
intro 24928
gen 24929
mp 13076 13093 24930
intro 24931
dne 24932
mp 24462 4510 24933
intro 24934
gen 24935
mp 24406 24451 24936
intro 24937
dne 24938
intro 24939
= 25 168
imp 24941 89
all 24942
imp 24943 89
imp 186 108
imp 24944 24945
spec 124 193 24614
spec 24946 17 24947
spec 102 1 4510
mp 102 24948 24949
mp 1517 24950 4510
mp 1421 24940 24951
intro 24952
intro 24953
gen 24954
mp 24426 24450 24955
mp 24409 24413 24956
intro 24957
intro 24958
intro 24959
gen 24960
gen 24961
gen 24962
gen 24963
mp 1667 24396 24964
intro 24965
mp 367 4510 4510
intro 24967
intro 24968
mp 369 4510 24969
intro 24970
dne 24971
+ 5 362
= 24973 127
spec 13045 362 4510
* 5 271
+ 17 24976
= 24977 1
subst 6321 127 363 4510 6323
= 25 42
spec 15 5 4510
spec 24980 362 24981
subst 24978 363 127 24979 24982
mp 24974 24975 24983
intro 24984
mp 13047 4510 24985
intro 24986
gen 24987
mp 366 24972 24988
intro 24989
dne 24990
intro 24991
gen 24992
gen 24993
gen 24994
gen 24995
mp 1634 24966 24996
intro 24997
* 6 265
s 24999
* 25000 1
* 11937 17
s 25002
= 25001 25003
imp 25004 89
all 25005
imp 25006 89
imp 16779 25007
all 25008
imp 25009 89
all 25010
imp 204 1470
imp 1386 25012
all 25013
* 6 292
s 25015
* 25016 1
* 11851 17
s 25018
= 25017 25019
imp 25020 89
all 25021
imp 25022 89
imp 1517 25023
all 25024
imp 25025 89
all 25026
imp 25027 89
imp 25014 25028
imp 1462 25029
spec 1534 17 4510
spec 25030 5 25031
mp 1572 25032 4510
mp 1579 25033 4510
= 5 12176
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
imp 12175 25039
imp 25040 89
imp 1686 24165
imp 1671 25042
all 25043
all 25044
imp 25045 89
imp 25041 25046
imp 25047 89
imp 25048 89
all 25049
imp 25050 89
* 271 5
s 25052
* 270 265
+ 25054 17
* 25053 25055
+ 265 25056
= 25057 277
imp 25058 89
all 25059
imp 25060 89
imp 25061 89
imp 275 25062
imp 25063 89
* 12055 112
s 25065
* 12054 285
+ 25067 127
* 25066 25068
+ 285 25069
= 25070 1598
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
imp 1596 25075
imp 25076 89
imp 1605 25077
imp 1590 25078
all 25079
all 25080
imp 25081 89
imp 25064 25082
imp 25083 89
s 690
* 356 127
+ 25086 5
* 25085 25087
+ 127 25088
spec 25049 25089 4510
= 25 270
imp 25091 89
all 25092
imp 25093 89
imp 121 14393
spec 175 5 4510
spec 25095 356 25096
= 128 270
imp 25098 89
all 25099
imp 25100 89
imp 23965 121
imp 15464 25102
imp 108 1638
imp 13037 25104
all 25105
spec 125 5 4510
spec 25106 112 25107
spec 25103 356 25108
mp 13032 25109 4510
+ 4574 1
= 25111 270
imp 25112 89
all 25113
imp 25114 89
= 128 4574
imp 25116 89
all 25117
imp 25118 89
* 51 265
= 4612 25120
imp 25121 89
all 25122
imp 25123 89
+ 25120 1
= 25125 5
imp 25126 89
all 25127
imp 25128 89
imp 25129 23965
imp 25124 25130
= 1862 17
imp 25132 89
all 25133
imp 25134 89
imp 108 23972
imp 25135 25136
all 25137
spec 125 112 4510
spec 25138 4571 25139
spec 25131 356 25140
= 112 4571
imp 17368 23965
spec 110 112 4510
spec 25143 4571 25144
= 1 4574
refl 4571
law 25147
subst 25146 4571 112 4591 25148
mp 25142 25145 25149
mp 25119 25141 25150
= 25125 250
imp 25152 89
all 25153
imp 25154 89
imp 23965 25155
imp 18245 25156
= 231 394
imp 25158 89
all 25159
imp 25160 89
+ 11824 1
= 25162 2083
imp 25163 89
all 25164
imp 25165 89
imp 108 25166
imp 25161 25167
all 25168
= 25162 148
imp 25170 89
all 25171
imp 25172 89
imp 108 25173
imp 1572 25174
all 25175
all 25176
spec 157 51 4510
spec 25177 168 25178
spec 25169 112 25179
spec 25157 112 25180
mp 18241 25181 18254
spec 92 112 4510
mp 16612 25182 25183
mp 25115 25151 25184
mp 25101 25110 25185
mp 25094 25097 25186
mp 275 4510 25187
* 1 25087
+ 25189 127
* 25190 357
+ 25191 5
= 25089 25192
spec 25059 25190 4510
s 1549
* 25195 25055
+ 265 25196
* 1 25055
+ 25198 265
* 25199 271
+ 25200 17
= 25197 25201
* 11937 1
s 25203
* 11936 292
+ 25205 5
* 25204 25206
+ 292 25207
* 1 25206
+ 25209 292
* 25210 11937
+ 25211 5
= 25208 25212
all 25213
* 12055 1
s 25215
* 12054 17
+ 25217 5
* 25216 25218
+ 17 25219
* 1 25218
+ 25221 17
* 25222 12055
+ 25223 5
= 25220 25224
all 25225
all 25226
spec 1547 356 4510
spec 25227 127 25228
spec 25214 5 25229
spec 25202 1 25230
mp 25193 25194 25231
intro 25232
mp 25061 25188 25233
intro 25234
mp 25064 4510 25235
* 1592 1
= 25237 25069
imp 25238 89
all 25239
imp 25240 89
* 11892 1
= 25242 5
imp 25243 89
all 25244
imp 25245 89
= 12539 11898
imp 25247 89
all 25248
imp 25249 89
imp 25250 89
imp 11896 25251
imp 25252 89
imp 25246 25253
imp 11905 25254
+ 25205 112
* 25003 25256
= 169 23753
imp 25258 89
all 25259
imp 25260 89
+ 23758 17
= 762 25262
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 25261 25267
imp 25268 89
* 23753 1
= 25270 5
imp 25271 89
all 25272
imp 25273 89
+ 762 5
= 25275 25262
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
imp 25261 25280
imp 25281 89
imp 25274 25282
imp 25269 25283
all 25284
= 169 24288
imp 25286 89
all 25287
imp 25288 89
+ 24293 17
= 333 25290
imp 25291 89
all 25292
imp 25293 89
imp 25294 89
imp 25289 25295
imp 25296 89
* 24288 1
= 25298 5
imp 25299 89
all 25300
imp 25301 89
= 6794 25290
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
imp 25289 25307
imp 25308 89
imp 25302 25309
imp 25297 25310
all 25311
all 25312
= 294 277
imp 25314 89
all 25315
imp 25316 89
imp 25317 89
imp 275 25318
imp 25319 89
+ 294 5
= 25321 277
imp 25322 89
all 25323
imp 25324 89
imp 25325 89
imp 275 25326
imp 25327 89
imp 1553 25328
imp 25320 25329
all 25330
all 25331
all 25332
spec 1567 292 4510
spec 25333 265 25334
spec 25313 5 25335
spec 25285 1 25336
spec 25255 25257 25337
mp 1605 25338 4510
= 25237 25066
imp 25340 89
all 25341
imp 25342 89
* 469 285
s 25344
* 25345 127
s 25346
= 25242 25347
imp 25348 89
all 25349
imp 25350 89
* 25347 5
= 25242 25352
imp 25353 89
all 25354
imp 25355 89
imp 25351 25356
= 25270 17
imp 25358 89
all 25359
imp 25360 89
= 25270 69
imp 25362 89
all 25363
imp 25364 89
imp 25361 25365
all 25366
spec 1406 25000 4510
spec 25367 25003 25368
spec 25357 25256 25369
* 6 285
s 25371
* 25372 1
= 25373 25347
imp 25374 89
all 25375
imp 25376 89
imp 2978 25377
spec 25378 5 4510
mp 1590 25379 4510
mp 25343 25370 25380
mp 25241 25339 25381
intro 25382
intro 25383
gen 25384
gen 25385
mp 25081 25236 25386
intro 25387
mp 25084 25090 25388
intro 25389
mp 25051 4510 25390
intro 25391
gen 25392
mp 25011 25034 25393
intro 25394
dne 25395
intro 25396
intro 25397
intro 25398
gen 25399
gen 25400
gen 25401
gen 25402
mp 1629 24998 25403
intro 25404
mp 275 4510 4510
intro 25406
intro 25407
mp 283 4510 25408
intro 25409
dne 25410
mp 275 4510 25411
mp 281 4510 4510
intro 25413
intro 25414
mp 283 4510 25415
intro 25416
dne 25417
= 6298 12176
imp 25419 89
all 25420
imp 25421 89
= 25203 17
imp 25423 89
all 25424
+ 12060 127
= 2173 25426
imp 25427 89
all 25428
imp 25429 89
* 8 11937
+ 25431 112
= 6298 25432
spec 25428 8 4510
* 18 12055
+ 25435 127
= 24214 25436
* 5 11937
+ 25438 112
subst 11848 292 25439 4510 21910
* 17 12055
+ 25441 127
+ 25442 1
= 25443 25436
* 12055 5
= 1 25445
refl 25203
law 25447
subst 25446 25203 17 4510 25448
subst 15963 17 25203 25449 15965
+ 25442 25445
= 25451 1
* 1 20007
+ 2733 112
+ 20008 25454
+ 5 25455
+ 4582 25456
+ 25453 25457
+ 1 25458
= 1 25436
= 25436 1
+ 20008 2733
+ 5 25462
+ 4582 25463
+ 25453 25464
+ 1 25465
+ 25466 112
+ 20027 17395
+ 17 25468
+ 13710 25469
+ 21225 25470
+ 5 25471
+ 25472 127
= 25473 1
+ 25465 112
+ 1 25475
+ 25471 127
+ 5 25477
= 25478 8
= 25477 1
+ 25464 112
+ 25453 25481
+ 25470 127
+ 21225 25483
+ 21225 1
= 25484 25485
= 25483 1
+ 25463 112
+ 4582 25488
+ 25469 127
+ 13710 25490
+ 13710 1
= 25491 25492
= 25490 1
+ 25462 112
+ 5 25495
+ 25468 127
+ 17 25497
= 25498 25
+ 25468 1
+ 17395 1
+ 20027 25501
= 25500 25502
+ 20162 5
+ 25504 1
+ 20162 8
= 25505 25506
all 25507
spec 23 20008 4510
spec 25508 2733 25509
spec 25503 112 25510
refl 25496
law 25512
subst 25499 25495 25455 25511 25513
+ 25469 1
+ 17 25500
= 25515 25516
+ 112 8
= 159 25518
all 25519
spec 23 5 4510
spec 25520 25462 25521
spec 25517 112 25522
subst 25494 25496 25456 25514 25523
refl 25489
law 25525
subst 25493 25488 25456 25524 25526
+ 25470 1
+ 13710 25515
= 25528 25529
+ 18092 5
+ 25531 1
+ 18092 8
= 25532 25533
all 25534
spec 23 4582 4510
spec 25535 25463 25536
spec 25530 112 25537
subst 25487 25489 25457 25527 25538
refl 25482
law 25540
subst 25486 25481 25457 25539 25541
+ 25471 1
+ 21225 25528
= 25543 25544
+ 21231 5
+ 25546 1
+ 21231 8
= 25547 25548
all 25549
spec 23 25453 4510
spec 25550 25464 25551
spec 25545 112 25552
subst 25480 25482 25458 25542 25553
refl 25476
law 25555
subst 25479 25475 25458 25554 25556
+ 25472 1
+ 5 25543
= 25558 25559
spec 22 25465 6995
spec 25560 112 25561
subst 25474 25476 25459 25557 25562
= 25436 6807
= 25435 1
+ 20007 265
+ 51 25566
* 13 25567
+ 5 17
+ 20000 292
+ 51 25570
* 25569 25571
= 25572 1
+ 25453 4582
+ 1 25574
+ 25575 25463
+ 21225 13710
+ 5 25577
+ 25578 25469
= 25579 1
+ 25574 25463
+ 1 25581
+ 25577 25469
+ 5 25583
= 25584 8
+ 25577 1
+ 21225 25492
= 25586 25587
spec 25550 4582 25551
spec 25588 25463 25589
refl 25582
law 25591
subst 25585 25581 25465 25590 25592
+ 25578 1
+ 5 25586
= 25594 25595
spec 22 25574 6995
spec 25596 25463 25597
subst 25580 25582 25466 25593 25598
* 1 25567
* 5 25567
+ 25600 25601
* 5 25571
* 17 25571
+ 25603 25604
= 25605 1
+ 25575 25601
+ 25578 25604
= 25608 25594
= 25604 1
* 5 25566
+ 17248 25611
* 17 51
* 17 25570
+ 25613 25614
= 25615 1
+ 5 25611
+ 17 25614
= 25618 25
+ 20000 1
* 17 25620
+ 20027 70
= 25621 25622
spec 21175 20007 21176
spec 25623 265 25624
refl 25617
law 25626
subst 25619 25611 25462 25625 25627
+ 1 25614
= 25615 25629
spec 53 5 4510
refl 25612
law 25632
subst 25630 17248 5 25631 25633
subst 25616 25617 25463 25628 25634
* 17 231
+ 25613 70
= 25636 25637
spec 21175 51 21176
spec 25638 25566 25639
subst 25610 25612 25463 25635 25640
refl 25607
law 25642
subst 25609 25601 25463 25641 25643
+ 1 25604
= 25605 25645
= 25603 1
* 1 25566
+ 52 25648
* 5 25570
+ 17248 25650
= 25651 1
+ 1 25648
+ 5 25650
= 25654 8
* 5 25620
+ 21225 59
= 25656 25657
spec 74 1 4510
spec 73 20007 25659
spec 25658 265 25660
refl 25653
law 25662
subst 25655 25648 25574 25661 25663
+ 1 25650
= 25651 25665
refl 25649
law 25667
subst 25666 52 1 17251 25668
subst 25652 25653 25575 25664 25669
* 5 231
+ 17248 59
= 25671 25672
spec 73 51 25659
spec 25673 25566 25674
subst 25647 25649 25575 25670 25675
refl 25602
law 25677
subst 25646 25600 25575 25676 25678
subst 25606 25607 25576 25644 25679
* 25569 1
+ 59 70
= 25681 25682
spec 80 1 4510
spec 79 5 25684
spec 25683 25567 25685
subst 25573 25602 25576 25680 25686
subst 25573 25576 25466 25599 25687
* 13 11937
* 25569 12055
= 25690 25681
= 12055 1
+ 25566 51
+ 25570 51
= 25694 1
+ 20007 4568
+ 20000 231
+ 51 25620
= 25697 25698
+ 20029 8
+ 20029 1
+ 5 25701
= 25700 25702
all 25703
spec 34 20007 4510
spec 25704 51 25705
spec 25699 265 25706
+ 20007 4617
+ 20000 19064
= 25709 25620
refl 25708
law 25711
subst 25710 4617 4568 19194 25712
+ 25570 1
+ 20000 1862
= 25714 25715
+ 20029 5
+ 25717 1
= 25718 25700
all 25719
spec 23 20007 4510
spec 25720 265 25721
spec 25716 51 25722
subst 25695 25708 25696 25713 25723
subst 25695 25696 25567 25707 25724
s 25566
= 1 25694
+ 25566 0
s 25728
+ 25570 0
s 25730
= 25731 193
add0 25566
law 25733
refl 25729
law 25735
subst 25732 25728 25566 25734 25736
addS 25566 0
law 25738
subst 25695 25729 25726 25737 25739
refl 25693
law 25741
subst 25727 25693 25726 25740 25742
= 12055 193
= 12054 1
* 4566 265
* 4568 292
= 25747 1
+ 265 20007
spec 6441 20007 6442
+ 25120 20007
* 51 292
+ 25752 20000
+ 1 20000
= 25753 25754
spec 56 265 4510
refl 25751
law 25757
subst 25755 25120 265 25756 25758
spec 4598 265 4605
subst 25748 25751 25749 25759 25760
subst 25748 25749 25566 25750 25761
= 12054 17387
refl 11936
law 25764
subst 25763 249 4566 4636 25765
subst 25745 25746 25566 25762 25766
refl 11937
law 25768
subst 25744 11936 25566 25767 25769
subst 25692 25726 25693 25743 25770
subst 25692 25693 25567 25725 25771
refl 25689
law 25773
subst 25691 11937 25567 25772 25774
= 25435 12060
spec 24980 1 24981
refl 25431
law 25778
subst 25776 8 13 25777 25779
subst 25565 25689 25568 25775 25780
subst 25565 25568 25466 25688 25781
refl 25432
law 25783
subst 25564 25431 25466 25782 25784
subst 25461 25467 25459 25563 25785
subst 25460 25432 25459 25786 25784
+ 25456 25575
+ 17395 127
+ 20027 25789
+ 17 25790
+ 25791 25578
= 25792 1
+ 4582 25455
+ 25453 25794
+ 1 25795
+ 5 25796
+ 13710 25790
+ 21225 25798
+ 5 25799
+ 17 25800
= 25801 1
+ 5 25795
+ 1 25803
+ 17 25799
+ 5 25805
= 25806 8
= 25805 1
+ 5 25794
+ 25453 25809
+ 17 25798
+ 21225 25811
= 25812 25485
+ 17 25492
+ 13710 25
= 25814 25815
+ 5 113
= 25518 25817
all 25818
spec 34 5 4510
spec 25819 4582 25820
spec 25816 25455 25821
refl 25810
law 25823
subst 25813 25809 25457 25822 25824
+ 17 25485
+ 21225 25
= 25826 25827
spec 25819 25453 25820
spec 25828 25794 25829
subst 25808 25810 25458 25825 25830
refl 25804
law 25832
subst 25807 25803 25458 25831 25833
spec 25819 1 25820
spec 32 25795 25835
subst 25802 25804 25459 25834 25836
+ 25455 25575
+ 5 25838
+ 25790 25578
+ 17 25840
= 25841 25
= 25840 1
+ 4582 25454
+ 25453 25844
+ 1 25845
+ 20008 25846
+ 13710 25789
+ 21225 25848
+ 5 25849
+ 20027 25850
= 25851 1
+ 20008 25845
+ 1 25853
+ 20027 25849
+ 5 25855
= 25856 8
= 25855 1
+ 20008 25844
+ 25453 25859
+ 20027 25848
+ 21225 25861
= 25862 25485
+ 20027 25492
+ 20027 1
+ 13710 25865
= 25864 25866
+ 20162 1
+ 5 25868
= 25506 25869
all 25870
spec 34 20008 4510
spec 25871 4582 25872
spec 25867 25454 25873
refl 25860
law 25875
subst 25863 25859 25794 25874 25876
+ 20027 25485
+ 21225 25865
= 25878 25879
spec 25871 25453 25872
spec 25880 25844 25881
subst 25858 25860 25795 25877 25882
refl 25854
law 25884
subst 25857 25853 25795 25883 25885
+ 20027 8
+ 5 25865
= 25887 25888
spec 25871 1 25872
spec 25889 25845 25890
subst 25852 25854 25796 25886 25891
+ 25454 25575
+ 20008 25893
+ 25789 25578
+ 20027 25895
= 25896 25865
= 25895 1
+ 4582 112
+ 25453 25899
+ 1 25900
+ 2733 25901
+ 13710 127
+ 21225 25903
+ 5 25904
+ 17395 25905
= 25906 1
+ 2733 25900
+ 1 25908
+ 17395 25904
+ 5 25910
= 25911 8
= 25910 1
+ 2733 25899
+ 25453 25914
+ 17395 25903
+ 21225 25916
= 25917 25485
+ 17395 25492
+ 13710 25501
= 25919 25920
+ 13848 8
+ 5 19472
= 25922 25923
all 25924
spec 34 2733 4510
spec 25925 4582 25926
spec 25921 112 25927
refl 25915
law 25929
subst 25918 25914 25844 25928 25930
+ 17395 25485
+ 21225 25501
= 25932 25933
spec 25925 25453 25926
spec 25934 25899 25935
subst 25913 25915 25845 25931 25936
refl 25909
law 25938
subst 25912 25908 25845 25937 25939
+ 17395 8
+ 5 25501
= 25941 25942
spec 25925 1 25926
spec 25943 25900 25944
subst 25907 25909 25846 25940 25945
+ 112 25575
+ 2733 25947
+ 127 25578
+ 17395 25949
= 25950 25501
= 25949 1
+ 112 25574
+ 1 25953
+ 127 25577
+ 5 25955
= 25956 8
= 25955 1
+ 112 4582
+ 25453 25959
+ 127 13710
+ 21225 25961
= 25962 25485
spec 6808 4582 6809
refl 25960
law 25965
subst 25963 25959 25899 25964 25966
+ 127 25485
+ 21225 128
= 25968 25969
+ 265 8
+ 5 4612
= 25971 25972
all 25973
spec 34 112 4510
spec 25974 25453 25975
spec 25970 4582 25976
subst 25958 25960 25900 25967 25977
refl 25954
law 25979
subst 25957 25953 25900 25978 25980
+ 5 128
= 19500 25982
spec 25974 1 25975
spec 25983 25574 25984
subst 25952 25954 25901 25981 25985
refl 25948
law 25987
subst 25951 25947 25901 25986 25988
+ 25789 1
+ 17395 128
= 25990 25991
+ 13848 5
+ 25993 1
= 25994 25922
all 25995
spec 23 2733 4510
spec 25996 112 25997
spec 25992 25575 25998
subst 25898 25948 25902 25989 25999
subst 25898 25902 25846 25946 26000
refl 25894
law 26002
subst 25897 25893 25846 26001 26003
+ 25790 1
+ 20027 25990
= 26005 26006
spec 25508 25454 25509
spec 26007 25575 26008
subst 25843 25894 25847 26004 26009
subst 25843 25847 25796 25892 26010
refl 25839
law 26012
subst 25842 25838 25796 26011 26013
+ 25791 1
+ 17 26005
= 26015 26016
spec 25520 25455 25521
spec 26017 25575 26018
subst 25793 25839 25797 26014 26019
subst 25793 25797 25459 25837 26020
+ 25456 25203
+ 25791 25445
= 26023 26015
= 25445 1
* 25567 1
* 25571 5
= 26027 1
* 25566 1
+ 55 26029
* 25570 5
+ 232 26031
= 26032 1
+ 1 26029
+ 5 26031
= 26035 8
= 26031 1
* 20007 1
+ 26038 4581
* 20000 5
+ 26040 18098
= 26041 1
+ 25453 4581
+ 21225 18098
= 26044 25485
refl 26043
law 26046
subst 26045 4581 4582 20537 26047
= 26041 21189
= 26040 1
* 127 4582
* 265 13710
= 26052 1
* 4608 265
* 2733 1
* 5 4581
= 26055 26056
spec 85 127 20530
spec 26057 265 26058
* 6653 265
* 6630 292
= 26061 17387
spec 4583 1 4584
refl 26060
law 26064
subst 26062 6653 4608 26063 26065
= 1 26061
spec 20907 1 20908
spec 6633 265 26068
subst 26067 26060 26051 26069 26065
subst 26053 26060 26054 26066 26070
subst 26053 26054 25453 26059 26071
* 127 4581
* 265 18098
= 26074 4581
refl 26073
law 26076
subst 26075 4581 4582 20537 26077
spec 21397 1 21398
subst 26050 26073 26051 26078 26079
subst 26050 26051 25453 26072 26080
refl 26039
law 26082
subst 26049 26038 25453 26081 26083
subst 26042 26043 25574 26048 26084
* 25570 1
+ 21395 17360
= 26086 26087
* 25717 1
+ 21421 59
= 26089 26090
all 26091
spec 80 20007 4510
spec 26092 265 26093
spec 26088 1 26094
subst 26037 26039 25574 26085 26095
refl 26034
law 26097
subst 26036 26029 25574 26096 26098
+ 1 26031
= 26032 26100
refl 26030
law 26102
subst 26101 55 1 21191 26103
subst 26033 26034 25575 26099 26104
* 25571 1
+ 55 26086
= 26106 26107
spec 4603 25566 4604
spec 26108 1 26109
subst 26028 26030 25575 26105 26110
= 25445 64
subst 26112 11937 25567 25772 25448
subst 26025 26026 25575 26111 26113
refl 26022
law 26115
subst 26024 25203 25575 26114 26116
+ 1 25445
= 25451 26118
= 25442 1
= 25442 6807
= 25441 1
= 25441 70
refl 25438
law 26124
subst 26123 11937 25567 25772 26125
subst 26122 25601 25463 25641 26126
refl 25439
law 26128
subst 26121 25438 25463 26127 26129
subst 26120 25488 25456 25524 26130
+ 25439 25203
refl 26132
law 26133
subst 26119 25439 25456 26131 26134
subst 25452 26022 25788 26117 26135
subst 25452 25788 25459 26021 26136
subst 25452 25459 25432 25787 26137
subst 25444 25203 17 25450 26138
subst 25437 25439 292 25440 26139
mp 25433 25434 26140
intro 26141
mp 25430 4510 26142
intro 26143
gen 26144
mp 25425 4510 26145
intro 26146
dne 26147
mp 25422 4510 26148
intro 26149
gen 26150
mp 280 25418 26151
intro 26152
dne 26153
mp 1558 25412 26154
intro 26155
intro 26156
intro 26157
gen 26158
gen 26159
gen 26160
gen 26161
gen 26162
mp 1568 25405 26163
intro 26164
+ 4572 17
* 251 26166
+ 112 26167
= 26168 1
* 1 17379
* 112 112
* 17 26171
* 1 26172
+ 17 17379
+ 5 26174
+ 26173 26175
+ 26170 26176
+ 19997 26177
+ 64 26178
* 5 26166
+ 26180 112
* 26181 249
+ 26182 17
= 1 26183
= 26183 1
+ 26173 26174
+ 26170 26186
+ 19997 26187
+ 64 26188
+ 26189 5
* 5 4558
* 127 127
* 112 26192
* 5 26193
+ 26194 4559
+ 26191 26195
+ 20038 26196
+ 17377 26197
+ 26198 17
= 26199 1
+ 26188 5
+ 64 26201
+ 26197 17
+ 17377 26203
= 26204 20747
= 26203 1
+ 26187 5
+ 19997 26207
+ 26196 17
+ 20038 26209
= 26210 20067
= 26209 1
+ 26186 5
+ 26170 26213
+ 26195 17
+ 26191 26215
+ 26191 1
= 26216 26217
= 26215 1
+ 26174 5
+ 26173 26220
+ 4559 17
+ 26194 26222
+ 26194 1
= 26223 26224
= 26222 1
+ 5 17379
+ 17 26227
+ 112 25
+ 17 113
= 26229 26230
all 25983
spec 34 17 4510
spec 26232 5 26233
spec 26231 17379 26234
+ 17 20725
+ 4558 17
+ 112 26237
= 26238 113
+ 4558 1
+ 1 4558
= 26240 26241
spec 15 17379 4510
spec 26242 5 26243
refl 26236
law 26245
subst 26239 20725 26227 26244 26246
+ 4559 1
+ 112 26240
= 26248 26249
spec 19502 17379 19503
spec 26250 5 26251
subst 26226 26236 26228 26247 26252
subst 26226 26228 26175 26235 26253
refl 26221
law 26255
subst 26225 26220 26175 26254 26256
+ 26195 1
+ 26194 26248
= 26258 26259
* 265 265
* 127 26261
* 17 26262
+ 26263 5
+ 26264 1
+ 26263 8
= 26265 26266
all 26267
spec 23 26173 4510
spec 26268 26174 26269
spec 26260 5 26270
subst 26219 26221 26176 26257 26271
refl 26214
law 26273
subst 26218 26213 26176 26272 26274
+ 26196 1
+ 26191 26258
= 26276 26277
* 17 20007
+ 26279 5
+ 26280 1
+ 26279 8
= 26281 26282
all 26283
spec 23 26170 4510
spec 26284 26186 26285
spec 26278 5 26286
subst 26212 26214 26177 26275 26287
refl 26208
law 26289
subst 26211 26207 26177 26288 26290
+ 26197 1
+ 20038 26276
= 26292 26293
spec 20442 26187 20443
spec 26294 5 26295
subst 26206 26208 26178 26291 26296
refl 26202
law 26298
subst 26205 26201 26178 26297 26299
+ 26198 1
+ 17377 26292
= 26301 26302
spec 21649 26188 21650
spec 26303 5 26304
subst 26200 26202 26179 26300 26305
= 26183 42
= 26182 1
+ 26170 17
+ 64 26309
+ 51 112
* 26310 26311
+ 26191 112
+ 17377 26313
* 26314 4566
= 26315 1
+ 64 19997
+ 26317 26187
+ 17377 20038
+ 26319 1
+ 17377 20067
= 26320 26321
spec 21649 19997 21650
spec 26322 26187 26323
* 64 26311
* 26309 26311
+ 26325 26326
* 17377 4566
* 26313 4566
+ 26328 26329
= 26330 1
+ 26317 26326
+ 26319 26329
= 26333 26320
= 26329 1
+ 26170 26173
+ 26336 26174
+ 26191 26194
+ 26338 1
+ 26191 26224
= 26339 26340
spec 26284 26173 26285
spec 26341 26174 26342
* 26170 26311
* 17 26311
+ 26344 26345
* 26191 4566
* 112 4566
+ 26347 26348
= 26349 1
+ 26336 26345
+ 26338 26348
= 26352 26339
= 26348 1
+ 25613 17379
* 112 51
+ 26356 4558
= 26357 26241
spec 53 17 4510
refl 26355
law 26360
subst 26358 25613 17 26359 26361
* 112 231
+ 26356 1395
= 26363 26364
* 127 8
+ 6701 6653
= 26366 26367
all 26368
spec 74 17 4510
spec 26369 51 26370
spec 26365 112 26371
subst 26354 26355 26174 26362 26372
refl 26351
law 26374
subst 26353 26345 26174 26373 26375
+ 1 26348
= 26349 26377
= 26347 1
* 26170 51
* 26170 112
+ 26380 26381
* 26191 51
* 26191 127
+ 26383 26384
= 26385 1
+ 26170 26381
+ 26191 26384
= 26388 26217
= 26384 1
* 17379 112
* 1 26391
* 4558 127
* 5 26393
= 26394 59
* 4558 1
* 112 6653
= 26396 26397
spec 6705 112 6706
spec 26398 112 26399
refl 26392
law 26401
subst 26395 26391 26172 26400 26402
* 26191 1
* 5 26396
= 26404 26405
spec 85 17379 20530
spec 26406 112 26407
subst 26390 26392 26173 26403 26408
refl 26387
law 26410
subst 26389 26381 26173 26409 26411
+ 1 26384
= 26385 26413
spec 53 26170 4510
refl 26382
law 26416
subst 26414 26380 26170 26415 26417
subst 26386 26387 26336 26412 26418
* 26191 231
+ 26383 26404
= 26420 26421
* 26279 8
* 26279 5
* 26279 1
+ 26424 26425
= 26423 26426
all 26427
spec 74 26170 4510
spec 26428 51 26429
spec 26422 112 26430
subst 26379 26382 26336 26419 26431
refl 26346
law 26433
subst 26378 26344 26336 26432 26434
subst 26350 26351 26337 26376 26435
* 26313 1
+ 26404 1395
= 26437 26438
* 26280 1
+ 26425 59
= 26440 26441
all 26442
spec 80 26170 4510
spec 26443 17 26444
spec 26439 26311 26445
subst 26335 26346 26337 26436 26446
subst 26335 26337 26187 26343 26447
refl 26332
law 26449
subst 26334 26326 26187 26448 26450
+ 1 26329
= 26330 26452
= 26328 1
* 64 51
+ 26455 20672
* 17377 51
+ 26457 20675
= 26458 1
+ 64 20672
+ 17377 20675
= 26461 20747
refl 26460
law 26463
subst 26462 20672 19997 20717 26464
+ 1 20675
= 26458 26466
spec 53 64 4510
refl 26456
law 26469
subst 26467 26455 64 26468 26470
subst 26459 26460 26317 26465 26471
* 17377 231
+ 26457 20713
= 26473 26474
spec 21612 51 21613
spec 26475 112 26476
subst 26454 26456 26317 26472 26477
refl 26327
law 26479
subst 26453 26325 26317 26478 26480
subst 26331 26332 26318 26451 26481
* 26314 1
+ 20713 26437
= 26483 26484
spec 20729 26309 20730
spec 26485 26311 26486
subst 26316 26327 26318 26482 26487
subst 26316 26318 26189 26324 26488
* 26310 247
* 26314 249
= 26491 26483
= 249 1
+ 112 51
spec 6808 51 6809
= 1 4611
= 4611 1
s 17028
= 4621 193
add0 112
law 26500
refl 26498
law 26502
subst 26499 17028 112 26501 26503
addS 112 0
law 26505
subst 26497 26498 247 26504 26506
refl 26494
law 26508
subst 26496 26494 247 26507 26509
subst 26493 26494 26311 26495 26510
refl 26490
law 26512
subst 26492 247 26311 26511 26513
* 1 249
= 26182 26515
= 26181 1
+ 64 26170
+ 26518 17
+ 17377 26191
+ 26520 1
+ 17377 26217
= 26521 26522
spec 21649 26170 21650
spec 26523 17 26524
= 26181 24214
= 26180 1
* 1 26227
* 5 25
+ 17377 59
= 26529 26530
spec 73 5 25659
spec 26531 17379 26532
= 26180 59
= 26166 1
= 26166 42
= 6653 4608
spec 66 112 4510
spec 26537 17 26538
refl 1537
law 26540
subst 26536 1451 17379 26539 26541
subst 26535 20725 26227 26244 26542
refl 1540
law 26544
subst 26534 1537 26227 26543 26545
subst 26527 26528 26518 26533 26546
refl 1541
law 26548
subst 26526 1540 26518 26547 26549
subst 26517 26519 26310 26525 26550
refl 1542
law 26552
subst 26516 1541 26310 26551 26553
subst 26308 26490 26312 26514 26554
subst 26308 26312 26189 26489 26555
refl 1543
law 26557
subst 26307 1542 26189 26556 26558
subst 26185 26190 26179 26306 26559
subst 26184 1543 26179 26560 26558
+ 26173 26227
+ 26170 26562
+ 19997 26563
+ 64 26564
+ 17 26565
+ 17 4558
+ 26194 26567
+ 26191 26568
+ 20038 26569
+ 17377 26570
+ 112 26571
= 26572 1
+ 17 26564
+ 64 26574
+ 112 26570
+ 17377 26576
= 26577 20747
= 26576 1
+ 17 26563
+ 19997 26580
+ 112 26569
+ 20038 26582
= 26583 20067
= 26582 1
+ 17 26562
+ 26170 26586
+ 112 26568
+ 26191 26588
= 26589 26217
= 26588 1
+ 26173 26228
+ 112 26567
+ 26194 26593
= 26594 26224
refl 26592
law 26596
subst 26595 26228 26175 26235 26597
+ 112 26224
+ 26194 113
= 26599 26600
spec 26232 26173 26233
spec 26601 26227 26602
subst 26591 26592 26176 26598 26603
refl 26587
law 26605
subst 26590 26586 26176 26604 26606
+ 112 26217
+ 26191 113
= 26608 26609
spec 26232 26170 26233
spec 26610 26562 26611
subst 26585 26587 26177 26607 26612
refl 26581
law 26614
subst 26584 26580 26177 26613 26615
+ 112 20067
+ 20038 113
= 26617 26618
spec 26232 19997 26233
spec 26619 26563 26620
subst 26579 26581 26178 26616 26621
refl 26575
law 26623
subst 26578 26574 26178 26622 26624
+ 112 20747
+ 17377 113
= 26626 26627
spec 26232 64 26233
spec 26628 26564 26629
subst 26573 26575 26179 26625 26630
= 26168 113
= 26167 1
+ 1 7023
+ 51 26634
* 26635 26227
+ 5 14721
+ 51 26637
* 26638 26567
= 26639 1
+ 19997 26336
+ 64 26641
+ 26227 26642
+ 20038 26338
+ 17377 26644
+ 26567 26645
= 26646 1
+ 26173 17379
+ 26170 26648
+ 19997 26649
+ 64 26650
+ 5 26651
+ 26194 4558
+ 26191 26653
+ 20038 26654
+ 17377 26655
+ 17 26656
= 26657 1
+ 5 26650
+ 64 26659
+ 17 26655
+ 17377 26661
= 26662 20747
= 26661 1
+ 5 26649
+ 19997 26665
+ 17 26654
+ 20038 26667
= 26668 20067
= 26667 1
+ 5 26648
+ 26170 26671
+ 17 26653
+ 26191 26673
= 26674 26217
+ 17 26224
+ 26194 25
= 26676 26677
spec 25819 26173 25820
spec 26678 17379 26679
refl 26672
law 26681
subst 26675 26671 26562 26680 26682
+ 17 26217
+ 26191 25
= 26684 26685
spec 25819 26170 25820
spec 26686 26648 26687
subst 26670 26672 26563 26683 26688
refl 26666
law 26690
subst 26669 26665 26563 26689 26691
+ 17 20067
+ 20038 25
= 26693 26694
spec 25819 19997 25820
spec 26695 26649 26696
subst 26664 26666 26564 26692 26697
refl 26660
law 26699
subst 26663 26659 26564 26698 26700
+ 17 20747
+ 17377 25
= 26702 26703
spec 25819 64 25820
spec 26704 26650 26705
subst 26658 26660 26565 26701 26706
+ 17379 26642
+ 5 26708
+ 4558 26645
+ 17 26710
= 26711 25
= 26710 1
+ 17379 26641
+ 64 26714
+ 4558 26644
+ 17377 26716
= 26717 20747
= 26716 1
+ 17379 26336
+ 19997 26720
+ 4558 26338
+ 20038 26722
= 26723 20067
= 26722 1
+ 17379 26173
+ 26170 26726
+ 4558 26194
+ 26191 26728
= 26729 26217
spec 26242 26173 26243
refl 26727
law 26732
subst 26730 26726 26648 26731 26733
+ 4558 26217
+ 26191 26240
= 26735 26736
+ 20007 8
+ 20007 1
+ 5 26739
= 26738 26740
all 26741
spec 34 17379 4510
spec 26742 26170 26743
spec 26737 26173 26744
subst 26725 26727 26649 26734 26745
refl 26721
law 26747
subst 26724 26720 26649 26746 26748
+ 4558 20067
+ 20038 26240
= 26750 26751
spec 26742 19997 26743
spec 26752 26336 26753
subst 26719 26721 26650 26749 26754
refl 26715
law 26756
subst 26718 26714 26650 26755 26757
+ 4558 20747
+ 17377 26240
= 26759 26760
spec 26742 64 26743
spec 26761 26641 26762
subst 26713 26715 26651 26758 26763
refl 26709
law 26765
subst 26712 26708 26651 26764 26766
+ 26567 1
+ 17 26240
= 26768 26769
spec 25520 17379 25521
spec 26770 26642 26771
subst 26647 26709 26652 26767 26772
subst 26647 26652 26565 26707 26773
* 51 26227
* 26634 26227
+ 26775 26776
* 51 26567
* 26637 26567
+ 26778 26779
= 26780 1
+ 26227 26776
+ 26567 26779
= 26783 26768
= 26779 1
+ 19997 26173
+ 26518 26786
+ 20038 26194
+ 26520 26788
= 26789 1
+ 26170 26786
+ 64 26791
+ 26191 26788
+ 17377 26793
= 26794 20747
+ 26191 20067
+ 20038 26217
= 26796 26797
+ 26279 1
+ 5 26799
= 26282 26800
all 26801
spec 34 26170 4510
spec 26802 19997 26803
spec 26798 26173 26804
refl 26792
law 26806
subst 26795 26791 26641 26805 26807
spec 26523 26786 26524
subst 26790 26792 26642 26808 26809
* 7023 26227
+ 26528 26811
* 5 26567
* 14721 26567
+ 26813 26814
= 26815 1
+ 26518 26811
+ 26520 26814
= 26818 26521
= 26814 1
* 7023 5
* 7023 17379
+ 26821 26822
* 14721 17
* 14721 4558
+ 26824 26825
= 26826 1
+ 19997 26822
+ 20038 26825
= 26829 20067
= 26825 1
* 112 17379
* 1 26832
* 127 4558
* 5 26834
= 26835 59
= 26834 1
* 1451 112
* 4572 127
= 26839 4608
refl 26838
law 26841
subst 26840 1451 17379 26539 26842
= 1 26839
* 4572 1
* 127 1395
= 26845 26846
spec 6634 17 6635
spec 26847 112 26848
subst 26844 26838 26832 26849 26842
subst 26837 26838 26391 26843 26850
subst 26837 26391 26172 26400 26851
refl 26833
law 26853
subst 26836 26832 26172 26852 26854
* 14721 1
* 5 6653
= 26856 26857
spec 85 112 20530
spec 26858 17379 26859
subst 26831 26833 26173 26855 26860
refl 26828
law 26862
subst 26830 26822 26173 26861 26863
+ 1 26825
= 26826 26865
= 26824 1
* 1 148
* 5 146
= 26869 59
spec 26537 5 26538
refl 26868
law 26872
subst 26870 148 14780 26871 26873
spec 26858 5 26859
subst 26867 26868 19997 26874 26875
refl 26823
law 26877
subst 26866 26821 19997 26876 26878
subst 26827 26828 26786 26864 26879
* 14721 25
+ 26824 26856
= 26881 26882
* 17372 8
* 17372 5
* 17372 1
+ 26885 26886
= 26884 26887
all 26888
spec 74 7023 4510
spec 26889 5 26890
spec 26883 17379 26891
subst 26820 26823 26786 26880 26892
refl 26817
law 26894
subst 26819 26811 26786 26893 26895
+ 1 26814
= 26815 26897
refl 26812
law 26899
subst 26898 26528 26518 26533 26900
subst 26816 26817 26787 26896 26901
* 26637 1
+ 59 26856
= 26903 26904
spec 79 7023 25684
spec 26905 26227 26906
subst 26785 26812 26787 26902 26907
subst 26785 26787 26642 26810 26908
refl 26782
law 26910
subst 26784 26776 26642 26909 26911
+ 1 26779
= 26780 26913
= 26778 1
* 51 17379
+ 232 26916
* 51 4558
+ 11824 26918
= 26919 1
+ 5 26916
+ 17 26918
= 26922 25
spec 56 17379 4510
refl 26921
law 26925
subst 26923 26916 17379 26924 26926
+ 1 26918
= 26919 26928
refl 26917
law 26930
subst 26929 232 5 20814 26931
subst 26920 26921 26227 26927 26932
* 51 25
+ 11824 55
= 26934 26935
spec 20649 5 20650
spec 26936 17379 26937
subst 26915 26917 26227 26933 26938
refl 26777
law 26940
subst 26914 26775 26227 26939 26941
subst 26781 26782 26643 26912 26942
* 26638 1
+ 55 26903
= 26944 26945
spec 4603 26634 4604
spec 26946 26227 26947
subst 26640 26777 26643 26943 26948
subst 26640 26643 26565 26774 26949
* 26635 1537
* 26638 26166
= 26952 26944
refl 26951
law 26954
subst 26953 1537 26227 26543 26955
* 1 26166
= 26167 26957
= 251 1
+ 26634 51
+ 26637 51
= 26961 1
+ 51 7023
+ 1 26963
+ 5 231
= 26965 19094
spec 34 1 4510
spec 33 51 26967
spec 26966 7023 26968
+ 7023 51
+ 1 26970
+ 14721 51
+ 5 26972
= 26973 8
+ 14721 1
+ 1 14721
= 26975 26976
spec 15 7023 4510
spec 26977 51 26978
refl 26971
law 26980
subst 26974 26970 26963 26979 26981
+ 26637 1
+ 5 26975
= 26983 26984
spec 22 7023 6995
spec 26985 51 26986
subst 26962 26971 26964 26982 26987
subst 26962 26964 26635 26969 26988
s 26634
= 1 26961
+ 26634 0
s 26992
+ 26637 0
s 26994
= 26995 193
add0 26634
law 26997
refl 26993
law 26999
subst 26996 26992 26634 26998 27000
addS 26634 0
law 27002
subst 26962 26993 26990 27001 27003
refl 26960
law 27005
subst 26991 26960 26990 27004 27006
= 251 193
= 250 1
* 26311 1
* 4566 5
= 27011 1
+ 55 1395
+ 232 6701
= 27014 1
+ 1 1395
+ 5 6701
= 27017 8
spec 26537 1 26538
refl 27016
law 27020
subst 27018 1395 7023 27019 27021
+ 1 6701
= 27014 27023
refl 27013
law 27025
subst 27024 55 1 21191 27026
subst 27015 27016 26634 27022 27027
* 4566 1
+ 55 6653
= 27029 27030
spec 4603 112 4604
spec 27031 1 27032
subst 27012 27013 26634 27028 27033
= 250 64
refl 663
law 27036
subst 27035 247 26311 26511 27037
subst 27009 27010 26634 27034 27038
refl 1536
law 27040
subst 27008 663 26634 27039 27041
subst 26959 26990 26960 27007 27042
subst 26959 26960 26635 26989 27043
refl 1538
law 27045
subst 26958 1536 26635 27044 27046
subst 26633 26951 26636 26956 27047
subst 26633 26636 26565 26950 27048
refl 1539
law 27050
subst 26632 1538 26565 27049 27051
subst 26169 26566 26179 26631 27052
subst 26169 26179 1543 26561 27053
gen 27054
gen 27055
gen 27056
gen 27057
mp 1548 26165 27058
intro 27059
imp 1517 25007
all 27061
imp 27062 89
all 27063
imp 27064 89
imp 204 27065
all 27066
spec 27066 1 4510
spec 92 1 4510
mp 92 27068 27069
intro 27070
imp 675 25007
all 27072
imp 27073 89
all 27074
imp 27075 89
imp 637 27076
imp 27066 27077
all 27078
imp 738 1526
all 27080
imp 27081 89
all 27082
imp 27083 89
imp 97 27084
ind 27066
* 6 112
s 27087
* 27088 1
* 357 0
s 27090
= 27089 27091
imp 27092 89
all 27093
imp 27094 89
imp 738 27095
all 27096
spec 27082 0 4510
spec 181 1 4510
imp 97 186
imp 1363 27100
imp 108 14169
imp 2422 27102
all 27103
spec 125 193 4510
spec 27104 0 27105
spec 27101 1 27106
mp 738 27107 4510
mp 97 27108 15080
mp 180 27099 27109
intro 27110
dne 27111
intro 27112
gen 27113
mp 27097 27098 27114
intro 27115
intro 27116
mp 27085 27086 27117
spec 24946 5 24947
mp 102 27119 24949
mp 637 27120 4510
mp 204 4510 27121
* 12055 17
s 27123
= 25017 27124
imp 27125 89
all 27126
imp 27127 89
imp 16820 27128
all 27129
imp 27130 89
all 27131
imp 27132 89
* 1478 5
= 27134 25204
imp 27135 89
all 27136
imp 27137 89
imp 27138 89
all 27139
* 1592 5
= 27141 25216
imp 27142 89
all 27143
imp 27144 89
imp 27145 89
all 27146
imp 27147 89
imp 16779 27148
imp 16612 27149
imp 24496 27150
imp 24489 27151
imp 24103 24538
imp 1386 27153
all 27154
* 1673 5
s 25242
= 27156 27157
imp 27158 89
all 27159
imp 27160 89
imp 27161 89
all 27162
imp 27163 89
imp 637 27164
imp 13047 27165
imp 27155 27166
imp 24534 27167
all 27168
= 231 285
imp 27170 89
all 27171
imp 27172 89
= 59 461
imp 27174 89
all 27175
imp 27176 89
imp 1466 27177
imp 1386 27178
all 27179
* 1705 5
* 23827 1
s 27182
= 27181 27183
imp 27184 89
all 27185
imp 27186 89
imp 27187 89
all 27188
imp 27189 89
imp 637 27190
imp 1227 27191
imp 27180 27192
imp 27173 27193
all 27194
all 27195
spec 1494 112 4510
spec 27196 17 27197
spec 27169 17 27198
spec 27152 5 27199
mp 1462 27200 4510
mp 1473 27201 4510
spec 92 17 4510
mp 16556 27202 27203
mp 1726 27204 4510
* 25345 17
s 27206
= 25373 27207
imp 27208 89
all 27209
imp 27210 89
imp 838 27211
all 27212
imp 27213 89
all 27214
imp 27215 89
* 24732 1
* 24760 17
s 27218
= 27217 27219
imp 27220 89
all 27221
imp 27222 89
imp 3317 27223
all 27224
imp 27225 89
all 27226
imp 27227 89
* 127 27207
+ 27229 17
* 25345 27230
s 27231
= 25373 27232
imp 27233 89
all 27234
imp 27235 89
imp 838 27236
all 27237
* 17 25204
+ 27239 1
spec 27226 27240 4510
* 1705 1
= 27242 5
imp 27243 89
all 27244
imp 27245 89
s 25445
* 25066 27247
* 112 27247
+ 27249 5
* 12055 27250
s 27251
= 1 27232
* 25345 1
s 27254
* 127 27255
+ 27256 1
* 25345 27257
s 27258
* 25347 27255
= 27259 27260
* 24760 1
s 27262
* 5 27263
+ 27264 1
* 24760 27265
s 27266
* 24760 5
s 27268
* 27269 27263
= 27267 27270
all 27271
spec 1505 12055 4510
spec 27272 112 27273
spec 27261 5 27274
refl 27252
law 27276
subst 27253 27252 27248 27275 27277
imp 15452 89
* 25347 27207
= 25373 27280
imp 27281 89
all 27282
imp 27283 89
* 24760 265
s 27285
= 27242 27286
imp 27287 89
all 27288
imp 27289 89
* 27286 5
= 27242 27291
imp 27292 89
all 27293
imp 27294 89
imp 27290 27295
= 25298 17
imp 27297 89
all 27298
imp 27299 89
= 25298 69
imp 27301 89
all 27302
imp 27303 89
imp 27300 27304
all 27305
* 193 292
s 27307
spec 1406 27308 4510
spec 27306 25066 27309
spec 27296 27247 27310
= 27217 27286
imp 27312 89
all 27313
imp 27314 89
imp 2978 27315
spec 27316 1 4510
spec 209 127 12370
spec 1408 127 12372
mp 838 27319 4510
mp 15957 27318 27320
mp 27279 27321 4510
mp 269 27317 27322
mp 25377 27311 27323
mp 27284 4510 27324
intro 27325
* 24760 112
s 27327
* 27286 27328
= 27217 27329
imp 27330 89
all 27331
imp 27332 89
subst 4525 1 127 4510 4545
* 469 461
s 27335
* 27336 1
= 27337 5
imp 27338 89
all 27339
imp 27340 89
* 27247 25066
= 1 27280
* 25347 1
* 1 25347
= 27344 27345
spec 66 25066 4510
spec 27346 27247 27347
refl 27248
law 27349
subst 27343 27248 27342 27348 27350
* 23797 1
= 27352 27207
imp 27353 89
all 27354
imp 27355 89
= 27337 27328
imp 27357 89
all 27358
imp 27359 89
* 27328 5
= 27337 27361
imp 27362 89
all 27363
imp 27364 89
imp 27360 27365
* 307 762
s 27367
* 27368 1
= 27369 17
imp 27370 89
all 27371
imp 27372 89
= 27369 69
imp 27374 89
all 27375
imp 27376 89
imp 27373 27377
all 27378
spec 1406 23768 4510
spec 27379 27247 27380
spec 27366 25066 27381
* 23768 17
= 27383 27247
spec 27354 17 4510
mp 27384 27385 4510
intro 27386
mp 27356 27382 27387
subst 27341 27342 27248 27351 27388
subst 27333 127 1 27334 27389
mp 27284 4510 27390
intro 27391
mp 27279 27326 27392
intro 27393
dne 27394
subst 27246 27248 27252 27278 27395
intro 27396
gen 27397
mp 27238 27241 27398
intro 27399
mp 27228 4510 27400
intro 27401
gen 27402
mp 27137 4510 27403
intro 27404
dne 27405
mp 27216 4510 27406
intro 27407
gen 27408
mp 27140 27205 27409
intro 27410
dne 27411
mp 27133 4510 27412
intro 27413
gen 27414
mp 27064 27122 27415
intro 27416
dne 27417
intro 27418
intro 27419
gen 27420
mp 27079 27118 27421
mp 27067 27071 27422
intro 27423
intro 27424
gen 27425
gen 27426
mp 1535 27060 27427
intro 27428
s 148
* 17 27430
+ 27431 5
* 112 27432
s 27433
= 27434 1
* 17 17
* 5 27436
* 1 27437
+ 13771 17377
+ 27438 27439
+ 51 27440
s 1451
* 27442 27430
= 1 27443
= 27443 1
+ 51 17377
+ 51 13771
* 27446 27447
+ 51 17379
+ 51 14780
* 27449 27450
= 27451 1
+ 27438 17377
+ 27447 27453
* 5 26172
+ 27455 17379
+ 27450 27456
= 27457 1
+ 13771 27453
+ 51 27459
+ 14780 27456
+ 51 27461
= 27462 231
+ 27455 1
+ 14780 27464
+ 14780 1
+ 27455 27466
= 27465 27467
+ 13979 8
+ 13979 1
+ 5 27470
= 27469 27471
all 27472
spec 34 13771 4510
spec 27473 27438 27474
spec 27468 17377 27475
refl 27460
law 27477
subst 27463 27459 27440 27476 27478
+ 27450 1
+ 51 27466
= 27480 27481
spec 19096 13771 19097
spec 27482 27453 27483
subst 27458 27460 27441 27479 27484
* 51 27447
* 17377 27447
+ 27486 27487
* 51 27450
* 17379 27450
+ 27489 27490
= 27491 1
+ 27447 27487
+ 27450 27490
= 27494 27480
= 27490 1
+ 17377 27438
+ 17379 1
+ 1 17379
= 27498 27499
spec 15 17377 4510
spec 27500 27438 27501
* 17377 13771
+ 26457 27503
* 17379 51
* 17379 14780
+ 27505 27506
= 27507 1
+ 17377 27503
+ 17379 27506
= 27510 27498
= 27506 1
* 1 27436
* 5 27513
* 5 26171
* 17 27515
= 27516 1
* 64 27436
spec 20715 27436 20716
* 59 27436
* 69 26171
* 1 26171
= 27521 27522
refl 27520
law 27524
subst 27523 59 64 20759 27525
= 1 27521
spec 84 27436 20764
subst 27527 27520 27514 27528 27525
subst 27517 27520 27518 27526 27529
subst 27517 27518 27438 27519 27530
* 17 13771
* 5 27532
* 112 14780
* 17 27534
= 27535 70
= 27534 1
* 13771 17
* 14780 1
* 5 1395
= 27539 27540
spec 85 17 20530
spec 27541 17 27542
* 70 17
* 148 112
= 27545 7023
spec 17431 1 17432
refl 27544
law 27548
subst 27546 70 13771 27547 27549
= 1 27545
spec 6705 1 6706
spec 17401 17 27552
subst 27551 27544 27532 27553 27549
subst 27537 27544 27538 27550 27554
subst 27537 27538 27513 27543 27555
refl 27533
law 27557
subst 27536 27532 27513 27556 27558
spec 17442 13771 17443
subst 27512 27533 27514 27559 27560
subst 27512 27514 27438 27531 27561
refl 27509
law 27563
subst 27511 27503 27438 27562 27564
+ 1 27506
= 27507 27566
spec 53 17377 4510
refl 27504
law 27569
subst 27567 26457 17377 27568 27570
subst 27508 27509 27497 27565 27571
* 17379 231
+ 27505 17440
= 27573 27574
* 4558 8
* 4558 5
+ 27577 26396
= 27576 27578
all 27579
spec 74 17377 4510
spec 27580 51 27581
spec 27575 13771 27582
subst 27496 27504 27497 27572 27583
subst 27496 27497 27453 27502 27584
refl 27493
law 27586
subst 27495 27487 27453 27585 27587
+ 1 27490
= 27491 27589
= 27489 1
* 51 13771
+ 14750 27592
* 51 14780
+ 14750 27594
= 27595 1
+ 51 27592
+ 51 27594
= 27598 231
spec 56 13771 4510
refl 27597
law 27601
subst 27599 27592 13771 27600 27602
+ 1 27594
= 27595 27604
refl 27593
law 27606
subst 27605 14750 51 14833 27607
subst 27596 27597 27447 27603 27608
* 51 231
+ 14750 55
= 27610 27611
spec 20649 51 20650
spec 27612 13771 27613
subst 27591 27593 27447 27609 27614
refl 27488
law 27616
subst 27590 27486 27447 27615 27617
subst 27492 27493 27454 27588 27618
* 27449 1
+ 55 17440
= 27620 27621
spec 4603 17377 4604
spec 27622 27447 27623
subst 27452 27488 27454 27619 27624
subst 27452 27454 27441 27485 27625
* 27446 1496
* 27449 27430
= 27628 27620
= 27430 1
+ 13771 51
+ 1 14780
= 27466 27632
spec 15 13771 4510
spec 27633 51 27634
s 13771
+ 14780 51
= 1 27637
= 27637 1
+ 13771 0
s 27640
+ 14780 0
s 27642
= 27643 193
add0 13771
law 27645
refl 27641
law 27647
subst 27644 27640 13771 27646 27648
addS 13771 0
law 27650
subst 27639 27641 27636 27649 27651
refl 27631
law 27653
subst 27638 27631 27636 27652 27654
= 27430 193
refl 1496
law 27657
subst 27656 70 13771 27547 27658
subst 27630 27636 27631 27655 27659
subst 27630 27631 27447 27635 27660
refl 27627
law 27662
subst 27629 1496 27447 27661 27663
* 1 27430
= 27443 27665
= 27442 1
+ 17377 51
spec 27500 51 27501
s 17377
+ 17379 51
= 1 27671
= 27671 1
+ 17377 0
s 27674
+ 17379 0
s 27676
= 27677 193
add0 17377
law 27679
refl 27675
law 27681
subst 27678 27674 17377 27680 27682
addS 17377 0
law 27684
subst 27673 27675 27670 27683 27685
refl 27668
law 27687
subst 27672 27668 27670 27686 27688
= 27442 193
refl 1501
law 27691
subst 27690 69 17377 17433 27692
subst 27667 27670 27668 27689 27693
subst 27667 27668 27446 27669 27694
refl 1502
law 27696
subst 27666 1501 27446 27695 27697
subst 27445 27627 27448 27664 27698
subst 27445 27448 27441 27626 27699
subst 27444 1502 27441 27700 27697
+ 27440 51
+ 14780 17379
+ 27455 27703
+ 27704 51
= 27705 1
+ 51 27439
+ 27438 27707
+ 27455 231
+ 51 27464
= 27709 27710
* 17 26193
+ 27712 8
+ 27712 1
+ 5 27714
= 27713 27715
all 27716
spec 34 27438 4510
spec 27717 51 27718
spec 27711 27439 27719
+ 27439 51
+ 27438 27721
+ 27703 51
+ 27455 27723
= 27724 27464
= 27723 1
+ 13771 27446
+ 14780 231
= 27728 27481
spec 27473 51 27474
spec 27729 17377 27730
+ 13771 27668
+ 14780 27671
= 27733 27466
refl 27732
law 27735
subst 27734 27668 27446 27669 27736
+ 27703 1
+ 14780 27498
= 27738 27739
+ 13979 5
+ 27741 1
= 27742 27469
all 27743
spec 23 13771 4510
spec 27744 17377 27745
spec 27740 51 27746
subst 27726 27732 27727 27737 27747
subst 27726 27727 27707 27731 27748
refl 27722
law 27750
subst 27725 27721 27707 27749 27751
+ 27704 1
+ 27455 27738
= 27753 27754
+ 27712 5
+ 27756 1
= 27757 27713
all 27758
spec 23 27438 4510
spec 27759 27439 27760
spec 27755 51 27761
subst 27706 27722 27708 27752 27762
subst 27706 27708 27441 27720 27763
s 27440
= 1 27705
+ 27440 0
s 27767
+ 27704 0
s 27769
= 27770 193
add0 27440
law 27772
refl 27768
law 27774
subst 27771 27767 27440 27773 27775
addS 27440 0
law 27777
subst 27706 27768 27765 27776 27778
refl 27702
law 27780
subst 27766 27702 27765 27779 27781
= 27434 193
= 27433 1
* 1 17377
+ 27785 5
+ 1 27786
* 17 27787
* 5 17379
+ 27789 17
+ 5 27790
* 112 27791
= 27792 1
* 17 27786
+ 70 27794
* 112 27790
+ 148 27796
= 27797 1
+ 13771 27794
+ 14780 27796
= 27800 27466
= 27796 1
* 17 27785
+ 27803 69
* 112 27789
+ 27805 1451
= 27806 1
+ 27438 69
+ 27455 1451
= 27809 27464
refl 27808
law 27811
subst 27810 69 17377 17433 27812
+ 1 1451
= 27806 27814
= 27805 1
* 17 17377
* 1 27817
* 5 26832
= 27819 59
= 26832 1
* 17377 17
spec 17442 17 17443
* 69 17
= 26838 7023
refl 27824
law 27826
subst 27825 69 17377 17433 27827
= 1 26838
* 112 70
= 13525 27830
spec 6705 5 6706
spec 27831 17 27832
subst 27829 27824 27817 27833 27827
subst 27821 27824 27822 27828 27834
subst 27821 27822 27437 27823 27835
refl 27818
law 27837
subst 27820 27817 27437 27836 27838
* 13771 17377
spec 27541 17377 27542
* 70 17377
* 148 17379
= 27843 26170
refl 27842
law 27845
subst 27844 70 13771 27547 27846
= 1 27843
spec 17401 17377 27552
subst 27848 27842 27803 27849 27846
subst 27816 27842 27840 27847 27850
subst 27816 27840 27818 27841 27851
subst 27816 27818 27438 27839 27852
refl 27804
law 27854
subst 27815 27803 27438 27853 27855
subst 27807 27808 27453 27813 27856
+ 27789 1
* 112 27858
+ 27805 1395
= 27859 27860
spec 26369 27785 26370
spec 27861 5 27862
subst 27802 27804 27453 27857 27863
refl 27799
law 27865
subst 27801 27794 27453 27864 27866
+ 1 27796
= 27797 27868
refl 27795
law 27870
subst 27869 70 13771 27547 27871
subst 27798 27799 27459 27867 27872
spec 26369 1 26370
spec 21174 27786 27874
subst 27793 27795 27459 27873 27875
subst 27793 27459 27440 27476 27876
= 27433 1395
= 27432 1
+ 27786 1
+ 27790 5
= 27881 1
+ 27785 13
+ 27789 8
+ 5 27858
= 27884 27885
* 17 4558
+ 27887 8
+ 27887 1
+ 5 27889
= 27888 27890
all 27891
spec 34 27785 4510
spec 27892 1 27893
spec 27886 5 27894
+ 27785 8
+ 27789 18
= 27897 27858
refl 27896
law 27899
subst 27898 8 13 25777 27900
+ 27790 1
+ 27789 25
= 27902 27903
+ 27887 5
+ 27905 1
= 27906 27888
all 27907
spec 23 27785 4510
spec 27908 5 27909
spec 27904 1 27910
subst 27882 27896 27883 27901 27911
subst 27882 27883 27787 27895 27912
= 27432 13
= 27431 1
* 5 27447
* 17 27450
= 27917 1
+ 5 27785
spec 24980 27785 24981
* 5 13771
+ 17248 27921
* 17 14780
+ 25613 27923
= 27924 1
+ 5 27921
+ 17 27923
= 27927 25
= 27923 1
* 64 17
spec 20715 17 20716
* 59 17
* 69 112
= 27933 7023
refl 27932
law 27935
subst 27934 59 64 20759 27936
= 1 27933
spec 84 17 20764
subst 27938 27932 27921 27939 27936
subst 27929 27932 27930 27937 27940
subst 27929 27930 27785 27931 27941
refl 27926
law 27943
subst 27928 27921 27785 27942 27944
+ 1 27923
= 27924 27946
refl 27922
law 27948
subst 27947 17248 5 25631 27949
subst 27925 27926 27919 27945 27950
spec 25638 13771 25639
subst 27918 27922 27919 27951 27952
subst 27918 27919 27786 27920 27953
= 27431 70
refl 1497
law 27956
subst 27955 1496 27447 27661 27957
subst 27915 27916 27786 27954 27958
refl 1498
law 27960
subst 27914 1497 27786 27959 27961
subst 27879 27880 27787 27913 27962
refl 1499
law 27964
subst 27878 1498 27787 27963 27965
subst 27784 27788 27440 27877 27966
refl 1500
law 27968
subst 27783 1499 27440 27967 27969
subst 27435 27765 27702 27782 27970
subst 27435 27702 27441 27764 27971
subst 27435 27441 1502 27701 27972
gen 27973
gen 27974
gen 27975
mp 1506 27429 27976
intro 27977
* 11851 5
* 23768 1
s 27980
= 27979 27981
imp 27982 89
all 27983
imp 27984 89
imp 27985 89
all 27986
imp 27987 89
= 58 265
imp 27989 89
all 27990
spec 24495 193 4510
spec 1044 1 4510
mp 1044 27992 27993
imp 1638 186
imp 24400 27995
spec 27104 17 27105
spec 27996 112 27997
+ 193 5
= 27999 17
spec 1515 5 4510
+ 6 17
= 28002 1
+ 51 13
+ 168 5
= 1 28005
= 28005 1
+ 51 17
+ 28008 5
= 28009 1
+ 51 18
= 28011 231
refl 19094
law 28013
subst 28012 8 13 25777 28014
+ 28008 1
+ 51 25
= 28016 28017
spec 19096 5 19097
spec 28018 1 28019
subst 28010 19094 28004 28015 28020
= 28005 13
= 168 1
+ 5 51
spec 24980 51 24981
+ 17 51
= 1 28026
= 28026 1
s 17018
s 17020
= 28030 193
refl 28029
law 28032
subst 28031 17018 5 17243 28033
addS 5 0
law 28035
subst 28028 28029 6 28034 28036
refl 28024
law 28038
subst 28027 28024 6 28037 28039
subst 28023 28024 4599 28025 28040
refl 7
law 28042
subst 28022 6 4599 28041 28043
subst 28007 19093 28004 28021 28044
subst 28006 7 28004 28045 28043
+ 231 5
spec 19096 1 19097
spec 19095 5 28048
= 28002 42
= 6 1
spec 15 1 4510
spec 14 51 28052
= 1 28024
= 28024 1
s 14842
= 28029 193
add0 1
law 28058
refl 28056
law 28060
subst 28057 14842 1 28059 28061
addS 1 0
law 28063
subst 28055 28056 193 28062 28064
refl 14860
law 28066
subst 28054 14860 193 28065 28067
subst 28051 14860 231 28053 28068
refl 27999
law 28070
subst 28050 193 231 28069 28071
subst 28003 28047 28004 28049 28072
subst 28003 28004 7 28046 28073
subst 28003 7 17 4510 28074
mp 28000 28001 28075
intro 28076
mp 1517 27998 28077
mp 2461 28078 4510
mp 16779 27994 28079
* 12218 5
s 27352
= 28081 28082
imp 28083 89
all 28084
imp 28085 89
imp 28086 89
all 28087
imp 28088 89
* 11851 1
* 11850 11850
* 11850 28091
s 28092
= 28090 28093
imp 28094 89
all 28095
= 231 11850
imp 28097 89
all 28098
imp 28099 89
spec 1449 1474 4510
spec 18251 265 18252
mp 18241 28102 18254
mp 24534 28103 4510
mp 28100 28101 28104
* 13558 5
s 27337
= 28106 28107
imp 28108 89
all 28109
imp 28110 89
imp 28111 89
all 28112
imp 28113 89
* 249 17
* 249 12217
* 28115 28116
+ 28117 5
* 12218 28118
= 28119 28082
imp 28120 89
all 28121
imp 28122 89
* 247 11850
* 22038 28124
+ 28125 1
spec 28112 28126 4510
* 11851 28126
* 23768 28125
s 28129
= 28128 28130
spec 28121 28125 4510
= 28119 1
* 11851 28125
+ 28134 28090
* 12218 28117
+ 28136 28081
= 28137 1
+ 28134 28093
* 12217 12217
* 12217 28140
s 28141
+ 28136 28142
= 28143 1
* 1591 28125
s 28145
+ 28134 28146
* 11891 28117
s 28148
+ 28136 28149
= 28150 1
+ 11851 1591
* 28152 28125
s 28153
+ 12218 11891
* 28155 28117
s 28156
* 1 28117
s 28158
= 28157 28159
= 1 23797
= 23797 1
+ 247 168
* 28163 292
s 28164
+ 249 247
* 28166 285
s 28167
= 28168 1
+ 11850 1591
s 28170
= 1 28155
+ 12218 1
+ 12217 1
s 28174
= 28173 28175
spec 11 11850 4510
spec 28176 1591 28177
refl 28152
law 28179
subst 28172 28152 28171 28178 28180
= 28168 193
* 28166 1
+ 647 663
= 28183 28184
+ 394 5
* 28186 1
+ 18380 59
= 28187 28188
all 28189
spec 80 247 4510
spec 28190 168 28191
spec 28185 292 28192
refl 28165
law 28194
subst 28182 28164 28170 28193 28195
subst 28169 28171 28152 28181 28196
s 18071
= 23797 28198
s 2162
= 1 28166
addS 247 17
law 28202
refl 28163
law 28204
subst 28201 28163 28200 28203 28205
= 394 193
+ 249 112
= 1 28208
refl 2162
law 28210
subst 28209 2162 127 4510 28211
refl 249
law 28213
subst 28207 127 2162 28212 28214
subst 4610 28200 28163 28206 28215
refl 23768
law 28217
subst 28199 249 28163 28216 28218
subst 28162 28165 28152 28197 28219
subst 28161 23768 28152 28220 28218
refl 28154
law 28222
subst 28160 28152 23768 28221 28223
+ 28134 28145
s 28225
+ 28136 28148
s 28227
= 28228 193
= 1 28156
* 28155 1
* 12218 1
* 11891 1
+ 28232 28233
= 28231 28234
+ 13558 5
* 28236 1
* 13558 1
+ 28238 59
= 28237 28239
all 28240
spec 80 11851 4510
spec 28241 1591 28242
spec 28235 28125 28243
refl 28153
law 28245
subst 28230 28153 28225 28244 28246
refl 28226
law 28248
subst 28229 28225 28153 28247 28249
addS 28134 28145
law 28251
subst 28151 28226 28154 28250 28252
subst 28151 28154 28130 28224 28253
+ 28136 193
= 28143 28255
= 1 28148
= 28148 1
* 168 22038
* 292 28124
* 28259 28260
* 285 28116
* 1 28262
= 28263 28141
* 247 28115
= 1 28265
= 28265 1
* 247 371
* 249 23466
= 28269 647
refl 28268
law 28271
subst 28270 371 292 4510 28272
+ 27789 14780
+ 17377 28274
+ 5 28275
= 1 28269
= 28269 1
+ 5 17377
* 26311 28279
* 4566 26174
= 28281 1
+ 28279 28274
+ 26174 1
+ 17 27498
= 28284 28285
spec 25520 17377 25521
spec 28286 28274 28287
* 51 28279
* 112 28279
+ 28289 28290
* 51 26174
* 127 26174
+ 28292 28293
= 28294 1
+ 28279 28290
+ 26174 28293
= 28297 28284
= 28293 1
+ 14780 27789
+ 1 13979
= 27470 28301
spec 15 14780 4510
spec 28302 27789 28303
* 112 17377
+ 148 28305
* 127 17379
+ 146 28307
= 28308 1
+ 14780 28305
+ 13979 28307
= 28311 27470
= 28307 1
* 5 1451
* 17 4572
= 28315 70
refl 28314
law 28317
subst 28316 1451 17379 26539 28318
* 14780 17
* 13979 1
* 17 6653
= 28321 28322
spec 17402 112 17403
spec 28323 17 28324
* 148 17
* 146 112
= 28327 7023
refl 28326
law 28329
subst 28328 148 14780 26871 28330
= 1 28327
* 146 1
* 127 70
= 28333 28334
spec 6634 5 6635
spec 28335 17 28336
subst 28332 28326 28305 28337 28330
subst 28313 28326 28320 28331 28338
subst 28313 28320 28314 28325 28339
subst 28313 28314 27789 28319 28340
refl 28310
law 28342
subst 28312 28305 27789 28341 28343
+ 1 28307
= 28308 28345
refl 28306
law 28347
subst 28346 148 14780 26871 28348
subst 28309 28310 28300 28344 28349
* 127 25
+ 146 6653
= 28351 28352
* 265 8
+ 6630 4581
= 28354 28355
all 28356
spec 74 112 4510
spec 28357 5 28358
spec 28353 17377 28359
subst 28299 28306 28300 28350 28360
subst 28299 28300 28274 28304 28361
refl 28296
law 28363
subst 28298 28290 28274 28362 28364
+ 1 28293
= 28294 28366
= 28292 1
* 51 17377
+ 232 28369
+ 11824 26916
= 28371 1
+ 5 28369
+ 17 26916
= 28374 25
spec 56 17377 4510
refl 28373
law 28377
subst 28375 28369 17377 28376 28378
+ 1 26916
= 28371 28380
refl 28370
law 28382
subst 28381 232 5 20814 28383
subst 28372 28373 28279 28379 28384
spec 26936 17377 26937
subst 28368 28370 28279 28385 28386
refl 28291
law 28388
subst 28367 28289 28279 28387 28389
subst 28295 28296 28283 28365 28390
spec 27031 28279 27032
subst 28282 28291 28283 28391 28392
subst 28282 28283 28276 28288 28393
* 26311 371
* 4566 23466
= 28396 27029
= 23466 1
* 28008 5
* 26311 17
= 28400 1
+ 232 69
+ 11824 1451
= 28403 1
+ 5 69
+ 17 1451
= 28406 25
refl 28405
law 28408
subst 28407 69 17377 17433 28409
= 28403 27814
refl 28402
law 28412
subst 28411 232 5 20814 28413
subst 28404 28405 28279 28410 28414
= 27010 27013
spec 4603 17 4604
spec 28416 5 28417
subst 28401 28402 28279 28415 28418
= 23466 13771
= 247 1
spec 24215 51 24216
= 1 26494
= 26494 1
= 26498 193
add0 17
law 28426
refl 28030
law 28428
subst 28425 17020 17 28427 28429
addS 17 0
law 28431
subst 28424 28030 168 28430 28432
refl 28026
law 28434
subst 28423 28026 168 28433 28435
subst 28421 28026 28008 28422 28436
refl 371
law 28438
subst 28420 168 28008 28437 28439
subst 28398 28399 28279 28419 28440
refl 28395
law 28442
subst 28397 371 28279 28441 28443
* 1 23466
= 28269 28445
subst 28446 247 26311 26511 28272
subst 28278 28395 28280 28444 28447
subst 28278 28280 28276 28394 28448
subst 28277 28268 28276 28449 28272
+ 5 14780
* 28008 28451
+ 17 13979
* 26311 28453
= 28454 1
+ 17377 27789
+ 28451 28456
+ 17379 27887
+ 28453 28458
= 28459 1
+ 14780 28456
+ 5 28461
+ 13979 28458
+ 17 28463
= 28464 25
= 28463 1
+ 17377 28300
+ 13979 27887
+ 17379 28468
= 28469 27498
refl 28467
law 28471
subst 28470 28300 28274 28304 28472
+ 13979 27498
+ 17379 27470
= 28474 28475
+ 2781 8
+ 2781 1
+ 5 28478
= 28477 28479
all 28480
spec 34 14780 4510
spec 28481 17377 28482
spec 28476 27789 28483
subst 28466 28467 28275 28473 28484
refl 28462
law 28486
subst 28465 28461 28275 28485 28487
+ 28453 1
+ 17 27470
= 28489 28490
spec 25520 14780 25521
spec 28491 28456 28492
subst 28460 28462 28276 28488 28493
* 51 28451
* 17 28451
+ 28495 28496
* 51 28453
* 112 28453
+ 28498 28499
= 28500 1
+ 28451 28496
+ 28453 28499
= 28503 28489
= 28499 1
+ 69 27923
* 112 13979
+ 1451 28507
= 28508 1
+ 17377 27923
+ 17379 28507
= 28511 27498
= 28507 1
* 17377 112
spec 17442 112 17443
* 1451 127
= 28516 4608
refl 27933
law 28518
subst 28517 69 17377 17433 28519
= 1 28516
spec 27831 112 27832
subst 28521 27933 27923 28522 28519
subst 28513 27933 28514 28520 28523
subst 28513 28514 27789 28515 28524
refl 28510
law 28526
subst 28512 27923 27789 28525 28527
+ 1 28507
= 28508 28529
refl 28506
law 28531
subst 28530 69 17377 17433 28532
subst 28509 28510 28456 28528 28533
* 112 25
+ 1451 1395
= 28535 28536
spec 26369 5 26370
spec 28537 14780 28538
subst 28505 28506 28456 28534 28539
refl 28502
law 28541
subst 28504 28496 28456 28540 28542
+ 1 28499
= 28500 28544
= 28498 1
+ 232 27594
* 51 13979
+ 11824 28548
= 28549 1
+ 5 27594
+ 17 28548
= 28552 25
spec 56 14780 4510
refl 28551
law 28555
subst 28553 27594 14780 28554 28556
+ 1 28548
= 28549 28558
refl 28547
law 28560
subst 28559 232 5 20814 28561
subst 28550 28551 28451 28557 28562
spec 26936 14780 26937
subst 28546 28547 28451 28563 28564
refl 28497
law 28566
subst 28545 28495 28451 28565 28567
subst 28501 28502 28457 28543 28568
spec 28416 28451 28417
subst 28455 28497 28457 28569 28570
subst 28455 28457 28276 28494 28571
* 28008 22038
* 26311 28115
= 28574 27010
= 28115 1
* 26311 5
* 4566 17
= 28578 1
+ 232 148
+ 11824 146
= 28581 1
+ 5 148
+ 17 146
= 28584 25
refl 28583
law 28586
subst 28585 148 14780 26871 28587
+ 1 146
= 28581 28589
refl 28580
law 28591
subst 28590 232 5 20814 28592
subst 28582 28583 28451 28588 28593
spec 27031 5 27032
subst 28579 28580 28451 28594 28595
= 28115 13771
refl 22038
law 28598
subst 28597 247 26311 26511 28599
subst 28576 28577 28451 28596 28600
refl 28573
law 28602
subst 28575 22038 28451 28601 28603
* 1 28115
= 28265 28605
refl 28259
law 28607
subst 28606 168 28008 28437 28608
subst 28267 28573 28452 28604 28609
subst 28267 28452 28276 28572 28610
subst 28267 28276 28268 28450 28611
subst 28267 28268 11850 28273 28612
subst 28266 28259 11850 28613 28608
* 12217 1
= 28615 28141
= 1 28262
= 28262 1
* 292 247
* 28619 11850
* 285 249
* 28621 12217
* 1 12217
= 28622 28623
spec 18085 247 18086
refl 28620
law 28626
subst 28624 28619 11850 28625 28627
= 1 28622
* 28621 1
* 285 647
= 28630 28631
spec 18115 247 18116
spec 28632 11850 28633
subst 28629 28620 28260 28634 28627
subst 28618 28620 28091 28628 28635
refl 28260
law 28637
subst 28617 28260 28091 28636 28638
refl 28092
law 28640
subst 28616 28091 28260 28639 28641
subst 28264 11850 28259 28614 28642
* 28115 1
* 11891 28644
* 28265 17359
= 28645 28646
* 23752 59
* 250 21028
= 28648 28649
all 28650
* 19347 59
* 2083 70
= 28652 28653
all 28654
all 28655
spec 1457 168 4510
spec 28656 292 28657
spec 28651 22038 28658
spec 28647 28124 28659
subst 28258 28261 28092 28643 28660
refl 28145
law 28662
subst 28257 28145 28092 28661 28663
refl 28139
law 28665
subst 28256 28092 28145 28664 28666
subst 28144 28147 28130 28254 28667
+ 28136 1
= 28137 28669
refl 28135
law 28671
subst 28670 28090 28093 4510 28672
subst 28138 28139 28130 28668 28673
+ 28117 1
* 12218 28675
+ 28136 28232
= 28676 28677
* 13558 8
+ 28106 28238
= 28679 28680
all 28681
spec 74 11851 4510
spec 28682 28125 28683
spec 28678 1 28684
subst 28133 28135 28130 28674 28685
mp 28131 28132 28686
intro 28687
mp 28123 28127 28688
intro 28689
mp 28114 4510 28690
intro 28691
gen 28692
mp 28096 28105 28693
intro 28694
dne 28695
mp 28089 4510 28696
intro 28697
gen 28698
mp 27991 28080 28699
intro 28700
dne 28701
mp 27988 4510 28702
intro 28703
gen 28704
mp 636 4510 28705
intro 28706
dne 28707
intro 28708
intro 28709
intro 28710
intro 28711
gen 28712
gen 28713
gen 28714
gen 28715
mp 1495 27978 28716
intro 28717
* 4572 69
= 28719 1
* 112 83
* 112 69
* 127 28722
= 28723 1
* 112 20714
* 146 148
= 1 28726
spec 28335 70 28336
refl 1453
law 28729
subst 28727 1453 28725 28728 28730
= 28723 6653
= 28722 1
* 17 148
= 1 28734
= 28734 1
= 28734 70
refl 20714
law 28738
subst 28737 70 13771 27547 28739
subst 28736 27921 27785 27942 28740
subst 28735 20714 27785 28741 28739
* 17 64
= 28305 1
* 1 69
= 28314 59
refl 28745
law 28747
subst 28746 69 17377 17433 28748
* 13771 5
spec 27541 5 27542
* 70 5
= 28326 13771
refl 28752
law 28754
subst 28753 70 13771 27547 28755
= 1 28326
spec 17401 5 27552
subst 28757 28752 28743 28758 28755
subst 28744 28752 28750 28756 28759
subst 28744 28750 28745 28751 28760
subst 28744 28745 27785 28749 28761
= 28722 1395
refl 83
law 28764
subst 28763 59 64 20759 28765
subst 28733 28743 27785 28762 28766
subst 28733 27785 20714 28742 28767
refl 28721
law 28769
subst 28732 83 20714 28768 28770
subst 28724 28725 1453 28731 28771
spec 26847 59 26848
subst 28720 28721 1453 28772 28773
gen 28774
gen 28775
gen 28776
gen 28777
mp 1458 28718 28778
intro 28779
spec 1440 1 4510
mp 1386 28781 4510
* 17 27436
s 28783
= 2110 28784
imp 28785 89
all 28786
imp 28787 89
s 59
* 6 28789
= 28790 1444
spec 28786 28789 4510
s 64
* 193 28793
* 1 1
* 1 28795
s 28796
= 28794 28797
subst 4213 5 193 4510 4521
* 6 5
s 28800
* 14406 28801
= 28802 1
+ 28795 28796
+ 28795 28804
+ 28795 28805
+ 1 28806
+ 1 28807
+ 1 28808
+ 51 28809
+ 51 28810
* 193 193
* 193 28812
s 28813
* 6 6
* 6 28815
s 28816
= 1 28817
= 28817 1
+ 28810 51
+ 1442 1443
+ 1442 28821
+ 1442 28822
+ 5 28823
+ 5 28824
+ 5 28825
+ 51 28826
+ 28827 51
= 28828 1
+ 28809 51
+ 51 28830
+ 28826 51
+ 51 28832
= 28833 231
= 28832 1
+ 51 28808
+ 1 28836
spec 26966 28808 26968
+ 28808 51
+ 1 28839
+ 28825 51
+ 5 28841
= 28842 8
= 28841 1
+ 51 28807
+ 1 28845
spec 26966 28807 26968
+ 28807 51
+ 1 28848
+ 28824 51
+ 5 28850
= 28851 8
= 28850 1
+ 51 28806
+ 1 28854
spec 26966 28806 26968
+ 28806 51
+ 1 28857
+ 28823 51
+ 5 28859
= 28860 8
= 28859 1
+ 51 28805
+ 28795 28863
+ 1442 231
+ 1442 1
+ 51 28866
= 28865 28867
+ 27436 8
+ 27436 1
+ 5 28870
= 28869 28871
all 28872
spec 34 28795 4510
spec 28873 51 28874
spec 28868 28805 28875
+ 28805 51
+ 28795 28877
+ 28822 51
+ 1442 28879
= 28880 28866
= 28879 1
+ 51 28804
+ 28795 28883
spec 28868 28804 28875
+ 28804 51
+ 28795 28886
+ 28821 51
+ 1442 28888
= 28889 28866
= 28888 1
+ 51 28796
+ 28795 28892
spec 28868 28796 28875
+ 28796 51
+ 28795 28895
+ 1443 51
+ 1442 28897
= 28898 28866
+ 1443 1
+ 1 1443
= 28900 28901
spec 15 28796 4510
spec 28902 51 28903
refl 28896
law 28905
subst 28899 28895 28892 28904 28906
+ 28821 1
+ 1442 28900
= 28908 28909
+ 27436 5
+ 28911 1
= 28912 28869
all 28913
spec 23 28795 4510
spec 28914 28796 28915
spec 28910 51 28916
subst 28891 28896 28893 28907 28917
subst 28891 28893 28883 28894 28918
refl 28887
law 28920
subst 28890 28886 28883 28919 28921
+ 28822 1
+ 1442 28908
= 28923 28924
spec 28914 28804 28915
spec 28925 51 28926
subst 28882 28887 28884 28922 28927
subst 28882 28884 28863 28885 28928
refl 28878
law 28930
subst 28881 28877 28863 28929 28931
+ 28823 1
+ 1442 28923
= 28933 28934
spec 28914 28805 28915
spec 28935 51 28936
subst 28862 28878 28864 28932 28937
subst 28862 28864 28854 28876 28938
refl 28858
law 28940
subst 28861 28857 28854 28939 28941
+ 28824 1
+ 5 28933
= 28943 28944
spec 22 28806 6995
spec 28945 51 28946
subst 28853 28858 28855 28942 28947
subst 28853 28855 28845 28856 28948
refl 28849
law 28950
subst 28852 28848 28845 28949 28951
+ 28825 1
+ 5 28943
= 28953 28954
spec 22 28807 6995
spec 28955 51 28956
subst 28844 28849 28846 28952 28957
subst 28844 28846 28836 28847 28958
refl 28840
law 28960
subst 28843 28839 28836 28959 28961
+ 28826 1
+ 5 28953
= 28963 28964
spec 22 28808 6995
spec 28965 51 28966
subst 28835 28840 28837 28962 28967
subst 28835 28837 28810 28838 28968
refl 28831
law 28970
subst 28834 28830 28810 28969 28971
+ 28827 1
+ 51 28963
= 28973 28974
spec 19096 28809 19097
spec 28975 51 28976
subst 28829 28831 28811 28972 28977
s 28810
= 1 28828
+ 28810 0
s 28981
+ 28827 0
s 28983
= 28984 193
add0 28810
law 28986
refl 28982
law 28988
subst 28985 28981 28810 28987 28989
addS 28810 0
law 28991
subst 28829 28982 28979 28990 28992
refl 28820
law 28994
subst 28980 28820 28979 28993 28995
= 28817 193
= 28816 1
+ 1 28795
+ 1 28999
+ 51 29000
* 231 29001
+ 5 1442
+ 5 29003
+ 51 29004
* 4599 29005
= 29006 1
+ 1 28805
+ 29001 29008
+ 5 28822
+ 29005 29010
= 29011 1
+ 29000 29008
+ 51 29013
+ 29004 29010
+ 51 29015
= 29016 231
= 29015 1
+ 28999 29008
+ 1 29019
+ 29003 29010
+ 5 29021
= 29022 8
= 29021 1
+ 28795 29008
+ 1 29025
+ 1442 29010
+ 5 29027
= 29028 8
+ 1442 8
+ 5 28866
= 29030 29031
spec 28873 1 28874
spec 29032 28805 29033
refl 29026
law 29035
subst 29029 29025 28807 29034 29036
+ 29003 1
= 29038 29031
spec 22 28795 6995
spec 29039 29008 29040
subst 29024 29026 28808 29037 29041
refl 29020
law 29043
subst 29023 29019 28808 29042 29044
+ 29004 1
+ 5 29038
= 29046 29047
spec 22 28999 6995
spec 29048 29008 29049
subst 29018 29020 28809 29045 29050
refl 29014
law 29052
subst 29017 29013 28809 29051 29053
+ 29005 1
+ 51 29046
= 29055 29056
spec 19096 29000 19097
spec 29057 29008 29058
subst 29012 29014 28810 29054 29059
* 51 29001
* 1 29001
+ 29061 29062
* 51 29005
* 5 29005
+ 29064 29065
= 29066 1
+ 29001 29062
+ 29005 29065
= 29069 29055
= 29065 1
* 1 29000
+ 52 29072
* 5 29004
+ 17248 29074
= 29075 1
+ 1 29072
+ 5 29074
= 29078 8
= 29074 1
* 1 28999
+ 28795 29081
* 5 29003
+ 1442 29083
= 29084 28866
* 5 8
+ 1442 59
= 29086 29087
spec 73 1 25659
spec 29088 28795 29089
refl 29082
law 29091
subst 29085 29081 28804 29090 29092
spec 29088 28999 29089
subst 29080 29082 28805 29093 29094
refl 29077
law 29096
subst 29079 29072 28805 29095 29097
+ 1 29074
= 29075 29099
refl 29073
law 29101
subst 29100 52 1 17251 29102
subst 29076 29077 29008 29098 29103
spec 25673 29000 25674
subst 29071 29073 29008 29104 29105
refl 29068
law 29107
subst 29070 29062 29008 29106 29108
+ 1 29065
= 29066 29110
= 29064 1
* 51 29000
+ 14750 29113
* 51 29004
+ 14750 29115
= 29116 1
+ 51 29113
+ 51 29115
= 29119 231
= 29115 1
* 51 28999
+ 55 29122
* 51 29003
+ 232 29124
= 29125 1
+ 1 29122
+ 5 29124
= 29128 8
= 29124 1
* 51 28795
+ 55 29131
* 51 1442
+ 232 29133
= 29134 1
+ 1 29131
+ 5 29133
= 29137 8
spec 56 28795 4510
refl 29136
law 29140
subst 29138 29131 28795 29139 29141
+ 1 29133
= 29134 29143
refl 29132
law 29145
subst 29144 55 1 21191 29146
subst 29135 29136 28999 29142 29147
spec 20649 1 20650
spec 20648 28795 29149
subst 29130 29132 28999 29148 29150
refl 29127
law 29152
subst 29129 29122 28999 29151 29153
+ 1 29124
= 29125 29155
refl 29123
law 29157
subst 29156 55 1 21191 29158
subst 29126 29127 29000 29154 29159
spec 20648 28999 29149
subst 29121 29123 29000 29160 29161
refl 29118
law 29163
subst 29120 29113 29000 29162 29164
+ 1 29115
= 29116 29166
refl 29114
law 29168
subst 29167 14750 51 14833 29169
subst 29117 29118 29001 29165 29170
spec 27612 29000 27613
subst 29112 29114 29001 29171 29172
refl 29063
law 29174
subst 29111 29061 29001 29173 29175
subst 29067 29068 29009 29109 29176
spec 4603 1 4604
spec 4602 29001 29178
subst 29007 29063 29009 29177 29179
subst 29007 29009 28810 29060 29180
* 231 28812
* 4599 28815
= 29183 4600
= 28815 1
* 231 231
* 4599 4599
= 29187 1
+ 231 28999
spec 19095 28999 28048
* 1 231
+ 27610 29191
* 51 4599
* 5 4599
+ 29193 29194
= 29195 1
+ 231 29191
+ 4599 29194
= 29198 19093
= 29194 1
+ 52 28795
+ 17248 1442
+ 1 1442
= 29202 29203
refl 29201
law 29205
subst 29204 52 1 17251 29206
spec 25673 1 25674
subst 29200 29201 28999 29207 29208
refl 29197
law 29210
subst 29199 29191 28999 29209 29211
+ 1 29194
= 29195 29213
= 29193 1
+ 14750 232
= 29216 1
+ 51 55
+ 51 232
= 29219 231
refl 29218
law 29221
subst 29220 55 1 21191 29222
+ 1 232
= 29216 29224
refl 27611
law 29226
subst 29225 14750 51 14833 29227
subst 29217 29218 231 29223 29228
spec 27612 1 27613
subst 29215 27611 231 29229 29230
refl 29192
law 29232
subst 29214 27610 231 29231 29233
subst 29196 29197 29189 29212 29234
spec 4602 231 29178
subst 29188 29192 29189 29235 29236
subst 29188 29189 29001 29190 29237
* 231 193
* 4599 6
= 29240 4600
refl 29239
law 29242
subst 29241 193 231 28069 29243
* 1 6
= 28815 29245
refl 28812
law 29247
subst 29246 193 231 28069 29248
subst 29185 29239 29186 29244 29249
subst 29185 29186 29001 29238 29250
refl 29182
law 29252
subst 29184 28812 29001 29251 29253
* 1 28815
= 28816 29255
refl 28813
law 29257
subst 29256 193 231 28069 29258
subst 28998 29182 29002 29254 29259
subst 28998 29002 28810 29181 29260
refl 28814
law 29262
subst 28997 28813 28810 29261 29263
subst 28819 28979 28820 28996 29264
subst 28819 28820 28811 28978 29265
subst 28818 28814 28811 29266 29263
+ 51 231
+ 51 28999
* 29268 29269
+ 51 4599
+ 51 29003
* 29271 29272
= 29273 1
+ 1 29008
+ 51 29275
+ 29269 29276
+ 5 29010
+ 51 29278
+ 29272 29279
= 29280 1
+ 28999 29276
+ 51 29282
+ 29003 29279
+ 51 29284
= 29285 231
= 29284 1
+ 28795 29276
+ 1 29288
+ 1442 29279
+ 5 29290
= 29291 8
= 29290 1
+ 28795 29275
+ 51 29294
+ 1442 29278
+ 51 29296
= 29297 231
= 29296 1
spec 29032 29008 29033
subst 29299 29026 28808 29037 29300
refl 29295
law 29302
subst 29298 29294 28808 29301 29303
spec 28868 29275 28875
subst 29293 29295 28836 29304 29305
refl 29289
law 29307
subst 29292 29288 28836 29306 29308
spec 29039 29276 29040
subst 29287 29289 28837 29309 29310
subst 29287 28837 28810 28838 29311
refl 29283
law 29313
subst 29286 29282 28810 29312 29314
+ 29272 1
+ 51 29038
= 29316 29317
spec 19096 28999 19097
spec 29318 29276 29319
subst 29281 29283 28811 29315 29320
* 51 29269
* 231 29269
+ 29322 29323
* 51 29272
* 4599 29272
+ 29325 29326
= 29327 1
+ 29269 29323
+ 29272 29326
= 29330 29316
= 29326 1
+ 1 28804
+ 29269 29333
+ 5 28821
+ 29272 29335
= 29336 1
+ 28999 29333
+ 51 29338
+ 29003 29335
+ 51 29340
= 29341 231
= 29340 1
+ 28795 29333
+ 1 29344
+ 1442 29335
+ 5 29346
= 29347 8
spec 29032 28804 29033
refl 29345
law 29350
subst 29348 29344 29008 29349 29351
spec 29039 29333 29040
subst 29343 29345 29275 29352 29353
refl 29339
law 29355
subst 29342 29338 29275 29354 29356
spec 29318 29333 29319
subst 29337 29339 29276 29357 29358
* 1 29269
+ 29322 29360
* 5 29272
+ 29325 29362
= 29363 1
+ 29269 29360
+ 29272 29362
= 29366 29316
= 29362 1
+ 52 29081
+ 17248 29083
= 29370 1
+ 1 29081
+ 5 29083
= 29373 8
refl 29372
law 29375
subst 29374 29081 28804 29090 29376
+ 1 29083
= 29370 29378
refl 29369
law 29380
subst 29379 52 1 17251 29381
subst 29371 29372 29333 29377 29382
spec 25673 28999 25674
subst 29368 29369 29333 29383 29384
refl 29365
law 29386
subst 29367 29360 29333 29385 29387
+ 1 29362
= 29363 29389
= 29325 1
+ 14750 29122
+ 14750 29124
= 29393 1
+ 51 29122
+ 51 29124
= 29396 231
refl 29395
law 29398
subst 29397 29122 28999 29151 29399
= 29393 29155
refl 29392
law 29402
subst 29401 14750 51 14833 29403
subst 29394 29395 29269 29400 29404
spec 27612 28999 27613
subst 29391 29392 29269 29405 29406
refl 29361
law 29408
subst 29390 29322 29269 29407 29409
subst 29364 29365 29334 29388 29410
spec 4602 29269 29178
subst 29332 29361 29334 29411 29412
subst 29332 29334 29276 29359 29413
refl 29329
law 29415
subst 29331 29323 29276 29414 29416
+ 1 29326
= 29327 29418
refl 29324
law 29420
subst 29419 29322 29269 29407 29421
subst 29328 29329 29277 29417 29422
* 29271 1
+ 55 4600
= 29424 29425
spec 4603 231 4604
spec 29426 29269 29427
subst 29274 29324 29277 29423 29428
subst 29274 29277 28811 29321 29429
* 193 1
s 29431
* 29268 29432
* 29271 28801
= 29434 29424
= 28801 1
+ 28999 51
+ 29003 51
= 29438 1
+ 51 28795
+ 1 29440
spec 26966 28795 26968
+ 28795 51
+ 1 29443
+ 1442 51
+ 5 29445
= 29446 8
= 28866 29203
spec 15 28795 4510
spec 29448 51 29449
refl 29444
law 29451
subst 29447 29443 29440 29450 29452
spec 29039 51 29040
subst 29439 29444 29441 29453 29454
subst 29439 29441 29269 29442 29455
s 28999
= 1 29438
+ 28999 0
s 29459
+ 29003 0
s 29461
= 29462 193
add0 28999
law 29464
refl 29460
law 29466
subst 29463 29459 28999 29465 29467
addS 28999 0
law 29469
subst 29439 29460 29457 29468 29470
refl 29437
law 29472
subst 29458 29437 29457 29471 29473
= 28801 193
= 28800 1
* 231 1
* 4599 5
= 29478 1
+ 55 28795
+ 232 1442
= 29481 29203
refl 29480
law 29483
subst 29482 55 1 21191 29484
spec 4602 1 29178
subst 29479 29480 28999 29485 29486
= 28800 64
refl 29431
law 29489
subst 29488 193 231 28069 29490
subst 29476 29477 28999 29487 29491
refl 29432
law 29493
subst 29475 29431 28999 29492 29494
subst 29436 29457 29437 29474 29495
subst 29436 29437 29269 29456 29496
refl 29433
law 29498
subst 29435 29432 29269 29497 29499
* 1 28801
= 28802 29501
s 193
= 14406 1
+ 231 51
+ 4599 51
= 29506 1
+ 51 14860
+ 51 28024
= 29509 231
refl 29508
law 29511
subst 29510 14860 231 28053 29512
spec 19095 51 28048
subst 29507 29508 29268 29513 29514
s 231
= 1 29506
+ 231 0
s 29518
+ 4599 0
s 29520
= 29521 193
add0 231
law 29523
refl 29519
law 29525
subst 29522 29518 231 29524 29526
addS 231 0
law 29528
subst 29507 29519 29516 29527 29529
refl 29505
law 29531
subst 29517 29505 29516 29530 29532
= 14406 193
refl 29503
law 29535
subst 29534 193 231 28069 29536
subst 29504 29516 29505 29533 29537
subst 29504 29505 29268 29515 29538
* 29503 29432
refl 29540
law 29541
subst 29502 29503 29268 29539 29542
subst 28803 29433 29270 29500 29543
subst 28803 29270 28811 29430 29544
subst 28803 28811 28814 29267 29545
subst 28798 193 5 28799 29546
mp 28791 28792 29547
intro 29548
mp 28788 4510 29549
intro 29550
gen 29551
mp 196 28782 29552
intro 29553
dne 29554
intro 29555
gen 29556
mp 1450 28780 29557
intro 29558
spec 17293 1 17294
mp 1386 29560 4510
mp 15074 29561 15116
intro 29562
mp 192 15128 29563
intro 29564
gen 29565
mp 1441 29559 29566
intro 29567
imp 15901 1425
imp 1386 29569
all 29570
imp 29571 1429
imp 29572 89
imp 29573 89
imp 1386 29574
imp 29575 89
imp 29576 89
all 29577
imp 29578 89
imp 1437 29579
all 29580
imp 15047 1425
imp 1386 29582
all 29583
imp 29584 200
imp 29585 89
imp 29586 89
imp 1386 29587
imp 29588 89
imp 29589 89
all 29590
imp 29591 89
ind 1437
= 59 168
imp 29594 89
all 29595
imp 29596 89
imp 15047 29597
imp 1386 29598
all 29599
imp 102 89
imp 29600 29601
imp 29602 89
imp 29603 89
imp 1044 29604
imp 29605 89
spec 29590 193 4510
mp 1044 4510 27993
= 231 0
imp 29609 89
all 29610
imp 29611 89
spec 181 0 4510
imp 108 1386
imp 1382 29614
all 29615
spec 125 51 4510
spec 29616 1 29617
spec 29615 0 29618
mp 1386 29619 4510
mp 15047 29620 4510
mp 29612 29613 29621
intro 29622
dne 29623
intro 29624
intro 29625
gen 29626
mp 29600 4510 29627
mp 102 29628 24949
intro 29629
mp 29603 29608 29630
intro 29631
mp 29606 29607 29632
intro 29633
mp 29592 29593 29634
= 8 249
imp 29636 89
all 29637
imp 29638 89
imp 29639 1425
imp 1386 29640
all 29641
imp 1638 89
imp 29642 29643
imp 29644 89
imp 29645 89
imp 1386 29646
imp 29647 89
imp 29648 89
all 29649
imp 29650 89
* 5 168
= 231 29652
imp 29653 89
all 29654
imp 29655 89
* 17 247
= 59 29657
imp 29658 89
all 29659
imp 29660 89
imp 15901 29661
imp 1386 29662
all 29663
= 113 29652
imp 29665 89
all 29666
imp 29667 89
imp 29668 89
imp 29664 29669
imp 29670 89
imp 29671 89
imp 29656 29672
imp 29673 89
spec 29649 29245 4510
= 231 168
imp 29676 89
all 29677
imp 29678 89
spec 1393 1 4510
spec 1392 6 29680
mp 1386 29681 4510
spec 1044 5 4510
mp 29679 29682 29683
mp 29656 4510 29684
= 1 168
imp 29686 89
= 70 112
imp 29688 89
all 29689
imp 29690 89
= 70 148
imp 29692 89
all 29693
imp 29694 89
imp 29691 29695
spec 1406 1 4510
spec 1405 5 29697
spec 29696 168 29698
imp 1466 1510
imp 1386 29700
spec 29701 1 4510
mp 1386 29702 4510
spec 1408 17 12372
spec 209 168 12370
mp 15901 29705 4510
mp 29687 29706 4510
mp 675 29704 29707
mp 1421 29703 29708
mp 1425 29699 29709
mp 29661 4510 29710
intro 29711
= 64 29652
spec 29659 5 4510
= 13771 29657
subst 4525 1 168 4510 4545
* 1 247
= 663 29717
spec 66 168 4510
spec 29718 5 29719
subst 29715 168 1 29716 29720
mp 29713 29714 29721
intro 29722
mp 29661 4510 29723
intro 29724
mp 29687 29712 29725
intro 29726
dne 29727
intro 29728
intro 29729
gen 29730
mp 29664 4510 29731
= 8 29652
imp 29733 89
all 29734
imp 29735 89
spec 24207 1 24208
spec 25105 29245 29737
mp 121 29738 4510
spec 1416 1 4510
spec 1415 6 29740
mp 29679 29741 29683
mp 29736 29739 29742
mp 29668 29732 29743
intro 29744
mp 29671 29685 29745
intro 29746
mp 29674 29675 29747
intro 29748
intro 29749
mp 121 4510 4510
intro 29751
intro 29752
mp 1430 4510 29753
intro 29754
dne 29755
mp 121 29750 29756
intro 29757
mp 1428 4510 4510
intro 29759
intro 29760
mp 1430 4510 29761
intro 29762
dne 29763
mp 1428 29758 29764
intro 29765
mp 1431 4510 4510
intro 29767
intro 29768
mp 1433 4510 29769
intro 29770
dne 29771
mp 1431 29766 29772
intro 29773
mp 1433 4510 24378
intro 29775
dne 29776
mp 1386 29774 29777
intro 29778
mp 1434 29779 4510
mp 29651 4510 29780
intro 29781
gen 29782
mp 1436 4510 29783
intro 29784
dne 29785
intro 29786
gen 29787
mp 29581 29635 29788
gen 29789
mp 1439 29568 29790
intro 29791
+ 25613 1
= 29793 69
imp 29794 89
all 29795
imp 29796 89
= 25 25613
imp 29798 89
all 29799
imp 29800 89
= 113 26356
imp 29802 89
all 29803
imp 29804 89
+ 26356 1
= 29806 5
imp 29807 89
all 29808
imp 29809 89
imp 29810 121
imp 29805 29811
spec 25106 17248 25107
spec 29812 59 29813
= 5 17248
imp 14384 121
spec 110 5 4510
spec 29816 17248 29817
= 1 25613
refl 17248
law 29820
subst 29819 17248 5 25631 29821
mp 29815 29818 29822
mp 29801 29814 29823
= 29806 148
imp 29825 89
all 29826
imp 29827 89
imp 1386 29828
imp 16556 29829
= 147 6701
imp 29831 89
all 29832
imp 29833 89
imp 108 29834
imp 16612 29835
all 29836
= 4612 112
imp 29838 89
all 29839
imp 29840 89
+ 17382 1
= 29842 148
imp 29843 89
all 29844
imp 29845 89
imp 108 29846
imp 29841 29847
all 29848
all 29849
spec 157 5 4510
spec 29850 5 29851
spec 29837 51 29852
spec 29830 1 29853
mp 16990 29854 24411
mp 1386 29855 4510
mp 29797 29824 29856
intro 29857
gen 29858
gen 29859
mp 1417 29792 29860
intro 29861
+ 28026 1
= 29863 28024
imp 29864 89
all 29865
imp 29866 89
= 19499 18
imp 29868 89
all 29869
imp 29870 89
imp 29871 13037
all 29872
spec 166 5 4510
spec 29873 1 29874
spec 164 51 29875
= 169 28024
imp 29877 89
all 29878
imp 29879 89
= 29863 168
imp 29881 89
all 29882
imp 29883 89
+ 26494 1
= 29885 247
imp 29886 89
all 29887
imp 29888 89
= 29885 5
imp 29890 89
all 29891
imp 29892 89
imp 14169 29893
imp 29889 29894
+ 4611 1
= 29896 17
imp 29897 89
all 29898
imp 29899 89
= 29896 5
imp 29901 89
all 29902
imp 29903 89
imp 108 29904
imp 29900 29905
all 29906
spec 125 28024 4510
spec 29907 6 29908
spec 29895 14860 29909
= 28024 6
imp 28028 29893
spec 110 28024 4510
spec 29912 6 29913
refl 6
law 29915
subst 29686 6 4599 28041 29916
subst 28028 4599 6 29917 28025
mp 29911 29914 29918
mp 29884 29910 29919
= 7 28024
imp 29921 89
all 29922
imp 29923 89
= 248 168
imp 29925 89
all 29926
imp 29927 89
imp 186 14169
imp 29928 29929
spec 14901 193 14902
spec 29930 14860 29931
mp 173 29932 4510
= 193 14860
imp 28051 186
spec 110 193 4510
spec 29935 14860 29936
subst 28054 14860 231 28053 28067
subst 28051 231 14860 29938 28069
mp 29934 29937 29939
mp 29924 29933 29940
mp 29880 29920 29941
mp 29867 29876 29942
intro 29943
gen 29944
gen 29945
mp 1410 29862 29946
intro 29947
= 6653 1451
imp 29949 89
all 29950
imp 29951 89
* 112 64
= 29953 69
spec 29950 64 4510
* 127 17377
= 29956 1
* 1395 5
* 6701 17
= 29959 13771
refl 29958
law 29961
subst 29960 1395 17 4510 29962
= 1 29959
spec 6634 1 6635
spec 6704 5 29965
subst 29964 29958 29953 29966 29962
subst 29957 29958 69 29963 29967
mp 29954 29955 29968
intro 29969
mp 29952 4510 29970
intro 29971
gen 29972
mp 1398 4510 29973
intro 29974
dne 29975
intro 29976
gen 29977
gen 29978
gen 29979
mp 1407 29948 29980
intro 29981
+ 14750 1
= 29983 69
imp 29984 89
all 29985
imp 29986 89
= 231 14750
imp 29988 89
all 29989
imp 29990 89
= 29983 5
imp 29992 89
all 29993
imp 29994 89
imp 29995 1386
imp 29991 29996
spec 29616 14750 29617
spec 29997 59 29998
= 51 14750
= 51 1
imp 30001 1386
spec 110 51 4510
spec 30002 14750 30003
= 1 14750
refl 14750
law 30006
subst 30005 14750 51 14833 30007
mp 30000 30004 30008
mp 29991 29999 30009
= 29983 148
imp 30011 89
all 30012
imp 30013 89
imp 1386 30014
imp 1572 30015
= 25162 6701
imp 30017 89
all 30018
imp 30019 89
imp 108 30020
imp 1462 30021
all 30022
spec 25177 5 25178
spec 30023 51 30024
spec 30016 1 30025
mp 1382 30026 4510
mp 1386 30027 4510
mp 29987 30010 30028
intro 30029
intro 30030
gen 30031
gen 30032
mp 1394 29982 30033
intro 30034
= 51 382
imp 30036 89
all 30037
imp 30038 89
imp 30039 89
imp 380 30040
imp 30041 89
imp 14720 30042
imp 1363 30043
all 30044
all 30045
imp 30046 14740
imp 30047 89
imp 30048 89
imp 14713 30049
imp 30050 89
imp 30051 89
all 30052
imp 30053 89
spec 1376 51 4510
= 373 14784
imp 30056 89
all 30057
imp 30058 89
+ 14789 371
= 51 30060
imp 30061 89
all 30062
imp 30063 89
imp 30064 89
imp 30059 30065
imp 30066 89
imp 14779 30067
imp 1363 30068
all 30069
all 30070
imp 30071 14802
imp 30072 89
imp 30073 89
imp 14764 30074
imp 30075 89
spec 30052 51 4510
mp 30071 4510 14914
mp 14764 30078 14878
intro 30079
mp 30073 14879 30080
intro 30081
mp 30076 30077 30082
intro 30083
mp 30054 30055 30084
intro 30085
mp 1378 30035 30086
intro 30087
intro 15083
mp 1262 4510 30089
spec 14901 1 14902
spec 27103 5 30091
mp 186 30092 4510
mp 204 30093 4510
mp 14883 14884 30094
intro 30095
dne 30096
intro 30097
mp 1353 30090 30098
intro 30099
intro 30100
gen 30101
gen 30102
mp 1359 30088 30103
intro 30104
imp 698 89
all 30106
+ 1549 5
= 30108 17
imp 30109 89
all 30110
imp 30111 89
imp 30112 89
imp 707 30113
imp 30114 89
imp 30115 89
all 30116
imp 30117 89
* 193 5
spec 1248 30119 4510
spec 30118 17 30120
imp 715 89
all 30122
imp 30123 89
spec 30122 1 4510
= 30108 265
imp 30126 89
all 30127
imp 30128 89
imp 30129 89
imp 707 30130
imp 30131 89
imp 30132 715
* 1475 1
+ 30134 5
= 30135 292
imp 30136 89
all 30137
imp 30138 89
imp 30139 89
imp 11577 30140
imp 30141 89
imp 30142 11586
all 30143
= 691 285
imp 30145 89
all 30146
imp 30147 89
imp 30148 89
imp 361 30149
imp 30150 89
= 285 363
imp 30152 89
all 30153
imp 30154 89
imp 30155 89
imp 361 30156
imp 30157 89
imp 30151 30158
all 30159
all 30160
spec 1253 112 4510
spec 30161 17 30162
spec 30144 5 30163
spec 30133 1 30164
mp 698 30165 4510
mp 370 30125 30166
intro 30167
mp 30124 4510 30168
intro 30169
gen 30170
mp 30107 30121 30171
intro 30172
dne 30173
gen 30174
gen 30175
gen 30176
mp 1260 30105 30177
intro 30178
mp 361 4510 4510
intro 30180
intro 30181
mp 697 4510 30182
intro 30183
dne 30184
mp 361 4510 30185
mp 695 4510 4510
intro 30187
intro 30188
mp 697 4510 30189
intro 30190
dne 30191
spec 279 1 4510
+ 25052 17
= 30194 42
= 1549 276
spec 66 357 4510
spec 30196 1 30197
refl 691
law 30199
subst 30195 690 362 30198 30200
= 1 30194
subst 30202 691 127 4510 30200
subst 22014 691 363 30201 30203
mp 364 30193 30204
intro 30205
mp 281 4510 30206
intro 30207
gen 30208
mp 694 30192 30209
intro 30210
dne 30211
mp 367 30186 30212
intro 30213
intro 30214
gen 30215
gen 30216
gen 30217
gen 30218
mp 1254 30179 30219
intro 30220
= 676 168
imp 30222 89
all 30223
imp 30224 89
imp 30225 89
imp 675 30226
imp 30227 89
imp 30228 89
all 30229
imp 30230 89
imp 1247 30231
all 30232
= 7 168
imp 30234 89
all 30235
imp 30236 89
+ 2110 5
= 30238 0
imp 30239 89
all 30240
imp 30241 89
imp 30242 89
imp 30237 30243
imp 30244 89
imp 30245 89
all 30246
imp 30247 89
ind 1247
+ 58 0
= 30250 0
imp 30251 89
all 30252
imp 30253 89
imp 30254 89
imp 1044 30255
imp 30256 89
spec 30246 0 4510
* 193 0
+ 30259 0
= 30260 0
spec 30252 0 4510
* 6 0
+ 30263 0
= 30264 1
mul0 193
law 30266
add0 30259
law 30268
subst 30265 30259 0 30267 30269
mp 30261 30262 30270
intro 30271
mp 30254 29608 30272
intro 30273
mp 30257 30258 30274
intro 30275
mp 30248 30249 30276
+ 647 5
= 30278 247
imp 30279 89
all 30280
imp 30281 89
imp 30282 89
imp 16820 30283
imp 30284 89
imp 30285 89
all 30286
imp 30287 89
mp 1241 4510 4510
intro 30289
intro 30290
mp 1243 4510 30291
intro 30292
dne 30293
+ 18380 5
= 30295 249
imp 30296 89
all 30297
imp 30298 89
imp 30299 89
imp 838 30300
imp 30301 89
imp 30302 89
all 30303
imp 30304 89
= 6 247
imp 30306 89
= 14125 249
imp 30308 89
all 30309
imp 30310 89
+ 647 168
= 30312 247
imp 30313 89
all 30314
imp 30315 89
imp 30316 89
imp 30311 30317
imp 30318 89
spec 30303 6 4510
imp 28023 89
imp 30321 15896
imp 14169 30322
spec 210 6 4510
spec 30323 247 30324
mp 24417 30325 4510
mp 30307 30326 4510
mp 30311 4510 30327
+ 663 6
= 30329 168
spec 30314 1 4510
+ 250 168
= 30332 1
s 676
+ 250 17
s 30335
= 30336 193
refl 30334
law 30338
subst 30337 676 17 4510 30339
addS 663 5
law 30341
subst 30333 30334 168 30340 30342
mp 30330 30331 30343
intro 30344
mp 30316 30328 30345
intro 30346
mp 30319 30320 30347
intro 30348
mp 30305 4510 30349
intro 30350
+ 647 0
= 30352 247
imp 30353 89
all 30354
imp 30355 89
imp 30356 89
imp 18245 30357
imp 30358 89
spec 30303 0 4510
spec 1044 112 4510
mp 18245 4510 30361
* 247 193
+ 30363 0
= 30364 168
spec 30354 193 4510
* 249 6
+ 30367 0
= 30368 1
+ 663 247
+ 250 249
= 30371 1
+ 64 1
+ 64 168
= 30373 30374
= 1 249
subst 29686 6 247 4510 29916
refl 247
law 30378
subst 30376 247 6 30377 30379
+ 58 6
refl 30381
law 30382
subst 30375 6 247 30380 30383
subst 30372 30329 168 30343 30384
mulS 247 1
law 30386
add0 30363
law 30388
subst 30369 30363 30370 30387 30389
subst 30369 30370 168 30385 30390
mp 30365 30366 30391
intro 30392
mp 30356 30362 30393
intro 30394
mp 30359 30360 30395
intro 30396
mp 30305 4510 30397
intro 30398
mp 30307 30351 30399
intro 30400
dne 30401
mp 30305 4510 30402
intro 30403
gen 30404
mp 1240 30294 30405
intro 30406
dne 30407
intro 30408
mp 675 4510 4510
intro 30410
intro 30411
mp 1243 4510 30412
intro 30413
dne 30414
mp 675 30409 30415
mp 30288 4510 30416
intro 30417
gen 30418
mp 1246 4510 30419
intro 30420
dne 30421
intro 30422
gen 30423
mp 30233 30277 30424
gen 30425
mp 1249 30221 30426
intro 30427
imp 1429 1421
spec 206 5 4510
spec 30429 1 30430
mp 200 30431 4510
imp 2461 1224
imp 132 191
imp 30434 89
imp 30433 30435
imp 30436 89
imp 30437 89
all 30438
imp 30439 89
spec 30438 1 4510
intro 4510
mp 1228 4510 30442
mp 117 4510 4510
intro 30444
dne 30445
intro 30446
mp 1229 30443 30447
intro 30448
mp 1232 30441 30449
intro 30450
mp 30440 4510 30451
intro 30452
gen 30453
mp 203 30432 30454
intro 30455
dne 30456
mp 1235 4510 30457
intro 30458
= 14842 5
imp 204 30460
imp 108 1261
imp 30462 89
imp 30461 30463
imp 30464 89
spec 1233 0 4510
= 17018 1
spec 214 1 4510
spec 213 5 30468
mp 204 30469 4510
mp 108 30470 4510
subst 30467 1 5 30471 28059
intro 30472
mp 30461 4510 30473
mp 30462 30474 30089
intro 30475
mp 30465 30466 30476
intro 30477
mp 1235 4510 30478
intro 30479
mp 200 30459 30480
intro 30481
dne 30482
gen 30483
gen 30484
mp 1237 30428 30485
intro 30486
= 0 239
imp 30488 89
all 30489
imp 30490 89
imp 30491 89
imp 237 30492
imp 30493 89
= 0 277
imp 30495 89
all 30496
imp 30497 89
imp 30498 89
imp 275 30499
imp 30500 89
= 286 333
imp 30502 89
all 30503
imp 30504 89
imp 30505 16724
= 6852 285
imp 30507 89
all 30508
imp 30509 89
imp 30510 302
imp 30511 89
imp 30506 30512
imp 30513 89
* 307 294
s 30515
= 248 30516
imp 30517 89
all 30518
imp 30519 89
* 1 30516
+ 30521 112
= 287 30522
imp 30523 89
all 30524
imp 30525 89
imp 30526 89
imp 30520 30527
imp 30528 89
= 8007 285
imp 30530 89
all 30531
imp 30532 89
imp 30533 331
= 334 308
imp 10238 505
imp 30536 89
imp 30537 89
imp 30535 30538
imp 30539 89
imp 30540 89
all 30541
imp 30542 89
imp 30543 89
all 30544
imp 30545 89
imp 30546 89
all 30547
imp 30548 89
imp 30549 89
all 30550
imp 30551 89
imp 30505 30552
imp 30553 89
imp 30534 30554
imp 30555 89
imp 30556 10276
imp 30557 89
imp 30558 89
imp 30529 30559
imp 30560 89
imp 30561 89
imp 30514 30562
imp 30563 89
imp 30564 89
all 30565
imp 30566 89
imp 30567 89
all 30568
imp 30569 89
imp 30570 89
all 30571
imp 30572 89
imp 30573 89
all 30574
imp 30575 89
= 0 592
imp 30577 89
all 30578
imp 30579 89
imp 30580 89
imp 590 30581
imp 30582 89
imp 30583 89
imp 30576 30584
imp 30585 89
imp 30586 89
imp 30501 30587
imp 30588 89
imp 30589 89
all 30590
imp 30591 89
imp 30592 89
all 30593
imp 30594 89
imp 738 30595
all 30596
imp 30597 89
imp 30494 30598
imp 30599 89
imp 30600 89
imp 30494 30601
imp 30602 89
imp 30603 89
all 30604
imp 30605 89
spec 1217 0 4510
* 51 0
s 30608
= 231 30609
imp 30610 89
all 30611
imp 30612 89
* 1 30609
+ 30614 0
= 0 30615
imp 30616 89
all 30617
imp 30618 89
imp 30619 89
imp 30613 30620
imp 30621 89
* 247 0
s 30623
= 169 30624
imp 30625 89
all 30626
imp 30627 89
* 1 30624
+ 30629 17
= 0 30630
imp 30631 89
all 30632
imp 30633 89
imp 30634 89
imp 30628 30635
imp 30636 89
* 584 0
s 30638
= 583 30639
imp 30640 89
all 30641
imp 30642 89
* 1 30639
+ 30644 18
= 0 30645
imp 30646 89
all 30647
imp 30648 89
imp 30649 89
imp 30643 30650
imp 30651 89
imp 30652 89
imp 3296 30653
imp 30654 89
imp 30655 89
imp 30637 30656
imp 30657 89
imp 30658 89
all 30659
imp 30660 89
imp 30661 89
all 30662
imp 30663 89
imp 738 30664
all 30665
imp 30666 89
imp 30622 30667
imp 30668 89
imp 30669 89
imp 30622 30670
imp 30671 89
spec 30604 0 4510
spec 1044 30608 4510
mp 30613 4510 30674
* 0 30609
+ 30676 0
= 0 30677
spec 30617 0 4510
= 1 30677
= 30677 1
= 30677 14842
= 30676 1
* 0 51
spec 49 51 4510
= 30676 48
= 30609 193
mul0 51
law 30688
refl 30609
law 30690
subst 30687 30608 0 30689 30691
refl 30676
law 30693
subst 30686 30609 51 30692 30694
subst 30683 30684 0 30685 30695
refl 30677
law 30697
subst 30682 30676 0 30696 30698
subst 30681 4553 0 4555 30699
subst 30680 30677 0 30700 30698
mp 30678 30679 30701
intro 30702
mp 30619 30675 30703
intro 30704
mp 30622 4510 30705
mp 30666 30706 27114
intro 30707
mp 30669 30706 30708
intro 30709
mp 30672 30673 30710
intro 30711
mp 30606 30607 30712
intro 30713
gen 30714
gen 30715
gen 30716
gen 30717
mp 1223 30487 30718
intro 30719
imp 97 1044
spec 175 0 4510
spec 30721 1 30722
mp 97 30723 15080
gen 30724
mp 1045 30720 30725
intro 30726
imp 10766 3789
all 30728
imp 30729 89
imp 1314 30730
imp 30731 89
imp 30732 89
imp 246 30733
imp 30734 89
imp 30735 89
all 30736
imp 30737 89
imp 30738 89
all 30739
imp 30740 89
imp 1268 13830
all 30742
all 30743
imp 30744 13427
imp 30745 89
imp 30746 89
imp 350 30747
imp 30748 89
imp 30749 89
all 30750
imp 30751 89
imp 30752 89
all 30753
imp 30754 89
= 112 8
imp 30756 89
imp 30755 30757
imp 30758 89
imp 30759 89
imp 30741 30760
imp 30761 89
imp 30762 89
all 30763
imp 30764 89
imp 30765 89
all 30766
imp 30767 89
imp 4888 5030
all 30769
imp 30770 89
imp 1840 30771
imp 30772 89
imp 30773 89
imp 246 30774
imp 30775 89
imp 30776 89
all 30777
imp 30778 89
imp 30779 89
all 30780
imp 30781 89
imp 742 4956
all 30783
all 30784
imp 30785 779
imp 30786 89
imp 30787 89
imp 350 30788
imp 30789 89
imp 30790 89
all 30791
imp 30792 89
imp 30793 89
all 30794
imp 30795 89
= 127 8
imp 30797 89
imp 30796 30798
imp 30799 89
imp 30800 89
imp 30782 30801
imp 30802 89
imp 30803 89
all 30804
imp 30805 89
imp 30806 89
all 30807
imp 30808 89
= 169 22715
imp 30810 89
all 30811
imp 30812 89
+ 22720 17
= 127 30814
imp 30815 89
all 30816
imp 30817 89
imp 30818 89
imp 30813 30819
imp 30820 89
= 583 22624
imp 30822 89
all 30823
imp 30824 89
+ 22629 18
= 127 30826
imp 30827 89
all 30828
imp 30829 89
imp 30830 89
imp 30825 30831
imp 30832 89
imp 30833 89
imp 30796 30834
imp 30835 89
imp 30836 89
imp 30821 30837
imp 30838 89
imp 30839 89
all 30840
imp 30841 89
imp 30842 89
all 30843
= 432 249
imp 30845 89
all 30846
imp 30847 89
spec 885 112 4510
spec 92 247 4510
mp 30848 30849 30850
imp 5048 4926
all 30852
imp 30853 89
imp 2498 30854
imp 30855 89
imp 30856 89
imp 246 30857
imp 30858 89
imp 30859 89
all 30860
imp 30861 89
imp 30862 89
all 30863
imp 30864 89
imp 842 2929
all 30866
all 30867
imp 30868 862
imp 30869 89
imp 30870 89
imp 350 30871
imp 30872 89
imp 30873 89
all 30874
imp 30875 89
imp 30876 89
all 30877
imp 30878 89
= 265 8
imp 30880 89
imp 30879 30881
imp 30882 89
imp 30883 89
imp 30865 30884
imp 30885 89
imp 30886 89
all 30887
imp 30888 89
imp 30889 89
all 30890
imp 30891 89
imp 7111 5093
all 30893
imp 30894 89
imp 2223 30895
imp 30896 89
imp 30897 89
imp 246 30898
imp 30899 89
imp 30900 89
all 30901
imp 30902 89
imp 30903 89
all 30904
imp 30905 89
imp 2178 3259
all 30907
all 30908
imp 30909 5123
imp 30910 89
imp 30911 89
imp 350 30912
imp 30913 89
imp 30914 89
all 30915
imp 30916 89
imp 30917 89
all 30918
imp 30919 89
= 292 8
imp 30921 89
imp 30920 30922
imp 30923 89
imp 30924 89
imp 30906 30925
imp 30926 89
imp 30927 89
all 30928
imp 30929 89
imp 30930 89
all 30931
imp 30932 89
imp 1816 30854
imp 30934 89
imp 30935 89
imp 246 30936
imp 30937 89
imp 30938 89
all 30939
imp 30940 89
imp 30941 89
all 30942
imp 30943 89
= 265 25
imp 30945 89
imp 30879 30946
imp 30947 89
imp 30948 89
imp 30944 30949
imp 30950 89
imp 30951 89
all 30952
imp 30953 89
spec 30931 5 4510
spec 30952 1 4510
= 265 239
imp 30957 89
all 30958
imp 30959 89
imp 30960 89
imp 237 30961
imp 30962 89
= 265 1004
imp 30964 89
all 30965
imp 30966 89
imp 30967 89
imp 1002 30968
imp 30969 89
= 461 592
imp 30971 89
all 30972
imp 30973 89
imp 30974 89
imp 590 30975
imp 30976 89
imp 30977 89
imp 3778 30978
imp 30979 89
imp 30980 89
imp 14535 30981
imp 30982 89
imp 30983 89
all 30984
imp 30985 89
imp 30986 89
all 30987
imp 30988 89
imp 10766 30989
all 30990
imp 30991 89
imp 30970 30992
imp 30993 89
imp 30994 89
imp 30963 30995
imp 30996 89
imp 30997 89
all 30998
imp 30999 89
spec 30780 112 4510
imp 948 11880
imp 31002 89
imp 31003 89
imp 11864 31004
imp 31005 89
imp 31006 89
all 31007
imp 31008 89
imp 31009 89
all 31010
imp 31011 89
imp 914 31012
all 31013
imp 31014 89
imp 30821 31015
imp 31016 89
imp 31017 89
imp 11801 31018
imp 31019 89
spec 30998 17 4510
mp 11801 4510 4510
mp 30821 4510 4510
imp 3778 11921
imp 31024 89
imp 31025 89
imp 11905 31026
imp 31027 89
imp 31028 89
all 31029
imp 31030 89
imp 31031 89
all 31032
imp 31033 89
imp 3995 31034
spec 31035 1 4510
imp 22571 186
imp 465 31037
spec 27104 292 27105
spec 31038 469 31039
mp 914 31040 4510
mp 22567 31041 22577
mp 3953 31036 31042
intro 31043
gen 31044
mp 31014 31023 31045
intro 31046
mp 31017 31022 31047
intro 31048
mp 31020 31021 31049
intro 31050
mp 31000 31001 31051
intro 31052
mp 30782 4510 31053
mp 30796 4510 4510
= 7095 22653
imp 31056 89
all 31057
imp 31058 89
+ 22658 292
= 265 31060
imp 31061 89
all 31062
imp 31063 89
imp 31064 89
imp 31059 31065
imp 31066 89
imp 22678 22014
imp 31067 31068
* 3521 265
s 31070
= 169 31071
imp 31072 89
all 31073
imp 31074 89
* 1 31071
+ 31076 17
= 292 31077
imp 31078 89
all 31079
imp 31080 89
imp 31081 89
imp 31075 31082
imp 31083 89
= 7 31071
imp 31085 89
all 31086
imp 31087 89
+ 31076 5
= 292 31089
imp 31090 89
all 31091
imp 31092 89
imp 31093 89
imp 31088 31094
imp 31095 89
imp 31096 104
imp 31084 31097
all 31098
spec 14528 394 14549
spec 31099 127 31100
spec 31069 8 31101
mp 22637 31102 4510
mp 30833 31103 4510
mp 30797 31055 31104
intro 31105
mp 30800 31054 31106
intro 31107
mp 30803 30956 31108
intro 31109
mp 30954 30955 31110
intro 31111
intro 31112
mp 30833 4510 4510
intro 31114
intro 31115
mp 30835 4510 31116
intro 31117
dne 31118
mp 30833 31113 31119
intro 31120
intro 31055
intro 31122
mp 30835 4510 31123
intro 31124
dne 31125
mp 30796 31121 31126
intro 31127
mp 30836 4510 4510
intro 31129
intro 31130
mp 30838 4510 31131
intro 31132
dne 31133
mp 30836 31128 31134
intro 31135
intro 31023
intro 31137
mp 30838 4510 31138
intro 31139
dne 31140
mp 30821 31136 31141
intro 31142
mp 30839 31143 4510
mp 30933 4510 31144
intro 31145
gen 31146
mp 30841 4510 31147
intro 31148
dne 31149
mp 30892 4510 31150
intro 31151
gen 31152
mp 30844 30851 31153
intro 31154
dne 31155
intro 31156
mp 886 4510 4510
intro 31158
intro 31159
mp 888 4510 31160
intro 31161
dne 31162
mp 886 31157 31163
intro 31164
mp 888 4510 22764
intro 31166
dne 31167
mp 834 31165 31168
intro 31169
mp 889 4510 4510
intro 31171
intro 31172
mp 891 4510 31173
intro 31174
dne 31175
mp 889 31170 31176
intro 31177
mp 891 4510 12999
intro 31179
dne 31180
mp 246 31178 31181
intro 31182
mp 892 31183 4510
mp 30809 4510 31184
intro 31185
gen 31186
mp 894 4510 31187
intro 31188
dne 31189
mp 30768 4510 31190
intro 31191
gen 31192
mp 897 4510 31193
intro 31194
dne 31195
intro 31196
gen 31197
gen 31198
gen 31199
mp 1040 30727 31200
intro 31201
spec 22824 0 22867
mp 734 31203 4510
mp 246 31204 4510
intro 31205
mp 803 4510 4510
intro 31207
intro 31208
mp 805 4510 31209
intro 31210
dne 31211
mp 803 31206 31212
intro 31213
mp 805 4510 22874
intro 31215
dne 31216
mp 734 31214 31217
intro 31218
mp 806 4510 4510
intro 31220
intro 31221
mp 808 4510 31222
intro 31223
dne 31224
mp 806 31219 31225
intro 31226
mp 808 4510 12999
intro 31228
dne 31229
mp 246 31227 31230
intro 31231
mp 809 31232 4510
mp 13478 4510 31233
intro 31234
gen 31235
mp 811 4510 31236
intro 31237
dne 31238
mp 331 4510 31239
intro 31240
gen 31241
mp 814 4510 31242
intro 31243
dne 31244
intro 31245
gen 31246
gen 31247
mp 818 31202 31248
intro 31249
+ 1549 17
= 31251 265
imp 31252 89
all 31253
imp 31254 89
imp 31255 89
imp 275 31256
imp 31257 89
+ 25203 112
= 31259 292
imp 31260 89
all 31261
imp 31262 89
imp 31263 89
imp 12175 31264
imp 31265 89
+ 25203 5
= 31267 292
imp 31268 89
all 31269
imp 31270 89
imp 31271 89
imp 12235 31272
imp 31273 89
imp 31274 14384
imp 31266 31275
+ 25215 17
= 31277 285
imp 31278 89
all 31279
imp 31280 89
imp 31281 89
imp 12059 31282
imp 31283 89
= 7 12055
imp 31285 89
all 31286
imp 31287 89
+ 25215 5
= 31289 285
imp 31290 89
all 31291
imp 31292 89
imp 31293 89
imp 31288 31294
imp 31295 89
imp 31296 104
imp 31284 31297
all 31298
= 664 461
imp 31300 89
all 31301
imp 31302 89
imp 31303 89
imp 662 31304
imp 31305 89
= 676 461
imp 31307 89
all 31308
imp 31309 89
imp 31310 89
imp 675 31311
imp 31312 89
imp 31313 104
imp 31306 31314
all 31315
all 31316
spec 688 127 4510
spec 31317 356 31318
spec 31299 5 31319
spec 31276 1 31320
imp 12243 31274
+ 25237 5
= 31323 285
imp 31324 89
all 31325
imp 31326 89
imp 31327 89
imp 1596 31328
imp 31329 89
imp 1605 31330
all 31331
= 461 363
imp 31333 89
all 31334
imp 31335 89
imp 31336 89
imp 361 31337
imp 31338 89
= 691 461
imp 31340 89
all 31341
imp 31342 89
imp 31343 89
imp 361 31344
imp 31345 89
imp 31339 31346
all 31347
all 31348
spec 702 127 4510
spec 31349 112 31350
spec 31332 17 31351
spec 31322 5 31352
mp 284 31353 4510
mp 31258 31321 31354
spec 31322 1 31352
mp 715 31356 4510
mp 30132 31355 31357
intro 31358
intro 31359
gen 31360
gen 31361
gen 31362
gen 31363
gen 31364
mp 722 31250 31365
intro 31366
mp 369 4510 30182
intro 31368
dne 31369
mp 361 4510 31370
spec 31253 1 4510
= 30194 1
subst 31373 363 127 24979 30201
mp 692 31372 31374
intro 31375
mp 31255 4510 31376
intro 31377
gen 31378
mp 366 24972 31379
intro 31380
dne 31381
mp 695 31371 31382
intro 31383
intro 31384
gen 31385
gen 31386
gen 31387
gen 31388
mp 703 31367 31389
intro 31390
imp 649 89
all 31392
= 645 30335
= 6807 24214
imp 31395 17281
spec 22074 17 22075
spec 31396 250 31397
+ 19347 127
= 31399 1
+ 18380 112
+ 19347 112
= 31401 31402
imp 1421 14384
imp 121 31404
spec 214 5 4510
spec 31405 1 31406
= 248 394
imp 31408 89
all 31409
imp 31410 89
+ 2083 112
= 31412 292
+ 18380 127
= 31414 292
imp 31415 204
imp 31413 31416
imp 15550 31417
+ 470 127
= 31419 285
+ 19741 265
= 31421 285
imp 31422 204
imp 31420 31423
imp 15653 31424
all 31425
= 7095 1272
imp 31427 89
all 31428
imp 31429 89
+ 997 265
= 31431 461
+ 19581 17
= 31433 461
imp 31434 204
imp 31432 31435
imp 31430 31436
all 31437
all 31438
+ 1273 112
= 31440 762
* 1272 1
+ 31442 17
= 31443 762
imp 31444 204
imp 31441 31445
imp 16460 31446
all 31447
all 31448
all 31449
= 645 333
= 648 333
imp 31452 204
imp 31451 31453
imp 644 31454
all 31455
all 31456
all 31457
all 31458
spec 657 265 4510
spec 31459 127 31460
spec 31450 17 31461
spec 31439 112 31462
spec 31426 1 31463
spec 31418 5 31464
mp 31411 31465 4510
mp 649 31466 4510
mp 646 31467 4510
mp 108 31407 31468
= 31399 292
= 31401 292
imp 31471 1421
imp 31470 31472
imp 16124 31473
+ 470 265
= 31475 285
+ 19741 127
= 31477 285
imp 31478 204
imp 31476 31479
imp 16239 31480
all 31481
+ 997 292
= 31483 461
imp 31484 31435
imp 16357 31485
all 31486
all 31487
spec 31450 112 31461
spec 31488 17 31489
spec 31482 5 31490
spec 31474 1 31491
mp 644 31492 4510
mp 646 31493 4510
mp 649 31494 4510
mp 204 31469 31495
subst 4213 5 1 31496 4521
subst 4525 1 5 31497 4545
refl 30335
law 31499
subst 31403 5 1 31498 31500
= 1 31412
refl 648
law 31503
subst 31502 648 265 4510 31504
subst 21950 648 30335 31501 31505
subst 31400 265 30335 31506 4510
mp 31394 31398 31507
mp 15940 4510 31508
intro 31509
gen 31510
mp 31393 4510 31511
intro 31512
dne 31513
mp 37 4510 31514
intro 31515
gen 31516
mp 667 4510 31517
intro 31518
dne 31519
intro 31520
mp 680 4510 4510
intro 31522
intro 31523
mp 682 4510 31524
intro 31525
dne 31526
mp 680 31521 31527
intro 31528
mp 682 4510 30412
intro 31530
dne 31531
mp 675 31529 31532
intro 31533
mp 683 31534 4510
intro 31535
mp 668 4510 4510
intro 31537
intro 31538
mp 670 4510 31539
intro 31540
dne 31541
mp 668 31536 31542
intro 31543
mp 662 4510 4510
intro 31545
intro 31546
mp 670 4510 31547
intro 31548
dne 31549
mp 662 31544 31550
intro 31551
mp 671 31552 4510
intro 31553
intro 31554
gen 31555
gen 31556
gen 31557
gen 31558
mp 689 31391 31559
intro 31560
s 31399
+ 31562 1
= 31563 31399
imp 31564 89
all 31565
imp 31566 89
spec 181 645 4510
+ 31412 1
= 31569 31399
imp 31570 89
all 31571
imp 31572 89
= 31563 31412
imp 31574 89
all 31575
imp 31576 89
+ 19350 265
s 31578
+ 31579 1
+ 19346 127
= 31580 31581
imp 31582 89
all 31583
imp 31584 89
+ 31581 1
= 31586 5
imp 31587 89
all 31588
imp 31589 89
= 31580 5
imp 31591 89
all 31592
imp 31593 89
imp 31590 31594
imp 31585 31595
* 307 127
+ 31597 292
s 31598
+ 31599 1
= 31600 17
imp 31601 89
all 31602
imp 31603 89
= 31600 5
imp 31605 89
all 31606
imp 31607 89
imp 108 31608
imp 31604 31609
all 31610
s 645
spec 125 31612 4510
spec 31611 648 31613
spec 31596 645 31614
+ 19347 394
+ 31616 1
= 31617 31412
imp 31618 89
all 31619
imp 31620 89
= 31563 31616
imp 31622 89
all 31623
imp 31624 89
+ 19350 469
= 31580 31626
imp 31627 89
all 31628
imp 31629 89
+ 31626 1
= 31631 5
imp 31632 89
all 31633
imp 31634 89
imp 31635 31594
imp 31630 31636
spec 31611 30371 31613
spec 31637 648 31638
+ 19347 249
+ 31640 1
= 31641 31616
imp 31642 89
all 31643
imp 31644 89
= 31563 31640
imp 31646 89
all 31647
imp 31648 89
+ 19350 394
= 31580 31650
imp 31651 89
all 31652
imp 31653 89
+ 31650 1
= 31655 5
imp 31656 89
all 31657
imp 31658 89
imp 31659 31594
imp 31654 31660
+ 250 247
spec 31611 31662 31613
spec 31661 30371 31663
= 31612 31662
= 31562 1
imp 31666 31594
spec 110 31612 4510
spec 31667 31662 31668
= 1 31640
addS 250 112
law 31671
refl 31662
law 31673
subst 31670 31662 31612 31672 31674
mp 31665 31669 31675
mp 31649 31664 31676
+ 19347 1
= 31678 19347
imp 31679 89
all 31680
imp 31681 89
+ 19350 1
= 31683 19350
imp 31684 89
all 31685
imp 31686 89
+ 19350 5
= 31655 31688
imp 31689 89
all 31690
imp 31691 89
imp 15952 31692
imp 31687 31693
+ 31597 1
= 31695 31597
imp 31696 89
all 31697
imp 31698 89
+ 31597 17
+ 31700 1
+ 31597 5
= 31701 31702
imp 31703 89
all 31704
imp 31705 89
imp 108 31706
imp 31699 31707
all 31708
+ 14553 1
= 31710 112
imp 31711 89
all 31712
imp 31713 89
+ 14553 17
+ 31715 1
= 31716 135
imp 31717 89
all 31718
imp 31719 89
imp 108 31720
imp 31714 31721
all 31722
all 31723
spec 144 250 4510
spec 31724 250 31725
spec 31709 247 31726
spec 31694 249 31727
spec 92 250 4510
mp 31682 31728 31729
mp 644 31730 4510
mp 31645 31677 31731
mp 31625 31639 31732
+ 2083 1
= 31734 31412
imp 31735 89
all 31736
imp 31737 89
= 31617 2083
imp 31739 89
all 31740
imp 31741 89
= 31631 19346
imp 31743 89
all 31744
imp 31745 89
+ 19346 1
= 31747 5
imp 31748 89
all 31749
imp 31750 89
imp 31751 31635
imp 31746 31752
+ 31597 307
+ 31754 1
= 31755 17
imp 31756 89
all 31757
imp 31758 89
= 31755 5
imp 31760 89
all 31761
imp 31762 89
imp 108 31763
imp 31759 31764
all 31765
spec 125 30371 4510
spec 31766 647 31767
spec 31753 648 31768
* 394 168
+ 31770 1
= 31771 2083
imp 31772 89
all 31773
imp 31774 89
= 31617 31770
imp 31776 89
all 31777
imp 31778 89
* 469 247
= 31631 31780
imp 31781 89
all 31782
imp 31783 89
+ 31780 1
= 31785 5
imp 31786 89
all 31787
imp 31788 89
imp 31789 31635
imp 31784 31790
spec 31766 30367 31767
spec 31791 647 31792
= 30371 30367
= 31616 1
imp 31795 31635
spec 110 30371 4510
spec 31796 30367 31797
= 1 31770
mulS 249 5
law 31800
refl 30367
law 31802
subst 31799 30367 30371 31801 31803
mp 31794 31798 31804
mp 31779 31793 31805
= 31785 470
imp 31807 89
all 31808
imp 31809 89
imp 14169 31810
imp 22714 31811
= 1855 307
imp 31813 89
all 31814
imp 31815 89
+ 18383 1
= 31817 997
imp 31818 89
all 31819
imp 31820 89
imp 108 31821
imp 31816 31822
all 31823
+ 12712 1
= 31825 148
imp 31826 89
all 31827
imp 31828 89
imp 108 31829
imp 15704 31830
all 31831
all 31832
spec 157 249 4510
spec 31833 249 31834
spec 31824 6 31835
spec 31812 1 31836
mp 4275 31837 4516
mp 186 31838 4510
mp 31775 31806 31839
mp 31742 31769 31840
= 648 648
spec 31736 17 4510
mp 31842 31843 31504
intro 31844
mp 31738 31841 31845
mp 31621 31733 31846
mp 31577 31615 31847
= 648 645
= 31412 1
imp 31850 31590
spec 110 648 4510
spec 31851 645 31852
= 1 31399
refl 645
law 31855
subst 31854 645 265 4510 31856
subst 31850 265 645 31857 4510
mp 31849 31853 31858
mp 31573 31848 31859
mp 31567 31568 31860
intro 31861
mp 186 31862 22921
intro 31863
dne 31864
intro 31865
intro 31866
intro 31867
gen 31868
gen 31869
gen 31870
gen 31871
gen 31872
gen 31873
mp 658 31561 31874
intro 31875
imp 4525 89
spec 209 5 12370
mp 204 31878 30432
spec 29816 1 29817
subst 4525 1 5 4510 4545
mp 104 31880 31881
mp 108 4510 31882
intro 31883
mp 31877 31879 31884
intro 31885
gen 31886
gen 31887
mp 640 31876 31888
intro 31889
mp 633 31890 30442
intro 31891
imp 117 89
= 221 220
* 112 193
= 220 31895
imp 31896 15942
imp 2461 31897
= 31895 221
= 112 5
imp 31899 31900
imp 13037 31901
all 31902
spec 226 5 4510
spec 31903 17 31904
spec 31898 1 31905
imp 29643 1466
spec 206 17 4510
spec 31907 5 31908
mp 31893 31909 4510
mp 1227 31906 31910
* 112 6
= 1 31912
refl 220
law 31914
subst 31913 220 221 4510 31915
mp 31894 31911 31916
subst 4213 5 17 31917 4521
mp 37 4510 31918
intro 31919
= 31895 220
imp 31921 15940
imp 132 31922
* 127 193
= 31924 221
= 127 5
imp 31925 31926
imp 13052 31927
all 31928
spec 226 17 4510
spec 31929 5 31930
spec 31923 1 31931
mp 117 31932 4510
mp 222 31933 4510
mp 37 4510 31934
intro 31935
mp 31893 31920 31936
intro 31937
dne 31938
intro 31939
gen 31940
gen 31941
gen 31942
mp 230 31892 31943
intro 31944
= 29245 0
= 127 128
= 1 4620
refl 17028
law 31949
subst 31948 17028 112 26501 31950
subst 31947 0 1 15116 31951
subst 17368 113 17 4510 31952
intro 31953
= 30373 0
= 20747 0
imp 31956 191
spec 218 64 4510
spec 31957 1 31958
+ 17377 5
= 31960 1
= 1 29652
mulS 1 5
law 31963
refl 29245
law 31965
subst 31962 29245 30373 31964 31966
subst 31961 29245 0 4510 31967
mp 31955 31959 31968
mp 191 31954 31969
intro 31970
+ 31912 29245
+ 31912 0
= 31972 31973
+ 1 29652
= 31975 14842
= 29652 0
imp 31976 31977
+ 1 29657
= 31979 13
= 29657 5
imp 31980 31981
all 31982
spec 46 29245 4510
spec 31983 0 31984
spec 31978 31912 31985
* 127 168
+ 31987 29652
= 31988 1
* 113 6
* 19498 168
= 31991 1
* 17 6
* 112 168
= 31994 1
+ 31987 0
= 1 31996
add0 31912
law 31998
refl 31973
law 32000
subst 31997 31973 31912 31999 32001
= 1 31987
refl 31912
law 32004
subst 32003 31912 31993 4510 32005
subst 31995 31912 31973 32002 32006
* 1 168
= 31991 32008
refl 31990
law 32010
subst 32009 113 17 4510 32011
subst 31992 31993 31973 32007 32012
+ 14780 112
+ 64 32014
+ 1 32015
= 1 31991
* 24214 4599
* 8564 28008
= 32019 1
+ 1 64
+ 32021 32014
+ 28279 1
+ 5 20747
= 32023 32024
spec 22 64 6995
spec 32025 32014 32026
* 1 4599
* 112 4599
+ 32028 32029
* 5 28008
* 127 28008
+ 32031 32032
= 32033 1
+ 32021 32029
+ 28279 32032
= 32036 32023
= 32032 1
+ 112 14780
spec 6808 14780 6809
+ 26356 148
* 127 51
+ 32042 146
= 32043 1
+ 112 148
+ 127 146
= 32046 128
refl 32045
law 32048
subst 32047 148 14780 26871 32049
= 32043 28589
spec 53 112 4510
refl 32041
law 32053
subst 32051 26356 112 32052 32054
subst 32044 32045 32039 32050 32055
* 127 231
+ 32042 6653
= 32057 32058
spec 28357 51 28358
spec 32059 5 32060
subst 32038 32041 32039 32056 32061
subst 32038 32039 32014 32040 32062
refl 32035
law 32064
subst 32037 32029 32014 32063 32065
+ 1 32032
= 32033 32067
= 32031 1
+ 52 64
+ 17248 17377
+ 1 17377
= 32071 32072
refl 32070
law 32074
subst 32073 52 1 17251 32075
spec 25673 5 25674
subst 32069 32070 32021 32076 32077
refl 32030
law 32079
subst 32068 32028 32021 32078 32080
subst 32034 32035 32022 32066 32081
* 8564 1
+ 59 6653
= 32083 32084
spec 79 112 25684
spec 32085 4599 32086
subst 32020 32030 32022 32082 32087
subst 32020 32022 32016 32027 32088
* 24214 6
* 8564 168
= 32091 32083
refl 32090
law 32093
subst 32092 6 4599 28041 32094
spec 6808 1 6809
subst 32009 113 24214 32096 32011
subst 31992 32090 32018 32095 32097
subst 31992 32018 32016 32089 32098
subst 32017 31990 32016 32099 32011
+ 32014 32021
+ 13979 127
+ 32102 28279
= 32103 1
+ 64 112
+ 1 32105
+ 14780 32106
+ 17377 127
+ 5 32108
+ 13979 32109
= 32110 1
+ 14780 32105
+ 1 32112
+ 13979 32108
+ 5 32114
= 32115 8
+ 13979 20747
+ 17377 27470
= 32117 32118
spec 28481 64 28482
spec 32119 112 32120
refl 32113
law 32122
subst 32116 32112 32015 32121 32123
spec 28481 1 28482
spec 27472 32105 32125
subst 32111 32113 32016 32124 32126
+ 112 32021
+ 14780 32128
+ 127 28279
+ 13979 32130
= 32131 27470
= 32130 1
+ 112 64
+ 1 32134
+ 127 17377
+ 5 32136
= 32137 8
spec 6808 64 6809
refl 32135
law 32140
subst 32138 32134 32105 32139 32141
spec 25983 64 25984
subst 32133 32135 32106 32142 32143
refl 32129
law 32145
subst 32132 32128 32106 32144 32146
+ 32102 1
+ 13979 128
= 32148 32149
+ 2781 5
+ 32151 1
= 32152 28477
all 32153
spec 23 14780 4510
spec 32154 112 32155
spec 32150 32021 32156
subst 32104 32129 32107 32147 32157
subst 32104 32107 32016 32127 32158
+ 32014 29245
+ 32102 29652
= 32161 32148
= 29652 1
= 29652 59
subst 32164 6 4599 28041 31966
subst 32163 32028 32021 32078 32165
refl 32160
law 32167
subst 32162 29245 32021 32166 32168
= 31988 31975
= 31987 1
= 31987 6653
subst 32172 6 4599 28041 32005
subst 32171 32029 32014 32063 32173
refl 31972
law 32175
subst 32170 31912 32014 32174 32176
subst 31989 32160 32101 32169 32177
subst 31989 32101 32016 32159 32178
subst 31989 32016 31990 32100 32179
subst 31989 31990 31973 32013 32180
mp 31974 31986 32181
mp 31946 31971 32182
mp 15940 4510 32183
intro 32184
gen 32185
mp 116 4510 32186
intro 32187
dne 32188
intro 32189
intro 32190
gen 32191
gen 32192
gen 32193
mp 227 31945 32194
intro 32195
+ 5 193
= 32197 0
= 193 0
imp 32198 32199
imp 217 32200
all 32201
= 14842 0
imp 32203 1261
ind 217
mp 32204 32205 30089
= 9 0
nz 8
law 32208
= 582 1
+ 17 6
= 1 32211
addS 5 1
law 32213
refl 32197
law 32215
subst 32212 32197 9 32214 32216
subst 32210 32197 0 4510 32217
mp 32207 32209 32218
intro 32219
dne 32220
intro 32221
intro 32222
gen 32223
mp 32202 32206 32224
gen 32225
mp 219 32196 32226
intro 32227
spec 14387 1 14388
mp 108 32229 4510
mp 187 32230 4510
mp 186 30092 32231
mp 204 32232 4510
mp 14883 14884 32233
intro 32234
dne 32235
intro 32236
intro 32237
gen 32238
gen 32239
mp 215 32228 32240
intro 32241
spec 2454 1 4510
= 16042 1
= 1 133
refl 135
law 32246
subst 32245 135 17 4510 32247
subst 15963 17 135 32248 15965
= 16042 128
+ 51 24214
+ 112 193
+ 127 6
= 1 32253
= 32253 1
+ 112 231
+ 127 4599
= 32257 1
+ 51 113
+ 51 19498
= 32260 231
refl 32259
law 32262
subst 32261 113 24214 32096 32263
+ 127 231
+ 51 128
= 32265 32266
spec 25974 51 25975
spec 32267 1 32268
subst 32258 32259 32251 32264 32269
= 32253 128
refl 32252
law 32272
subst 32271 193 231 28069 32273
subst 32255 32256 32251 32270 32274
subst 32254 32252 32251 32275 32273
+ 26311 1
+ 4566 5
= 32278 1
+ 4566 1
= 32280 32266
spec 19096 112 19097
spec 32281 1 32282
subst 32279 32259 32251 32264 32283
= 16042 13
refl 248
law 32286
subst 32285 247 26311 26511 32287
subst 32244 32277 32251 32284 32288
subst 32244 32251 32252 32276 32289
subst 32250 193 5 28799 32290
subst 32244 135 17 32249 32291
mp 2419 32243 32292
intro 32293
mp 2456 4510 32294
intro 32295
gen 32296
mp 196 15129 32297
intro 32298
dne 32299
mp 2422 4510 32300
intro 32301
= 112 113
= 1 17028
refl 17020
law 32305
subst 32304 17020 17 28427 32306
subst 32303 0 1 15116 32307
subst 4209 25 5 4510 32308
mp 37 4510 32309
intro 32310
dne 32311
mp 2422 4510 32312
intro 32313
mp 192 32302 32314
intro 32315
dne 32316
mp 2422 4510 32317
intro 32318
gen 32319
mp 107 4510 32320
intro 32321
dne 32322
intro 32323
intro 32324
gen 32325
gen 32326
mp 211 32242 32327
intro 32328
imp 2045 15854
all 32330
imp 206 32331
all 32332
imp 97 89
imp 32334 15047
all 32335
ind 206
mp 97 4510 15080
intro 32338
dne 32339
intro 32340
gen 32341
mp 32336 32337 32342
spec 175 1 4510
spec 174 17 32344
spec 31907 1 4510
= 432 6
imp 32347 89
all 32348
imp 32349 89
imp 1638 32350
spec 175 17 4510
spec 32351 1 32352
mp 121 32353 4510
subst 12301 193 5 28799 32354
mp 2422 4510 32355
intro 32356
mp 1429 32346 32357
mp 1421 32345 32358
subst 29639 193 5 28799 32359
mp 14935 4510 32360
intro 32361
gen 32362
mp 196 15129 32363
intro 32364
dne 32365
mp 15854 4510 32366
intro 32367
spec 97 6 4510
subst 15901 0 1 15116 32369
mp 15854 4510 32370
intro 32371
mp 192 32368 32372
intro 32373
dne 32374
intro 32375
gen 32376
intro 32377
gen 32378
mp 32333 32343 32379
mp 207 32329 32380
intro 32381
imp 32199 89
= 6 193
imp 32384 89
all 32385
imp 32386 89
imp 32383 32387
imp 198 32388
all 32389
imp 1261 89
= 0 193
imp 32392 89
all 32393
imp 32394 89
imp 32391 32395
ind 198
mp 1261 4510 15083
intro 32398
dne 32399
intro 32400
mp 32396 32397 32401
= 193 193
spec 32385 1 4510
refl 193
law 32405
mp 32403 32404 32406
intro 32407
intro 32408
intro 32409
gen 32410
mp 32390 32402 32411
mp 199 32382 32412
intro 32413
spec 110 1 4510
spec 109 5 32415
subst 4213 5 1 4510 4521
mp 4525 32416 32417
mp 204 30093 32418
mp 14883 14884 32419
intro 32420
intro 32421
gen 32422
gen 32423
mp 190 32414 32424
intro 32425
nz 1
law 32427
= 32197 17018
+ 1 6
= 32430 14842
= 6 0
imp 32431 32432
+ 1 168
= 32434 13
= 168 5
imp 32435 32436
all 32437
spec 46 193 4510
spec 32438 0 32439
spec 32433 5 32440
= 32211 1
= 1 17020
refl 17018
law 32444
subst 32443 17018 5 17243 32445
subst 28007 5 17018 32446 4510
+ 17 4599
= 32448 1
+ 17 231
= 32450 28017
spec 25819 51 25820
spec 32451 1 32452
subst 32449 19094 28004 28015 32453
= 32211 25
subst 32455 193 231 28069 32216
subst 32442 26965 28004 32454 32456
subst 32442 28004 7 28046 32457
subst 32442 7 17018 32447 32458
mp 32429 32441 32459
mp 32199 32428 32460
mp 89 4510 32461
intro 32462
gen 32463
mp 179 4510 32464
intro 32465
dne 32466
intro 32467
gen 32468
mp 182 32426 32469
intro 32470
spec 29926 1 4510
+ 247 5
= 32473 193
= 1 135
refl 25
law 32476
subst 32475 25 5 4510 32477
subst 4213 5 25 32478 4521
= 32473 1
+ 51 42
s 25
= 1 12184
= 12184 1
+ 42 51
+ 8359 51
= 32486 1
+ 1 28008
spec 26966 17 26968
+ 1 28026
+ 5 26494
= 32491 8
refl 32490
law 32493
subst 32492 28026 28008 28422 32494
+ 8359 1
= 32496 25817
spec 22 17 6995
spec 32497 51 32498
subst 32487 32490 32488 32495 32499
subst 32487 32488 32481 32489 32500
s 42
= 1 32486
+ 42 0
s 32504
+ 8359 0
s 32506
= 32507 193
add0 42
law 32509
refl 32505
law 32511
subst 32508 32504 42 32510 32512
addS 42 0
law 32514
subst 32487 32505 32502 32513 32515
refl 32485
law 32517
subst 32503 32485 32502 32516 32518
= 12184 193
spec 24215 1 24216
refl 32482
law 32522
subst 32520 25 42 32521 32523
subst 32484 32502 32485 32519 32524
subst 32484 32485 32481 32501 32525
subst 32483 32482 32481 32526 32523
+ 26311 5
= 32528 1
+ 51 135
= 32530 231
refl 28017
law 32532
subst 32531 25 42 32521 32533
= 32277 32259
spec 19096 17 19097
spec 32535 1 32536
subst 32529 28017 32481 32534 32537
= 32473 13
refl 169
law 32540
subst 32539 168 28008 28437 32541
subst 32480 28016 32481 32538 32542
subst 32480 32481 32482 32527 32543
subst 32474 25 5 32479 32544
mp 170 32472 32545
intro 32546
mp 29928 4510 32547
intro 32548
gen 32549
mp 107 4510 32550
intro 32551
dne 32552
intro 32553
gen 32554
gen 32555
mp 176 32471 32556
intro 32557
spec 130 1 4510
+ 113 5
= 32560 18
= 19499 113
= 19498 112
imp 32562 32563
= 23914 8
= 23913 5
imp 32565 32566
all 32567
spec 40 113 4510
spec 32568 17 32569
spec 32564 5 32570
+ 19498 17
= 32572 1
+ 1 8359
+ 133 5
= 1 32575
= 32575 1
+ 17 127
+ 32578 5
= 32579 1
+ 5 24214
spec 32 112 25835
+ 17 19498
= 32583 25
refl 25817
law 32585
subst 32584 113 24214 32096 32586
+ 32578 1
+ 17 128
= 32588 32589
spec 25520 112 25521
spec 32590 1 32591
subst 32580 25817 32581 32587 32592
subst 32580 32581 32574 32582 32593
= 32575 13
spec 6808 5 6809
refl 159
law 32597
subst 32595 135 8359 32596 32598
subst 32577 32496 32574 32594 32599
subst 32576 159 32574 32600 32598
+ 24214 5
+ 8564 17
= 32603 1
+ 1 135
+ 5 133
= 32606 8
refl 32605
law 32608
subst 32607 135 8359 32596 32609
+ 8564 1
= 32611 25982
spec 22 112 6995
spec 32612 5 32613
subst 32604 32605 32574 32610 32614
= 32572 42
refl 32560
law 32617
subst 32616 113 24214 32096 32618
subst 32573 32602 32574 32615 32619
subst 32573 32574 159 32601 32620
subst 32573 159 18 4510 32621
mp 32561 32571 32622
mp 114 32559 32623
intro 32624
mp 132 4510 32625
intro 32626
gen 32627
mp 162 4510 32628
intro 32629
dne 32630
intro 32631
gen 32632
gen 32633
gen 32634
mp 167 32558 32635
intro 32636
+ 20487 1
= 32638 146
imp 32639 89
all 32640
imp 32641 89
+ 20489 1
= 32643 20487
imp 32644 89
all 32645
imp 32646 89
+ 14780 6653
+ 20487 32648
= 32649 146
spec 32645 32648 4510
+ 13979 64
+ 20489 32652
= 32653 7023
= 1 6298
refl 1554
law 32656
subst 32655 1554 127 4510 32657
subst 6321 127 1554 32658 6323
* 6298 5
+ 13979 32660
+ 20489 32661
* 6298 1
= 32662 32663
= 1 19498
refl 113
law 32666
subst 32665 113 17 4510 32667
subst 15963 17 113 32668 15965
= 32662 1
+ 14780 2781
+ 4582 32671
+ 64 32672
* 1554 113
* 6298 19498
= 1 32675
= 32675 1
* 8979 24214
+ 17 292
* 32679 8564
= 32680 1
+ 64 14780
+ 4582 2781
+ 32682 32683
+ 17377 13979
+ 13710 13895
+ 32685 32686
= 32687 1
+ 14780 32683
+ 64 32689
+ 13979 32686
+ 17377 32691
= 32692 20747
+ 13979 25492
+ 13710 27470
= 32694 32695
spec 28481 4582 28482
spec 32696 2781 32697
refl 32690
law 32699
subst 32693 32689 32672 32698 32700
+ 32685 1
= 32702 32118
spec 21649 14780 21650
spec 32703 32683 32704
subst 32688 32690 32673 32701 32705
* 5 24214
* 265 24214
+ 32707 32708
* 17 8564
* 292 8564
+ 32710 32711
= 32712 1
+ 32682 32708
+ 32685 32711
= 32715 32702
= 32711 1
+ 4581 20487
+ 18098 20489
= 32719 1
+ 4582 20487
+ 13710 20489
= 32722 25492
refl 32721
law 32724
subst 32723 20487 2781 20492 32725
+ 1 20489
= 32719 32727
refl 32718
law 32729
subst 32728 4581 4582 20537 32730
subst 32720 32721 32683 32726 32731
* 292 8
+ 18098 17360
= 32733 32734
spec 20611 1 20612
spec 32735 112 32736
subst 32717 32718 32683 32732 32737
refl 32714
law 32739
subst 32716 32708 32683 32738 32740
+ 1 32711
= 32712 32742
= 32710 1
+ 59 14780
+ 69 13979
= 32746 28301
refl 32745
law 32748
subst 32747 59 64 20759 32749
spec 72 112 21177
subst 32744 32745 32682 32750 32751
refl 32709
law 32753
subst 32743 32707 32682 32752 32754
subst 32713 32714 32684 32741 32755
* 32679 1
+ 70 17360
= 32757 32758
spec 20793 265 20794
spec 32759 24214 32760
subst 32681 32709 32684 32756 32761
subst 32681 32684 32673 32706 32762
* 8979 113
* 32679 19498
= 32765 32757
refl 32764
law 32767
subst 32766 113 24214 32096 32768
* 1 19498
= 32675 32770
spec 6441 5 6442
refl 32674
law 32773
subst 32771 1554 8979 32772 32774
subst 32677 32764 32678 32769 32775
subst 32677 32678 32673 32763 32776
subst 32676 32674 32673 32777 32774
+ 4582 14780
+ 64 32779
+ 2781 32780
+ 13710 13979
+ 17377 32782
+ 13895 32783
= 32784 1
+ 2781 32779
+ 64 32786
+ 13895 32782
+ 17377 32788
= 32789 20747
= 32788 1
+ 2781 14780
+ 4582 32792
+ 13895 13979
+ 13710 32794
= 32795 25492
+ 13895 1
+ 1 13895
= 32797 32798
spec 15 2781 4510
spec 32799 14780 32800
refl 32793
law 32802
subst 32796 32792 32671 32801 32803
+ 13895 25492
+ 13710 32797
= 32805 32806
+ 13929 8
+ 13929 1
+ 5 32809
= 32808 32810
all 32811
spec 34 2781 4510
spec 32812 4582 32813
spec 32807 14780 32814
subst 32791 32793 32672 32804 32815
refl 32787
law 32817
subst 32790 32786 32672 32816 32818
+ 13895 20747
+ 17377 32797
= 32820 32821
spec 32812 64 32813
spec 32822 32779 32823
subst 32785 32787 32673 32819 32824
* 1554 1
+ 14780 32826
+ 2781 32827
+ 13895 32661
= 32829 32797
= 32661 1
+ 64 4582
+ 14780 32832
+ 17377 13710
+ 13979 32834
= 32835 1
+ 14780 4582
+ 64 32837
+ 13979 13710
+ 17377 32839
= 32840 20747
spec 28302 4582 28303
refl 32838
law 32843
subst 32841 32837 32779 32842 32844
spec 32119 4582 32120
subst 32836 32838 32780 32845 32846
= 32661 27470
= 32660 1
* 8979 1
* 32679 5
= 32851 1
+ 59 4581
+ 69 18098
= 32854 1
+ 64 4581
+ 17377 18098
= 32857 20747
refl 32856
law 32859
subst 32858 4581 4582 20537 32860
= 32854 21189
refl 32853
law 32863
subst 32862 59 64 20759 32864
subst 32855 32856 32832 32861 32865
spec 32759 1 32760
subst 32852 32853 32832 32866 32867
= 32660 64
refl 32826
law 32870
subst 32869 1554 8979 32772 32871
subst 32849 32850 32832 32868 32872
refl 32827
law 32874
subst 32848 32826 32832 32873 32875
subst 32831 32833 32780 32847 32876
refl 32828
law 32878
subst 32830 32827 32780 32877 32879
+ 1 32661
= 32662 32881
+ 20487 32827
refl 32883
law 32884
subst 32882 20487 2781 20492 32885
subst 32670 32828 32781 32880 32886
subst 32670 32781 32673 32825 32887
subst 32670 32673 32674 32778 32888
subst 32664 113 17 32669 32889
subst 32654 1554 127 32659 32890
mp 32650 32651 32891
intro 32892
mp 32647 4510 32893
intro 32894
gen 32895
mp 116 4510 32896
intro 32897
dne 32898
mp 32642 4510 32899
intro 32900
gen 32901
mp 131 4510 32902
intro 32903
dne 32904
intro 32905
intro 32906
gen 32907
gen 32908
gen 32909
gen 32910
mp 158 32637 32911
intro 32912
+ 1800 1
= 32914 133
imp 32915 89
all 32916
imp 32917 89
+ 15552 1
= 32919 1800
imp 32920 89
all 32921
imp 32922 89
+ 1800 8
= 32924 133
spec 32921 8 4510
+ 15552 18
= 32927 24214
+ 6298 1
= 32927 32929
= 32927 1
+ 112 265
+ 5 32932
+ 1 32933
+ 1554 113
+ 6298 19498
= 1 32936
= 32936 1
+ 8979 24214
+ 32679 8564
= 32940 1
+ 1 32932
+ 5 32942
spec 32 32932 25835
+ 265 24214
+ 5 32945
+ 292 8564
+ 17 32947
= 32948 25
= 32947 1
+ 1 1800
+ 5 15552
= 32952 8
spec 6441 112 6442
refl 32951
law 32955
subst 32953 1800 32932 32954 32956
spec 7048 112 7049
subst 32950 32951 32942 32957 32958
refl 32946
law 32960
subst 32949 32945 32942 32959 32961
+ 32679 1
+ 17 1862
= 32963 32964
spec 25520 265 25521
spec 32965 24214 32966
subst 32941 32946 32943 32962 32967
subst 32941 32943 32934 32944 32968
+ 8979 113
+ 32679 19498
= 32971 32963
refl 32970
law 32973
subst 32972 113 24214 32096 32974
+ 1 19498
= 32936 32976
refl 32935
law 32978
subst 32977 1554 8979 32772 32979
subst 32938 32970 32939 32975 32980
subst 32938 32939 32934 32969 32981
subst 32937 32935 32934 32982 32979
+ 32932 13
+ 127 292
+ 32985 25569
= 32986 1
+ 1 8979
+ 112 32988
+ 5 32679
+ 127 32990
= 32991 1
+ 112 8979
+ 1 32993
+ 127 32679
+ 5 32995
= 32996 8
+ 127 25
= 32998 32589
spec 25974 5 25975
spec 32999 265 33000
refl 32994
law 33002
subst 32997 32993 32933 33001 33003
spec 25983 8979 25984
subst 32992 32994 32934 33004 33005
+ 265 13
+ 112 33007
+ 292 25569
+ 127 33009
= 33010 128
= 33009 1
+ 1 1554
+ 5 6298
= 33014 8
refl 33013
law 33016
subst 33015 1554 8979 32772 33017
spec 7048 5 7049
subst 33012 33013 32988 33018 33019
refl 33008
law 33021
subst 33011 33007 32988 33020 33022
+ 32985 1
+ 127 1862
= 33024 33025
+ 1554 1
= 33027 25971
all 33028
spec 23 112 4510
spec 33029 265 33030
spec 33026 13 33031
subst 32987 33008 32989 33023 33032
subst 32987 32989 32934 33006 33033
+ 32932 8
+ 32985 18
= 33036 33024
refl 33035
law 33038
subst 33037 8 13 25777 33039
+ 1 18
= 32927 33041
refl 32924
law 33043
subst 33042 1800 32932 32954 33044
subst 32931 33035 32984 33040 33045
subst 32931 32984 32934 33034 33046
subst 32931 32934 32935 32983 33047
subst 32930 113 17 32669 33048
subst 32928 1554 127 32659 33049
mp 32925 32926 33050
intro 33051
mp 32923 4510 33052
intro 33053
gen 33054
mp 116 4510 33055
intro 33056
dne 33057
mp 32918 4510 33058
intro 33059
gen 33060
mp 131 4510 33061
intro 33062
dne 33063
intro 33064
intro 33065
gen 33066
gen 33067
gen 33068
gen 33069
mp 145 32913 33070
intro 33071
= 19500 17
spec 29839 8 4510
+ 265 18
= 33075 1
= 33075 13
= 1 23913
subst 33078 19498 112 4510 24042
subst 15452 112 19498 33079 15454
+ 1 8564
+ 23913 5
= 1 33082
= 33082 1
+ 24211 5
= 33085 1
+ 5 6807
spec 32 127 25835
+ 17 1554
= 33089 25
spec 4614 1 4615
refl 25982
law 33092
subst 33090 128 6807 33091 33093
+ 24211 1
+ 17 4612
= 33095 33096
spec 25520 127 25521
spec 33097 1 33098
subst 33086 25982 33087 33094 33099
subst 33086 33087 33081 33088 33100
= 33082 13
spec 4614 5 4615
refl 19499
law 33104
subst 33102 19498 8564 33103 33105
subst 33084 32611 33081 33101 33106
subst 33083 19499 33081 33107 33105
+ 127 13
+ 265 25569
= 33110 1
+ 5 23913
= 33112 8
refl 32976
law 33114
subst 33113 19498 8564 33103 33115
all 7048
spec 34 127 4510
spec 33117 1 33118
spec 25973 5 33119
subst 33111 32976 33081 33116 33120
= 33075 4612
refl 19500
law 33123
subst 33122 8 13 25777 33124
subst 33076 33109 33081 33121 33125
subst 33076 33081 19499 33108 33126
subst 33077 19498 112 33080 33127
subst 33076 113 17 32669 33128
mp 33073 33074 33129
intro 33130
mp 29841 4510 33131
intro 33132
gen 33133
mp 116 4510 33134
intro 33135
dne 33136
mp 13037 4510 33137
intro 33138
gen 33139
mp 116 4510 33140
intro 33141
dne 33142
intro 33143
intro 33144
gen 33145
gen 33146
gen 33147
mp 126 33072 33148
intro 33149
spec 106 0 4510
= 17020 1
subst 33152 5 1 4510 17243
mp 30467 33151 33153
intro 33154
intro 33155
gen 33156
gen 33157
mp 111 33150 33158
intro 33159
= 14860 193
spec 100 51 4510
= 1 6
subst 33163 193 231 28069 32406
subst 28055 231 193 33164 28053
mp 33161 33162 33165
intro 33166
gen 33167
mp 103 33160 33168
intro 33169
spec 95 1 4510
spec 3 1 4510
mp 3 33171 33172
intro 33173
gen 33174
mp 98 33170 33175
intro 33176
= 14842 1
spec 90 0 4510
mp 33178 33179 28059
intro 33180
gen 33181
mp 93 33177 33182
intro 33183
* 69 193
* 17 221
= 33185 33186
imp 84 33187
all 33188
* 5 4563
= 1327 33190
ind 84
* 69 0
= 33193 1
* 17 0
= 33195 70
= 1 527
mul0 1
law 33198
refl 4563
law 33200
subst 33197 4563 0 33199 33201
refl 527
law 33203
subst 33196 0 4563 33202 33204
= 1 33195
mul0 5
law 33207
subst 33206 527 0 33208 33204
subst 15074 527 33190 33205 33209
mul0 59
law 33211
subst 33194 0 33190 33210 33212
mp 33191 33192 33213
* 1451 6
= 33215 1
+ 82 69
+ 13524 1451
= 33218 1
+ 83 69
+ 28722 1451
= 33221 1
+ 59 5
* 17 33223
+ 69 17
* 112 33225
= 33226 1395
= 1 31993
mulS 5 1
law 33229
refl 221
law 33231
subst 33228 221 33223 33230 33232
refl 33224
law 33234
subst 33227 33223 221 33233 33235
= 1 33226
+ 69 1
* 112 33238
+ 28722 1395
= 33239 33240
spec 26369 59 26370
spec 33241 5 33242
subst 33237 33224 33220 33243 33235
subst 33222 33224 33186 33236 33244
= 33218 27814
refl 33217
law 33247
subst 33246 82 83 4510 33248
subst 33219 33220 33186 33245 33249
mulS 69 1
law 33251
subst 33216 33217 33186 33250 33252
intro 33253
gen 33254
mp 33189 33214 33255
gen 33256
gen 33257
mp 87 33184 33258
intro 33259
* 6311 5
= 33261 1
* 1 18
* 5 6311
= 33264 1
+ 13771 64
+ 14780 17377
= 33267 1
+ 70 64
+ 148 17377
+ 148 1
= 33270 33271
spec 66 1 4510
spec 65 5 33273
refl 33269
law 33275
subst 33272 64 59 33274 33276
= 33267 32072
spec 65 17 33273
refl 33266
law 33280
subst 33278 13771 70 33279 33281
subst 33268 33269 77 33277 33282
* 5 113
+ 14780 59
= 33284 33285
spec 73 17 25659
spec 33286 5 33287
subst 33265 33266 77 33283 33288
* 6311 1
* 1 6311
= 33290 33291
spec 66 18 4510
spec 33292 1 33293
subst 33262 33263 77 33289 33294
gen 33295
gen 33296
gen 33297
mp 81 33260 33298
intro 33299
* 17 32197
+ 69 220
= 33301 33302
imp 72 33303
all 33304
* 5 14842
+ 59 527
= 33306 33307
ind 72
* 17 17018
= 33310 1
= 69 1
+ 59 0
+ 69 0
= 33314 33238
refl 33313
law 33316
subst 33315 0 527 33209 33317
= 1 33314
add0 59
law 33320
subst 33319 33313 59 33321 33317
subst 33312 33313 33307 33318 33322
= 33310 70
refl 33306
law 33325
subst 33324 14842 1 28059 33326
subst 33311 59 33307 33323 33327
mp 33308 33309 33328
* 112 32211
= 33330 1
* 17 9
* 112 582
= 33333 1
+ 68 17
* 112 18
+ 33336 112
= 33337 1
+ 71 17
+ 1451 148
+ 33340 112
= 33341 1
+ 70 17
+ 69 33343
+ 148 112
+ 1451 33345
+ 1451 1
= 33346 33347
mulS 17 1
law 33349
subst 31913 220 33343 33350 31915
refl 33344
law 33352
subst 33348 33343 220 33351 33353
+ 33340 1
+ 1451 33271
= 33355 33356
+ 4572 5
+ 33358 1
+ 4572 8
= 33359 33360
all 33361
spec 23 69 4510
spec 33362 70 33363
spec 33357 17 33364
subst 33342 33344 33302 33354 33365
= 33337 24214
refl 33335
law 33368
subst 33367 68 71 4510 33369
subst 33338 33339 33302 33366 33370
mulS 17 8
law 33372
subst 33334 33335 33302 33371 33373
= 33330 1395
refl 33301
law 33376
subst 33375 32197 9 32214 33377
subst 33331 33332 33302 33374 33378
intro 33379
gen 33380
mp 33305 33329 33381
gen 33382
gen 33383
mp 75 33300 33384
intro 33385
= 221 30119
imp 65 33387
all 33388
= 4563 48
ind 65
= 527 1
* 0 5
= 1 33393
spec 49 1 4510
refl 48
law 33396
subst 33394 48 0 33395 33397
subst 33392 0 48 33398 33199
mp 33390 33391 33399
= 31993 1
= 33225 1
+ 64 5
= 1 23601
spec 62 1 4510
spec 61 5 33405
refl 30119
law 33407
subst 33404 30119 33403 33406 33408
= 33225 42
refl 33223
law 33411
subst 33410 59 64 4510 33412
subst 33402 33403 30119 33409 33413
subst 33401 33223 30119 33414 33230
intro 33415
gen 33416
mp 33389 33400 33417
gen 33418
mp 67 33386 33419
intro 33420
* 6 193
+ 221 193
= 33422 33423
imp 61 33424
all 33425
+ 4563 0
= 30259 33427
ind 61
= 30263 1
+ 527 0
= 1 33431
add0 4563
law 33433
refl 33427
law 33435
subst 33432 33427 4563 33434 33436
subst 15074 4563 33427 33437 33202
subst 33430 0 33427 33438 30267
mp 33428 33429 33439
* 168 6
= 33441 1
+ 371 168
= 33443 1
+ 60 6
+ 69 5
+ 33446 168
= 33447 1
+ 60 5
s 33449
+ 33446 17
s 33451
= 33452 1
+ 33223 1
s 33454
+ 33225 5
s 33456
= 33457 1
+ 33223 193
+ 33225 6
= 33460 32430
refl 33459
law 33462
subst 33461 33223 221 33233 33463
= 1 33460
addS 33223 1
law 33466
subst 33465 33459 33455 33467 33463
subst 33458 33459 33423 33464 33468
= 33452 193
+ 33446 1
+ 33238 5
= 33471 33472
+ 1537 1
+ 33347 5
= 33474 33475
all 33476
spec 29 59 4510
spec 33477 1 33478
spec 33473 5 33479
refl 33450
law 33481
subst 33470 33449 33454 33480 33482
subst 33453 33455 33423 33469 33483
addS 60 5
law 33485
subst 33448 33450 33423 33484 33486
= 33443 32434
subst 33488 58 60 4510 30383
subst 33444 33445 33423 33487 33489
mulS 6 1
law 33491
subst 33442 30381 33423 33490 33492
intro 33493
gen 33494
mp 33426 33440 33495
gen 33496
mp 63 33421 33497
intro 33498
* 51 193
= 33500 193
imp 56 33501
all 33502
= 30608 0
ind 56
mp 33504 33505 30689
* 51 6
= 33507 1
+ 55 51
+ 232 51
= 33510 1
+ 55 0
s 33512
+ 232 0
s 33514
= 33515 1
s 55
= 233 193
refl 33517
law 33519
subst 33518 55 1 4510 33520
= 33515 193
add0 55
law 33523
refl 33513
law 33525
subst 33522 33512 55 33524 33526
subst 33516 33517 193 33521 33527
addS 55 0
law 33529
subst 33511 33513 193 33528 33530
mulS 51 1
law 33532
subst 33508 33509 193 33531 33533
intro 33534
gen 33535
mp 33503 33506 33536
mp 57 33499 33537
intro 33538
= 17248 1
+ 4563 1
+ 527 5
= 33542 1
= 33542 13
refl 33541
law 33545
subst 33544 4563 0 33199 33546
subst 33543 2 1 33172 33547
mulS 1 0
law 33549
subst 33540 33541 1 33548 33550
gen 33551
mp 54 33539 33552
intro 33553
* 0 193
= 33555 0
imp 49 33556
all 33557
* 0 0
= 33559 0
ind 49
mul0 0
law 33562
mp 33560 33561 33563
* 0 6
= 33565 1
+ 48 0
+ 33393 0
= 33568 1
add0 48
law 33570
subst 33569 48 0 4510 33571
mulS 0 1
law 33573
subst 33566 33567 0 33572 33574
intro 33575
gen 33576
mp 33558 33564 33577
mp 50 33554 33578
intro 33579
= 113 25
imp 33581 15940
= 128 8
imp 33583 31926
all 33584
spec 40 17 4510
spec 33585 5 33586
spec 33582 1 33587
= 135 1
= 8359 1
spec 14 5 28052
subst 33590 13 8 33591 4510
subst 33589 42 8 33592 32521
mp 36 33588 33593
intro 33594
gen 33595
gen 33596
gen 33597
mp 47 33580 33598
intro 33599
+ 17 193
= 33601 32197
imp 33602 37
imp 38 33603
all 33604
= 17018 14842
imp 33606 104
ind 38
subst 33152 14842 1 28059 4510
subst 14384 17018 1 33609 32446
intro 33610
mp 33607 33608 33611
= 32482 9
inj 25 8
law 33614
+ 112 6
= 33616 1
subst 33617 32197 9 32214 4510
= 1 33616
addS 17 1
law 33620
refl 33601
law 33622
subst 33619 33601 32482 33621 33623
subst 32484 33601 9 33618 33624
mp 33613 33615 33625
mp 36 4510 33626
intro 33627
intro 33628
gen 33629
mp 33605 33612 33630
gen 33631
gen 33632
mp 41 33600 33633
intro 33634
+ 112 18
= 33636 1
+ 6311 5
= 33638 1
+ 25569 1
+ 6568 1
= 33641 26230
spec 25520 17 25521
spec 33642 1 33643
= 33638 13
spec 24215 5 24216
refl 19
law 33647
subst 33645 18 25569 33646 33648
subst 33639 33640 31 33644 33649
= 1 33638
+ 6311 1
= 33652 26229
spec 19502 5 19503
spec 33653 1 33654
subst 33651 19 20 33655 33648
subst 33637 19 31 33650 33656
gen 33657
gen 33658
gen 33659
mp 35 33635 33660
intro 33661
+ 17 13
+ 135 17
= 1 33664
spec 19502 1 19503
spec 25519 5 33666
refl 26
law 33668
subst 33665 26 33663 33667 33669
= 33636 113
refl 20
law 33672
subst 33671 8 13 25777 33673
subst 33637 33663 26 33670 33674
subst 33639 20 26 33675 33655
gen 33676
gen 33677
gen 33678
mp 30 33662 33679
intro 33680
+ 18 193
+ 17 32197
= 33682 33683
imp 21 33684
all 33685
+ 8 0
+ 5 14842
= 33687 33688
ind 21
+ 18 0
= 33691 1
= 18 25
= 1 17018
refl 14842
law 33695
subst 33694 14842 1 28059 33696
subst 33693 1 14842 33697 16830
add0 8
law 33699
subst 33692 8 33688 33698 33700
mp 33689 33690 33701
+ 6311 6
= 33703 1
s 19
s 33638
= 33706 1
s 20
s 33636
= 33709 1
+ 17 9
+ 112 582
= 33712 113
refl 33711
law 33714
subst 33713 9 32197 32217 33715
= 1 33712
addS 17 8
law 33718
subst 33717 33711 33708 33719 33715
subst 33710 33711 33683 33716 33720
= 33706 193
refl 33705
law 33723
subst 33722 19 20 4510 33724
subst 33707 33708 33683 33721 33725
addS 18 1
law 33727
subst 33704 33705 33683 33726 33728
intro 33729
gen 33730
mp 33686 33702 33731
gen 33732
gen 33733
mp 24 33681 33734
intro 33735
= 32197 27999
imp 14 33737
all 33738
= 14842 2
ind 14
= 1 22955
refl 2
law 33743
subst 33742 2 1 33172 33744
subst 30467 1 2 33745 28059
mp 33740 33741 33746
s 13
= 1 28002
spec 11 1 4510
spec 10 5 33750
subst 33749 27999 33748 33751 28071
= 582 193
refl 9
law 33754
subst 33753 8 13 4510 33755
subst 32210 33748 27999 33752 33756
subst 32442 9 27999 33757 32214
intro 33758
gen 33759
mp 33739 33747 33760
gen 33761
mp 16 33736 33762
intro 33763
+ 6 193
s 32197
= 33765 33766
imp 10 33767
all 33768
+ 193 0
= 33770 28056
ind 10
+ 6 0
= 33773 1
subst 32384 1 14842 33697 32406
add0 193
law 33776
subst 33774 193 28056 33775 33777
mp 33771 33772 33778
+ 168 6
= 33780 1
s 7
s 28005
= 33783 1
s 9
s 582
= 33786 193
refl 33785
law 33788
subst 33787 9 32197 32217 33789
= 33783 193
refl 33782
law 33792
subst 33791 7 9 4510 33793
subst 33784 33785 33766 33790 33794
addS 6 1
law 33796
subst 33781 33782 33766 33795 33797
intro 33798
gen 33799
mp 33769 33779 33800
gen 33801
mp 12 33764 33802
intro 33803
+ 0 193
= 33805 193
imp 3 33806
all 33807
= 4553 0
ind 3
mp 33809 33810 4555
+ 0 6
= 33812 1
s 2
s 22955
= 33815 193
refl 33814
law 33817
subst 33816 2 1 4510 33818
addS 0 1
law 33820
subst 33813 33814 193 33819 33821
intro 33822
gen 33823
mp 33808 33811 33824
mp 4 33804 33825"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 5 result12 bodyOk)))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((((∀ n14 : Nat, (((n7 + n14) = n2) → False)) → False) → ((n7 + n10) = n2)) → ((((∀ n14 : Nat, (((n2 + n14) = n7) → False)) → False) → (n10 = 0)) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n7) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n7) → False)) → False) → (n12 = 0)) → ((((∀ n14 : Nat, (((n7 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n7 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n7) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n7) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n7) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n12) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * 0)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 = ((n11 * n12) * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = 0)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n7)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n21 : Nat, ((((Nat.succ n4) + n21) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n14) * n1))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n19) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * n6)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = ((n18 * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n8)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n21 : Nat, ((((Nat.succ n4) + n21) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ n14) * n3))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n19) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * n6)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = ((n18 * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n21 : Nat, ((((Nat.succ n4) + n21) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n14) * n1))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n19) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * (Nat.succ n6))) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * (Nat.succ n6)))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = ((n18 * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n10)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n21 : Nat, ((((Nat.succ n4) + n21) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ n14) * n3))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n19) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * (Nat.succ n6))) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * (Nat.succ n6)))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = ((n18 * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 + n8) = ((n10 + n7) + (((Nat.succ n4) * n5) * n11)))))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ n4)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((((((∀ n19 : Nat, (((n12 + n19) = (Nat.succ n4)) → False)) → False) → ((n12 + n15) = (Nat.succ n4))) → ((((∀ n19 : Nat, ((((Nat.succ n4) + n19) = n12) → False)) → False) → (n15 = 0)) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n12) * n1))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ n4)) + n19) = n12) → False)) → False) → (n17 = 0)) → ((((∀ n19 : Nat, (((n12 + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n12 + n19) = (Nat.succ n4)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n4)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n12) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n17) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n6)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n14 = ((n16 * n17) * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ n4)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((((((∀ n19 : Nat, (((n12 + n19) = (Nat.succ n4)) → False)) → False) → ((n12 + n15) = (Nat.succ n4))) → ((((∀ n19 : Nat, ((((Nat.succ n4) + n19) = n12) → False)) → False) → (n15 = 0)) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n12) * n3))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ n4)) + n19) = n12) → False)) → False) → (n17 = 0)) → ((((∀ n19 : Nat, (((n12 + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n12 + n19) = (Nat.succ n4)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n4)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n12) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n17) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n6)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n14 = ((n16 * n17) * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n4) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n12)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n12))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n4) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n7 = (n8 + (((Nat.succ n4) * n5) * n9)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n2)) → (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((∃ n14 : Nat, ((n7 + n14) = n2)) → ((n7 + n10) = n2)) ∧ ((∃ n14 : Nat, ((n2 + n14) = n7)) → (n10 = 0))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n7) * n1))) + n11)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n7)) → (n12 = 0)) ∧ ((∃ n14 : Nat, ((n7 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n7 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n7)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n7) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n7) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n12) = n15))))))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * 0)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * 0))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (n9 = ((n11 * n12) * n13)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (n4 = 0)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n7)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n21 : Nat, (((Nat.succ n4) + n21) = n14)) → (n17 = 0))) ∧ (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n14) * n1))) + n18)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n14)) → (n19 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n19) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * n6)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n6))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (n16 = ((n18 * n19) * n20)))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n8)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n21 : Nat, (((Nat.succ n4) + n21) = n14)) → (n17 = 0))) ∧ (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ n14) * n3))) + n18)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n14)) → (n19 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n19) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * n6)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n6))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (n16 = ((n18 * n19) * n20)))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n21 : Nat, (((Nat.succ n4) + n21) = n14)) → (n17 = 0))) ∧ (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n14) * n1))) + n18)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n14)) → (n19 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n19) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * (Nat.succ n6))) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * (Nat.succ n6)))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (n16 = ((n18 * n19) * n20)))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n10)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n21 : Nat, (((Nat.succ n4) + n21) = n14)) → (n17 = 0))) ∧ (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ n14) * n3))) + n18)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n14)) → (n19 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n19) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * (Nat.succ n6))) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * (Nat.succ n6)))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (n16 = ((n18 * n19) * n20)))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)))))))) → ((n9 + n8) = ((n10 + n7) + (((Nat.succ n4) * n5) * n11)))))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ n4))) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, ((n12 + n19) = (Nat.succ n4))) → ((n12 + n15) = (Nat.succ n4))) ∧ ((∃ n19 : Nat, (((Nat.succ n4) + n19) = n12)) → (n15 = 0))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n12) * n1))) + n16)))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ n4)) + n19) = n12)) → (n17 = 0)) ∧ ((∃ n19 : Nat, ((n12 + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n12 + n19) = (Nat.succ n4)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n4))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n12)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n17) = n20))))))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n6)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n6))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (n14 = ((n16 * n17) * n18)))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n8)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ n4))) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, ((n12 + n19) = (Nat.succ n4))) → ((n12 + n15) = (Nat.succ n4))) ∧ ((∃ n19 : Nat, (((Nat.succ n4) + n19) = n12)) → (n15 = 0))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n12) * n3))) + n16)))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ n4)) + n19) = n12)) → (n17 = 0)) ∧ ((∃ n19 : Nat, ((n12 + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n12 + n19) = (Nat.succ n4)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n4))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n12)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n17) = n20))))))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n6)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n6))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (n14 = ((n16 * n17) * n18)))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n4)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n12)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n12))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n4) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n14)))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → (n7 = (n8 + (((Nat.succ n4) * n5) * n9)))))))))))))))))) :=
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
