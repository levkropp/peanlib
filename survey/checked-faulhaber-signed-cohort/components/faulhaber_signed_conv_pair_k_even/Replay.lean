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
all 467
imp 283 281
imp 280 284
imp 470 8
imp 469 471
imp 472 8
imp 473 8
imp 275 474
imp 475 8
imp 476 8
all 477
imp 478 8
imp 479 409
imp 480 8
imp 481 8
all 482
imp 483 8
imp 484 8
all 485
imp 486 8
imp 487 437
imp 488 8
imp 489 8
imp 65 490
imp 491 8
imp 492 8
all 493
imp 494 8
imp 495 8
all 496
imp 497 8
imp 48 498
all 499
imp 500 8
imp 41 501
imp 502 8
imp 503 8
imp 21 504
imp 505 8
imp 506 8
all 507
imp 508 8
imp 509 8
all 510
imp 511 8
imp 512 8
all 513
imp 514 8
all 515
all 516
all 517
= 181 44
imp 519 8
all 520
imp 521 8
= 44 276
imp 523 8
all 524
imp 525 8
= 143 25
imp 527 8
all 528
imp 529 8
imp 530 284
+ 25 2
= 532 44
imp 533 8
all 534
imp 535 8
v n7
+ 537 22
= 538 209
= 50 66
imp 540 8
all 541
imp 542 8
imp 543 138
all 544
all 545
s 295
* 547 4
s 548
= 181 549
imp 550 8
all 551
imp 552 8
* 2 549
+ 554 25
= 12 555
imp 556 8
all 557
imp 558 8
imp 559 8
imp 553 560
imp 561 8
imp 562 8
imp 546 563
imp 564 8
imp 565 8
imp 98 566
imp 567 8
imp 568 8
all 569
imp 570 8
imp 571 8
all 572
imp 573 8
* 245 69
= 575 12
imp 576 8
imp 244 577
imp 578 8
imp 579 8
imp 574 580
imp 581 8
imp 582 8
imp 344 583
imp 584 8
imp 585 8
imp 539 586
imp 587 8
imp 588 8
all 589
imp 590 8
imp 591 8
all 592
imp 593 8
imp 594 8
all 595
imp 596 8
imp 597 8
all 598
imp 599 8
imp 536 600
imp 601 8
imp 531 602
imp 603 8
s 537
* 605 4
s 606
= 181 607
imp 608 8
all 609
imp 610 8
* 2 607
+ 612 25
= 12 613
imp 614 8
all 615
imp 616 8
imp 617 8
imp 611 618
imp 619 8
= 43 209
imp 621 8
all 622
imp 623 8
s 306
+ 625 2
= 626 69
imp 627 8
all 628
imp 629 8
imp 630 74
= 76 306
imp 632 8
all 633
imp 634 8
= 82 352
v n21
= 50 637
imp 638 8
all 639
imp 640 8
imp 641 138
all 642
all 643
v n19
s 645
* 646 4
s 647
= 143 648
imp 649 8
all 650
imp 651 8
* 2 648
+ 653 44
= 12 654
imp 655 8
all 656
imp 657 8
imp 658 8
imp 652 659
imp 660 8
imp 661 8
imp 644 662
imp 663 8
imp 664 8
imp 98 665
imp 666 8
imp 667 8
all 668
imp 669 8
imp 670 8
all 671
imp 672 8
imp 673 254
imp 674 8
imp 675 8
imp 636 676
imp 677 8
imp 678 8
all 679
imp 680 8
imp 681 8
all 682
imp 683 8
imp 684 8
all 685
imp 686 8
imp 687 8
all 688
imp 689 8
imp 635 690
imp 691 8
imp 631 692
imp 693 8
imp 694 289
imp 695 8
imp 696 8
all 697
imp 698 8
= 143 316
imp 700 8
all 701
imp 702 8
imp 703 74
+ 316 2
= 705 44
imp 706 8
all 707
imp 708 8
+ 173 22
= 710 209
= 50 645
imp 712 8
all 713
imp 714 8
imp 715 138
all 716
all 717
v n17
s 719
* 720 4
s 721
= 181 722
imp 723 8
all 724
imp 725 8
* 2 722
+ 727 25
= 12 728
imp 729 8
all 730
imp 731 8
imp 732 8
imp 726 733
imp 734 8
imp 735 8
imp 718 736
imp 737 8
imp 738 8
imp 98 739
imp 740 8
imp 741 8
all 742
imp 743 8
imp 744 8
all 745
imp 746 8
imp 747 251
imp 748 8
imp 749 8
imp 344 750
imp 751 8
imp 752 8
imp 711 753
imp 754 8
imp 755 8
all 756
imp 757 8
imp 758 8
all 759
imp 760 8
imp 761 8
all 762
imp 763 8
imp 764 8
all 765
imp 766 8
imp 709 767
imp 768 8
imp 704 769
imp 770 8
imp 771 406
imp 772 8
imp 773 8
imp 699 774
imp 775 8
imp 776 8
all 777
imp 778 8
imp 779 8
all 780
imp 781 8
imp 782 437
imp 783 8
imp 784 8
imp 65 785
imp 786 8
imp 787 8
all 788
imp 789 8
imp 790 8
all 791
imp 792 8
imp 624 793
all 794
imp 795 8
imp 620 796
imp 797 8
imp 798 8
imp 21 799
imp 800 8
imp 801 8
all 802
imp 803 8
imp 804 8
all 805
imp 806 8
= 24 607
imp 808 8
all 809
imp 810 8
+ 612 22
= 12 812
imp 813 8
all 814
imp 815 8
imp 816 8
imp 811 817
imp 818 8
imp 694 474
imp 820 8
imp 821 8
all 822
imp 823 8
imp 824 774
imp 825 8
imp 826 8
all 827
imp 828 8
imp 829 8
all 830
imp 831 8
imp 832 437
imp 833 8
imp 834 8
imp 65 835
imp 836 8
imp 837 8
all 838
imp 839 8
imp 840 8
all 841
imp 842 8
imp 624 843
all 844
imp 845 8
imp 819 846
imp 847 8
imp 848 8
imp 21 849
imp 850 8
imp 851 8
all 852
imp 853 8
imp 854 8
all 855
imp 856 8
+ 4 12
= 858 2
imp 857 859
imp 807 860
imp 604 861
imp 526 862
imp 522 863
all 864
all 865
all 866
all 867
all 868
= 86 4
imp 870 8
all 871
imp 872 8
= 4 276
imp 874 8
all 875
imp 876 8
* 142 4
s 878
= 181 879
imp 880 8
all 881
imp 882 8
* 2 879
+ 884 25
= 12 885
imp 886 8
all 887
imp 888 8
imp 889 8
imp 883 890
imp 891 8
= 43 69
imp 893 8
all 894
imp 895 8
+ 317 2
= 897 69
imp 898 8
all 899
imp 900 8
imp 901 74
= 76 316
imp 903 8
all 904
imp 905 8
= 82 173
= 143 722
imp 908 8
all 909
imp 910 8
+ 727 44
= 12 912
imp 913 8
all 914
imp 915 8
imp 916 8
imp 911 917
imp 918 8
imp 919 8
imp 718 920
imp 921 8
imp 922 8
imp 98 923
imp 924 8
imp 925 8
all 926
imp 927 8
imp 928 8
all 929
imp 930 8
imp 931 254
imp 932 8
imp 933 8
imp 907 934
imp 935 8
imp 936 8
all 937
imp 938 8
imp 939 8
all 940
imp 941 8
imp 942 8
all 943
imp 944 8
imp 945 8
all 946
imp 947 8
imp 906 948
imp 949 8
imp 902 950
imp 951 8
imp 952 289
imp 953 8
imp 954 8
all 955
imp 956 8
= 143 1
imp 958 8
all 959
imp 960 8
imp 961 74
= 3 44
imp 963 8
all 964
imp 965 8
+ 1 22
= 967 209
= 50 1
imp 969 8
all 970
imp 971 8
imp 972 138
all 973
all 974
* 85 4
s 976
= 181 977
imp 978 8
all 979
imp 980 8
* 2 977
+ 982 25
= 12 983
imp 984 8
all 985
imp 986 8
imp 987 8
imp 981 988
imp 989 8
imp 990 8
imp 975 991
imp 992 8
imp 993 8
imp 98 994
imp 995 8
imp 996 8
all 997
imp 998 8
imp 999 8
all 1000
imp 1001 8
imp 1002 251
imp 1003 8
imp 1004 8
imp 344 1005
imp 1006 8
imp 1007 8
imp 968 1008
imp 1009 8
imp 1010 8
all 1011
imp 1012 8
imp 1013 8
all 1014
imp 1015 8
imp 1016 8
all 1017
imp 1018 8
imp 1019 8
all 1020
imp 1021 8
imp 966 1022
imp 1023 8
imp 962 1024
imp 1025 8
imp 1026 406
imp 1027 8
imp 1028 8
imp 957 1029
imp 1030 8
imp 1031 8
all 1032
imp 1033 8
imp 1034 8
all 1035
imp 1036 8
imp 1037 437
imp 1038 8
imp 1039 8
imp 65 1040
imp 1041 8
imp 1042 8
all 1043
imp 1044 8
imp 1045 8
all 1046
imp 1047 8
imp 896 1048
all 1049
imp 1050 8
imp 892 1051
imp 1052 8
imp 1053 8
imp 21 1054
imp 1055 8
imp 1056 8
all 1057
imp 1058 8
imp 1059 8
all 1060
imp 1061 8
= 24 879
imp 1063 8
all 1064
imp 1065 8
+ 884 22
= 12 1067
imp 1068 8
all 1069
imp 1070 8
imp 1071 8
imp 1066 1072
imp 1073 8
imp 952 474
imp 1075 8
imp 1076 8
all 1077
imp 1078 8
imp 1079 1029
imp 1080 8
imp 1081 8
all 1082
imp 1083 8
imp 1084 8
all 1085
imp 1086 8
imp 1087 437
imp 1088 8
imp 1089 8
imp 65 1090
imp 1091 8
imp 1092 8
all 1093
imp 1094 8
imp 1095 8
all 1096
imp 1097 8
imp 896 1098
all 1099
imp 1100 8
imp 1074 1101
imp 1102 8
imp 1103 8
imp 21 1104
imp 1105 8
imp 1106 8
all 1107
imp 1108 8
imp 1109 8
all 1110
imp 1111 8
imp 859 8
imp 1112 1113
imp 1114 8
imp 1115 8
imp 1062 1116
imp 1117 8
imp 1118 8
all 1119
imp 1120 8
imp 1121 8
all 1122
imp 1123 8
imp 877 1124
imp 873 1125
all 1126
imp 869 1127
imp 518 1128
imp 468 1129"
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
= 456 239
imp 2043 89
all 2044
imp 2045 89
+ 244 0
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
= 7 234
imp 2055 89
all 2056
imp 2057 89
+ 1157 1
= 2059 375
imp 2060 89
all 2061
imp 2062 89
imp 2063 191
= 1104 1156
imp 2065 89
all 2066
imp 2067 89
= 1109 1111
v n20
= 169 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 292
all 2075
all 2076
v n18
s 2078
* 2079 5
s 2080
= 297 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 234
= 17 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 89
imp 2077 2095
imp 2096 89
imp 2097 89
imp 252 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 1184 1618
imp 2107 89
imp 2108 89
imp 2106 2109
imp 2110 89
imp 2111 89
imp 2069 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2068 2126
imp 2127 89
imp 2064 2128
imp 2129 89
+ 1 1
= 375 2131
imp 2132 89
all 2133
imp 2134 89
= 17 1
imp 2135 2136
imp 2135 89
= 17 0
imp 2138 2139
imp 2140 89
imp 2137 2141
imp 2142 89
imp 2143 89
imp 2130 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
= 297 253
imp 2150 89
all 2151
imp 2152 89
imp 2153 191
+ 253 1
= 2155 234
imp 2156 89
all 2157
imp 2158 89
+ 1119 112
= 2160 298
= 169 2078
imp 2162 89
all 2163
imp 2164 89
imp 2165 292
all 2166
all 2167
v n16
s 2169
* 2170 5
s 2171
= 336 2172
imp 2173 89
all 2174
imp 2175 89
* 1 2172
+ 2177 127
= 17 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2176 2183
imp 2184 89
imp 2185 89
imp 2168 2186
imp 2187 89
imp 2188 89
imp 252 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 1618
imp 2198 89
imp 2199 89
imp 1503 2200
imp 2201 89
imp 2202 89
imp 2161 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2159 2217
imp 2218 89
imp 2154 2219
imp 2220 89
= 17 59
imp 2222 89
imp 2221 2223
imp 2224 89
imp 2225 89
imp 2149 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
s 18
+ 2235 1
s 373
* 2237 127
s 2238
= 2236 2239
imp 2240 89
all 2241
imp 2242 89
* 1 2239
+ 2244 18
= 234 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2243 2250
imp 2251 89
imp 2252 89
imp 2234 2253
imp 2254 89
imp 2255 89
imp 692 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2058 2264
all 2265
imp 2266 89
imp 896 2267
imp 2268 89
imp 2269 89
imp 2054 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
all 2281
all 2282
all 2283
imp 2284 2284
imp 2138 2136
imp 2135 2139
imp 2287 89
imp 2286 2288
imp 2289 89
imp 2290 89
imp 2130 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 2226
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 2253
imp 2305 89
imp 2306 89
imp 692 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2058 2315
all 2316
imp 2317 89
imp 896 2318
imp 2319 89
imp 2320 89
imp 2054 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
all 2332
all 2333
all 2334
imp 2335 2335
= 7 51
imp 2337 89
all 2338
imp 2339 89
imp 2340 191
+ 51 112
= 2342 127
= 169 51
imp 2344 89
all 2345
imp 2346 89
imp 2347 292
all 2348
all 2349
* 236 5
s 2351
= 336 2352
imp 2353 89
all 2354
imp 2355 89
* 1 2352
+ 2357 127
= 17 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2356 2363
imp 2364 89
imp 2365 89
imp 2350 2366
imp 2367 89
imp 2368 89
imp 252 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 1618
imp 2378 89
imp 2379 89
imp 1258 2380
imp 2381 89
imp 2382 89
imp 2343 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 469 2397
imp 2398 89
imp 2341 2399
imp 2400 89
all 2401
imp 2347 191
= 2342 234
imp 326 2380
imp 2405 89
imp 2406 89
imp 2404 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 465 2421
imp 2422 89
imp 2403 2423
imp 2424 89
= 1 5
imp 2425 2426
all 2427
all 2428
= 234 2131
imp 2430 89
all 2431
imp 2432 89
imp 1460 2139
* 59 375
= 2435 17
imp 2436 89
imp 403 2437
imp 2438 89
imp 2439 89
imp 1538 2440
imp 2441 89
imp 2442 89
imp 1503 2443
imp 2444 89
imp 2445 89
imp 1468 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 1466 2460
imp 2461 89
imp 2434 2462
imp 2463 89
= 7 298
imp 2465 89
all 2466
imp 2467 89
+ 1120 1
= 2469 375
imp 2470 89
all 2471
imp 2472 89
imp 2473 191
= 1104 1119
imp 2475 89
all 2476
imp 2477 89
= 1109 2169
v n21
= 169 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 292
all 2485
all 2486
v n19
s 2488
* 2489 5
s 2490
= 297 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 234
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2504 89
imp 2487 2505
imp 2506 89
imp 2507 89
imp 252 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 2109
imp 2517 89
imp 2518 89
imp 2479 2519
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
imp 2478 2533
imp 2534 89
imp 2474 2535
imp 2536 89
imp 2537 2144
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
= 297 1035
imp 2543 89
all 2544
imp 2545 89
imp 2546 191
+ 1035 1
= 2548 234
imp 2549 89
all 2550
imp 2551 89
+ 1148 112
= 2553 298
= 169 2488
imp 2555 89
all 2556
imp 2557 89
imp 2558 292
all 2559
all 2560
v n17
s 2562
* 2563 5
s 2564
= 336 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 127
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 89
imp 2561 2579
imp 2580 89
imp 2581 89
imp 252 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 1618
imp 2591 89
imp 2592 89
imp 1503 2593
imp 2594 89
imp 2595 89
imp 2554 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2552 2610
imp 2611 89
imp 2547 2612
imp 2613 89
imp 2614 2223
imp 2615 89
imp 2616 89
imp 2542 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 2253
imp 2626 89
imp 2627 89
imp 692 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2468 2636
all 2637
imp 2638 89
imp 353 2639
imp 2640 89
imp 2641 89
imp 2054 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
= 374 340
imp 2651 89
all 2652
imp 2653 89
+ 345 112
= 17 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 2537 2291
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 2617
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 2253
imp 2676 89
imp 2677 89
imp 692 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2468 2686
all 2687
imp 2688 89
imp 2662 2689
imp 2690 89
imp 2691 89
imp 2054 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
+ 5 17
= 2701 1
imp 2700 2702
imp 2650 2703
imp 2464 2704
imp 2433 2705
imp 1577 2706
all 2707
all 2708
all 2709
all 2710
all 2711
imp 2712 2712
imp 2425 89
all 2714
hyp
spec 2041 1 2716
spec 2040 51 2717
= 336 378
imp 2719 89
all 2720
imp 2721 89
+ 383 127
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
= 7 337
imp 2731 89
all 2732
imp 2733 89
= 297 51
imp 2735 89
all 2736
imp 2737 89
imp 2738 191
= 456 234
imp 2740 89
all 2741
imp 2742 89
= 2342 298
imp 1503 2380
imp 2745 89
imp 2746 89
imp 2744 2747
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
imp 2743 2761
imp 2762 89
imp 2739 2763
imp 2764 89
imp 2765 2223
imp 2766 89
imp 2767 89
imp 2149 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 2253
imp 2777 89
imp 2778 89
imp 692 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2734 2787
all 2788
imp 2789 89
imp 2730 2790
imp 2791 89
imp 2792 89
imp 2054 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2296 2768
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 2253
imp 2810 89
imp 2811 89
imp 692 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2734 2820
all 2821
imp 2822 89
imp 391 2823
imp 2824 89
imp 2825 89
imp 2054 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
+ 5 112
= 2835 1
imp 2836 89
imp 2834 2837
imp 2838 89
imp 2839 89
imp 2801 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
= 7 375
imp 2849 89
all 2850
imp 2851 89
+ 1476 1
= 2853 375
imp 2854 89
all 2855
imp 2856 89
imp 2857 191
= 1104 1035
imp 2859 89
all 2860
imp 2861 89
= 1109 1148
= 297 2565
imp 2864 89
all 2865
imp 2866 89
+ 2570 234
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2875 89
imp 2561 2876
imp 2877 89
imp 2878 89
imp 252 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 2109
imp 2888 89
imp 2889 89
imp 2863 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2862 2904
imp 2905 89
imp 2858 2906
imp 2907 89
imp 2908 2144
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 2768
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 2253
imp 2922 89
imp 2923 89
imp 692 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2852 2932
all 2933
imp 2934 89
imp 1390 2935
imp 2936 89
imp 2937 89
imp 2054 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2058 2787
all 2949
imp 2950 89
imp 896 2951
imp 2952 89
imp 2953 89
imp 2054 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2542 2226
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 2253
imp 2974 89
imp 2975 89
imp 692 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2058 2984
all 2985
imp 2986 89
imp 896 2987
imp 2988 89
imp 2989 89
imp 2054 2990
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
all 3001
mp 2284 2716 2716
spec 2283 5 3003
spec 3002 51 3004
spec 2965 5 3005
imp 2542 2768
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 2253
imp 3015 89
imp 3016 89
imp 692 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 2468 3025
all 3026
imp 3027 89
imp 353 3028
imp 3029 89
imp 3030 89
imp 2054 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 2667 2768
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 2253
imp 3048 89
imp 3049 89
imp 692 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 2468 3058
all 3059
imp 3060 89
imp 2662 3061
imp 3062 89
imp 3063 89
imp 2054 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
+ 5 127
= 3073 1
imp 3074 89
imp 3072 3075
imp 3076 89
imp 3077 89
imp 3039 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 2834 89
all 3087
imp 2058 3058
all 3089
imp 3090 89
imp 896 3091
imp 3092 89
imp 3093 89
imp 2054 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
s 1148
+ 3106 1
= 3107 375
imp 3108 89
all 3109
imp 3110 89
imp 3111 191
= 1104 1148
imp 3113 89
all 3114
imp 3115 89
= 1109 2562
v n22
= 169 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 292
all 3123
all 3124
s 2070
* 3126 5
s 3127
= 297 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 234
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
imp 252 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 2109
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
imp 3174 2291
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 2226
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 2253
imp 3188 89
imp 3189 89
imp 692 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 2058 3198
all 3199
imp 3200 89
imp 896 3201
imp 3202 89
imp 3203 89
imp 2054 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
all 3215
mp 2335 2716 2716
spec 2334 17 3217
spec 3216 51 3218
spec 3105 17 3219
= 7 327
imp 3221 89
all 3222
imp 3223 89
imp 3174 2144
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 2768
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 2253
imp 3238 89
imp 3239 89
imp 692 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3224 3248
all 3249
imp 3250 89
imp 1082 3251
imp 3252 89
imp 3253 89
imp 2054 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
= 374 301
imp 3263 89
all 3264
imp 3265 89
+ 306 112
= 17 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
imp 3179 2768
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 2253
imp 3283 89
imp 3284 89
imp 692 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3224 3293
all 3294
imp 3295 89
imp 3274 3296
imp 3297 89
imp 3298 89
imp 2054 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
+ 5 234
= 3308 1
imp 3309 89
imp 3307 3310
imp 3311 89
imp 3312 89
imp 3262 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 1246 3028
imp 3322 89
imp 3323 89
imp 2054 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
+ 17 127
= 3333 1
imp 3334 89
imp 3072 3335
imp 3336 89
imp 3337 89
imp 3332 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
spec 3319 5 2716
spec 3341 1 2716
mp 2801 2716 2716
mp 2834 2716 2716
= 336 51
imp 3348 89
all 3349
imp 3350 89
imp 3351 2139
= 2342 337
imp 2377 2440
imp 3354 89
imp 3355 89
imp 1796 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 583 3373
imp 3374 89
imp 3352 3375
imp 3376 89
= 1 127
imp 2765 3378
spec 2428 112 2716
spec 3379 17 3380
mp 3377 3381 2716
= 127 2131
imp 3383 89
all 3384
imp 3385 89
= 237 127
imp 3387 89
all 3388
imp 3389 89
= 237 234
imp 3391 89
all 3392
imp 3393 89
= 112 0
imp 2738 3395
* 59 337
= 3397 17
imp 3398 89
imp 403 3399
imp 3400 89
imp 3401 89
imp 2377 3402
imp 3403 89
imp 3404 89
imp 1503 3405
imp 3406 89
imp 3407 89
imp 2744 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 2743 3422
imp 3423 89
imp 3396 3424
imp 3425 89
+ 17 112
= 3427 1
imp 3072 3428
imp 3332 3429
imp 3426 3430
imp 2433 3431
imp 3394 3432
= 237 375
imp 3434 89
all 3435
imp 3436 89
+ 376 1
= 3438 51
imp 3439 89
all 3440
imp 3441 89
imp 3442 1102
= 456 375
imp 3444 89
all 3445
imp 3446 89
= 2342 327
= 297 1159
imp 3449 89
all 3450
imp 3451 89
+ 1164 234
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3452 3458
imp 3459 89
imp 3460 89
imp 1155 3461
imp 3462 89
imp 3463 89
imp 252 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 2377 1190
imp 3473 89
imp 3474 89
imp 3472 3475
imp 3476 89
imp 3477 89
imp 3448 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3447 3492
imp 3493 89
imp 3443 3494
imp 3495 89
imp 3307 3074
imp 3262 3497
imp 3496 3498
imp 2135 3499
imp 3437 3500
all 3501
= 237 337
imp 3503 89
all 3504
imp 3505 89
= 337 2131
imp 3507 89
all 3508
imp 3509 89
= 1097 51
imp 3511 89
all 3512
imp 3513 89
imp 3514 2139
= 456 337
imp 3516 89
all 3517
imp 3518 89
= 2342 253
imp 1147 3356
imp 3521 89
imp 3522 89
imp 3520 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3519 3537
imp 3538 89
imp 3515 3539
imp 3540 89
= 7 253
imp 3542 89
all 3543
imp 3544 89
s 1111
+ 3546 1
= 3547 375
imp 3548 89
all 3549
imp 3550 89
imp 3551 191
= 1104 1111
imp 3553 89
all 3554
imp 3555 89
= 1109 2078
v n23
= 169 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 292
all 3563
all 3564
s 2480
* 3566 5
s 3567
= 297 3568
imp 3569 89
all 3570
imp 3571 89
* 1 3568
+ 3573 234
= 17 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3572 3579
imp 3580 89
imp 3581 89
imp 3565 3582
imp 3583 89
imp 3584 89
imp 252 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 2109
imp 3594 89
imp 3595 89
imp 3557 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3556 3610
imp 3611 89
imp 3552 3612
imp 3613 89
imp 3614 2144
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 2768
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 2253
imp 3628 89
imp 3629 89
imp 692 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3545 3638
all 3639
imp 3640 89
imp 1808 3641
imp 3642 89
imp 3643 89
imp 2054 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
= 374 1045
imp 3653 89
all 3654
imp 3655 89
+ 1050 112
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3656 3662
imp 3663 89
imp 3614 2291
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 2768
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 2253
imp 3678 89
imp 3679 89
imp 692 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3545 3688
all 3689
imp 3690 89
imp 3664 3691
imp 3692 89
imp 3693 89
imp 2054 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 2702
imp 3652 3703
imp 3541 3704
imp 3510 3705
imp 3506 3706
all 3707
all 3708
= 336 298
imp 3710 89
all 3711
imp 3712 89
= 298 2131
imp 3714 89
all 3715
imp 3716 89
+ 299 1
= 3718 127
imp 3719 89
all 3720
imp 3721 89
imp 3722 2139
= 128 298
imp 3724 89
all 3725
imp 3726 89
= 1467 1035
= 169 2169
imp 3729 89
all 3730
imp 3731 89
imp 3732 292
all 3733
all 3734
* 3106 5
s 3736
= 297 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 234
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3750 89
imp 3735 3751
imp 3752 89
imp 3753 89
imp 252 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 2443
imp 3763 89
imp 3764 89
imp 3728 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3727 3779
imp 3780 89
imp 3723 3781
imp 3782 89
= 7 1035
imp 3784 89
all 3785
imp 3786 89
+ 2170 1
= 3788 375
imp 3789 89
all 3790
imp 3791 89
imp 3792 191
= 1104 2169
imp 3794 89
all 3795
imp 3796 89
= 1109 2488
v n24
= 169 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 292
all 3804
all 3805
s 3118
* 3807 5
s 3808
= 297 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 234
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
imp 252 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 2109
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
imp 3855 2144
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 2617
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 2253
imp 3869 89
imp 3870 89
imp 692 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3787 3879
all 3880
imp 3881 89
imp 1526 3882
imp 3883 89
imp 3884 89
imp 2054 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
= 374 1513
imp 3894 89
all 3895
imp 3896 89
+ 1518 112
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3897 3903
imp 3904 89
imp 3855 2291
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 2617
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 2253
imp 3919 89
imp 3920 89
imp 692 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3787 3929
all 3930
imp 3931 89
imp 3905 3932
imp 3933 89
imp 3934 89
imp 2054 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 2702
imp 3893 3944
imp 3783 3945
imp 3717 3946
imp 3713 3947
all 3948
all 3949
all 3950
mp 2712 2716 2716
spec 2711 112 3952
spec 3951 51 3953
spec 3709 17 3954
spec 3502 5 3955
spec 3433 1 3956
mp 3390 3957 2716
mp 3386 3958 2716
mp 3377 3959 2716
mp 2801 3960 2716
mp 2834 3961 2716
subst 105 17 112 3382 3962
mp 2836 3347 3963
intro 3964
mp 2839 3346 3965
intro 3966
mp 2842 3345 3967
intro 3968
mp 3343 3344 3969
intro 3970
mp 3321 2716 3971
intro 3972
gen 3973
mp 3088 3220 3974
intro 3975
dne 3976
mp 3086 2716 3977
intro 3978
gen 3979
mp 2948 3006 3980
intro 3981
dne 3982
mp 2848 2716 3983
intro 3984
gen 3985
mp 2715 2718 3986
intro 3987
dne 3988
intro 3989
intro 3990
gen 3991
intro 3992
intro 3993
intro 3994
intro 3995
intro 2716
mp 2713 3996 3997
intro 3998
imp 2347 1461
imp 2377 1544
imp 4001 89
imp 4002 89
imp 326 4003
imp 4004 89
imp 4005 89
imp 2404 4006
imp 4007 89
imp 4008 89
all 4009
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
imp 465 4020
imp 4021 89
imp 4000 4022
imp 4023 89
= 374 51
imp 4025 89
all 4026
imp 4027 89
imp 4028 1461
= 2342 375
imp 1070 4003
imp 4031 89
imp 4032 89
imp 4030 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 716 4047
imp 4048 89
imp 4029 4049
imp 4050 89
imp 4028 191
imp 1070 2380
imp 4053 89
imp 4054 89
imp 4030 4055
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
imp 716 4069
imp 4070 89
imp 4052 4071
imp 4072 89
imp 4073 104
imp 4051 4074
imp 3351 1461
imp 1796 4003
imp 4077 89
imp 4078 89
imp 3353 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 583 4093
imp 4094 89
imp 4076 4095
imp 4096 89
imp 3351 191
imp 1796 2380
imp 4099 89
imp 4100 89
imp 3353 4101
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
imp 4112 89
all 4113
imp 4114 89
imp 583 4115
imp 4116 89
imp 4098 4117
imp 4118 89
imp 4119 104
imp 4097 4120
all 4121
= 297 112
imp 4123 89
all 4124
imp 4125 89
imp 4126 1461
= 113 234
imp 4128 89
all 4129
imp 4130 89
= 1771 298
imp 1503 1823
imp 4133 89
imp 4134 89
imp 4132 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4131 4149
imp 4150 89
imp 4127 4151
imp 4152 89
imp 4126 191
imp 1503 1848
imp 4155 89
imp 4156 89
imp 4132 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4131 4171
imp 4172 89
imp 4154 4173
imp 4174 89
imp 4175 104
imp 4153 4176
all 4177
all 4178
spec 1874 5 2716
spec 4179 51 4180
spec 4122 1 4181
spec 4075 5 4182
mp 2425 4183 2716
spec 2401 5 2716
mp 4024 4184 4185
intro 4186
gen 4187
gen 4188
mp 2429 3999 4189
intro 4190
s 6
+ 4192 1
= 4193 51
imp 4194 89
all 4195
imp 4196 89
= 193 0
imp 4197 4198
= 2342 335
= 169 1043
imp 4201 89
all 4202
imp 4203 89
imp 4204 292
all 4205
all 4206
s 338
* 4208 5
s 4209
= 297 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 234
= 17 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
imp 4223 89
imp 4207 4224
imp 4225 89
imp 4226 89
imp 252 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
* 59 335
= 4236 17
imp 4237 89
imp 403 4238
imp 4239 89
imp 4240 89
imp 2377 4241
imp 4242 89
imp 4243 89
imp 4235 4244
imp 4245 89
imp 4246 89
imp 4200 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 460 4261
imp 4262 89
imp 4199 4263
imp 4264 89
imp 2401 4265
all 4266
= 456 51
imp 4268 89
all 4269
imp 4270 89
imp 4271 231
= 456 0
imp 4273 89
all 4274
imp 4275 89
= 2342 0
= 297 239
imp 4278 89
all 4279
imp 4280 89
+ 244 234
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 4289 89
imp 443 4290
imp 4291 89
imp 4292 89
imp 252 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 2377 409
imp 4302 89
imp 4303 89
imp 4301 4304
imp 4305 89
imp 4306 89
imp 4277 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4276 4321
imp 4322 89
imp 4272 4323
imp 4324 89
ind 2401
imp 469 231
imp 216 89
all 4328
imp 4329 89
= 233 0
imp 4301 412
imp 4332 89
imp 4333 89
imp 4331 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4330 4348
imp 4349 89
imp 4327 4350
imp 4351 89
imp 469 4352
spec 435 0 2716
spec 4353 51 4354
spec 92 51 2716
mp 4271 4355 4356
mp 4325 4326 4357
+ 276 1
= 4359 51
imp 4360 89
all 4361
imp 4362 89
imp 4363 191
= 456 168
imp 4365 89
all 4366
imp 4367 89
= 2342 296
= 169 1511
imp 4370 89
all 4371
imp 4372 89
imp 4373 292
all 4374
all 4375
s 299
* 4377 5
s 4378
= 297 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 234
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
imp 4392 89
imp 4376 4393
imp 4394 89
imp 4395 89
imp 252 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 2380
imp 4405 89
imp 4406 89
imp 4369 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4368 4421
imp 4422 89
imp 4364 4423
imp 4424 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2716
spec 14 51 4429
+ 5 51
= 1 4431
= 4431 1
+ 1 0
s 4434
+ 5 0
s 4436
= 4437 193
add0 1
law 4439
refl 4435
law 4441
subst 4438 4434 1 4440 4442
addS 1 0
law 4444
subst 4433 4435 193 4443 4445
refl 4428
law 4447
subst 4432 4428 193 4446 4448
subst 4427 4428 456 4430 4449
refl 193
law 4451
subst 4426 193 456 4450 4452
imp 440 1231
= 2 17
imp 4455 89
all 4456
imp 4457 89
= 1233 234
imp 326 1291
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
imp 4363 4273
+ 51 127
* 59 4482
= 4483 17
imp 4484 89
imp 403 4485
imp 4486 89
imp 4487 89
imp 2377 4488
imp 4489 89
imp 4490 89
imp 4404 4491
imp 4492 89
imp 4493 89
imp 4369 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4368 4508
imp 4509 89
imp 4481 4510
imp 4511 89
imp 2425 4512
imp 4480 4513
= 374 0
imp 4515 89
all 4516
imp 4517 89
imp 4518 1461
= 2 112
imp 4520 89
all 4521
imp 4522 89
= 1233 375
imp 1282 1544
imp 4525 89
imp 4526 89
imp 1070 4527
imp 4528 89
imp 4529 89
imp 4524 4530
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
imp 4523 4544
imp 4545 89
imp 4519 4546
imp 4547 89
+ 2237 1
= 4549 51
imp 4550 89
all 4551
imp 4552 89
imp 4553 216
= 456 373
imp 4555 89
all 4556
imp 4557 89
= 2342 376
= 297 1923
imp 4560 89
all 4561
imp 4562 89
+ 1928 234
= 17 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
imp 4571 89
imp 1920 4572
imp 4573 89
imp 4574 89
imp 252 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 2377 1692
imp 4584 89
imp 4585 89
imp 4583 4586
imp 4587 89
imp 4588 89
imp 4559 4589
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
imp 4558 4603
imp 4604 89
imp 4554 4605
imp 4606 89
imp 4073 4607
imp 4548 4608
all 4609
spec 2036 1 2716
spec 2035 0 4611
spec 4610 51 4612
spec 4514 1 4613
spec 1312 1 2716
mp 1312 4614 4615
mp 2401 4616 2716
subst 4425 456 193 4453 4617
intro 4618
gen 4619
mp 4267 4358 4620
mp 2402 4191 4621
intro 4622
mp 2336 4623 3997
intro 4624
mp 2285 4625 3997
intro 4626
= 4549 17
imp 4628 89
all 4629
imp 4630 89
imp 4631 191
= 25 373
imp 4633 89
all 4634
imp 4635 89
= 1033 376
imp 4583 1735
imp 4638 89
imp 4639 89
imp 4637 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4636 4654
imp 4655 89
imp 4632 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
all 4661
imp 2041 4662
all 4663
imp 465 191
= 25 0
imp 4666 89
all 4667
imp 4668 89
= 1033 0
imp 4301 1735
imp 4671 89
imp 4672 89
imp 4670 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4669 4687
imp 4688 89
imp 4665 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
all 4694
ind 2041
spec 4692 0 2716
spec 4353 1 4354
= 0 1
imp 4699 89
imp 4700 469
imp 97 4701
spec 210 0 2716
spec 4702 1 4703
spec 97 1 2716
mp 97 4704 4705
refl 0
law 4707
subst 191 0 1 2716 4708
mp 191 2716 4709
intro 4710
mp 4700 4706 4711
mp 469 4698 4712
mp 4352 4697 4713
intro 4714
mp 4694 2716 4715
intro 4716
imp 469 1231
imp 4301 1880
imp 4719 89
imp 4720 89
imp 4331 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4330 4735
imp 4736 89
imp 4718 4737
imp 4738 89
spec 4692 51 2716
refl 1
law 4741
subst 2426 1 0 2716 4742
spec 1312 0 2716
subst 4739 0 1 4743 4744
mp 4739 4740 4745
intro 4746
mp 4694 2716 4747
intro 4748
mp 192 4717 4749
intro 4750
dne 4751
gen 4752
mp 4695 4696 4753
spec 198 1 2716
mp 192 4755 2716
= 1973 112
imp 4757 89
all 4758
imp 4759 89
imp 4760 191
= 113 335
imp 4762 89
all 4763
imp 4764 89
= 1771 338
imp 2007 1848
imp 4767 89
imp 4768 89
imp 4766 4769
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
imp 4780 89
all 4781
imp 4782 89
imp 4765 4783
imp 4784 89
imp 4761 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
= 336 17
imp 4791 89
all 4792
imp 4793 89
imp 4794 191
= 25 127
imp 4796 89
all 4797
imp 4798 89
= 1033 337
imp 1796 1735
imp 4801 89
imp 4802 89
imp 4800 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4799 4817
imp 4818 89
imp 4795 4819
imp 4820 89
imp 4821 89
all 4822
= 297 17
imp 4824 89
all 4825
imp 4826 89
imp 4827 191
= 25 234
imp 4829 89
all 4830
imp 4831 89
= 1033 298
imp 1503 1735
imp 4834 89
imp 4835 89
imp 4833 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4832 4850
imp 4851 89
imp 4828 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
spec 4857 1 2716
= 1644 127
imp 4859 89
all 4860
imp 4861 89
imp 4862 191
= 128 296
imp 4864 89
all 4865
imp 4866 89
= 1467 299
imp 1538 1618
imp 4869 89
imp 4870 89
imp 1685 4871
imp 4872 89
imp 4873 89
imp 4868 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4867 4888
imp 4889 89
imp 4863 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
= 297 373
imp 4896 89
all 4897
imp 4898 89
imp 4899 191
= 374 234
imp 4901 89
all 4902
imp 4903 89
= 1912 298
imp 1503 1951
imp 4906 89
imp 4907 89
imp 4905 4908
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
imp 4904 4922
imp 4923 89
imp 4900 4924
imp 4925 89
imp 4926 89
all 4927
= 3438 17
imp 4929 89
all 4930
imp 4931 89
imp 4932 191
= 25 375
imp 4934 89
all 4935
imp 4936 89
= 1033 327
imp 3472 1735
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
imp 4959 89
all 4960
imp 4961 89
spec 4962 6 2716
s 376
+ 4964 1
= 4965 234
imp 4966 89
all 4967
imp 4968 89
imp 4969 191
+ 234 1
= 4971 376
imp 4972 89
all 4973
imp 4974 89
+ 298 112
= 4976 1043
= 169 3106
imp 4978 89
all 4979
imp 4980 89
imp 4981 292
all 4982
all 4983
s 1157
* 4985 5
s 4986
= 297 4987
imp 4988 89
all 4989
imp 4990 89
* 1 4987
+ 4992 234
= 17 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4991 4998
imp 4999 89
imp 5000 89
imp 4984 5001
imp 5002 89
imp 5003 89
imp 252 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
= 336 1478
imp 5013 89
all 5014
imp 5015 89
+ 1483 127
= 17 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5016 5022
imp 5023 89
imp 5024 89
imp 1475 5025
imp 5026 89
imp 5027 89
imp 252 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 1618
imp 5037 89
imp 5038 89
imp 5012 5039
imp 5040 89
imp 5041 89
imp 4977 5042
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
imp 5053 89
all 5054
imp 5055 89
imp 4975 5056
imp 5057 89
imp 4970 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 4862 216
imp 1538 1692
imp 5065 89
imp 5066 89
imp 1685 5067
imp 5068 89
imp 5069 89
imp 4868 5070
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
imp 4867 5084
imp 5085 89
imp 5064 5086
imp 5087 89
spec 5061 8 2716
= 4965 5
imp 5090 89
all 5091
imp 5092 89
= 18 0
imp 5093 5094
= 8 376
imp 5096 89
all 5097
imp 5098 89
= 233 1043
+ 375 234
* 59 5101
= 5102 17
imp 5103 89
imp 403 5104
imp 5105 89
imp 5106 89
imp 365 5107
imp 5108 89
imp 5109 89
imp 5012 5110
imp 5111 89
imp 5112 89
imp 5100 5113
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
imp 5099 5127
imp 5128 89
imp 5095 5129
imp 5130 89
refl 112
law 5132
subst 3378 112 168 2716 5133
= 3438 127
imp 5135 89
all 5136
imp 5137 89
imp 5138 2139
= 128 375
imp 5140 89
all 5141
imp 5142 89
= 1467 327
imp 3472 2443
imp 5145 89
imp 5146 89
imp 5144 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5143 5161
imp 5162 89
imp 5139 5163
imp 5164 89
= 3438 335
imp 5166 89
all 5167
imp 5168 89
imp 5169 191
= 336 375
imp 5171 89
all 5172
imp 5173 89
= 1578 327
imp 3472 1621
imp 5176 89
imp 5177 89
imp 5175 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5174 5192
imp 5193 89
imp 5170 5194
imp 5195 89
= 4965 335
imp 5197 89
all 5198
imp 5199 89
imp 5200 4666
= 336 376
imp 5202 89
all 5203
imp 5204 89
= 1578 1043
+ 375 127
* 59 5207
= 5208 17
imp 5209 89
imp 403 5210
imp 5211 89
imp 5212 89
imp 1614 5213
imp 5214 89
imp 5215 89
imp 5012 5216
imp 5217 89
imp 5218 89
imp 5206 5219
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
imp 5230 89
all 5231
imp 5232 89
imp 5205 5233
imp 5234 89
imp 5201 5235
imp 5236 89
imp 5196 5237
imp 5165 5238
= 1097 234
imp 5240 89
all 5241
imp 5242 89
imp 5243 1461
= 4971 337
imp 5245 89
all 5246
imp 5247 89
= 4976 253
imp 5036 1544
imp 5250 89
imp 5251 89
imp 1147 5252
imp 5253 89
imp 5254 89
imp 5249 5255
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
imp 5266 89
all 5267
imp 5268 89
imp 5248 5269
imp 5270 89
imp 5244 5271
imp 5272 89
= 1097 296
imp 5274 89
all 5275
imp 5276 89
imp 5277 191
= 297 337
imp 5279 89
all 5280
imp 5281 89
+ 299 112
= 5283 253
= 336 1660
imp 5285 89
all 5286
imp 5287 89
+ 1665 127
= 17 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5288 5294
imp 5295 89
imp 5296 89
imp 1657 5297
imp 5298 89
imp 5299 89
imp 252 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 1618
imp 5309 89
imp 5310 89
imp 1147 5311
imp 5312 89
imp 5313 89
imp 5284 5314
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
imp 5282 5328
imp 5329 89
imp 5278 5330
imp 5331 89
+ 4208 1
= 5333 296
imp 5334 89
all 5335
imp 5336 89
imp 5337 216
= 297 338
imp 5339 89
all 5340
imp 5341 89
= 5283 1511
= 169 3546
imp 5344 89
all 5345
imp 5346 89
imp 5347 292
all 5348
all 5349
s 1120
* 5351 5
s 5352
= 297 5353
imp 5354 89
all 5355
imp 5356 89
* 1 5353
+ 5358 234
= 17 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5357 5364
imp 5365 89
imp 5366 89
imp 5350 5367
imp 5368 89
imp 5369 89
imp 252 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5308 1692
imp 5379 89
imp 5380 89
imp 5378 5381
imp 5382 89
imp 5383 89
imp 5343 5384
imp 5385 89
imp 5386 89
all 5387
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
imp 5342 5398
imp 5399 89
imp 5338 5400
imp 5401 89
imp 5332 5402
imp 5273 5403
all 5404
= 3718 112
imp 5406 89
all 5407
imp 5408 89
imp 5409 1461
= 113 298
imp 5411 89
all 5412
imp 5413 89
= 1771 1035
imp 3762 1823
imp 5416 89
imp 5417 89
imp 5415 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5414 5432
imp 5433 89
imp 5410 5434
imp 5435 89
= 3718 373
imp 5437 89
all 5438
imp 5439 89
imp 5440 191
= 374 298
imp 5442 89
all 5443
imp 5444 89
= 1912 1035
imp 3762 1951
imp 5447 89
imp 5448 89
imp 5446 5449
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
imp 5460 89
all 5461
imp 5462 89
imp 5445 5463
imp 5464 89
imp 5441 5465
imp 5466 89
+ 4377 1
= 5468 373
imp 5469 89
all 5470
imp 5471 89
imp 5472 216
= 374 299
imp 5474 89
all 5475
imp 5476 89
= 1912 1476
= 169 2170
imp 5479 89
all 5480
imp 5481 89
imp 5482 292
all 5483
all 5484
s 3106
* 5486 5
s 5487
= 297 5488
imp 5489 89
all 5490
imp 5491 89
* 1 5488
+ 5493 234
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5492 5499
imp 5500 89
imp 5501 89
imp 5485 5502
imp 5503 89
imp 5504 89
imp 252 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 2010
imp 5514 89
imp 5515 89
imp 5478 5516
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
imp 5477 5530
imp 5531 89
imp 5473 5532
imp 5533 89
imp 5467 5534
imp 5436 5535
all 5536
all 5537
spec 2036 127 2716
spec 5538 17 5539
spec 5405 5 5540
spec 5239 1 5541
mp 4153 5542 2716
mp 4926 5543 2716
subst 5131 168 112 5134 5544
mp 5088 5089 5545
intro 5546
mp 5063 2716 5547
intro 5548
gen 5549
mp 4928 4963 5550
intro 5551
dne 5552
mp 4895 2716 5553
intro 5554
gen 5555
mp 4823 4858 5556
intro 5557
dne 5558
mp 4790 2716 5559
intro 5560
gen 5561
mp 196 4756 5562
intro 5563
dne 5564
mp 4661 2716 5565
intro 5566
= 4359 5
imp 5568 89
all 5569
imp 5570 89
imp 5571 1231
= 8 168
imp 5573 89
all 5574
imp 5575 89
= 233 296
imp 4404 1880
imp 5578 89
imp 5579 89
imp 5577 5580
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
imp 5576 5594
imp 5595 89
imp 5572 5596
imp 5597 89
spec 4659 51 2716
= 4549 5
imp 5600 89
all 5601
imp 5602 89
imp 5603 1231
= 8 373
imp 5605 89
all 5606
imp 5607 89
= 233 376
imp 4583 1880
imp 5610 89
imp 5611 89
imp 5609 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5608 5626
imp 5627 89
imp 5604 5628
imp 5629 89
spec 1312 6 2716
subst 5630 0 1 4743 5631
mp 5598 5599 5632
intro 5633
mp 4661 2716 5634
intro 5635
mp 192 5567 5636
intro 5637
dne 5638
gen 5639
intro 5640
gen 5641
mp 4664 4754 5642
mp 2042 4627 5643
intro 5644
imp 1765 89
= 112 17
imp 5647 89
= 17 112
imp 5649 89
= 112 1
imp 5651 89
= 336 5
imp 5653 89
all 5654
imp 5655 89
imp 5652 5656
imp 853 5657
spec 210 17 2716
spec 5658 112 5659
= 297 5
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
= 8 234
imp 5666 89
all 5667
imp 5668 89
imp 5665 5669
spec 1316 112 2716
spec 5670 17 5671
mp 5646 5672 2716
mp 1770 5660 5673
= 1 112
refl 17
law 5676
subst 5675 17 112 2716 5677
mp 5647 2716 5678
intro 5679
mp 5650 5674 5680
imp 1648 5094
imp 1614 5107
imp 5683 89
imp 5684 89
imp 1685 5685
imp 5686 89
imp 5687 89
imp 1650 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 785 5702
imp 5703 89
imp 5682 5704
imp 5705 89
imp 1572 1461
imp 1614 1544
imp 5708 89
imp 5709 89
imp 1503 5710
imp 5711 89
imp 5712 89
imp 1579 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 1577 5727
imp 5728 89
imp 5707 5729
imp 5730 89
+ 335 5
= 5732 234
= 3438 234
imp 5734 89
all 5735
imp 5736 89
imp 5737 3395
= 4971 375
imp 5739 89
all 5740
imp 5741 89
= 4976 327
imp 5036 3402
imp 5744 89
imp 5745 89
imp 3472 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5742 5763
imp 5764 89
imp 5738 5765
imp 5766 89
= 3438 296
imp 5768 89
all 5769
imp 5770 89
imp 5771 191
= 297 375
imp 5773 89
all 5774
imp 5775 89
= 5283 327
imp 3472 5311
imp 5778 89
imp 5779 89
imp 5777 5780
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
imp 5776 5794
imp 5795 89
imp 5772 5796
imp 5797 89
= 4965 296
imp 5799 89
all 5800
imp 5801 89
= 113 0
imp 5802 5803
= 297 376
imp 5805 89
all 5806
imp 5807 89
= 5283 1043
+ 337 127
* 59 5810
= 5811 17
imp 5812 89
imp 403 5813
imp 5814 89
imp 5815 89
imp 5308 5816
imp 5817 89
imp 5818 89
imp 5012 5819
imp 5820 89
imp 5821 89
imp 5809 5822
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
imp 5808 5836
imp 5837 89
imp 5804 5838
imp 5839 89
imp 5798 5840
imp 5767 5841
imp 5733 5842
+ 296 17
= 5844 375
imp 1101 1461
imp 1184 1544
imp 5847 89
imp 5848 89
imp 1147 5849
imp 5850 89
imp 5851 89
imp 1110 5852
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
imp 5863 89
all 5864
imp 5865 89
imp 1108 5866
imp 5867 89
imp 5846 5868
imp 5869 89
= 1097 376
imp 5871 89
all 5872
imp 5873 89
imp 5874 191
= 3438 337
imp 5876 89
all 5877
imp 5878 89
+ 1043 112
= 5880 253
= 336 4987
imp 5882 89
all 5883
imp 5884 89
+ 4992 127
= 17 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
imp 5893 89
imp 4984 5894
imp 5895 89
imp 5896 89
imp 252 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 1618
imp 5906 89
imp 5907 89
imp 1147 5908
imp 5909 89
imp 5910 89
imp 5881 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5879 5925
imp 5926 89
imp 5875 5927
imp 5928 89
= 5333 376
imp 5930 89
all 5931
imp 5932 89
imp 5933 216
= 3438 338
imp 5935 89
all 5936
imp 5937 89
= 5880 1511
imp 5905 1692
imp 5940 89
imp 5941 89
imp 5378 5942
imp 5943 89
imp 5944 89
imp 5939 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5938 5959
imp 5960 89
imp 5934 5961
imp 5962 89
imp 5929 5963
imp 5870 5964
imp 5845 5965
all 5966
+ 376 17
= 5968 337
= 3718 337
imp 5970 89
all 5971
imp 5972 89
imp 5973 1461
+ 337 1
= 5975 298
imp 5976 89
all 5977
imp 5978 89
+ 253 112
= 5980 1035
= 336 1122
imp 5982 89
all 5983
imp 5984 89
+ 1127 127
= 17 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 5993 89
imp 1118 5994
imp 5995 89
imp 5996 89
imp 252 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 1544
imp 6006 89
imp 6007 89
imp 3762 6008
imp 6009 89
imp 6010 89
imp 5981 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 5979 6025
imp 6026 89
imp 5974 6027
imp 6028 89
= 3718 338
imp 6030 89
all 6031
imp 6032 89
imp 6033 191
= 1097 298
imp 6035 89
all 6036
imp 6037 89
+ 1511 112
= 6039 1035
= 336 5353
imp 6041 89
all 6042
imp 6043 89
+ 5358 127
= 17 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6044 6050
imp 6051 89
imp 6052 89
imp 5350 6053
imp 6054 89
imp 6055 89
imp 252 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 1618
imp 6065 89
imp 6066 89
imp 3762 6067
imp 6068 89
imp 6069 89
imp 6040 6070
imp 6071 89
imp 6072 89
all 6073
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
imp 6038 6084
imp 6085 89
imp 6034 6086
imp 6087 89
= 5468 338
imp 6089 89
all 6090
imp 6091 89
imp 6092 216
= 1097 299
imp 6094 89
all 6095
imp 6096 89
= 6039 1476
imp 6064 1692
imp 6099 89
imp 6100 89
imp 5513 6101
imp 6102 89
imp 6103 89
imp 6098 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6097 6118
imp 6119 89
imp 6093 6120
imp 6121 89
imp 6088 6122
imp 6029 6123
imp 5969 6124
all 6125
all 6126
= 1455 298
+ 1043 1
= 6129 127
imp 6130 89
all 6131
imp 6132 89
imp 6133 1461
= 128 327
imp 6135 89
all 6136
imp 6137 89
= 1467 1156
= 169 2562
imp 6140 89
all 6141
imp 6142 89
imp 6143 292
all 6144
all 6145
* 3546 5
s 6147
= 297 6148
imp 6149 89
all 6150
imp 6151 89
* 1 6148
+ 6153 234
= 17 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
imp 6161 89
imp 6146 6162
imp 6163 89
imp 6164 89
imp 252 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 1547
imp 6174 89
imp 6175 89
imp 6139 6176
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
imp 6187 89
all 6188
imp 6189 89
imp 6138 6190
imp 6191 89
imp 6134 6192
imp 6193 89
= 6129 335
imp 6195 89
all 6196
imp 6197 89
imp 6198 191
= 336 327
imp 6200 89
all 6201
imp 6202 89
= 1578 1156
imp 6173 1621
imp 6205 89
imp 6206 89
imp 6204 6207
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
imp 6218 89
all 6219
imp 6220 89
imp 6203 6221
imp 6222 89
imp 6199 6223
imp 6224 89
+ 1921 1
= 6226 335
imp 6227 89
all 6228
imp 6229 89
imp 6230 216
= 336 1043
imp 6232 89
all 6233
imp 6234 89
= 1578 1157
= 169 2563
imp 6237 89
all 6238
imp 6239 89
imp 6240 292
all 6241
all 6242
s 3546
* 6244 5
s 6245
= 297 6246
imp 6247 89
all 6248
imp 6249 89
* 1 6246
+ 6251 234
= 17 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6250 6257
imp 6258 89
imp 6259 89
imp 6243 6260
imp 6261 89
imp 6262 89
imp 252 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 1695
imp 6272 89
imp 6273 89
imp 6236 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6235 6288
imp 6289 89
imp 6231 6290
imp 6291 89
imp 6225 6292
imp 6194 6293
imp 6128 6294
all 6295
all 6296
all 6297
spec 1723 127 2716
spec 6298 112 6299
spec 6127 1 6300
spec 5967 17 6301
spec 5843 5 6302
mp 1908 6303 2716
mp 2464 6304 2716
mp 5731 6305 2716
mp 5706 2716 6306
intro 6307
gen 6308
mp 1910 5681 6309
intro 6310
dne 6311
mp 2031 2716 6312
intro 6313
imp 1648 191
imp 1685 1621
imp 6316 89
imp 6317 89
imp 1650 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 785 6332
imp 6333 89
imp 6315 6334
imp 6335 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 6340 89
all 6341
imp 6342 89
imp 6343 1231
= 113 112
imp 6345 89
all 6346
imp 6347 89
= 1771 375
imp 1820 1288
imp 6350 89
imp 6351 89
imp 1070 6352
imp 6353 89
imp 6354 89
imp 6349 6355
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
imp 6348 6369
imp 6370 89
imp 6344 6371
imp 6372 89
imp 6343 1461
imp 1070 1823
imp 6375 89
imp 6376 89
imp 6349 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6348 6391
imp 6392 89
imp 6374 6393
imp 6394 89
= 336 127
imp 6396 89
all 6397
imp 6398 89
imp 6399 2139
= 128 127
imp 6401 89
all 6402
imp 6403 89
= 1467 337
imp 1796 2443
imp 6406 89
imp 6407 89
imp 6405 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6404 6422
imp 6423 89
imp 6400 6424
imp 6425 89
imp 6399 191
imp 1796 4871
imp 6428 89
imp 6429 89
imp 6405 6430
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
imp 6441 89
all 6442
imp 6443 89
imp 6404 6444
imp 6445 89
imp 6427 6446
imp 6447 89
imp 6448 2136
imp 6426 6449
= 297 234
imp 6451 89
all 6452
imp 6453 89
imp 6454 1461
= 4971 234
imp 6456 89
all 6457
imp 6458 89
= 4976 298
imp 1503 5252
imp 6461 89
imp 6462 89
imp 6460 6463
imp 6464 89
imp 6465 89
all 6466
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
imp 6459 6477
imp 6478 89
imp 6455 6479
imp 6480 89
imp 6454 191
imp 1503 5039
imp 6483 89
imp 6484 89
imp 6460 6485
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
imp 6459 6499
imp 6500 89
imp 6482 6501
imp 6502 89
imp 6503 104
imp 6481 6504
all 6505
= 3438 112
imp 6507 89
all 6508
imp 6509 89
imp 6510 1461
= 113 375
imp 6512 89
all 6513
imp 6514 89
= 1771 327
imp 3472 1823
imp 6517 89
imp 6518 89
imp 6516 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6515 6533
imp 6534 89
imp 6511 6535
imp 6536 89
imp 6510 191
imp 3472 1848
imp 6539 89
imp 6540 89
imp 6516 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6515 6555
imp 6556 89
imp 6538 6557
imp 6558 89
imp 6559 104
imp 6537 6560
all 6561
all 6562
spec 1874 17 2716
spec 6563 17 6564
spec 6506 5 6565
spec 6450 51 6566
= 7 127
imp 6568 89
all 6569
imp 6570 89
imp 6571 2139
= 1467 127
imp 1258 2443
imp 6574 89
imp 6575 89
imp 6573 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 853 6590
imp 6591 89
imp 6572 6592
imp 6593 89
subst 6594 112 17 2716 2716
mp 6395 6567 6595
spec 1901 17 2716
mp 6373 6596 6597
refl 5
law 6599
subst 6339 5 51 6598 6600
imp 1642 191
imp 1572 6602
imp 4959 191
imp 4932 6604
all 6605
spec 1760 112 2716
spec 6606 168 6607
spec 6603 1 6608
= 7 335
imp 6610 89
all 6611
imp 6612 89
subst 3378 112 17 2716 5133
spec 92 168 2716
subst 6613 17 112 6614 6615
mp 1906 6609 6616
mp 1972 6617 2716
subst 2426 1 0 6618 4742
add0 51
law 6620
subst 4268 0 1 6619 6621
subst 6338 51 5 6601 6622
refl 8
law 6624
subst 6337 8 51 6623 6625
imp 6613 1231
= 1578 127
imp 1614 1288
imp 6629 89
imp 6630 89
imp 1258 6631
imp 6632 89
imp 6633 89
imp 6628 6634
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
imp 5656 6648
imp 6649 89
imp 6627 6650
imp 6651 89
= 373 193
refl 168
law 6654
subst 6653 17 112 6614 6655
spec 1901 168 2716
subst 6652 168 373 6656 6657
subst 6336 51 8 6626 6658
mp 2031 2716 6659
intro 6660
mp 5648 6314 6661
intro 6662
dne 6663
mp 2031 2716 6664
intro 6665
= 13 0
imp 1460 191
imp 1503 4871
imp 6669 89
imp 6670 89
imp 1468 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 1466 6685
imp 6686 89
imp 6668 6687
imp 6688 89
imp 6689 191
imp 1460 6690
spec 6606 17 6607
spec 6691 5 6692
mp 1765 6693 2716
mp 1844 6694 2716
subst 6339 5 0 6695 6600
= 2 0
= 113 373
imp 6698 89
all 6699
imp 6700 89
imp 853 5664
imp 1460 6702
= 3438 5
imp 6704 89
all 6705
imp 6706 89
imp 108 6707
imp 4932 6708
all 6709
spec 125 373 2716
spec 6710 17 6711
spec 6703 168 6712
mp 1765 6713 2716
spec 102 17 2716
mp 6701 6714 6715
mp 1906 6609 6716
mp 1972 6717 2716
subst 2426 1 0 6718 4742
add0 0
law 6720
subst 6697 0 1 6719 6721
subst 6667 0 5 6696 6722
subst 6337 8 0 6723 6625
= 1644 5
imp 6725 89
all 6726
imp 6727 89
imp 6728 231
= 8 296
imp 6730 89
all 6731
imp 6732 89
= 233 299
imp 1685 412
imp 6735 89
imp 6736 89
imp 6734 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6733 6751
imp 6752 89
imp 6729 6753
imp 6754 89
imp 6728 6755
spec 435 373 2716
spec 6756 168 6757
= 1644 6
imp 6759 89
all 6760
imp 6761 89
imp 5664 6762
spec 175 373 2716
spec 6763 17 6764
mp 1765 6765 2716
mp 1977 6758 6766
subst 6336 0 8 6724 6767
mp 2031 2716 6768
intro 6769
mp 5646 6666 6770
intro 6771
dne 6772
intro 6773
intro 6774
gen 6775
gen 6776
gen 6777
gen 6778
mp 2037 5645 6779
intro 6780
spec 1031 1 2716
= 169 17
imp 6783 89
all 6784
imp 6785 89
imp 6786 1231
= 25 17
imp 6788 89
all 6789
imp 6790 89
= 1033 234
imp 1094 1288
imp 6793 89
imp 6794 89
imp 326 6795
imp 6796 89
imp 6797 89
imp 6792 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6791 6812
imp 6813 89
imp 6787 6814
imp 6815 89
* 52 51
= 6817 1
= 4436 5
+ 17 0
= 6820 17
= 1283 5
imp 6822 6373
imp 1341 6823
imp 1437 6824
imp 1437 6825
imp 6821 6826
+ 112 0
= 6828 112
= 297 378
imp 6830 89
all 6831
imp 6832 89
+ 383 234
= 17 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6833 6839
imp 6840 89
imp 6841 89
imp 372 6842
imp 6843 89
imp 6844 89
imp 252 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 2730 89
imp 372 6854
imp 6855 89
imp 6856 89
imp 252 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6399 1231
imp 1538 1288
imp 6867 89
imp 6868 89
imp 1796 6869
imp 6870 89
imp 6871 89
imp 6405 6872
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
imp 6404 6886
imp 6887 89
imp 6866 6888
imp 6889 89
imp 1284 6890
imp 1341 6891
imp 6865 6892
imp 6853 6893
imp 6829 6894
all 6895
+ 127 0
= 6897 127
imp 6454 1231
imp 5036 1288
imp 6900 89
imp 6901 89
imp 1503 6902
imp 6903 89
imp 6904 89
imp 6460 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6459 6919
imp 6920 89
imp 6899 6921
imp 6922 89
imp 1284 6923
imp 1341 6924
imp 365 6925
imp 1258 6926
imp 6898 6927
all 6928
all 6929
= 3438 375
imp 6931 89
all 6932
imp 6933 89
imp 6934 1231
= 1104 375
imp 6936 89
all 6937
imp 6938 89
= 1109 327
imp 1184 1288
imp 6941 89
imp 6942 89
imp 3472 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6939 6960
imp 6961 89
imp 6935 6962
imp 6963 89
imp 1284 6964
imp 403 6965
imp 1094 6966
imp 326 6967
imp 6792 6968
all 6969
all 6970
all 6971
= 1097 337
imp 6973 89
all 6974
imp 6975 89
imp 6976 1102
= 5975 337
imp 6978 89
all 6979
imp 6980 89
= 5980 253
imp 6005 1190
imp 6983 89
imp 6984 89
imp 1147 6985
imp 6986 89
imp 6987 89
imp 6982 6988
imp 6989 89
imp 6990 89
all 6991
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
imp 6981 7002
imp 7003 89
imp 6977 7004
imp 7005 89
imp 1096 7006
imp 403 7007
imp 1820 7008
imp 1070 7009
imp 6349 7010
all 7011
all 7012
all 7013
all 7014
= 3718 375
imp 7016 89
all 7017
imp 7018 89
imp 7019 1102
= 1104 298
imp 7021 89
all 7022
imp 7023 89
= 1109 1035
imp 3762 1193
imp 7026 89
imp 7027 89
imp 7025 7028
imp 7029 89
imp 7030 89
all 7031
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
imp 7024 7042
imp 7043 89
imp 7020 7044
imp 7045 89
imp 1096 7046
imp 403 7047
imp 1094 7048
imp 1796 7049
imp 4800 7050
all 7051
all 7052
all 7053
all 7054
all 7055
spec 1225 5 2716
spec 7056 5 7057
spec 7015 51 7058
spec 6972 0 7059
spec 6930 1 7060
spec 6896 1 7061
spec 6827 51 7062
add0 5
law 7064
mp 6819 7063 7065
mp 987 7066 2716
mp 987 7067 2716
mp 455 7068 2716
* 5 51
* 7070 51
= 7071 1
spec 53 1 2716
= 7071 52
refl 6817
law 7075
subst 7074 52 1 7073 7076
subst 7072 52 1 7073 7077
mp 6818 7069 7078
mp 6816 2716 7079
intro 7080
gen 7081
mp 1030 6782 7082
intro 7083
dne 7084
gen 7085
mp 1902 6781 7086
intro 7087
imp 3274 89
imp 295 7089
imp 7090 89
imp 7091 89
imp 252 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
spec 1031 127 2716
= 127 112
imp 403 89
all 7105
spec 1031 17 2716
= 234 127
= 69 193
imp 7109 89
all 7110
= 59 0
imp 7112 89
spec 198 59 2716
= 0 59
imp 469 4700
spec 189 0 2716
spec 7116 59 7117
= 456 148
imp 7119 89
all 7120
imp 7121 89
imp 469 7122
imp 716 7123
spec 476 5 2716
spec 7124 1 7125
imp 3905 89
imp 1510 7127
imp 7128 89
imp 7129 89
imp 252 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 469
spec 1726 375 2716
spec 7139 5 7140
mp 1820 7141 2716
mp 465 7126 7142
imp 2662 89
imp 334 7144
imp 7145 89
imp 7146 89
imp 252 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 469
spec 1726 112 2716
spec 7156 1 7157
mp 403 7158 2716
mp 469 7143 7159
mp 473 7118 7160
= 1 69
refl 59
law 7163
subst 7162 59 0 2716 7164
mp 7115 7161 7165
intro 7166
mp 7113 7114 7167
= 375 234
* 375 193
* 234 193
= 7170 7171
* 337 193
= 7173 7170
= 337 375
imp 7174 7175
* 298 193
= 7177 221
= 298 5
imp 7178 7179
all 7180
spec 229 375 2716
spec 7181 234 7182
spec 7176 1 7183
* 337 1
* 375 1
= 7185 7186
* 337 572
= 7188 1
* 69 375
* 234 69
* 572 337
= 7192 1
= 127 1
* 69 234
* 572 375
= 7196 1
* 17 234
* 5 7198
* 375 572
= 1 7200
= 7200 1
* 5 17
* 234 7203
* 17 112
* 375 7205
= 7206 1
* 234 17
* 5 7208
* 375 112
* 17 7210
= 7211 70
* 1 375
= 7186 7213
spec 66 234 2716
spec 7214 17 7215
refl 7209
law 7217
subst 7212 7208 7198 7216 7218
* 5 234
* 7220 17
* 17 375
* 7222 1
* 17 7186
= 7223 7224
* 148 1
* 112 59
= 7226 7227
all 7228
spec 86 5 2716
spec 7229 234 7230
spec 7225 17 7231
* 234 5
* 7233 17
* 375 17
* 7235 112
* 1 112
= 7236 7237
spec 7214 5 7215
refl 7234
law 7240
subst 7238 7233 7220 7239 7241
= 1 7236
* 7235 1
* 375 70
= 7244 7245
* 337 5
* 7247 1
* 337 59
= 7248 7249
all 7250
spec 86 234 2716
spec 7251 5 7252
spec 7246 17 7253
subst 7243 7234 7204 7254 7241
subst 7207 7234 7221 7242 7255
subst 7207 7221 7209 7232 7256
subst 7207 7209 7199 7219 7257
= 7200 7186
= 478 7237
spec 66 17 2716
spec 7260 5 7261
refl 7191
law 7263
subst 7259 69 7203 7262 7264
subst 7202 7204 7199 7258 7265
subst 7201 7191 7199 7266 7264
* 7203 234
* 7205 1
* 17 478
= 7269 7270
spec 7229 17 7230
spec 7271 234 7272
= 7196 7213
refl 7195
law 7275
subst 7274 69 7203 7262 7276
subst 7197 7268 7199 7273 7277
subst 7197 7199 7191 7267 7278
= 1 7196
= 3438 1478
imp 7281 89
all 7282
imp 7283 89
+ 1483 375
= 17 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7284 7290
imp 7291 89
imp 7292 89
imp 1475 7293
imp 7294 89
imp 7295 89
imp 252 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
= 5810 298
= 6129 298
imp 7306 89
all 7307
imp 7308 89
= 234 0
imp 7309 7310
+ 298 1
= 7312 327
imp 7313 89
all 7314
imp 7315 89
+ 1035 112
= 7317 1156
= 336 3737
imp 7319 89
all 7320
imp 7321 89
+ 3742 127
= 17 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7322 7328
imp 7329 89
imp 7330 89
imp 3735 7331
imp 7332 89
imp 7333 89
imp 252 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
* 59 327
= 7343 17
imp 7344 89
imp 403 7345
imp 7346 89
imp 7347 89
imp 7342 7348
imp 7349 89
imp 7350 89
imp 6173 7351
imp 7352 89
imp 7353 89
imp 7318 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7316 7368
imp 7369 89
imp 7311 7370
imp 7371 89
+ 1511 1
= 7373 327
imp 7374 89
all 7375
imp 7376 89
= 375 0
imp 7377 7378
+ 327 1
= 7380 253
imp 7381 89
all 7382
imp 7383 89
+ 1156 112
= 7385 1119
= 297 2172
imp 7387 89
all 7388
imp 7389 89
+ 2177 234
= 17 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7390 7396
imp 7397 89
imp 7398 89
imp 2168 7399
imp 7400 89
imp 7401 89
imp 252 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
= 336 6148
imp 7411 89
all 7412
imp 7413 89
+ 6153 127
= 17 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7414 7420
imp 7421 89
imp 7422 89
imp 6146 7423
imp 7424 89
imp 7425 89
imp 252 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
* 59 253
= 7435 17
imp 7436 89
imp 403 7437
imp 7438 89
imp 7439 89
imp 7434 7440
imp 7441 89
imp 7442 89
imp 7410 7443
imp 7444 89
imp 7445 89
imp 7386 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7384 7460
imp 7461 89
imp 7379 7462
imp 7463 89
+ 298 234
= 7465 327
= 1097 1159
imp 7467 89
all 7468
imp 7469 89
+ 1164 337
= 17 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
imp 7478 89
imp 1155 7479
imp 7480 89
imp 7481 89
imp 252 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
* 478 375
= 7491 127
imp 7100 7492
imp 7304 7493
imp 7490 7494
imp 7466 7495
imp 7464 7496
= 2853 253
imp 7498 89
all 7499
imp 7500 89
= 337 0
imp 7501 7502
= 2155 1035
imp 7504 89
all 7505
imp 7506 89
= 2160 1148
* 59 1035
= 7509 17
imp 7510 89
imp 403 7511
imp 7512 89
imp 7513 89
imp 2197 7514
imp 7515 89
imp 7516 89
imp 2887 7517
imp 7518 89
imp 7519 89
imp 7508 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7507 7534
imp 7535 89
imp 7503 7536
imp 7537 89
+ 327 375
= 7539 253
= 3718 1122
imp 7541 89
all 7542
imp 7543 89
+ 1127 298
= 17 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7544 7550
imp 7551 89
imp 7552 89
imp 1118 7553
imp 7554 89
imp 7555 89
imp 252 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 3664 89
imp 1042 7565
imp 7566 89
imp 7567 89
imp 252 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
= 3397 234
imp 7576 7577
imp 1184 7578
imp 7564 7579
imp 7540 7580
imp 7538 7581
all 7582
= 2059 1035
imp 7584 89
all 7585
imp 7586 89
= 298 0
imp 7587 7588
= 2548 1156
imp 7590 89
all 7591
imp 7592 89
= 2553 1111
* 59 1156
= 7595 17
imp 7596 89
imp 403 7597
imp 7598 89
imp 7599 89
imp 2590 7600
imp 7601 89
imp 7602 89
imp 2106 7603
imp 7604 89
imp 7605 89
imp 7594 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7593 7620
imp 7621 89
imp 7589 7622
imp 7623 89
+ 253 337
= 7625 1035
imp 7138 1186
imp 6005 7627
imp 3762 7628
imp 7626 7629
imp 7624 7630
all 7631
all 7632
= 2469 1156
imp 7634 89
all 7635
imp 7636 89
= 327 0
imp 7637 7638
+ 1156 1
= 7640 1119
imp 7641 89
all 7642
imp 7643 89
+ 1111 112
= 7645 2169
= 336 2081
imp 7647 89
all 7648
imp 7649 89
+ 2086 127
= 17 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7650 7656
imp 7657 89
imp 7658 89
imp 2077 7659
imp 7660 89
imp 7661 89
imp 252 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
* 59 1119
= 7671 17
imp 7672 89
imp 403 7673
imp 7674 89
imp 7675 89
imp 7670 7676
imp 7677 89
imp 7678 89
imp 2516 7679
imp 7680 89
imp 7681 89
imp 7646 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7644 7696
imp 7697 89
imp 7639 7698
imp 7699 89
imp 403 7344
imp 7342 7701
imp 6173 7702
imp 7318 7703
imp 7700 7704
all 7705
all 7706
all 7707
= 3107 1119
imp 7709 89
all 7710
imp 7711 89
imp 7712 1102
+ 1119 1
= 7714 1148
imp 7715 89
all 7716
imp 7717 89
+ 2169 112
= 7719 2562
= 336 2491
imp 7721 89
all 7722
imp 7723 89
+ 2496 127
= 17 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7724 7730
imp 7731 89
imp 7732 89
imp 2487 7733
imp 7734 89
imp 7735 89
imp 252 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 1190
imp 7745 89
imp 7746 89
imp 3153 7747
imp 7748 89
imp 7749 89
imp 7720 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7718 7764
imp 7765 89
imp 7713 7766
imp 7767 89
imp 7434 1443
imp 7410 7769
imp 7386 7770
imp 7768 7771
all 7772
all 7773
all 7774
all 7775
imp 3551 1102
imp 3593 1193
imp 7778 89
imp 7779 89
imp 3557 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 3556 7794
imp 7795 89
imp 7777 7796
imp 7797 89
= 1033 1148
imp 2887 1444
imp 7799 7800
imp 7798 7801
all 7802
all 7803
all 7804
all 7805
all 7806
spec 1453 298 2716
spec 7807 337 7808
spec 7776 234 7809
spec 7708 127 7810
spec 7633 112 7811
spec 7583 17 7812
spec 7497 5 7813
mp 7372 7814 2716
mp 7305 7815 2716
mp 7304 7816 2716
mp 1796 7817 2716
mp 365 7818 2716
subst 7280 7195 112 7819 7276
subst 7194 7195 7191 7279 7820
imp 7309 7378
imp 7342 7440
imp 7823 89
imp 7824 89
imp 6173 7825
imp 7826 89
imp 7827 89
imp 7318 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7316 7842
imp 7843 89
imp 7822 7844
imp 7845 89
imp 7377 7502
imp 7434 7514
imp 7848 89
imp 7849 89
imp 7410 7850
imp 7851 89
imp 7852 89
imp 7386 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7384 7867
imp 7868 89
imp 7847 7869
imp 7870 89
* 478 337
= 7872 127
imp 7100 7873
imp 7304 7874
imp 7490 7875
imp 7466 7876
imp 7871 7877
imp 7501 7588
imp 2197 7600
imp 7880 89
imp 7881 89
imp 2887 7882
imp 7883 89
imp 7884 89
imp 7508 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7507 7899
imp 7900 89
imp 7879 7901
imp 7902 89
= 1185 234
imp 7576 7904
imp 1184 7905
imp 7564 7906
imp 7540 7907
imp 7903 7908
all 7909
imp 7587 7638
imp 2590 7676
imp 7912 89
imp 7913 89
imp 2106 7914
imp 7915 89
imp 7916 89
imp 7594 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7593 7931
imp 7932 89
imp 7911 7933
imp 7934 89
imp 7138 7344
imp 6005 7936
imp 3762 7937
imp 7626 7938
imp 7935 7939
all 7940
all 7941
= 253 0
imp 7637 7943
* 59 1148
= 7945 17
imp 7946 89
imp 403 7947
imp 7948 89
imp 7949 89
imp 7670 7950
imp 7951 89
imp 7952 89
imp 2516 7953
imp 7954 89
imp 7955 89
imp 7646 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7644 7970
imp 7971 89
imp 7944 7972
imp 7973 89
imp 403 7436
imp 7342 7975
imp 6173 7976
imp 7318 7977
imp 7974 7978
all 7979
all 7980
all 7981
spec 7776 375 7809
spec 7982 127 7983
spec 7942 112 7984
spec 7910 17 7985
spec 7878 5 7986
mp 7846 7987 2716
mp 7305 7988 2716
mp 7304 7989 2716
mp 1796 7990 2716
mp 365 7991 2716
subst 7193 112 7191 7821 7992
* 5 7222
= 1 7192
* 7203 375
spec 7271 375 7272
* 1 337
= 7192 7998
refl 7190
law 8000
subst 7999 69 7203 7262 8001
subst 7193 7996 7994 7997 8002
subst 7995 7190 7994 8003 8001
* 375 7203
* 337 7205
= 8006 1
* 5 7235
* 337 112
* 17 8009
= 8010 70
= 7185 7998
spec 66 375 2716
spec 8012 17 8013
refl 8008
law 8015
subst 8011 7235 7222 8014 8016
* 5 375
* 8018 17
* 17 337
* 8020 1
* 17 7185
= 8021 8022
spec 7229 375 7230
spec 8023 17 8024
* 375 5
* 8026 17
* 337 17
* 8028 112
= 8029 7237
spec 8012 5 8013
refl 8027
law 8032
subst 8030 8026 8018 8031 8033
= 1 8029
* 8028 1
* 337 70
= 8036 8037
* 298 5
* 8039 1
* 298 59
= 8040 8041
all 8042
spec 86 375 2716
spec 8043 5 8044
spec 8038 17 8045
subst 8035 8027 8005 8046 8033
subst 8007 8027 8019 8034 8047
subst 8007 8019 8008 8025 8048
subst 8007 8008 7994 8017 8049
= 7188 7185
* 375 69
refl 8052
law 8053
subst 8051 69 7203 7262 8054
subst 7189 8005 7994 8050 8055
subst 7189 7994 7190 8004 8056
subst 7189 7190 7191 7993 8057
subst 7187 69 193 2716 8058
mp 7172 7184 8059
mp 7169 2716 8060
intro 8061
gen 8062
mp 7111 7168 8063
intro 8064
dne 8065
mp 7108 2716 8066
intro 8067
gen 8068
mp 7106 7107 8069
intro 8070
dne 8071
mp 7104 2716 8072
intro 8073
gen 8074
mp 7102 7103 8075
intro 8076
dne 8077
mp 5647 2716 8078
intro 8079
gen 8080
mp 7102 7103 8081
intro 8082
dne 8083
mp 37 2716 8084
intro 8085
gen 8086
mp 1769 5673 8087
intro 8088
dne 8089
mp 104 2716 8090
intro 8091
spec 6691 1 6692
mp 1765 8093 2716
mp 1869 8094 2716
subst 2426 1 0 8095 4742
subst 2136 0 1 8096 6695
mp 104 2716 8097
intro 8098
mp 5646 8092 8099
intro 8100
dne 8101
intro 8102
intro 8103
gen 8104
gen 8105
gen 8106
gen 8107
mp 1875 7088 8108
intro 8109
mp 1732 2716 2716
intro 8111
intro 8112
mp 1755 2716 8113
intro 8114
dne 8115
mp 1731 8116 2716
intro 8117
intro 8118
gen 8119
gen 8120
gen 8121
mp 1761 8110 8122
intro 8123
imp 1368 469
all 8125
imp 1726 8126
all 8127
imp 1341 469
all 8129
ind 1726
spec 1343 1 2716
mp 1341 8132 2716
subst 2426 1 51 8133 4742
spec 460 0 2716
subst 469 51 1 8134 8135
intro 8136
gen 8137
mp 8130 8131 8138
= 169 338
imp 8140 89
all 8141
imp 8142 89
imp 8143 292
all 8144
all 8145
* 1643 5
s 8147
= 374 8148
imp 8149 89
all 8150
imp 8151 89
* 1 8148
+ 8153 112
= 17 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8152 8159
imp 8160 89
imp 8161 89
imp 8146 8162
imp 8163 89
imp 8164 89
imp 252 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
= 5 527
imp 8174 89
imp 403 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8173 8180
spec 1412 5 2716
spec 8181 1 8182
mp 1368 8183 2716
subst 6339 5 1403 2716 6600
= 456 335
imp 8186 89
all 8187
imp 8188 89
= 456 786
imp 8190 89
all 8191
imp 8192 89
imp 469 8193
imp 8189 8194
spec 476 168 2716
spec 8195 1 8196
spec 460 17 2716
mp 4558 8197 8198
imp 403 469
spec 8200 1 2716
mp 1402 8201 2716
mp 469 8199 8202
subst 469 1403 5 8185 8203
intro 8204
mp 1404 2716 2716
intro 8206
intro 8207
mp 1406 2716 8208
intro 8209
dne 8210
mp 1404 8205 8211
intro 8212
mp 1402 2716 2716
intro 8214
intro 8215
mp 1406 2716 8216
intro 8217
dne 8218
mp 1402 8213 8219
intro 8220
mp 1407 8221 2716
mp 465 2716 8222
intro 8223
gen 8224
mp 1409 8184 8225
intro 8226
dne 8227
intro 8228
gen 8229
intro 8230
gen 8231
mp 8128 8139 8232
mp 1727 8124 8233
intro 8234
imp 5802 5094
imp 5308 5107
imp 8237 89
imp 8238 89
imp 5012 8239
imp 8240 89
imp 8241 89
imp 5809 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 5808 8256
imp 8257 89
imp 8236 8258
imp 8259 89
+ 112 17
= 8261 0
imp 5933 8262
+ 337 375
* 59 8264
= 8265 17
imp 8266 89
imp 403 8267
imp 8268 89
imp 8269 89
imp 5905 8270
imp 8271 89
imp 8272 89
imp 5378 8273
imp 8274 89
imp 8275 89
imp 5939 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 5938 8290
imp 8291 89
imp 8263 8292
imp 8293 89
imp 6092 4331
+ 298 337
* 59 8296
= 8297 17
imp 8298 89
imp 403 8299
imp 8300 89
imp 8301 89
imp 6064 8302
imp 8303 89
imp 8304 89
imp 5513 8305
imp 8306 89
imp 8307 89
imp 6098 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 6097 8322
imp 8323 89
imp 8295 8324
imp 8325 89
* 296 1
* 377 8327
* 8328 233
* 338 17
= 8329 8330
* 299 112
s 8332
+ 8333 1
= 8334 4379
imp 8335 89
all 8336
imp 8337 89
+ 4384 8332
= 17 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
imp 8346 89
imp 4376 8347
imp 8348 89
imp 8349 89
imp 252 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
* 1043 127
s 8359
+ 8360 1
= 8361 1923
imp 8362 89
all 8363
imp 8364 89
+ 1928 8359
= 17 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8365 8371
imp 8372 89
imp 8373 89
imp 1920 8374
imp 8375 89
imp 8376 89
imp 252 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
* 1511 234
s 8386
+ 8387 1
= 8388 1589
imp 8389 89
all 8390
imp 8391 89
+ 1594 8386
= 17 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 8392 8398
imp 8399 89
imp 8400 89
imp 1586 8401
imp 8402 89
imp 8403 89
imp 252 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
+ 376 296
= 8413 338
+ 338 376
= 8415 299
* 1476 375
s 8417
+ 8418 1
= 8419 1660
imp 8420 89
all 8421
imp 8422 89
+ 1665 8417
= 17 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8423 8429
imp 8430 89
imp 8431 89
imp 1657 8432
imp 8433 89
imp 8434 89
imp 252 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
= 374 1923
imp 8444 89
all 8445
imp 8446 89
+ 1928 112
= 17 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8447 8453
imp 8454 89
imp 8455 89
imp 1920 8456
imp 8457 89
imp 8458 89
imp 252 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
* 8330 1
* 8468 1686
= 8469 8332
= 6226 299
imp 8471 89
all 8472
imp 8473 89
= 1686 0
imp 8474 8475
= 3718 1043
imp 8477 89
all 8478
imp 8479 89
+ 1476 112
= 8481 1157
= 336 5488
imp 8483 89
all 8484
imp 8485 89
+ 5493 127
= 17 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8486 8492
imp 8493 89
imp 8494 89
imp 5485 8495
imp 8496 89
imp 8497 89
imp 252 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
+ 327 298
* 59 8507
= 8508 17
imp 8509 89
imp 403 8510
imp 8511 89
imp 8512 89
imp 8506 8513
imp 8514 89
imp 8515 89
imp 6271 8516
imp 8517 89
imp 8518 89
imp 8482 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8480 8533
imp 8534 89
imp 8476 8535
imp 8536 89
imp 8470 8537
imp 8467 8538
imp 8412 8539
imp 8443 8540
imp 8416 8541
+ 299 338
= 8543 1043
* 1157 337
s 8545
+ 8546 1
= 8547 4987
imp 8548 89
all 8549
imp 8550 89
+ 4992 8545
= 17 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8551 8557
imp 8558 89
imp 8559 89
imp 4984 8560
imp 8561 89
imp 8562 89
imp 252 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
= 374 1589
imp 8572 89
all 8573
imp 8574 89
+ 1594 112
= 17 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8575 8581
imp 8582 89
imp 8583 89
imp 1586 8584
imp 8585 89
imp 8586 89
imp 252 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
= 5102 8359
+ 1587 1
= 8597 1043
imp 8598 89
all 8599
imp 8600 89
= 5101 0
imp 8601 8602
= 6129 1511
imp 8604 89
all 8605
imp 8606 89
+ 1157 112
= 8608 1120
= 169 2079
imp 8610 89
all 8611
imp 8612 89
imp 8613 292
all 8614
all 8615
s 2170
* 8617 5
s 8618
= 297 8619
imp 8620 89
all 8621
imp 8622 89
* 1 8619
+ 8624 234
= 17 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8623 8630
imp 8631 89
imp 8632 89
imp 8616 8633
imp 8634 89
imp 8635 89
imp 252 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
= 336 6246
imp 8645 89
all 8646
imp 8647 89
+ 6251 127
= 17 8649
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 8648 8654
imp 8655 89
imp 8656 89
imp 6243 8657
imp 8658 89
imp 8659 89
imp 252 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
+ 253 327
* 59 8669
= 8670 17
imp 8671 89
imp 403 8672
imp 8673 89
imp 8674 89
imp 8668 8675
imp 8676 89
imp 8677 89
imp 8644 8678
imp 8679 89
imp 8680 89
imp 8609 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8607 8695
imp 8696 89
imp 8603 8697
imp 8698 89
imp 8596 8699
imp 8595 8700
imp 5308 8701
imp 8571 8702
imp 8544 8703
all 8704
+ 1043 299
= 8706 1511
= 374 1660
imp 8708 89
all 8709
imp 8710 89
+ 1665 112
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 89
imp 1657 8720
imp 8721 89
imp 8722 89
imp 252 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
+ 1658 1
= 8732 1511
imp 8733 89
all 8734
imp 8735 89
= 8264 0
imp 8736 8737
= 7373 1476
imp 8739 89
all 8740
imp 8741 89
+ 1120 112
= 8743 3106
= 169 2489
imp 8745 89
all 8746
imp 8747 89
imp 8748 292
all 8749
all 8750
s 2563
* 8752 5
s 8753
= 297 8754
imp 8755 89
all 8756
imp 8757 89
* 1 8754
+ 8759 234
= 17 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8758 8765
imp 8766 89
imp 8767 89
imp 8751 8768
imp 8769 89
imp 8770 89
imp 252 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
= 336 8619
imp 8780 89
all 8781
imp 8782 89
+ 8624 127
= 17 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8783 8789
imp 8790 89
imp 8791 89
imp 8616 8792
imp 8793 89
imp 8794 89
imp 252 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
+ 1035 253
* 59 8804
= 8805 17
imp 8806 89
imp 403 8807
imp 8808 89
imp 8809 89
imp 8803 8810
imp 8811 89
imp 8812 89
imp 8779 8813
imp 8814 89
imp 8815 89
imp 8744 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8742 8830
imp 8831 89
imp 8738 8832
imp 8833 89
imp 8266 8834
imp 8731 8835
imp 5905 8836
imp 5378 8837
imp 8707 8838
all 8839
all 8840
+ 4985 1
= 8842 1476
imp 8843 89
all 8844
imp 8845 89
= 8296 0
imp 8846 8847
= 2853 1157
imp 8849 89
all 8850
imp 8851 89
+ 3106 112
= 8853 3546
= 169 3126
imp 8855 89
all 8856
imp 8857 89
imp 8858 292
all 8859
all 8860
s 2079
* 8862 5
s 8863
= 297 8864
imp 8865 89
all 8866
imp 8867 89
* 1 8864
+ 8869 234
= 17 8870
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8868 8875
imp 8876 89
imp 8877 89
imp 8861 8878
imp 8879 89
imp 8880 89
imp 252 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
= 336 8754
imp 8890 89
all 8891
imp 8892 89
+ 8759 127
= 17 8894
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 8893 8899
imp 8900 89
imp 8901 89
imp 8751 8902
imp 8903 89
imp 8904 89
imp 252 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
+ 1156 1035
* 59 8914
= 8915 17
imp 8916 89
imp 403 8917
imp 8918 89
imp 8919 89
imp 8913 8920
imp 8921 89
imp 8922 89
imp 8889 8923
imp 8924 89
imp 8925 89
imp 8854 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8852 8940
imp 8941 89
imp 8848 8942
imp 8943 89
imp 8298 8944
imp 403 8945
imp 6064 8946
imp 5513 8947
imp 6098 8948
all 8949
all 8950
all 8951
+ 5351 1
= 8953 1157
imp 8954 89
all 8955
imp 8956 89
imp 8957 1102
= 2059 1120
imp 8959 89
all 8960
imp 8961 89
+ 3546 112
= 8963 2170
= 169 3566
imp 8965 89
all 8966
imp 8967 89
imp 8968 292
all 8969
all 8970
s 2489
* 8972 5
s 8973
= 297 8974
imp 8975 89
all 8976
imp 8977 89
* 1 8974
+ 8979 234
= 17 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8978 8985
imp 8986 89
imp 8987 89
imp 8971 8988
imp 8989 89
imp 8990 89
imp 252 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
= 336 8864
imp 9000 89
all 9001
imp 9002 89
+ 8869 127
= 17 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
imp 9011 89
imp 8861 9012
imp 9013 89
imp 9014 89
imp 252 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 1190
imp 9024 89
imp 9025 89
imp 8999 9026
imp 9027 89
imp 9028 89
imp 8964 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 8962 9043
imp 9044 89
imp 8958 9045
imp 9046 89
imp 1096 9047
imp 403 9048
imp 8506 9049
imp 6271 9050
imp 8482 9051
all 9052
all 9053
all 9054
all 9055
= 1033 1120
+ 5486 1
= 9058 375
imp 9059 89
all 9060
imp 9061 89
imp 9062 1102
= 1104 3106
imp 9064 89
all 9065
imp 9066 89
= 1109 2563
= 169 3807
imp 9069 89
all 9070
imp 9071 89
imp 9072 292
all 9073
all 9074
s 3126
* 9076 5
s 9077
= 297 9078
imp 9079 89
all 9080
imp 9081 89
* 1 9078
+ 9083 234
= 17 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9082 9089
imp 9090 89
imp 9091 89
imp 9075 9092
imp 9093 89
imp 9094 89
imp 252 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 1193
imp 9104 89
imp 9105 89
imp 9068 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9067 9120
imp 9121 89
imp 9063 9122
imp 9123 89
imp 1096 9124
imp 403 9125
imp 1094 9126
imp 8644 9127
imp 9057 9128
all 9129
all 9130
all 9131
all 9132
all 9133
spec 1225 338 2716
spec 9134 376 9135
spec 9056 233 9136
spec 8952 296 9137
spec 8841 8330 9138
spec 8705 377 9139
spec 8542 8327 9140
= 8415 1
+ 376 234
s 9143
+ 338 375
s 9145
= 9146 193
refl 9144
law 9148
subst 9147 9143 337 2716 9149
+ 234 375
+ 51 9151
+ 51 9152
= 1 9146
= 9146 1
+ 9152 51
+ 375 337
+ 51 9157
+ 9158 51
= 9159 1
+ 9151 51
+ 51 9161
+ 9157 51
+ 51 9163
= 9164 456
= 9163 1
+ 51 375
+ 234 9167
+ 375 456
+ 51 1104
= 9169 9170
+ 337 8
+ 5 5975
= 9172 9173
all 9174
spec 34 234 2716
spec 9175 51 9176
spec 9171 375 9177
+ 375 51
+ 234 9179
+ 337 51
+ 375 9181
= 9182 1104
+ 1 337
= 5975 9184
spec 15 375 2716
spec 9185 51 9186
refl 9180
law 9188
subst 9183 9179 9167 9187 9189
+ 9157 1
+ 375 5975
= 9191 9192
+ 337 5
+ 9194 1
= 9195 9172
all 9196
spec 23 234 2716
spec 9197 375 9198
spec 9193 51 9199
subst 9166 9180 9168 9190 9200
subst 9166 9168 9152 9178 9201
refl 9162
law 9203
subst 9165 9161 9152 9202 9204
+ 9158 1
+ 51 9191
= 9206 9207
+ 51 5
+ 9209 1
+ 51 8
= 9210 9211
all 9212
spec 23 51 2716
spec 9213 9151 9214
spec 9208 51 9215
subst 9160 9162 9153 9205 9216
s 9152
= 1 9159
+ 9152 0
s 9220
+ 9158 0
s 9222
= 9223 193
add0 9152
law 9225
refl 9221
law 9227
subst 9224 9220 9152 9226 9228
addS 9152 0
law 9230
subst 9160 9221 9218 9229 9231
refl 9156
law 9233
subst 9219 9156 9218 9232 9234
= 9145 1
+ 9167 234
+ 51 337
+ 9238 375
= 9239 1
+ 51 5101
+ 51 8264
= 9242 456
spec 9185 234 9186
refl 9241
law 9245
subst 9243 5101 9151 9244 9246
+ 9238 1
+ 51 5975
= 9248 9249
spec 9213 375 9214
spec 9250 234 9251
subst 9240 9241 9152 9247 9252
+ 1 375
= 9145 9254
= 338 1
= 1 9181
= 9181 1
+ 375 0
s 9259
+ 337 0
s 9261
= 9262 193
add0 375
law 9264
refl 9260
law 9266
subst 9263 9259 375 9265 9267
addS 375 0
law 9269
subst 9258 9260 376 9268 9270
refl 9179
law 9272
subst 9257 9179 376 9271 9273
subst 9256 9179 9167 9187 9274
refl 9143
law 9276
subst 9255 376 9167 9275 9277
subst 9236 9237 9152 9253 9278
subst 9147 9143 9152 9279 9149
subst 9155 9218 9156 9235 9280
subst 9155 9156 9153 9217 9281
subst 9154 9144 9153 9282 9149
+ 51 234
+ 9167 9284
+ 9238 9167
= 9286 1
+ 375 9284
+ 51 9288
+ 337 9167
+ 51 9290
= 9291 456
= 9290 1
+ 337 456
= 9294 9249
+ 298 8
+ 5 7312
= 9296 9297
all 9298
spec 34 375 2716
spec 9299 51 9300
spec 9295 234 9301
subst 9293 9241 9152 9247 9302
refl 9289
law 9304
subst 9292 9288 9152 9303 9305
spec 9250 9284 9251
subst 9287 9289 9153 9306 9307
+ 9167 296
+ 9238 376
= 9310 9248
= 376 1
+ 234 51
= 1104 9254
spec 15 234 2716
spec 9314 51 9315
= 1 9179
= 9179 1
+ 234 0
s 9319
= 9260 193
add0 234
law 9322
refl 9320
law 9324
subst 9321 9319 234 9323 9325
addS 234 0
law 9327
subst 9318 9320 296 9326 9328
refl 9313
law 9330
subst 9317 9313 296 9329 9331
subst 9312 9313 9284 9316 9332
refl 9309
law 9334
subst 9311 296 9284 9333 9335
+ 1 376
= 8415 9337
refl 8413
law 9339
subst 9338 376 9167 9275 9340
subst 9142 9309 9285 9336 9341
subst 9142 9285 9153 9308 9342
subst 9142 9153 9144 9283 9343
subst 9142 9144 338 9150 9344
mp 8414 9141 9345
= 374 1478
imp 9347 89
all 9348
imp 9349 89
+ 1483 112
= 17 9351
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 9350 9356
imp 9357 89
imp 9358 89
imp 1475 9359
imp 9360 89
imp 9361 89
imp 252 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
* 1476 112
s 9371
+ 9372 1
= 9373 1660
imp 9374 89
all 9375
imp 9376 89
+ 1665 9371
= 17 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 9377 9383
imp 9384 89
imp 9385 89
imp 1657 9386
imp 9387 89
imp 9388 89
imp 252 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9370 9397
spec 1027 337 2716
spec 9398 17 9399
mp 1796 9400 2716
mp 8412 9346 9401
* 1511 112
s 9403
+ 9404 1
= 9405 1589
imp 9406 89
all 9407
imp 9408 89
+ 1594 9403
= 17 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9409 9415
imp 9416 89
imp 9417 89
imp 1586 9418
imp 9419 89
imp 9420 89
imp 252 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 7138 9429
spec 1027 375 2716
spec 9430 5 9431
mp 1820 9432 2716
mp 8385 9402 9433
* 1043 112
s 9435
+ 9436 1
= 9437 1923
imp 9438 89
all 9439
imp 9440 89
+ 1928 9435
= 17 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9441 9447
imp 9448 89
imp 9449 89
imp 1920 9450
imp 9451 89
imp 9452 89
imp 252 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 7576 9461
spec 1027 234 2716
spec 9462 1 9463
mp 7100 9464 2716
mp 8358 9434 9465
* 8330 377
* 9467 1686
= 9468 1
* 5 8327
* 9470 127
* 376 9471
* 377 1
* 9473 112
* 296 9474
+ 9472 9475
* 17 377
* 9477 234
* 338 9478
* 8330 5
* 9480 127
* 376 9481
+ 9479 9482
= 9483 1
* 376 17
* 296 17
+ 9485 9486
* 338 112
* 376 112
+ 9488 9489
* 193 112
= 9490 9491
= 1 298
= 1 9145
subst 9494 9143 337 2716 9277
refl 337
law 9496
subst 9493 337 9143 9495 9497
= 9490 1
+ 7198 7222
+ 17 9500
+ 17 9501
* 9144 17
* 9146 112
= 1 9504
= 9504 1
* 9153 17
+ 51 9158
* 9508 112
= 9509 1
* 51 17
* 9152 17
+ 9511 9512
* 51 112
* 9158 112
+ 9514 9515
= 9516 1
+ 17 9512
+ 112 9515
= 9519 113
= 9515 1
* 9151 17
+ 9511 9522
* 9157 112
+ 9514 9524
= 9525 1
+ 17 9522
+ 112 9524
= 9528 113
= 9524 1
+ 7208 7235
+ 7210 8009
= 9532 1
+ 7198 7235
* 112 375
+ 9535 8009
+ 9535 1
= 9536 9537
refl 9534
law 9539
subst 9538 7235 7222 8014 9540
+ 1 8009
= 9532 9542
refl 9531
law 9544
subst 9543 7208 7198 7216 9545
subst 9533 9534 9500 9541 9546
* 9157 1
+ 7186 7185
= 9548 9549
* 9194 1
+ 7185 59
= 9551 9552
all 9553
spec 80 234 2716
spec 9554 375 9555
spec 9550 17 9556
subst 9530 9531 9500 9547 9557
refl 9527
law 9559
subst 9529 9522 9500 9558 9560
+ 1 9524
= 9525 9562
spec 56 17 2716
refl 9523
law 9565
subst 9563 9511 17 9564 9566
subst 9526 9527 9501 9561 9567
* 9158 1
+ 55 9548
= 9569 9570
* 9209 1
+ 55 59
= 9572 9573
all 9574
spec 80 51 2716
spec 9575 9151 9576
spec 9571 17 9577
subst 9521 9523 9501 9568 9578
refl 9518
law 9580
subst 9520 9512 9501 9579 9581
+ 1 9515
= 9516 9583
refl 9513
law 9585
subst 9584 9511 17 9564 9586
subst 9517 9518 9502 9582 9587
* 9508 1
+ 55 9569
= 9589 9590
spec 9575 9152 9576
spec 9591 17 9592
subst 9510 9513 9502 9588 9593
= 9504 7237
refl 9503
law 9596
subst 9595 9144 9153 9282 9597
subst 9506 9507 9502 9594 9598
subst 9505 9503 9502 9599 9597
+ 17 7222
+ 17 7198
+ 9601 9602
* 112 337
+ 112 9604
+ 112 9535
+ 9605 9606
= 9607 1
+ 7222 9602
+ 17 9609
+ 9604 9606
+ 112 9611
= 9612 113
= 9611 1
+ 7222 7198
+ 17 9615
+ 9604 9535
+ 112 9617
= 9618 113
+ 9604 1
+ 1 9604
= 9620 9621
spec 15 7222 2716
spec 9622 7198 9623
refl 9616
law 9625
subst 9619 9615 9500 9624 9626
+ 9604 113
+ 112 9620
= 9628 9629
* 127 298
+ 9631 8
+ 9631 1
+ 5 9633
= 9632 9634
all 9635
spec 34 7222 2716
spec 9636 17 9637
spec 9630 7198 9638
subst 9614 9616 9501 9627 9639
refl 9610
law 9641
subst 9613 9609 9501 9640 9642
+ 9605 1
= 9644 9629
+ 127 5
+ 9646 1
+ 127 8
= 9647 9648
all 9649
spec 23 17 2716
spec 9650 7222 9651
spec 9645 9602 9652
subst 9608 9610 9502 9643 9653
+ 9601 9486
+ 9605 9489
= 9656 9644
= 9489 1
* 9284 17
* 9167 112
= 9660 1
+ 9511 7208
+ 9514 7210
= 9663 1
+ 17 7208
+ 112 7210
= 9666 113
refl 9665
law 9668
subst 9667 7208 7198 7216 9669
+ 1 7210
= 9663 9671
refl 9662
law 9673
subst 9672 9511 17 9564 9674
subst 9664 9665 9602 9670 9675
* 9167 1
+ 55 7186
= 9677 9678
spec 9575 234 9576
spec 9679 17 9680
subst 9661 9662 9602 9676 9681
= 9489 7237
refl 9486
law 9684
subst 9683 296 9284 9333 9685
subst 9658 9659 9602 9682 9686
refl 9655
law 9688
subst 9657 9486 9602 9687 9689
+ 1 9489
= 9490 9691
= 9488 1
* 9167 17
* 9238 112
= 9695 1
+ 9511 7235
+ 9514 8009
= 9698 1
+ 17 7235
+ 112 8009
= 9701 113
refl 9700
law 9703
subst 9702 7235 7222 8014 9704
= 9698 9542
refl 9697
law 9707
subst 9706 9511 17 9564 9708
subst 9699 9700 9601 9705 9709
* 9238 1
+ 55 7185
= 9711 9712
spec 9575 375 9576
spec 9713 17 9714
subst 9696 9697 9601 9710 9715
= 9488 7237
refl 9485
law 9718
subst 9717 376 9167 9275 9719
subst 9693 9694 9601 9716 9720
refl 9487
law 9722
subst 9692 9485 9601 9721 9723
subst 9499 9655 9603 9690 9724
subst 9499 9603 9502 9654 9725
subst 9499 9502 9503 9600 9726
subst 9492 9143 337 9498 9727
* 338 1
+ 9729 9482
= 9730 9490
= 1 9478
+ 375 296
= 9733 337
imp 5973 1102
imp 3762 6985
imp 9736 89
imp 9737 89
imp 5981 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 5979 9752
imp 9753 89
imp 9735 9754
imp 9755 89
+ 337 376
= 9757 298
* 70 234
= 9759 112
imp 8467 9760
imp 1796 9761
imp 7304 9762
imp 9758 9763
imp 7372 9764
+ 298 338
= 9766 327
= 2435 127
imp 8595 9768
imp 5036 9769
imp 7490 9770
imp 9767 9771
imp 7464 9772
all 9773
+ 327 299
= 9775 253
imp 8731 3398
imp 1184 9777
imp 1147 9778
imp 9776 9779
imp 7538 9780
all 9781
all 9782
imp 403 1186
imp 6005 9784
imp 3762 9785
imp 5981 9786
imp 7624 9787
all 9788
all 9789
all 9790
imp 7637 1102
imp 7670 1190
imp 9793 89
imp 9794 89
imp 2516 9795
imp 9796 89
imp 9797 89
imp 7646 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 7644 9812
imp 9813 89
imp 9792 9814
imp 9815 89
imp 7342 1443
imp 6173 9817
imp 7318 9818
imp 9816 9819
all 9820
all 9821
all 9822
all 9823
imp 3111 1102
imp 3153 1193
imp 9826 89
imp 9827 89
imp 3117 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 3116 9842
imp 9843 89
imp 9825 9844
imp 9845 89
= 1033 1119
imp 7410 1444
imp 9847 9848
imp 9846 9849
all 9850
all 9851
all 9852
all 9853
all 9854
spec 1453 337 2716
spec 9855 375 9856
spec 9824 127 9857
spec 9791 296 9858
spec 9783 17 9859
spec 9774 5 9860
spec 9765 8327 9861
mp 9756 9862 2716
= 9757 1
subst 9494 9143 9152 9279 9277
= 9757 5975
refl 9733
law 9867
subst 9866 296 9284 9333 9868
subst 9864 9288 9152 9303 9869
subst 9864 9152 9143 9865 9870
subst 9864 9143 337 2716 9871
mp 9734 9863 9872
mp 1796 9873 2716
mp 1820 9874 2716
mp 8358 9875 9465
refl 9471
law 9877
subst 9732 9471 17 9876 9878
* 376 1
+ 9488 9880
= 9881 9490
= 1 9481
= 9143 337
imp 6033 3395
imp 6064 3402
imp 9886 89
imp 9887 89
imp 3762 9888
imp 9889 89
imp 9890 89
imp 6040 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 6038 9905
imp 9906 89
imp 9885 9907
imp 9908 89
= 6129 299
imp 9910 89
all 9911
imp 9912 89
imp 9913 1102
= 3718 327
imp 9915 89
all 9916
imp 9917 89
= 8481 1156
imp 8506 1190
imp 9920 89
imp 9921 89
imp 6173 9922
imp 9923 89
imp 9924 89
imp 9919 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9918 9939
imp 9940 89
imp 9914 9941
imp 9942 89
= 9145 298
* 8468 127
= 9945 112
imp 7576 9946
imp 8412 9947
imp 7304 9948
imp 9944 9949
imp 9943 9950
= 7373 1043
imp 9952 89
all 9953
imp 9954 89
imp 9955 7310
= 6129 253
imp 9957 89
all 9958
imp 9959 89
= 8608 1119
imp 8668 7348
imp 9962 89
imp 9963 89
imp 7410 9964
imp 9965 89
imp 9966 89
imp 9961 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9960 9981
imp 9982 89
imp 9956 9983
imp 9984 89
+ 299 337
= 9986 327
= 1539 127
imp 7138 9988
imp 5308 9989
imp 7490 9990
imp 9987 9991
imp 9985 9992
all 9993
= 2853 1511
imp 9995 89
all 9996
imp 9997 89
imp 9998 7378
= 7373 1035
imp 10000 89
all 10001
imp 10002 89
= 8743 1148
imp 8803 7440
imp 10005 89
imp 10006 89
imp 2887 10007
imp 10008 89
imp 10009 89
imp 10004 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10003 10024
imp 10025 89
imp 9999 10026
imp 10027 89
+ 1043 298
= 10029 253
imp 9370 2436
imp 5905 10031
imp 1147 10032
imp 10030 10033
imp 10028 10034
all 10035
all 10036
= 2059 1476
imp 10038 89
all 10039
imp 10040 89
imp 10041 7502
= 2853 1156
imp 10043 89
all 10044
imp 10045 89
= 8853 1111
imp 8913 7514
imp 10048 89
imp 10049 89
imp 2106 10050
imp 10051 89
imp 10052 89
imp 10047 10053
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
imp 10064 89
all 10065
imp 10066 89
imp 10046 10067
imp 10068 89
imp 10042 10069
imp 10070 89
imp 403 3398
imp 6064 10072
imp 3762 10073
imp 6040 10074
imp 10071 10075
all 10076
all 10077
all 10078
= 2469 1157
imp 10080 89
all 10081
imp 10082 89
imp 10083 1102
= 2059 1119
imp 10085 89
all 10086
imp 10087 89
= 8963 2169
imp 2516 9026
imp 10090 89
imp 10091 89
imp 10089 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10088 10106
imp 10107 89
imp 10084 10108
imp 10109 89
imp 8506 1443
imp 6173 10111
imp 9919 10112
imp 10110 10113
all 10114
all 10115
all 10116
all 10117
spec 9855 376 9856
spec 10118 112 10119
spec 10079 234 10120
spec 10037 17 10121
spec 9994 377 10122
spec 9951 1 10123
mp 9909 10124 2716
mp 9884 10125 2716
mp 1796 10126 2716
mp 8385 10127 9433
mp 7100 10128 2716
refl 9474
law 10130
subst 9883 9474 17 10129 10131
subst 9882 17 9474 10132 9723
subst 9731 17 9471 9879 10133
subst 9484 9487 8330 9728 10134
* 5 112
* 1 10136
* 112 234
* 5 10138
* 1 10139
* 234 375
* 112 10141
* 5 10142
* 1 10143
* 5 9535
* 1 10145
* 5 127
* 1 10147
* 127 234
* 5 10149
* 1 10150
* 127 10141
* 5 10152
* 1 10153
* 127 375
* 5 10155
* 1 10156
+ 10154 10157
+ 10151 10158
+ 10148 10159
+ 10146 10160
+ 10144 10161
+ 10140 10162
+ 10137 10163
= 1 9483
+ 10144 10146
+ 10140 10166
+ 10137 10167
+ 10160 10168
* 17 10141
* 5 10170
* 375 337
* 234 10172
* 17 10173
* 5 10174
* 234 337
* 17 10176
* 5 10177
+ 10175 10178
+ 10171 10179
+ 7199 10180
* 17 127
* 5 10182
* 17 10155
* 5 10184
* 127 10172
* 17 10186
* 5 10187
* 127 337
* 17 10189
* 5 10190
+ 10188 10191
+ 10185 10192
+ 10183 10193
+ 10181 10194
= 10195 1
+ 10146 10159
+ 10144 10197
+ 10140 10198
+ 10137 10199
+ 10148 10200
+ 10191 10180
+ 10188 10202
+ 10185 10203
+ 10183 10204
+ 7199 10205
= 10206 1
+ 10148 10199
+ 10137 10208
+ 7199 10204
+ 10183 10210
+ 10183 1
= 10211 10212
= 10210 1
+ 10148 10198
+ 10140 10215
+ 7199 10203
+ 10185 10217
+ 10185 1
= 10218 10219
= 10217 1
+ 10148 10197
+ 10144 10222
+ 7199 10202
+ 10188 10224
+ 10188 1
= 10225 10226
+ 10191 1
+ 7199 10228
+ 7199 1
+ 10191 10230
= 10229 10231
* 17 9535
+ 10233 8
+ 10233 1
+ 5 10235
= 10234 10236
all 10237
spec 34 10148 2716
spec 10238 10146 10239
spec 10232 10159 10240
refl 10223
law 10242
subst 10227 10222 10161 10241 10243
+ 7199 10226
+ 10188 10230
= 10245 10246
spec 10238 10144 10239
spec 10247 10197 10248
subst 10221 10223 10162 10244 10249
refl 10216
law 10251
subst 10220 10215 10162 10250 10252
+ 7199 10219
+ 10185 10230
= 10254 10255
spec 10238 10140 10239
spec 10256 10198 10257
subst 10214 10216 10163 10253 10258
refl 10209
law 10260
subst 10213 10208 10163 10259 10261
+ 7199 10212
+ 10183 10230
= 10263 10264
spec 10238 10137 10239
spec 10265 10199 10266
subst 10207 10209 10164 10262 10267
+ 10159 10168
+ 10148 10269
+ 10180 10194
+ 7199 10271
= 10272 10230
= 10271 1
+ 10146 10158
+ 10144 10275
+ 10140 10276
+ 10137 10277
+ 10151 10278
+ 10191 10179
+ 10188 10280
+ 10185 10281
+ 10183 10282
+ 10171 10283
= 10284 1
+ 10151 10277
+ 10137 10286
+ 10171 10282
+ 10183 10288
= 10289 10212
= 10288 1
+ 10151 10276
+ 10140 10292
+ 10171 10281
+ 10185 10294
= 10295 10219
= 10294 1
+ 10151 10275
+ 10144 10298
+ 10171 10280
+ 10188 10300
= 10301 10226
+ 10171 10228
+ 10171 1
+ 10191 10304
= 10303 10305
* 112 10172
* 17 10307
+ 10308 8
+ 10308 1
+ 5 10310
= 10309 10311
all 10312
spec 34 10151 2716
spec 10313 10146 10314
spec 10306 10158 10315
refl 10299
law 10317
subst 10302 10298 10197 10316 10318
+ 10171 10226
+ 10188 10304
= 10320 10321
spec 10313 10144 10314
spec 10322 10275 10323
subst 10297 10299 10198 10319 10324
refl 10293
law 10326
subst 10296 10292 10198 10325 10327
+ 10171 10219
+ 10185 10304
= 10329 10330
spec 10313 10140 10314
spec 10331 10276 10332
subst 10291 10293 10199 10328 10333
refl 10287
law 10335
subst 10290 10286 10199 10334 10336
+ 10171 10212
+ 10183 10304
= 10338 10339
spec 10313 10137 10314
spec 10340 10277 10341
subst 10285 10287 10200 10337 10342
+ 10158 10168
+ 10151 10344
+ 10179 10194
+ 10171 10346
= 10347 10304
= 10346 1
+ 10146 10157
+ 10144 10350
+ 10140 10351
+ 10137 10352
+ 10154 10353
+ 10191 10178
+ 10188 10355
+ 10185 10356
+ 10183 10357
+ 10175 10358
= 10359 1
+ 10154 10352
+ 10137 10361
+ 10175 10357
+ 10183 10363
= 10364 10212
= 10363 1
+ 10154 10351
+ 10140 10367
+ 10175 10356
+ 10185 10369
= 10370 10219
= 10369 1
+ 10154 10350
+ 10144 10373
+ 10175 10355
+ 10188 10375
= 10376 10226
+ 10175 10228
+ 10175 1
+ 10191 10379
= 10378 10380
* 337 298
* 375 10382
* 112 10383
* 17 10384
+ 10385 8
+ 10385 1
+ 5 10387
= 10386 10388
all 10389
spec 34 10154 2716
spec 10390 10146 10391
spec 10381 10157 10392
refl 10374
law 10394
subst 10377 10373 10275 10393 10395
+ 10175 10226
+ 10188 10379
= 10397 10398
spec 10390 10144 10391
spec 10399 10350 10400
subst 10372 10374 10276 10396 10401
refl 10368
law 10403
subst 10371 10367 10276 10402 10404
+ 10175 10219
+ 10185 10379
= 10406 10407
spec 10390 10140 10391
spec 10408 10351 10409
subst 10366 10368 10277 10405 10410
refl 10362
law 10412
subst 10365 10361 10277 10411 10413
+ 10175 10212
+ 10183 10379
= 10415 10416
spec 10390 10137 10391
spec 10417 10352 10418
subst 10360 10362 10278 10414 10419
+ 10157 10168
+ 10154 10421
+ 10178 10194
+ 10175 10423
= 10424 10379
= 10423 1
+ 10157 10167
+ 10137 10427
+ 10178 10193
+ 10183 10429
= 10430 10212
= 10429 1
+ 10157 10166
+ 10140 10433
+ 10178 10192
+ 10185 10435
= 10436 10219
= 10435 1
+ 10157 10146
+ 10144 10439
+ 10178 10191
+ 10188 10441
= 10442 10226
+ 10178 1
+ 1 10178
= 10444 10445
spec 15 10157 2716
spec 10446 10146 10447
refl 10440
law 10449
subst 10443 10439 10350 10448 10450
+ 10178 10226
+ 10188 10444
= 10452 10453
* 375 298
* 112 10455
* 17 10456
+ 10457 8
+ 10457 1
+ 5 10459
= 10458 10460
all 10461
spec 34 10157 2716
spec 10462 10144 10463
spec 10454 10146 10464
subst 10438 10440 10351 10451 10465
refl 10434
law 10467
subst 10437 10433 10351 10466 10468
+ 10178 10219
+ 10185 10444
= 10470 10471
spec 10462 10140 10463
spec 10472 10166 10473
subst 10432 10434 10352 10469 10474
refl 10428
law 10476
subst 10431 10427 10352 10475 10477
+ 10178 10212
+ 10183 10444
= 10479 10480
spec 10462 10137 10463
spec 10481 10167 10482
subst 10426 10428 10353 10478 10483
refl 10422
law 10485
subst 10425 10421 10353 10484 10486
+ 10179 1
+ 10175 10444
= 10488 10489
+ 10385 5
+ 10491 1
= 10492 10386
all 10493
spec 23 10154 2716
spec 10494 10157 10495
spec 10490 10168 10496
subst 10349 10422 10354 10487 10497
subst 10349 10354 10278 10420 10498
refl 10345
law 10500
subst 10348 10344 10278 10499 10501
+ 10180 1
+ 10171 10488
= 10503 10504
+ 10308 5
+ 10506 1
= 10507 10309
all 10508
spec 23 10151 2716
spec 10509 10158 10510
spec 10505 10168 10511
subst 10274 10345 10279 10502 10512
subst 10274 10279 10200 10343 10513
refl 10270
law 10515
subst 10273 10269 10200 10514 10516
+ 10181 1
+ 7199 10503
= 10518 10519
+ 10233 5
+ 10521 1
= 10522 10234
all 10523
spec 23 10148 2716
spec 10524 10159 10525
spec 10520 10168 10526
subst 10196 10270 10201 10517 10527
subst 10196 10201 10164 10268 10528
+ 10160 9475
+ 10181 9482
= 10531 10518
= 9482 1
+ 10137 10146
* 9284 10534
+ 10183 10191
* 9167 10536
= 10537 1
+ 10140 10144
+ 10534 10539
+ 10185 10188
+ 10536 10541
= 10542 1
+ 10146 10539
+ 10137 10544
+ 10191 10541
+ 10183 10546
= 10547 10212
= 10546 1
+ 10146 10144
+ 10140 10550
+ 10191 10188
+ 10185 10552
= 10553 10219
+ 1 10191
= 10228 10555
spec 15 10146 2716
spec 10556 10144 10557
refl 10551
law 10559
subst 10554 10550 10166 10558 10560
+ 10191 10219
+ 10185 10228
= 10562 10563
* 234 298
* 112 10565
* 17 10566
+ 10567 8
+ 10567 1
+ 5 10569
= 10568 10570
all 10571
spec 34 10146 2716
spec 10572 10140 10573
spec 10564 10144 10574
subst 10549 10551 10167 10561 10575
refl 10545
law 10577
subst 10548 10544 10167 10576 10578
+ 10536 1
+ 10183 10228
= 10580 10581
* 17 10138
+ 10583 5
+ 10584 1
+ 10583 8
= 10585 10586
all 10587
spec 23 10137 2716
spec 10588 10146 10589
spec 10582 10539 10590
subst 10543 10545 10168 10579 10591
* 51 10534
* 234 10534
+ 10593 10594
* 51 10536
* 375 10536
+ 10596 10597
= 10598 1
+ 10534 10594
+ 10536 10597
= 10601 10580
= 10597 1
* 234 10137
* 234 10146
+ 10604 10605
* 375 10183
* 375 10191
+ 10607 10608
= 10609 1
+ 10140 10605
+ 10185 10608
= 10612 10219
= 10608 1
* 234 10145
* 1 10615
* 375 10190
* 5 10617
= 10618 59
= 10617 1
* 234 9535
* 5 10621
* 375 10189
* 17 10623
= 10624 70
= 10623 1
* 10138 375
* 10155 1
* 127 7186
= 10628 10629
* 7233 1
* 234 59
= 10631 10632
all 10633
spec 86 112 2716
spec 10634 234 10635
spec 10630 375 10636
* 234 112
* 10638 375
* 375 127
* 10640 337
= 10641 7998
spec 7214 112 7215
refl 10639
law 10644
subst 10642 10638 10138 10643 10645
= 1 10641
* 10640 1
* 127 1
* 375 10649
= 10648 10650
spec 7251 112 7252
spec 10651 375 10652
subst 10647 10639 10621 10653 10645
subst 10626 10639 10627 10646 10654
subst 10626 10627 10142 10637 10655
refl 10622
law 10657
subst 10625 10621 10142 10656 10658
* 7220 9535
spec 7225 9535 7231
* 7233 9535
* 7235 10189
* 1 10189
= 10663 10664
refl 10662
law 10666
subst 10665 7233 7220 7239 10667
= 1 10663
spec 7246 9535 7253
subst 10669 10662 10615 10670 10667
subst 10620 10662 10660 10668 10671
subst 10620 10660 10622 10661 10672
subst 10620 10622 10143 10659 10673
refl 10616
law 10675
subst 10619 10615 10143 10674 10676
* 1 234
* 10678 10145
* 8018 1
* 5 7186
= 10680 10681
spec 86 1 2716
spec 85 234 10683
spec 10682 10145 10684
* 234 1
* 10686 10145
* 8026 10190
* 1 10190
= 10688 10689
spec 7214 1 7215
refl 10687
law 10692
subst 10690 10686 10678 10691 10693
= 1 10688
* 8026 1
* 375 59
= 10696 10697
spec 7251 1 7252
spec 10698 10145 10699
subst 10695 10687 10605 10700 10693
subst 10614 10687 10679 10694 10701
subst 10614 10679 10616 10685 10702
subst 10614 10616 10144 10677 10703
refl 10611
law 10705
subst 10613 10605 10144 10704 10706
+ 1 10608
= 10609 10708
= 10607 1
* 234 10136
* 1 10711
* 375 10182
* 5 10713
= 10714 59
= 10713 1
* 5 10638
* 17 10640
= 10718 70
refl 10717
law 10720
subst 10719 10638 10138 10643 10721
* 7220 112
spec 7225 112 7231
* 7233 112
* 7235 127
* 1 127
= 10726 10727
refl 10725
law 10729
subst 10728 7233 7220 7239 10730
= 1 10726
spec 7246 112 7253
subst 10732 10725 10711 10733 10730
subst 10716 10725 10723 10731 10734
subst 10716 10723 10717 10724 10735
subst 10716 10717 10139 10722 10736
refl 10712
law 10738
subst 10715 10711 10139 10737 10739
* 10678 10136
spec 10682 10136 10684
* 10686 10136
* 8026 10182
* 1 10182
= 10744 10745
refl 10743
law 10747
subst 10746 10686 10678 10691 10748
= 1 10744
spec 10698 10136 10699
subst 10750 10743 10604 10751 10748
subst 10710 10743 10741 10749 10752
subst 10710 10741 10712 10742 10753
subst 10710 10712 10140 10740 10754
refl 10606
law 10756
subst 10709 10604 10140 10755 10757
subst 10610 10611 10539 10707 10758
* 375 10212
+ 10607 7186
= 10760 10761
* 337 8
+ 7247 7185
= 10763 10764
all 10765
spec 74 234 2716
spec 10766 10137 10767
spec 10762 10146 10768
subst 10603 10606 10539 10759 10769
refl 10600
law 10771
subst 10602 10594 10539 10770 10772
+ 1 10597
= 10598 10774
= 10596 1
* 51 10137
* 51 10146
+ 10777 10778
* 51 10183
* 51 10191
+ 10780 10781
= 10782 1
+ 10137 10778
+ 10183 10781
= 10785 10212
spec 56 10146 2716
refl 10784
law 10788
subst 10786 10778 10146 10787 10789
+ 1 10781
= 10782 10791
spec 56 10137 2716
refl 10779
law 10794
subst 10792 10777 10137 10793 10795
subst 10783 10784 10534 10790 10796
* 51 10212
+ 10780 55
= 10798 10799
* 51 8
+ 238 55
= 10801 10802
all 10803
spec 74 51 2716
spec 10804 10137 10805
spec 10800 10146 10806
subst 10776 10779 10534 10797 10807
refl 10595
law 10809
subst 10775 10593 10534 10808 10810
subst 10599 10600 10540 10773 10811
spec 9679 10534 9680
subst 10538 10595 10540 10812 10813
subst 10538 10540 10168 10592 10814
* 9284 9474
* 9167 9481
= 10817 9677
= 9481 1
* 1 8018
+ 64 10820
* 10821 112
* 5 8020
+ 7203 10823
* 10824 127
= 10825 1
* 64 112
* 10820 112
+ 10827 10828
* 7203 127
* 10823 127
+ 10830 10831
= 10832 1
+ 10137 10828
+ 10183 10831
= 10835 10212
= 10831 1
* 8018 112
* 1 10838
* 8020 127
* 5 10840
= 10841 59
= 10840 1
* 5 7210
* 337 127
* 17 10845
= 10846 70
spec 8012 112 8013
refl 10844
law 10849
subst 10847 7210 9535 10848 10850
spec 8023 112 8024
subst 10843 10844 10145 10851 10852
refl 10839
law 10854
subst 10842 10838 10145 10853 10855
* 10823 1
* 5 8021
= 10857 10858
spec 85 8018 10683
spec 10859 112 10860
subst 10837 10839 10146 10856 10861
refl 10834
law 10863
subst 10836 10828 10146 10862 10864
+ 1 10831
= 10832 10866
* 7203 1
* 5 70
= 10868 10869
spec 85 5 10683
spec 10870 112 10871
refl 10829
law 10873
subst 10867 10827 10137 10872 10874
subst 10833 10834 10534 10865 10875
* 10824 1
+ 10868 10857
= 10877 10878
+ 7205 5
* 10880 1
+ 7269 59
= 10881 10882
all 10883
spec 80 64 2716
spec 10884 10820 10885
spec 10879 112 10886
subst 10826 10829 10534 10876 10887
= 9481 10727
= 9480 1
+ 5 8018
* 10891 1
+ 17 8020
* 10893 5
= 10894 1
+ 59 10680
* 8020 5
+ 69 10897
= 10898 1
+ 64 10680
+ 7203 10897
+ 7203 1
= 10901 10902
= 10897 1
* 5 7213
* 5 337
* 17 10906
= 10907 1
* 64 375
spec 10870 375 10871
* 69 337
= 10911 7998
* 1 17
= 70 10913
spec 66 5 2716
spec 10914 1 10915
refl 2435
law 10917
subst 10912 59 64 10916 10918
= 1 10911
spec 7229 1 7230
spec 84 375 10921
subst 10920 2435 10905 10922 10918
subst 10908 2435 10909 10919 10923
subst 10908 10909 10820 10910 10924
* 17 7247
= 10926 70
spec 8012 1 8013
refl 10681
law 10929
subst 10927 7186 7213 10928 10930
spec 8023 1 8024
subst 10904 10681 10905 10931 10932
subst 10904 10905 10820 10925 10933
refl 10900
law 10935
subst 10903 10680 10820 10934 10936
+ 1 10897
= 10898 10938
refl 10896
law 10940
subst 10939 59 64 10916 10941
subst 10899 10900 10821 10937 10942
* 10893 1
+ 70 8021
= 10944 10945
* 135 1
+ 478 59
= 10947 10948
all 10949
spec 80 5 2716
spec 10950 8018 10951
spec 10946 1 10952
subst 10895 10896 10821 10943 10953
= 9480 64
= 8330 1
* 9167 5
* 9238 17
= 10958 1
+ 238 8026
+ 9511 8028
= 10961 1
+ 5 8026
+ 17 8028
= 10964 25
refl 10963
law 10966
subst 10965 8026 8018 8031 10967
+ 1 8028
= 10961 10969
spec 56 5 2716
refl 10960
law 10972
subst 10970 238 5 10971 10973
subst 10962 10963 10891 10968 10974
spec 9713 5 9714
subst 10959 10960 10891 10975 10976
= 8330 10913
refl 377
law 10979
subst 10978 376 9167 9275 10980
subst 10956 10957 10891 10977 10981
refl 9473
law 10983
subst 10955 377 10891 10982 10984
subst 10890 10892 10821 10954 10985
subst 10889 9473 10821 10986 10131
subst 10819 10822 10534 10888 10987
refl 10816
law 10989
subst 10818 9474 10534 10988 10990
* 1 9481
= 9482 10992
refl 9475
law 10994
subst 10993 296 9284 9333 10995
subst 10533 10816 10535 10991 10996
subst 10533 10535 10168 10815 10997
refl 10530
law 10999
subst 10532 9475 10168 10998 11000
+ 1 9482
= 9483 11002
= 9479 1
+ 10148 10151
* 9167 11005
+ 7199 10171
* 9238 11007
= 11008 1
+ 11005 10158
+ 11007 1
+ 7199 10304
= 11011 11012
spec 10524 10151 10525
spec 11013 10158 11014
* 51 11005
* 375 11005
+ 11016 11017
* 51 11007
* 337 11007
+ 11019 11020
= 11021 1
+ 11005 11017
+ 11007 11020
= 11024 11011
= 11020 1
+ 10157 10154
spec 10446 10154 10447
* 375 10148
* 375 10151
+ 11029 11030
* 337 7199
* 337 10171
+ 11032 11033
= 11034 1
+ 10157 11030
+ 10178 11033
= 11037 10444
= 11033 1
* 375 10150
* 1 11040
* 337 10170
* 5 11042
= 11043 59
= 11042 1
* 375 10149
* 5 11046
* 337 10141
* 17 11048
= 11049 70
= 11048 1
* 375 234
* 127 11052
* 337 375
* 234 11054
= 11055 10686
spec 8012 234 8013
refl 11053
law 11058
subst 11056 11052 10141 11057 11059
* 10155 234
* 10176 1
* 234 7185
= 11062 11063
all 10698
spec 86 127 2716
spec 11065 375 11066
spec 11064 234 11067
* 10640 234
* 337 234
* 11070 375
= 11071 7213
spec 8012 127 8013
refl 11069
law 11074
subst 11072 10640 10155 11073 11075
= 1 11071
* 11070 1
* 337 10686
= 11078 11079
spec 8043 127 8044
spec 11080 234 11081
subst 11077 11069 11046 11082 11075
subst 11051 11069 11061 11076 11083
subst 11051 11061 11053 11068 11084
subst 11051 11053 10152 11060 11085
refl 11047
law 11087
subst 11050 11046 10152 11086 11088
* 8018 10149
spec 8023 10149 8024
* 8026 10149
* 8028 10141
* 1 10141
= 11093 11094
refl 11092
law 11096
subst 11095 8026 8018 8031 11097
= 1 11093
spec 8038 10149 8045
subst 11099 11092 11040 11100 11097
subst 11045 11092 11090 11098 11101
subst 11045 11090 11047 11091 11102
subst 11045 11047 10153 11089 11103
refl 11041
law 11105
subst 11044 11040 10153 11104 11106
* 7213 10150
* 10906 1
* 5 7185
= 11109 11110
spec 85 375 10683
spec 11111 10150 11112
* 7186 10150
* 7247 10170
* 1 10170
= 11115 11116
refl 11114
law 11118
subst 11117 7186 7213 10928 11119
= 1 11115
spec 8043 1 8044
spec 7250 10150 11122
subst 11121 11114 11030 11123 11119
subst 11039 11114 11108 11120 11124
subst 11039 11108 11041 11113 11125
subst 11039 11041 10154 11107 11126
refl 11036
law 11128
subst 11038 11030 10154 11127 11129
+ 1 11033
= 11034 11131
= 11032 1
* 375 10147
* 1 11134
* 337 7198
* 5 11136
= 11137 59
= 11136 1
* 5 10640
* 17 11070
= 11141 70
refl 11140
law 11143
subst 11142 10640 10155 11073 11144
* 8018 127
spec 8023 127 8024
* 8026 127
* 8028 234
= 11149 10678
refl 11148
law 11151
subst 11150 8026 8018 8031 11152
= 1 11149
spec 8038 127 8045
subst 11154 11148 11134 11155 11152
subst 11139 11148 11146 11153 11156
subst 11139 11146 11140 11147 11157
subst 11139 11140 10156 11145 11158
refl 11135
law 11160
subst 11138 11134 10156 11159 11161
* 7213 10147
spec 11111 10147 11112
* 7186 10147
* 7247 7198
* 1 7198
= 11166 11167
refl 11165
law 11169
subst 11168 7186 7213 10928 11170
= 1 11166
spec 7250 10147 11122
subst 11172 11165 11029 11173 11170
subst 11133 11165 11163 11171 11174
subst 11133 11163 11135 11164 11175
subst 11133 11135 10157 11162 11176
refl 11031
law 11178
subst 11132 11029 10157 11177 11179
subst 11035 11036 11027 11130 11180
* 337 10230
+ 11032 7185
= 11182 11183
* 298 8
* 298 1
+ 8039 11186
= 11185 11187
all 11188
spec 74 375 2716
spec 11189 10148 11190
spec 11184 10151 11191
subst 11026 11031 11027 11181 11192
subst 11026 11027 10158 11028 11193
refl 11023
law 11195
subst 11025 11017 10158 11194 11196
+ 1 11020
= 11021 11198
= 11019 1
* 51 10148
* 51 10151
+ 11201 11202
* 51 7199
* 51 10171
+ 11204 11205
= 11206 1
+ 10148 11202
+ 7199 11205
= 11209 10230
spec 56 10151 2716
refl 11208
law 11212
subst 11210 11202 10151 11211 11213
+ 1 11205
= 11206 11215
spec 56 10148 2716
refl 11203
law 11218
subst 11216 11201 10148 11217 11219
subst 11207 11208 11005 11214 11220
* 51 10230
+ 11204 55
= 11222 11223
spec 10804 10148 10805
spec 11224 10151 11225
subst 11200 11203 11005 11221 11226
refl 11018
law 11228
subst 11199 11016 11005 11227 11229
subst 11022 11023 11010 11197 11230
spec 9713 11005 9714
subst 11009 11018 11010 11231 11232
subst 11009 11010 10160 11015 11233
* 9167 9471
* 9238 9478
= 11236 9711
= 9478 1
* 1 7220
+ 64 11239
* 11240 127
+ 7203 7994
* 11242 234
= 11243 1
* 64 127
* 11239 127
+ 11245 11246
* 7994 234
+ 7268 11248
= 11249 1
+ 10148 11246
+ 7199 11248
= 11252 10230
= 11248 1
* 7220 127
* 1 11255
* 7222 234
* 5 11257
= 11258 59
= 11257 1
* 234 127
* 5 11261
* 17 11052
= 11263 70
spec 7214 127 7215
refl 11262
law 11266
subst 11264 11261 10149 11265 11267
spec 7225 127 7231
subst 11260 11262 10150 11268 11269
refl 11256
law 11271
subst 11259 11255 10150 11270 11272
* 7994 1
* 5 7223
= 11274 11275
spec 85 7220 10683
spec 11276 127 11277
subst 11254 11256 10151 11273 11278
refl 11251
law 11280
subst 11253 11246 10151 11279 11281
+ 1 11248
= 11249 11283
spec 10870 127 10871
refl 11247
law 11286
subst 11284 11245 10148 11285 11287
subst 11250 11251 11005 11282 11288
* 11242 1
+ 10868 11274
= 11290 11291
spec 10884 11239 10885
spec 11292 127 11293
subst 11244 11247 11005 11289 11294
= 9478 10678
= 9477 1
+ 1 10678
* 5 11298
* 17 10891
= 11300 1
* 5 10678
+ 59 11302
* 17 8018
+ 69 11304
= 11305 1
+ 64 11302
+ 7203 11304
= 11308 10902
= 11304 1
* 64 234
spec 10870 234 10871
= 7190 7213
refl 1539
law 11314
subst 11313 59 64 10916 11315
= 1 7190
spec 84 234 10921
subst 11317 1539 11302 11318 11315
subst 11310 1539 11311 11316 11319
subst 11310 11311 11239 11312 11320
refl 11307
law 11322
subst 11309 11302 11239 11321 11323
+ 1 11304
= 11305 11325
refl 11303
law 11327
subst 11326 59 64 10916 11328
subst 11306 11307 11240 11324 11329
* 112 8
+ 148 478
= 11331 11332
all 11333
spec 74 5 2716
spec 11334 1 11335
spec 72 10678 11336
subst 11301 11303 11240 11330 11337
= 9477 70
= 377 1
* 9284 1
= 10957 1
+ 55 10686
= 10960 1
+ 1 10686
= 10963 8
refl 11345
law 11347
subst 11346 10686 10678 10691 11348
+ 1 8026
= 10960 11350
spec 56 1 2716
refl 11343
law 11353
subst 11351 55 1 11352 11354
subst 11344 11345 11298 11349 11355
spec 9679 1 9680
subst 11342 11343 11298 11356 11357
= 377 64
refl 8327
law 11360
subst 11359 296 9284 9333 11361
subst 11340 11341 11298 11358 11362
refl 9470
law 11364
subst 11339 8327 11298 11363 11365
subst 11297 11299 11240 11338 11366
subst 11296 9470 11240 11367 9878
subst 11238 11241 11005 11295 11368
refl 11235
law 11370
subst 11237 9471 11005 11369 11371
* 1 9478
= 9479 11373
refl 9472
law 11375
subst 11374 376 9167 9275 11376
subst 11004 11235 11006 11372 11377
subst 11004 11006 10160 11234 11378
refl 9476
law 11380
subst 11003 9472 10160 11379 11381
subst 9484 10530 10169 11001 11382
subst 9484 10169 10164 10529 11383
subst 10165 9476 10164 11384 11381
* 5 10141
* 1 11386
+ 11387 10820
+ 11239 11388
+ 64 11389
+ 112 127
* 11390 11391
* 17 10172
* 5 11393
+ 11394 10823
+ 7994 11395
+ 7203 11396
+ 127 234
* 11397 11398
= 11399 1
+ 10137 10148
+ 11401 10199
+ 10183 7199
+ 11403 10204
= 11404 1
+ 11403 1
= 11406 10264
spec 10588 10148 10589
spec 11407 10199 11408
subst 11405 10209 10164 10262 11409
* 64 11391
* 11389 11391
+ 11411 11412
* 7203 11398
* 11396 11398
+ 11414 11415
= 11416 1
+ 11401 11412
+ 11403 11415
= 11419 11406
= 11415 1
+ 10140 10151
+ 11422 10276
+ 10185 10171
+ 11424 10281
= 11425 1
+ 11424 1
= 11427 10330
* 112 10176
* 17 11429
+ 11430 5
+ 11431 1
+ 11430 8
= 11432 11433
all 11434
spec 23 10140 2716
spec 11435 10151 11436
spec 11428 10276 11437
subst 11426 10293 10199 10328 11438
* 11239 11391
* 11388 11391
+ 11440 11441
* 7994 11398
* 11395 11398
+ 11443 11444
= 11445 1
+ 11422 11441
+ 11424 11444
= 11448 11427
= 11444 1
+ 10144 10154
+ 11451 10350
+ 10188 10175
+ 11453 10355
= 11454 1
+ 11453 1
= 11456 10398
* 234 10382
* 112 11458
* 17 11459
+ 11460 5
+ 11461 1
+ 11460 8
= 11462 11463
all 11464
spec 23 10144 2716
spec 11465 10154 11466
spec 11457 10350 11467
subst 11455 10374 10276 10396 11468
* 11387 11391
* 10820 11391
+ 11470 11471
* 11394 11398
* 10823 11398
+ 11473 11474
= 11475 1
+ 11451 11471
+ 11453 11474
= 11478 11456
= 11474 1
* 10820 127
+ 10828 11481
* 10823 234
+ 10831 11483
= 11484 1
+ 10146 11481
+ 10191 11483
= 11487 10228
= 11483 1
* 1 11146
* 8020 234
* 5 11491
= 11492 59
= 11491 1
subst 11494 11140 10156 11145 11147
refl 11490
law 11496
subst 11493 11146 10156 11495 11497
spec 10859 127 10860
subst 11489 11490 10157 11498 11499
refl 11486
law 11501
subst 11488 11481 10157 11500 11502
+ 1 11483
= 11484 11504
refl 11482
law 11506
subst 11505 10828 10146 10862 11507
subst 11485 11486 10350 11503 11508
* 10823 128
+ 10831 10857
= 11510 11511
* 112 298
* 17 11513
* 11514 8
* 11514 5
* 11514 1
+ 11516 11517
= 11515 11518
all 11519
spec 74 10820 2716
spec 11520 112 11521
spec 11512 127 11522
subst 11480 11482 10350 11509 11523
refl 11477
law 11525
subst 11479 11471 10350 11524 11526
+ 1 11474
= 11475 11528
= 11473 1
* 11387 112
* 11387 127
+ 11531 11532
* 11394 127
* 11394 234
+ 11534 11535
= 11536 1
+ 10144 11532
+ 10188 11535
= 11539 10226
= 11535 1
* 11386 127
* 1 11542
* 11393 234
* 5 11544
= 11545 59
= 11544 1
* 10141 127
* 5 11548
* 10172 234
* 17 11550
= 11551 70
= 11550 1
* 234 10155
* 375 10176
= 11555 1
* 10149 375
* 10141 1
* 234 7186
= 11558 11559
spec 11065 234 11066
spec 11560 375 11561
* 11261 375
* 11052 337
= 11564 7998
refl 11563
law 11566
subst 11565 11261 10149 11265 11567
= 1 11564
* 11052 1
* 375 10686
= 11570 11571
spec 7251 127 7252
spec 11572 375 11573
subst 11569 11563 11554 11574 11567
subst 11556 11563 11557 11568 11575
subst 11556 11557 10152 11562 11576
* 234 10640
* 375 11070
= 11579 7186
refl 11578
law 11581
subst 11580 10640 10155 11073 11582
* 10172 1
* 375 7185
= 11584 11585
spec 7251 375 7252
spec 11586 127 11587
subst 11553 11578 11554 11583 11588
subst 11553 11554 10152 11577 11589
refl 11549
law 11591
subst 11552 11548 10152 11590 11592
* 11393 1
* 17 11584
= 11594 11595
spec 7229 10141 7230
spec 11596 127 11597
subst 11547 11549 10153 11593 11598
refl 11543
law 11600
subst 11546 11542 10153 11599 11601
* 11394 1
* 5 11594
= 11603 11604
spec 85 11386 10683
spec 11605 127 11606
subst 11541 11543 10154 11602 11607
refl 11538
law 11609
subst 11540 11532 10154 11608 11610
+ 1 11535
= 11536 11612
= 11534 1
* 11386 112
* 1 11615
* 11393 127
* 5 11617
= 11618 59
= 11617 1
* 10141 112
* 5 11621
* 10172 127
* 17 11623
= 11624 70
= 11623 1
* 234 7210
* 375 10845
= 11628 7186
refl 11627
law 11630
subst 11629 7210 9535 10848 11631
spec 11586 112 11587
subst 11626 11627 10621 11632 11633
subst 11626 10621 10142 10656 11634
refl 11622
law 11636
subst 11625 11621 10142 11635 11637
spec 11596 112 11597
subst 11620 11622 10143 11638 11639
refl 11616
law 11641
subst 11619 11615 10143 11640 11642
spec 11605 112 11606
subst 11614 11616 10144 11643 11644
refl 11533
law 11646
subst 11613 11531 10144 11645 11647
subst 11537 11538 11451 11611 11648
* 11394 128
+ 11534 11603
= 11650 11651
* 112 10382
* 17 11653
* 11654 8
* 11654 5
* 11654 1
+ 11656 11657
= 11655 11658
all 11659
spec 74 11387 2716
spec 11660 112 11661
spec 11652 127 11662
subst 11530 11533 11451 11649 11663
refl 11472
law 11665
subst 11529 11470 11451 11664 11666
subst 11476 11477 11452 11527 11667
* 11395 1
+ 11603 10857
= 11669 11670
+ 11654 5
* 11672 1
+ 11657 59
= 11673 11674
all 11675
spec 80 11387 2716
spec 11676 10820 11677
spec 11671 11391 11678
subst 11450 11472 11452 11668 11679
subst 11450 11452 10276 11469 11680
refl 11447
law 11682
subst 11449 11441 10276 11681 11683
+ 1 11444
= 11445 11685
= 11443 1
* 11239 112
+ 11688 11246
* 7994 127
+ 11690 11248
= 11691 1
+ 10140 11246
+ 10185 11248
= 11694 10219
refl 11693
law 11696
subst 11695 11246 10151 11279 11697
= 11691 11283
= 11690 1
* 1 10723
* 7222 127
* 5 11702
= 11703 59
= 11702 1
subst 11705 10717 10139 10722 10724
refl 11701
law 11707
subst 11704 10723 10139 11706 11708
spec 11276 112 11277
subst 11700 11701 10140 11709 11710
refl 11689
law 11712
subst 11699 11688 10140 11711 11713
subst 11692 11693 11422 11698 11714
* 7994 128
+ 11690 11274
= 11716 11717
* 17 9604
* 11719 8
* 11719 5
* 11719 1
+ 11721 11722
= 11720 11723
all 11724
spec 74 11239 2716
spec 11725 112 11726
spec 11718 127 11727
subst 11687 11689 11422 11715 11728
refl 11442
law 11730
subst 11686 11440 11422 11729 11731
subst 11446 11447 11423 11684 11732
* 11396 1
+ 11274 11669
= 11734 11735
+ 11719 5
* 11737 1
+ 11722 59
= 11738 11739
all 11740
spec 80 11239 2716
spec 11741 11388 11742
spec 11736 11391 11743
subst 11421 11442 11423 11733 11744
subst 11421 11423 10199 11439 11745
refl 11418
law 11747
subst 11420 11412 10199 11746 11748
+ 1 11415
= 11416 11750
= 11414 1
+ 10827 11245
+ 10830 7268
= 11754 1
+ 10137 11245
+ 10183 7268
= 11757 10212
refl 11756
law 11759
subst 11758 11245 10148 11285 11760
+ 1 7268
= 11754 11762
refl 11753
law 11764
subst 11763 10827 10137 10872 11765
subst 11755 11756 11401 11761 11766
* 7203 128
+ 10830 10868
= 11768 11769
* 7205 8
* 7205 5
+ 11772 7269
= 11771 11773
all 11774
spec 74 64 2716
spec 11775 112 11776
spec 11770 127 11777
subst 11752 11753 11401 11767 11778
refl 11413
law 11780
subst 11751 11411 11401 11779 11781
subst 11417 11418 11402 11749 11782
* 11397 1
+ 10868 11734
= 11784 11785
spec 10884 11389 10885
spec 11786 11391 11787
subst 11400 11413 11402 11783 11788
subst 11400 11402 10164 11410 11789
* 11390 233
* 11397 1686
= 11792 11784
+ 1 234
= 4971 11794
spec 15 127 2716
spec 11795 112 11796
refl 11791
law 11798
subst 11793 233 11391 11797 11799
* 1 1686
= 9468 11801
= 9467 1
* 10891 11298
* 10893 10891
= 11805 1
+ 11240 11388
+ 11242 1
+ 7994 1
+ 7203 11809
= 11808 11810
+ 10880 1
+ 7205 8
= 11812 11813
all 11814
spec 23 64 2716
spec 11815 11239 11816
spec 11811 11388 11817
* 8018 11298
+ 11299 11819
* 8020 10891
+ 11300 11821
= 11822 1
+ 11240 11819
+ 11242 11821
= 11825 11808
= 11821 1
+ 10820 11387
+ 10823 1
+ 1 10823
= 11829 11830
spec 15 10820 2716
spec 11831 11387 11832
* 8018 10678
+ 10680 11834
* 8020 8018
+ 10897 11836
= 11837 1
+ 10820 11834
+ 10823 11836
= 11840 11829
= 11836 1
* 5 11094
* 5 10172
* 17 11844
= 11845 1
* 64 10141
spec 10870 10141 10871
* 59 10141
* 69 10172
* 1 10172
= 11850 11851
refl 11849
law 11853
subst 11852 59 64 10916 11854
= 1 11850
spec 84 10141 10921
subst 11856 11849 11843 11857 11854
subst 11846 11849 11847 11855 11858
subst 11846 11847 11387 11848 11859
* 375 10678
* 5 11861
* 337 8018
* 17 11863
= 11864 70
= 11863 1
* 1 11052
* 5 11054
= 11868 59
refl 11867
law 11870
subst 11869 11052 10141 11057 11871
* 7213 234
spec 11111 234 11112
* 7186 234
* 7247 375
= 11876 7213
refl 11875
law 11878
subst 11877 7186 7213 10928 11879
= 1 11876
spec 7250 234 11122
subst 11881 11875 11861 11882 11879
subst 11866 11875 11873 11880 11883
subst 11866 11873 11867 11874 11884
subst 11866 11867 11094 11872 11885
refl 11862
law 11887
subst 11865 11861 11094 11886 11888
spec 8023 10678 8024
subst 11842 11862 11843 11889 11890
subst 11842 11843 11387 11860 11891
refl 11839
law 11893
subst 11841 11834 11387 11892 11894
+ 1 11836
= 11837 11896
refl 11835
law 11898
subst 11897 10680 10820 10934 11899
subst 11838 11839 11828 11895 11900
* 8020 8
+ 10897 8021
= 11902 11903
* 11513 8
* 11513 5
* 11513 1
+ 11906 11907
= 11905 11908
all 11909
spec 74 8018 2716
spec 11910 1 11911
spec 11904 10678 11912
subst 11827 11835 11828 11901 11913
subst 11827 11828 11388 11833 11914
refl 11824
law 11916
subst 11826 11819 11388 11915 11917
+ 1 11821
= 11822 11919
refl 11820
law 11921
subst 11920 11299 11240 11338 11922
subst 11823 11824 11807 11918 11923
spec 10946 11298 10952
subst 11806 11820 11807 11924 11925
subst 11806 11807 11390 11818 11926
* 10891 8327
* 10893 377
= 11929 10944
refl 11928
law 11931
subst 11930 8327 11298 11363 11932
* 1 377
= 9467 11934
refl 8328
law 11936
subst 11935 377 10891 10982 11937
subst 11803 11928 11804 11933 11938
subst 11803 11804 11390 11927 11939
refl 8329
law 11941
subst 11802 8328 11390 11940 11942
subst 9469 11791 11392 11800 11943
subst 9469 11392 10164 11790 11944
subst 9469 10164 9476 11385 11945
subst 9469 9476 8330 10135 11946
mp 8331 9466 11947
mp 8326 2716 11948
intro 11949
gen 11950
mp 7102 7103 11951
intro 11952
dne 11953
mp 8294 2716 11954
intro 11955
gen 11956
mp 7102 7103 11957
intro 11958
dne 11959
mp 8260 2716 11960
intro 11961
gen 11962
mp 7102 7103 11963
intro 11964
dne 11965
intro 11966
intro 11967
intro 11968
gen 11969
gen 11970
gen 11971
gen 11972
gen 11973
mp 1724 8235 11974
intro 11975
mp 1211 2716 2716
intro 11977
intro 11978
mp 1213 2716 11979
intro 11980
dne 11981
spec 1106 112 2716
mp 1034 11983 2716
intro 11984
mp 1108 11982 11985
= 7195 112
= 7196 127
* 127 112
* 11989 337
= 11990 234
* 11261 298
= 11992 375
* 11052 327
= 11994 1
= 1 337
= 6129 1122
imp 11997 89
all 11998
imp 11999 89
+ 1127 327
= 17 12001
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 12000 12006
imp 12007 89
imp 12008 89
imp 1118 12009
imp 12010 89
imp 12011 89
imp 252 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
= 7373 3737
imp 12021 89
all 12022
imp 12023 89
+ 3742 253
= 17 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12024 12030
imp 12031 89
imp 12032 89
imp 3735 12033
imp 12034 89
imp 12035 89
imp 252 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
= 374 3737
imp 12045 89
all 12046
imp 12047 89
+ 3742 112
= 17 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 12048 12054
imp 12055 89
imp 12056 89
imp 3735 12057
imp 12058 89
imp 12059 89
imp 252 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
= 337 1
imp 12068 12069
imp 12044 12070
= 374 6148
imp 12072 89
all 12073
imp 12074 89
+ 6153 112
= 17 12076
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
imp 12075 12081
imp 12082 89
imp 12083 89
imp 6146 12084
imp 12085 89
imp 12086 89
imp 252 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 104
imp 7434 12096
all 12097
spec 1441 253 2716
spec 12098 375 12099
spec 12071 17 12100
mp 12020 12101 2716
mp 1147 12102 2716
refl 375
law 12104
subst 11996 375 17 12103 12105
* 10678 327
= 12107 112
= 1 375
= 3718 1159
imp 12110 89
all 12111
imp 12112 89
+ 1164 298
= 17 12114
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 12113 12119
imp 12120 89
imp 12121 89
imp 1155 12122
imp 12123 89
imp 12124 89
imp 252 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
= 374 1122
imp 12134 89
all 12135
imp 12136 89
+ 1127 112
= 17 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12137 12143
imp 12144 89
imp 12145 89
imp 1118 12146
imp 12147 89
imp 12148 89
imp 252 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
= 375 1
imp 12157 12158
imp 12020 12159
imp 12068 104
imp 7342 12161
all 12162
spec 1441 327 2716
spec 12163 234 12164
spec 12160 5 12165
mp 12133 12166 2716
mp 1184 12167 2716
refl 234
law 12169
subst 12109 234 5 12168 12170
* 70 327
= 12172 112
= 1 234
= 1097 1513
imp 12175 89
all 12176
imp 12177 89
+ 1518 337
= 17 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 12178 12184
imp 12185 89
imp 12186 89
imp 1510 12187
imp 12188 89
imp 12189 89
imp 252 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
= 3718 1478
imp 12199 89
all 12200
imp 12201 89
+ 1483 298
= 17 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12202 12208
imp 12209 89
imp 12210 89
imp 1475 12211
imp 12212 89
imp 12213 89
imp 252 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
= 234 1
imp 9370 12223
imp 12222 12224
= 374 1159
imp 12226 89
all 12227
imp 12228 89
+ 1164 112
= 17 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12229 12235
imp 12236 89
imp 12237 89
imp 1155 12238
imp 12239 89
imp 12240 89
imp 252 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 104
imp 1184 12250
all 12251
spec 1441 337 2716
spec 12252 127 12253
spec 12225 1 12254
mp 12198 12255 2716
imp 734 292
all 12257
all 12258
* 373 5
s 12260
= 336 12261
imp 12262 89
all 12263
imp 12264 89
* 1 12261
+ 12266 127
= 17 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 12265 12272
imp 12273 89
imp 12274 89
imp 12259 12275
imp 12276 89
imp 12277 89
imp 252 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
+ 327 337
= 1109 12287
+ 1 127
+ 1 298
= 12289 12290
= 127 298
imp 12291 12292
= 11794 13
= 234 5
imp 12294 12295
all 12296
spec 46 112 2716
spec 12297 337 12298
spec 12293 327 12299
+ 253 127
= 12301 1
+ 253 298
= 1 12303
refl 12287
law 12305
subst 12304 12287 253 2716 12306
subst 12302 253 12287 12307 2716
mp 12288 12300 12308
subst 12286 112 337 12309 2716
mp 7138 12256 12310
refl 127
law 12312
subst 12174 127 1 12311 12313
subst 12173 1 127 12314 2716
subst 12108 5 234 12171 12315
subst 11995 17 375 12106 12316
intro 12317
mp 1186 2716 2716
intro 12319
intro 12320
mp 1188 2716 12321
intro 12322
dne 12323
mp 1186 12318 12324
intro 12325
mp 403 2716 2716
intro 12327
intro 12328
mp 1188 2716 12329
intro 12330
dne 12331
mp 403 12326 12332
intro 12333
mp 1189 2716 2716
intro 12335
intro 12336
mp 1191 2716 12337
intro 12338
dne 12339
mp 1189 12334 12340
intro 12341
mp 1184 2716 2716
intro 12343
intro 12344
mp 1191 2716 12345
intro 12346
dne 12347
mp 1184 12342 12348
intro 12349
mp 1192 2716 2716
intro 12351
intro 12352
mp 1194 2716 12353
intro 12354
dne 12355
mp 1192 12350 12356
intro 12357
mp 1147 2716 2716
intro 12359
intro 12360
mp 1194 2716 12361
intro 12362
dne 12363
mp 1147 12358 12364
intro 12365
mp 1195 2716 2716
intro 12367
intro 12368
mp 1197 2716 12369
intro 12370
dne 12371
mp 1195 12366 12372
intro 12373
mp 1110 2716 2716
intro 12375
intro 12376
mp 1197 2716 12377
intro 12378
dne 12379
mp 1110 12374 12380
intro 12381
mp 1198 12382 2716
mp 11993 2716 12383
intro 12384
gen 12385
mp 1200 2716 12386
intro 12387
dne 12388
mp 11991 2716 12389
intro 12390
gen 12391
mp 1203 2716 12392
intro 12393
dne 12394
mp 11988 2716 12395
intro 12396
gen 12397
mp 1206 2716 12398
intro 12399
dne 12400
mp 11987 2716 12401
intro 12402
gen 12403
mp 1209 11986 12404
intro 12405
dne 12406
intro 12407
intro 12408
intro 12409
intro 12410
intro 12411
gen 12412
gen 12413
gen 12414
gen 12415
gen 12416
gen 12417
gen 12418
mp 1454 11976 12419
intro 12420
= 336 8148
imp 12422 89
all 12423
imp 12424 89
+ 8153 127
= 17 12426
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 12425 12431
imp 12432 89
imp 12433 89
imp 8146 12434
imp 12435 89
imp 12436 89
imp 252 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 8173 104
imp 12445 12446
all 12447
all 12448
imp 1441 12449
all 12450
imp 1341 104
imp 1282 12452
all 12453
all 12454
ind 1441
spec 1343 5 2716
mp 1282 12457 2716
subst 2136 51 1 8134 12458
intro 12459
intro 12460
gen 12461
gen 12462
mp 12455 12456 12463
= 17 527
imp 12465 89
imp 403 12466
imp 12467 89
imp 12468 89
all 12469
= 169 299
imp 12471 89
all 12472
imp 12473 89
imp 12474 292
all 12475
all 12476
* 4964 5
s 12478
= 374 12479
imp 12480 89
all 12481
imp 12482 89
* 1 12479
+ 12484 112
= 17 12485
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
imp 12483 12490
imp 12491 89
imp 12492 89
imp 12477 12493
imp 12494 89
imp 12495 89
imp 252 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
= 5 789
imp 12505 89
imp 7155 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12504 12511
spec 1412 17 2716
spec 12512 5 12513
mp 12445 12514 2716
= 17 789
imp 12516 89
imp 7155 12517
imp 12518 89
imp 12519 89
all 12520
= 336 12479
imp 12522 89
all 12523
imp 12524 89
+ 12484 127
= 17 12526
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12525 12531
imp 12532 89
imp 12533 89
imp 12477 12534
imp 12535 89
imp 12536 89
imp 252 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
= 374 4210
imp 12546 89
all 12547
imp 12548 89
+ 4215 112
= 17 12550
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12549 12555
imp 12556 89
imp 12557 89
imp 4207 12558
imp 12559 89
imp 12560 89
imp 252 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
= 5 8327
imp 12570 89
imp 7100 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12569 12576
spec 1412 112 2716
spec 12577 5 12578
mp 12545 12579 2716
= 9486 1
mp 12516 2716 2716
intro 12582
intro 12583
mp 12518 2716 12584
intro 12585
dne 12586
subst 5675 17 789 12587 5677
= 9486 8327
imp 7100 2136
imp 326 12590
imp 7576 104
imp 1820 12592
all 12593
spec 12594 5 2716
spec 12591 1 12595
= 112 786
imp 12597 89
imp 365 12598
mp 365 2716 2716
intro 12600
intro 12601
mp 12599 2716 12602
intro 12603
dne 12604
mp 365 12596 12605
mp 7155 2716 2716
intro 12607
intro 12608
mp 12518 2716 12609
intro 12610
dne 12611
mp 7155 12606 12612
refl 786
law 12614
subst 12589 5 1 12613 12615
subst 12581 789 17 12588 12616
mp 12597 2716 2716
intro 12618
intro 12619
mp 12599 2716 12620
intro 12621
dne 12622
subst 7194 786 17 12617 12623
mp 5647 2716 12624
intro 12625
gen 12626
mp 12521 12580 12627
intro 12628
dne 12629
mp 37 2716 12630
intro 12631
gen 12632
mp 12470 12515 12633
intro 12634
dne 12635
intro 12636
intro 12637
gen 12638
gen 12639
intro 12640
gen 12641
mp 12451 12464 12642
mp 1442 12421 12643
intro 12644
imp 12470 89
= 112 789
imp 12647 89
imp 7155 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
s 9486
= 7 12654
imp 12655 89
all 12656
imp 12657 89
* 1 12654
+ 12659 5
= 112 12660
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 12658 12665
imp 12666 89
imp 12667 89
all 12668
= 234 265
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 263 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
all 12679
spec 559 5 2716
spec 12680 1 12681
spec 557 112 12682
= 127 8327
imp 12684 89
imp 7100 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
spec 12688 1 2716
= 127 245
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 243 12696
imp 12697 89
= 375 265
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 263 12703
imp 12704 89
= 375 284
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 282 12710
imp 12711 89
imp 12705 12712
imp 369 12713
all 12714
all 12715
= 169 378
imp 12717 89
all 12718
imp 12719 89
+ 383 17
= 127 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12720 12726
imp 12727 89
imp 12728 89
imp 12716 12729
imp 12730 89
imp 12731 89
imp 12698 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
spec 7153 17 2716
s 9511
= 237 12739
imp 12740 89
all 12741
imp 12742 89
* 1 12739
+ 12744 51
= 112 12745
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 12743 12750
imp 12751 89
* 276 127
s 12753
= 275 12754
imp 12755 89
all 12756
imp 12757 89
* 1 12754
+ 12759 273
= 234 12760
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 12758 12765
imp 12766 89
imp 962 12767
imp 1372 12768
all 12769
all 12770
imp 12771 12668
imp 12772 89
imp 12773 89
imp 12752 12774
imp 12775 89
spec 12735 5 2716
mp 12752 2716 2716
= 7 607
imp 12779 89
all 12780
imp 12781 89
* 1 607
+ 12783 5
= 375 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
+ 12261 1
* 2237 234
s 12793
= 12792 12794
imp 12795 89
all 12796
imp 12797 89
* 1 12794
+ 12799 12260
= 375 12800
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 12798 12805
imp 12806 89
imp 12791 12807
imp 5477 12808
* 276 375
s 12810
= 275 12811
imp 12812 89
all 12813
imp 12814 89
* 1 12811
+ 12816 273
= 337 12817
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
imp 12815 12822
imp 12823 89
imp 749 12824
imp 4204 12825
all 12826
spec 12827 5 2716
spec 12809 1 12828
= 5975 338
imp 12830 89
all 12831
imp 12832 89
= 7312 5
imp 12834 89
all 12835
imp 12836 89
= 374 5
imp 12838 89
all 12839
imp 12840 89
imp 12837 12841
imp 5445 12842
imp 108 5656
imp 4794 12844
all 12845
spec 125 6 2716
spec 12846 375 12847
spec 12843 376 12848
mp 1372 12849 2716
spec 102 375 2716
mp 12833 12850 12851
mp 8143 12829 12852
mp 962 12853 2716
intro 12854
intro 12855
gen 12856
gen 12857
mp 12771 2716 12858
mp 12667 12859 2716
intro 12860
mp 12773 12778 12861
intro 12862
mp 12776 12777 12863
intro 12864
mp 12737 12738 12865
intro 12866
mp 7155 2716 12867
+ 1377 1
* 1643 17
s 12870
= 12869 12871
imp 12872 89
all 12873
imp 12874 89
* 1 12871
+ 12876 1376
= 112 12877
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 12875 12882
imp 12883 89
= 336 12871
imp 12885 89
all 12886
imp 12887 89
+ 12876 127
= 112 12889
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
imp 12888 12894
imp 12895 89
* 4964 112
s 12897
= 297 12898
imp 12899 89
all 12900
imp 12901 89
* 1 12898
+ 12903 234
= 127 12904
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 12902 12909
imp 12910 89
= 7 12898
imp 12912 89
all 12913
imp 12914 89
+ 12903 5
= 127 12916
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 12915 12921
imp 12922 89
imp 12923 7194
imp 12911 12924
* 4208 127
s 12926
= 169 12927
imp 12928 89
all 12929
imp 12930 89
* 1 12927
+ 12932 17
= 234 12933
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 12931 12938
imp 12939 89
= 7 12927
imp 12941 89
all 12942
imp 12943 89
+ 12932 5
= 234 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12944 12950
imp 12951 89
imp 12952 104
imp 12940 12953
all 12954
= 169 607
imp 12956 89
all 12957
imp 12958 89
+ 12783 17
= 375 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12959 12965
imp 12966 89
imp 12791 104
imp 12967 12968
all 12969
all 12970
= 337 685
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 683 12976
imp 12977 89
= 337 835
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 834 12983
imp 12984 89
imp 12985 104
imp 12978 12986
all 12987
all 12988
all 12989
spec 848 17 2716
spec 12990 5 12991
spec 12971 335 12992
spec 12955 112 12993
spec 12925 789 12994
mp 12896 12995 2716
= 297 296
imp 12997 89
all 12998
imp 12999 89
= 3438 376
imp 13001 89
all 13002
imp 13003 89
s 9489
= 7 13005
imp 13006 89
all 13007
imp 13008 89
* 1 13005
+ 13010 5
= 127 13011
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
imp 13009 13016
imp 13017 89
+ 378 1
= 13019 12898
imp 13020 89
all 13021
imp 13022 89
+ 12903 377
= 127 13024
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
imp 13023 13029
imp 13030 89
imp 13018 13031
imp 13004 13032
imp 8143 12768
all 13034
spec 13035 127 2716
spec 13033 1 13036
spec 92 335 2716
mp 13000 13037 13038
mp 12667 13039 2716
mp 12884 12996 13040
mp 12647 12868 13041
intro 13042
mp 12650 12691 13043
intro 13044
mp 12690 2716 13045
intro 13046
gen 13047
mp 12669 12683 13048
intro 13049
dne 13050
intro 13051
mp 1356 2716 2716
intro 13053
intro 13054
mp 1358 2716 13055
intro 13056
dne 13057
mp 1356 13052 13058
intro 13059
mp 994 2716 2716
intro 13061
intro 13062
mp 1358 2716 13063
intro 13064
dne 13065
mp 994 13060 13066
intro 13067
mp 1359 2716 2716
intro 13069
intro 13070
mp 1361 2716 13071
intro 13072
dne 13073
mp 1359 13068 13074
intro 13075
mp 252 2716 2716
intro 13077
intro 13078
mp 1361 2716 13079
intro 13080
dne 13081
mp 252 13076 13082
intro 13083
mp 1362 13084 2716
mp 12653 2716 13085
intro 13086
gen 13087
mp 1364 2716 13088
intro 13089
dne 13090
mp 12646 2716 13091
intro 13092
gen 13093
mp 1367 2716 13094
intro 13095
dne 13096
intro 13097
gen 13098
gen 13099
mp 1413 12645 13100
intro 13101
= 5 51
= 17 51
= 336 12739
imp 13105 89
all 13106
imp 13107 89
+ 12744 127
= 112 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13108 13114
imp 13115 89
= 7 12739
imp 13117 89
all 13118
imp 13119 89
+ 12744 5
= 112 13121
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 13120 13126
imp 13127 89
imp 13128 5651
imp 13116 13129
s 9514
= 169 13131
imp 13132 89
all 13133
imp 13134 89
* 1 13131
+ 13136 17
= 127 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13135 13142
imp 13143 89
= 7 13131
imp 13145 89
all 13146
imp 13147 89
+ 13136 5
= 127 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13148 13154
imp 13155 89
imp 13156 104
imp 13144 13157
all 13158
= 375 685
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 683 13164
imp 13165 89
= 375 835
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 834 13171
imp 13172 89
imp 13173 104
imp 13166 13174
all 13175
all 13176
all 13177
spec 848 5 2716
spec 13178 1 13179
spec 846 0 13180
spec 13159 17 13181
spec 13130 51 13182
mp 1329 13183 2716
mp 252 13184 2716
intro 13185
mp 1329 2716 2716
intro 13187
intro 13188
mp 1331 2716 13189
intro 13190
dne 13191
mp 1329 13186 13192
intro 13193
mp 443 2716 2716
intro 13195
intro 13196
mp 1331 2716 13197
intro 13198
dne 13199
mp 443 13194 13200
intro 13201
mp 1332 2716 2716
intro 13203
intro 13204
mp 1334 2716 13205
intro 13206
dne 13207
mp 1332 13202 13208
intro 13209
mp 1334 2716 13079
intro 13211
dne 13212
mp 252 13210 13213
intro 13214
mp 1335 13215 2716
mp 13104 2716 13216
intro 13217
gen 13218
mp 1337 2716 13219
intro 13220
dne 13221
mp 13103 2716 13222
intro 13223
gen 13224
mp 1340 2716 13225
intro 13226
dne 13227
intro 13228
gen 13229
mp 1344 13102 13230
intro 13231
imp 204 89
spec 780 1 2716
spec 779 5 13234
mp 13233 13235 2716
mp 186 2716 13236
intro 13237
dne 13238
intro 13239
gen 13240
gen 13241
mp 1317 13232 13242
intro 13243
* 55 51
= 13245 1
+ 0 5
= 13247 5
+ 0 17
= 13249 17
= 13245 5
imp 4518 1231
imp 1070 1291
imp 13253 89
imp 13254 89
imp 4524 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 4523 13269
imp 13270 89
imp 13252 13271
imp 13272 89
imp 13251 13273
imp 1402 13274
imp 455 13275
imp 1437 13276
imp 13250 13277
= 1233 112
= 336 0
imp 13280 89
all 13281
imp 13282 89
imp 13283 1231
= 2 127
imp 13285 89
all 13286
imp 13287 89
= 1233 337
imp 1796 1291
imp 13290 89
imp 13291 89
imp 13289 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13288 13306
imp 13307 89
imp 13284 13308
imp 13309 89
imp 1284 13310
imp 403 13311
imp 1282 13312
imp 6853 13313
imp 13279 13314
all 13315
+ 0 127
= 13317 127
= 297 0
imp 13319 89
all 13320
imp 13321 89
imp 13322 1231
= 2 234
imp 13324 89
all 13325
imp 13326 89
= 1233 298
imp 1503 1291
imp 13329 89
imp 13330 89
imp 13328 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13327 13345
imp 13346 89
imp 13323 13347
imp 13348 89
imp 1284 13349
imp 7155 13350
imp 1282 13351
imp 1258 13352
imp 13318 13353
all 13354
all 13355
= 3438 0
imp 13357 89
all 13358
imp 13359 89
imp 13360 1231
= 2 375
imp 13362 89
all 13363
imp 13364 89
= 1233 327
imp 3472 1291
imp 13367 89
imp 13368 89
imp 13366 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13365 13383
imp 13384 89
imp 13361 13385
imp 13386 89
imp 1284 13387
imp 403 13388
imp 1282 13389
imp 326 13390
imp 4459 13391
all 13392
all 13393
all 13394
= 1097 0
imp 13396 89
all 13397
imp 13398 89
imp 13399 1102
= 2 337
imp 13401 89
all 13402
imp 13403 89
= 1233 253
imp 1282 1190
imp 13406 89
imp 13407 89
imp 1147 13408
imp 13409 89
imp 13410 89
imp 13405 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13404 13425
imp 13426 89
imp 13400 13427
imp 13428 89
imp 1096 13429
imp 403 13430
imp 1282 13431
imp 1070 13432
imp 4524 13433
all 13434
all 13435
all 13436
all 13437
spec 7056 0 7057
spec 13438 51 13439
spec 13395 5 13440
spec 13356 1 13441
spec 13316 51 13442
spec 13278 1 13443
spec 3 5 2716
mp 13248 13444 13445
mp 987 13446 2716
mp 455 13447 2716
mp 987 13448 2716
* 238 51
= 13450 1
= 13450 52
refl 13245
law 13453
subst 13452 55 1 11352 13454
subst 13451 52 1 7073 13455
mp 13246 13449 13456
mp 4480 2716 13457
intro 13458
gen 13459
mp 1030 6782 13460
intro 13461
dne 13462
gen 13463
mp 1313 13244 13464
intro 13465
spec 181 375 2716
= 5975 5
imp 13468 89
all 13469
imp 13470 89
= 3718 5
imp 13472 89
all 13473
imp 13474 89
imp 13471 13475
imp 5973 13476
= 6129 17
imp 13478 89
all 13479
imp 13480 89
= 6129 5
imp 13482 89
all 13483
imp 13484 89
imp 108 13485
imp 13481 13486
all 13487
spec 125 376 2716
spec 13488 234 13489
spec 13477 375 13490
mp 1101 13491 2716
mp 1108 13492 11985
mp 6976 13467 13493
intro 13494
dne 13495
intro 13496
mp 1103 2716 13497
+ 298 375
= 13499 327
imp 7576 3399
imp 13501 89
imp 13502 89
imp 5036 13503
imp 13504 89
imp 13505 89
imp 3472 13506
imp 13507 89
imp 13508 89
imp 13500 13509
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
spec 1208 112 2716
+ 337 234
= 13522 298
= 1097 1478
imp 13524 89
all 13525
imp 13526 89
+ 1483 337
= 17 13528
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
imp 13527 13533
imp 13534 89
imp 13535 89
imp 1475 13536
imp 13537 89
imp 13538 89
imp 252 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 9768 89
imp 7100 13548
imp 13549 89
imp 13550 89
imp 1538 13551
imp 13552 89
imp 13553 89
imp 13547 13554
imp 13555 89
imp 13556 89
imp 13523 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
spec 13518 17 2716
= 5207 337
= 3438 1513
imp 13568 89
all 13569
imp 13570 89
+ 1518 375
= 17 13572
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 13571 13577
imp 13578 89
imp 13579 89
imp 1510 13580
imp 13581 89
imp 13582 89
imp 252 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 9760 89
imp 7155 13592
imp 13593 89
imp 13594 89
imp 1070 13595
imp 13596 89
imp 13597 89
imp 13591 13598
imp 13599 89
imp 13600 89
imp 13567 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
spec 13563 5 2716
spec 13604 1 2716
mp 1034 2716 2716
mp 1070 2716 2716
mp 1094 2716 2716
mp 1096 12327 2716
intro 13612
mp 1617 13611 13613
intro 13614
mp 1734 13610 13615
intro 13616
mp 1737 13609 13617
intro 13618
mp 1740 13608 13619
intro 13620
mp 13606 13607 13621
intro 13622
mp 13565 13566 13623
intro 13624
mp 13520 13521 13625
intro 13626
intro 13627
mp 1211 13498 13628
intro 13629
intro 13630
intro 13631
intro 13632
intro 13633
intro 13634
gen 13635
gen 13636
gen 13637
gen 13638
gen 13639
gen 13640
gen 13641
mp 1226 13466 13642
intro 13643
imp 1368 89
all 13645
imp 13646 89
imp 1031 13647
all 13648
imp 1341 89
all 13650
imp 13651 89
ind 1031
spec 13650 51 2716
mp 455 13654 2716
intro 13655
mp 13652 13653 13656
imp 8173 89
all 13658
imp 13659 89
spec 13658 58 2716
* 296 112
s 13662
+ 13663 1
= 13664 8148
imp 13665 89
all 13666
imp 13667 89
+ 8153 13662
= 17 13669
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 13668 13674
imp 13675 89
imp 13676 89
imp 8146 13677
imp 13678 89
imp 13679 89
imp 252 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 1402 13688
spec 1027 5 2716
spec 13689 1 13690
mp 987 13691 2716
mp 1025 13661 13692
intro 13693
mp 13660 2716 13694
intro 13695
gen 13696
mp 1030 2716 13697
intro 13698
dne 13699
intro 13700
gen 13701
mp 13649 13657 13702
mp 1032 13644 13703
intro 13704
* 296 127
s 13706
+ 13707 1
= 13708 8148
imp 13709 89
all 13710
imp 13711 89
+ 8153 13706
= 17 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13712 13718
imp 13719 89
imp 13720 89
imp 8146 13721
imp 13722 89
imp 13723 89
imp 252 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
* 376 234
s 13733
+ 13734 1
= 13735 12479
imp 13736 89
all 13737
imp 13738 89
+ 12484 13733
= 17 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13739 13745
imp 13746 89
imp 13747 89
imp 12477 13748
imp 13749 89
imp 13750 89
imp 252 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
= 7 604
imp 13760 89
all 13761
imp 13762 89
* 1 604
+ 13764 5
= 375 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13763 13770
imp 13771 89
imp 13772 272
imp 12474 13773
all 13774
all 13775
imp 13776 89
imp 13747 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
all 13783
imp 749 272
imp 4204 13785
all 13786
all 13787
imp 13788 89
imp 12557 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
* 373 17
= 327 908
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 906 13803
imp 13804 89
imp 13805 272
imp 900 13806
all 13807
all 13808
imp 13809 89
imp 896 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
all 13818
all 13819
spec 931 5 2716
spec 13820 1 13821
spec 929 373 13822
spec 13797 13798 13823
* 338 375
s 13825
+ 13826 1
= 13827 4210
imp 13828 89
all 13829
imp 13830 89
+ 4215 13825
= 17 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13831 13837
imp 13838 89
imp 13839 89
imp 4207 13840
imp 13841 89
imp 13842 89
imp 252 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
* 299 337
s 13852
+ 13853 1
= 13854 4379
imp 13855 89
all 13856
imp 13857 89
+ 4384 13852
= 17 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13858 13864
imp 13865 89
imp 13866 89
imp 4376 13867
imp 13868 89
imp 13869 89
imp 252 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
= 112 245
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 243 13883
imp 13884 89
= 234 284
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 282 13890
imp 13891 89
imp 12676 13892
imp 4204 13893
all 13894
all 13895
= 112 13832
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 13831 13901
imp 13902 89
imp 13903 89
imp 13896 13904
imp 13905 89
imp 13906 89
imp 13885 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
spec 13876 5 2716
spec 13910 1 2716
= 237 13131
imp 13915 89
all 13916
imp 13917 89
+ 13136 51
= 127 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
imp 13918 13924
imp 13925 89
= 456 376
imp 13927 89
all 13928
imp 13929 89
= 456 338
imp 13931 89
all 13932
imp 13933 89
* 51 127
s 13935
= 7 13936
imp 13937 89
all 13938
imp 13939 89
* 1 13936
+ 13941 5
= 234 13942
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
imp 13940 13947
imp 13948 89
imp 13949 13128
imp 13934 13950
spec 13775 0 2716
spec 13951 51 13952
spec 460 234 2716
mp 13930 13953 13954
mp 13926 13955 2716
mp 252 2716 13956
= 5 337
imp 13958 89
* 276 234
s 13960
= 275 13961
imp 13962 89
all 13963
imp 13964 89
* 1 13961
+ 13966 273
= 375 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13965 13972
imp 13973 89
= 4359 299
imp 13975 89
all 13976
imp 13977 89
= 4549 1043
imp 13979 89
all 13980
imp 13981 89
* 2237 375
s 13983
= 7 13984
imp 13985 89
all 13986
imp 13987 89
* 1 13984
+ 13989 5
= 337 13990
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 13988 13995
imp 13996 89
= 7 2239
imp 13998 89
all 13999
imp 14000 89
+ 2244 5
= 234 14002
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 14001 14007
imp 14008 89
imp 13997 14009
imp 13982 14010
imp 915 13772
imp 4373 14012
all 14013
spec 14014 6 2716
spec 14011 58 14015
= 4549 6
imp 14017 89
all 14018
imp 14019 89
imp 12841 14020
spec 175 6 2716
spec 14021 337 14022
mp 369 14023 2716
mp 13978 14016 14024
= 374 327
imp 14026 89
all 14027
imp 14028 89
* 373 375
s 14030
= 7 14031
imp 14032 89
all 14033
imp 14034 89
* 1 14031
+ 14036 5
= 337 14037
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14035 14042
imp 14043 89
= 12792 13984
imp 14045 89
all 14046
imp 14047 89
+ 13989 12260
= 337 14049
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 14048 14054
imp 14055 89
imp 14044 14056
imp 14029 14057
* 276 337
s 14059
= 275 14060
imp 14061 89
all 14062
imp 14063 89
* 1 14060
+ 14065 273
= 298 14066
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 14064 14071
imp 14072 89
imp 915 14073
imp 257 14074
all 14075
spec 14076 5 2716
spec 14058 1 14077
mp 369 14078 2716
all 14014
imp 1917 948
all 14081
all 14082
= 374 1043
imp 14084 89
all 14085
imp 14086 89
imp 842 14044
imp 14087 14088
imp 14083 14089
* 168 327
s 14091
= 7 14092
imp 14093 89
all 14094
imp 14095 89
* 1 14092
+ 14097 5
= 253 14098
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 14096 14103
imp 14104 89
imp 14105 915
imp 1583 14106
all 14107
all 14108
imp 13772 915
imp 4373 14110
imp 14109 14111
all 14112
* 168 253
s 14114
= 7 14115
imp 14116 89
all 14117
imp 14118 89
* 1 14115
+ 14120 5
= 1035 14121
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 14119 14126
imp 14127 89
imp 14128 947
imp 734 14129
all 14130
all 14131
imp 749 947
imp 955 14133
imp 14132 14134
all 14135
all 14136
* 168 1035
s 14138
= 7 14139
imp 14140 89
all 14141
imp 14142 89
* 1 14139
+ 14144 5
= 1156 14145
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 14143 14150
imp 14151 89
= 253 742
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
imp 740 14157
imp 14158 89
imp 14152 14159
imp 734 14160
all 14161
all 14162
= 298 861
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 859 14168
imp 14169 89
imp 14170 14105
imp 955 14171
imp 14163 14172
all 14173
all 14174
all 14175
* 168 1156
s 14177
= 7 14178
imp 14179 89
all 14180
imp 14181 89
* 1 14178
+ 14183 5
= 1119 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14182 14189
imp 14190 89
imp 14191 749
imp 734 14192
all 14193
all 14194
imp 962 14128
imp 955 14196
imp 14195 14197
all 14198
all 14199
all 14200
all 14201
= 1148 940
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 938 14207
imp 14208 89
imp 14209 749
imp 734 14210
all 14211
all 14212
= 1156 742
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 740 14218
imp 14219 89
imp 962 14220
imp 955 14221
imp 14213 14222
all 14223
all 14224
all 14225
all 14226
all 14227
spec 971 234 2716
spec 14228 127 14229
spec 14202 112 14230
spec 14176 17 14231
spec 14137 338 14232
spec 14113 5 14233
spec 14090 1 14234
mp 14080 14235 2716
mp 12474 14236 2716
mp 272 14237 2716
mp 13772 14079 14238
mp 13974 14025 14239
intro 14240
= 25 298
imp 14242 89
all 14243
imp 14244 89
imp 2136 89
imp 14246 12841
imp 121 14247
spec 210 5 2716
spec 14248 337 14249
= 374 6
imp 14251 89
all 14252
imp 14253 89
imp 14254 121
spec 492 5 2716
spec 14255 337 14256
mp 12474 14257 2716
mp 14245 14250 14258
mp 13959 14259 2716
mp 369 14241 14260
mp 291 2716 14261
intro 14262
* 6 17
s 14264
+ 14265 1
* 4192 127
s 14267
= 14266 14268
imp 14269 89
all 14270
imp 14271 89
* 1 14268
+ 14273 14264
= 234 14274
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 14272 14279
imp 14280 89
subst 6339 5 337 2716 6600
+ 1045 1
* 1921 127
s 14284
= 14283 14285
imp 14286 89
all 14287
imp 14288 89
* 1 14285
+ 14290 1044
= 234 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14289 14296
imp 14297 89
= 7 8333
imp 14299 89
all 14300
imp 14301 89
* 1 8333
+ 14303 5
= 127 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 14302 14309
imp 14310 89
= 1097 8333
imp 14312 89
all 14313
imp 14314 89
+ 14303 337
= 127 14316
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 14315 14321
imp 14322 89
= 3718 8360
imp 14324 89
all 14325
imp 14326 89
* 1 8360
+ 14328 298
= 234 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14327 14334
imp 14335 89
= 7 8360
imp 14337 89
all 14338
imp 14339 89
+ 14328 5
= 234 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14340 14346
imp 14347 89
imp 14348 12069
imp 14336 14349
= 169 8387
imp 14351 89
all 14352
imp 14353 89
* 1 8387
+ 14355 17
= 375 14356
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 14354 14361
imp 14362 89
= 7 8387
imp 14364 89
all 14365
imp 14366 89
+ 14355 5
= 375 14368
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 14367 14373
imp 14374 89
imp 14375 104
imp 14363 14376
all 14377
= 169 14031
imp 14379 89
all 14380
imp 14381 89
+ 14036 17
= 337 14383
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 14382 14388
imp 14389 89
imp 14044 104
imp 14390 14391
all 14392
all 14393
= 298 685
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 683 14399
imp 14400 89
= 298 835
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 834 14406
imp 14407 89
imp 14408 104
imp 14401 14409
all 14410
all 14411
all 14412
spec 848 112 2716
spec 14413 17 14414
spec 14394 337 14415
spec 14378 375 14416
spec 14350 1 14417
* 299 234
s 14419
= 1097 14420
imp 14421 89
all 14422
imp 14423 89
* 1 14420
+ 14425 337
= 375 14426
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 14424 14431
imp 14432 89
= 3718 299
imp 14434 89
all 14435
imp 14436 89
= 6129 1043
imp 14438 89
all 14439
imp 14440 89
* 1043 375
s 14442
= 7 14443
imp 14444 89
all 14445
imp 14446 89
* 1 14443
+ 14448 5
= 337 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 14447 14454
imp 14455 89
imp 14456 14348
imp 14441 14457
spec 14014 337 2716
spec 14458 375 14459
spec 92 338 2716
mp 14437 14460 14461
mp 14433 14462 2716
mp 14323 14418 14463
= 169 648
imp 14465 89
all 14466
imp 14467 89
* 1 648
+ 14469 17
= 234 14470
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 14468 14475
imp 14476 89
subst 14477 5 337 2716 2716
mp 14311 14464 14478
subst 14298 375 1 14479 2716
subst 14281 337 5 14282 14480
mp 291 2716 14481
intro 14482
mp 13959 14263 14483
intro 14484
dne 14485
intro 14486
intro 14487
gen 14488
gen 14489
mp 12477 2716 14490
mp 13747 14491 2716
intro 14492
mp 13750 13957 14493
intro 14494
mp 13753 13914 14495
intro 14496
mp 13912 13913 14497
intro 14498
intro 14499
mp 13776 2716 2716
intro 14501
intro 14502
mp 13778 2716 14503
intro 14504
dne 14505
mp 13776 14500 14506
intro 14507
mp 13747 2716 2716
intro 14509
intro 14510
mp 13778 2716 14511
intro 14512
dne 14513
mp 13747 14508 14514
intro 14515
mp 13779 14516 2716
mp 13878 2716 14517
intro 14518
gen 14519
mp 13781 2716 14520
intro 14521
dne 14522
mp 13851 2716 14523
intro 14524
gen 14525
mp 13784 13824 14526
intro 14527
dne 14528
intro 14529
mp 896 2716 2716
intro 14531
intro 14532
mp 977 2716 14533
intro 14534
dne 14535
mp 896 14530 14536
intro 14537
mp 975 2716 2716
intro 14539
intro 14540
mp 977 2716 14541
intro 14542
dne 14543
mp 975 14538 14544
intro 14545
mp 978 2716 2716
intro 14547
intro 14548
mp 980 2716 14549
intro 14550
dne 14551
mp 978 14546 14552
intro 14553
mp 980 2716 13079
intro 14555
dne 14556
mp 252 14554 14557
intro 14558
mp 981 14559 2716
mp 13759 2716 14560
intro 14561
gen 14562
mp 983 2716 14563
intro 14564
dne 14565
mp 13732 2716 14566
intro 14567
gen 14568
mp 986 2716 14569
intro 14570
dne 14571
intro 14572
gen 14573
gen 14574
mp 1028 13705 14575
intro 14576
* 373 337
s 14578
= 7 14579
imp 14580 89
all 14581
imp 14582 89
* 1 14579
+ 14584 5
= 298 14585
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 14583 14590
imp 14591 89
imp 14592 89
all 14593
imp 947 89
all 14595
imp 14596 89
= 253 265
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 263 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
all 14607
spec 559 375 2716
spec 14608 234 14609
spec 14597 5 14610
= 169 14579
imp 14612 89
all 14613
imp 14614 89
+ 14584 17
= 298 14616
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 14615 14621
imp 14622 89
* 335 298
s 14624
= 7 14625
imp 14626 89
all 14627
imp 14628 89
* 1 14625
+ 14630 5
= 327 14631
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 14629 14636
imp 14637 89
* 335 375
s 14639
= 169 14640
imp 14641 89
all 14642
imp 14643 89
* 1 14640
+ 14645 17
= 337 14646
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 14644 14651
imp 14652 89
= 7 14640
imp 14654 89
all 14655
imp 14656 89
+ 14645 5
= 337 14658
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 14657 14663
imp 14664 89
imp 14665 104
imp 14653 14666
* 296 337
s 14668
= 169 14669
imp 14670 89
all 14671
imp 14672 89
* 1 14669
+ 14674 17
= 298 14675
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 14673 14680
imp 14681 89
= 7 14669
imp 14683 89
all 14684
imp 14685 89
+ 14674 5
= 298 14687
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 14686 14692
imp 14693 89
imp 14694 104
imp 14682 14695
all 14696
* 373 298
s 14698
= 169 14699
imp 14700 89
all 14701
imp 14702 89
* 1 14699
+ 14704 17
= 327 14705
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 14703 14710
imp 14711 89
= 7 14699
imp 14713 89
all 14714
imp 14715 89
+ 14704 5
= 327 14717
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 14716 14722
imp 14723 89
imp 14724 104
imp 14712 14725
all 14726
all 14727
= 253 685
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 683 14733
imp 14734 89
= 253 835
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
imp 834 14740
imp 14741 89
imp 14742 104
imp 14735 14743
all 14744
all 14745
all 14746
spec 848 234 2716
spec 14747 127 14748
spec 14728 17 14749
spec 14697 1 14750
spec 14667 5 14751
imp 14638 14665
imp 1577 14753
imp 900 14106
all 14755
spec 14756 17 2716
spec 14754 1 14757
mp 1911 14758 2716
mp 14592 14759 2716
mp 12791 14752 14760
mp 12967 14761 2716
subst 14638 1 5 14762 2716
mp 14623 2716 14763
intro 14764
gen 14765
mp 14594 14611 14766
intro 14767
dne 14768
intro 14769
intro 14770
intro 14771
gen 14772
gen 14773
gen 14774
gen 14775
gen 14776
gen 14777
gen 14778
mp 972 14577 14779
intro 14780
imp 587 508
imp 469 14782
all 14783
+ 234 17
+ 14785 1
= 14786 5
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 14784 14791
imp 14792 89
imp 14793 89
imp 469 14794
imp 14795 89
imp 14796 89
all 14797
+ 1771 1
= 14799 5
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 511 14804
imp 14805 89
imp 14806 89
imp 469 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
spec 521 113 2716
spec 14812 5 14813
imp 947 272
imp 1372 14815
all 14816
all 14817
imp 14818 89
imp 1425 14819
imp 14820 89
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 915 868
imp 900 14828
all 14829
all 14830
imp 14831 89
all 14832
= 4971 5
imp 14834 89
all 14835
imp 14836 89
imp 5669 508
imp 469 14838
all 14839
= 1104 5
imp 14841 89
all 14842
imp 14843 89
imp 947 868
imp 1372 14845
all 14846
all 14847
imp 14848 89
all 14849
imp 14850 89
imp 14844 14851
imp 14840 14852
imp 469 14853
imp 14105 868
imp 734 14855
all 14856
all 14857
imp 14858 89
all 14859
imp 14860 89
imp 13471 14861
imp 511 14862
imp 469 14863
all 14864
= 1035 742
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 740 14870
imp 14871 89
imp 14872 868
imp 734 14873
all 14874
all 14875
imp 14876 89
all 14877
imp 14878 89
imp 12837 14879
imp 511 14880
imp 469 14881
all 14882
all 14883
spec 881 127 2716
spec 14884 112 14885
spec 14865 17 14886
spec 14854 1 14887
mp 469 14888 2716
mp 14784 14889 2716
= 4971 14785
imp 14891 89
all 14892
imp 14893 89
= 1104 1771
imp 14895 89
all 14896
imp 14897 89
imp 14803 14844
imp 14898 14899
= 5975 17
imp 14901 89
all 14902
imp 14903 89
imp 108 13471
imp 14904 14905
all 14906
spec 125 127 2716
spec 14907 9646 14908
spec 14900 1 14909
= 9646 9646
spec 14892 5 2716
refl 9646
law 14913
mp 14911 14912 14914
intro 14915
mp 14894 14910 14916
mp 14790 14917 2716
mp 14837 14890 14918
imp 14105 272
imp 369 14920
all 14921
all 14922
imp 14923 89
imp 6841 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
= 336 13663
imp 14933 89
all 14934
imp 14935 89
* 1 13663
+ 14937 127
= 5 14938
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
imp 14936 14943
imp 14944 89
= 127 13765
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 13763 14950
imp 14951 89
= 112 13765
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 13763 14957
imp 14958 89
imp 14952 14959
imp 1372 14960
all 14961
all 14962
imp 14963 89
imp 14945 14964
imp 14965 89
imp 14966 89
all 14967
imp 5669 639
imp 469 14969
all 14970
= 8 375
imp 14972 89
all 14973
imp 14974 89
imp 14975 720
imp 469 14976
all 14977
* 376 127
s 14979
= 169 14980
imp 14981 89
all 14982
imp 14983 89
* 1 14980
+ 14985 17
= 5 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14984 14991
imp 14992 89
= 234 742
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 740 14998
imp 14999 89
imp 15000 756
imp 369 15001
all 15002
all 15003
imp 15004 89
imp 14993 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 504 15010
imp 14978 15011
imp 716 15012
imp 504 591
imp 469 15014
all 15015
= 5 12960
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 12959 15021
imp 15022 89
= 375 908
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 906 15028
imp 15029 89
= 112 908
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
imp 906 15035
imp 15036 89
imp 15030 15037
imp 734 15038
all 15039
all 15040
imp 15041 89
imp 15023 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 587 15047
imp 15016 15048
imp 583 15049
all 15050
spec 772 1 2716
spec 771 5 15052
spec 15051 112 15053
spec 15013 17 15054
mp 465 15055 2716
mp 14971 15056 2716
= 14799 17
imp 15058 89
all 15059
imp 15060 89
= 113 1771
imp 15062 89
all 15063
imp 15064 89
= 128 5810
imp 15066 89
all 15067
imp 15068 89
+ 5810 1
= 15070 5
imp 15071 89
all 15072
imp 15073 89
imp 15074 853
imp 15069 15075
= 4971 17
imp 15077 89
all 15078
imp 15079 89
imp 108 14837
imp 15080 15081
all 15082
spec 125 17 2716
spec 15083 14785 15084
spec 15076 5 15085
+ 17 234
= 15087 14785
spec 15063 234 2716
+ 1 112
= 113 15090
spec 15 17 2716
spec 15091 234 15092
mp 15088 15089 15093
intro 15094
mp 15065 15086 15095
mp 15061 15096 2716
mp 117 15057 15097
= 3438 340
imp 15099 89
all 15100
imp 15101 89
+ 345 375
= 17 15103
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
imp 15102 15108
imp 15109 89
imp 14128 272
imp 331 15111
all 15112
all 15113
imp 15114 89
imp 15110 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
all 15121
imp 15122 89
spec 15121 1 2716
imp 947 14959
imp 1372 15125
all 15126
all 15127
imp 15128 89
imp 14945 15129
imp 15130 89
spec 14927 17 2716
mp 14945 2716 2716
= 234 14037
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 14035 15138
imp 15139 89
= 127 14037
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 14035 15145
imp 15146 89
imp 15140 15147
imp 5445 15148
= 234 908
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
imp 906 15154
imp 15155 89
imp 15030 15156
imp 331 15157
all 15158
spec 15159 5 2716
spec 15149 1 15160
mp 1372 15161 2716
* 373 327
s 15163
= 7 15164
imp 15165 89
all 15166
imp 15167 89
* 1 15164
+ 15169 5
= 253 15170
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 15168 15175
imp 15176 89
imp 15177 15140
imp 5445 15178
imp 14128 15030
imp 331 15180
all 15181
spec 15182 5 2716
spec 15179 1 15183
mp 1372 15184 2716
mp 947 15185 2716
mp 14952 15162 15186
intro 15187
intro 15188
gen 15189
gen 15190
mp 15128 15133 15191
intro 15192
mp 15131 15132 15193
intro 15194
mp 14929 15124 15195
intro 15196
intro 15197
mp 14963 2716 2716
intro 15199
intro 15200
mp 14965 2716 15201
intro 15202
dne 15203
mp 14963 15198 15204
intro 15205
intro 15133
intro 15207
mp 14965 2716 15208
intro 15209
dne 15210
mp 14945 15206 15211
intro 15212
mp 14966 15213 2716
mp 15123 2716 15214
intro 15215
gen 15216
mp 14968 15098 15217
intro 15218
dne 15219
mp 14932 2716 15220
intro 15221
gen 15222
mp 14833 14919 15223
intro 15224
dne 15225
intro 15226
mp 14790 2716 2716
intro 15228
intro 15229
mp 14792 2716 15230
intro 15231
dne 15232
mp 14790 15227 15233
intro 15234
mp 14784 2716 2716
intro 15236
intro 15237
mp 14792 2716 15238
intro 15239
dne 15240
mp 14784 15235 15241
intro 15242
mp 14793 2716 2716
intro 15244
intro 15245
mp 14795 2716 15246
intro 15247
dne 15248
mp 14793 15243 15249
intro 15250
mp 469 2716 2716
intro 15252
intro 15253
mp 14795 2716 15254
intro 15255
dne 15256
mp 469 15251 15257
intro 15258
mp 14796 15259 2716
mp 14827 2716 15260
intro 15261
gen 15262
mp 14798 14814 15263
intro 15264
dne 15265
gen 15266
gen 15267
gen 15268
gen 15269
mp 932 14781 15270
intro 15271
= 169 127
imp 15273 89
all 15274
imp 15275 89
imp 915 14959
imp 15276 15277
all 15278
all 15279
imp 15280 89
all 15281
imp 15282 89
imp 504 15283
all 15284
spec 15284 5 2716
spec 92 5 2716
mp 6791 15286 15287
intro 15288
= 169 335
imp 15290 89
all 15291
imp 15292 89
imp 15293 15277
all 15294
all 15295
imp 15296 89
all 15297
imp 15298 89
imp 646 15299
imp 15284 15300
all 15301
imp 440 869
all 15303
all 15304
imp 15305 89
all 15306
imp 15307 89
imp 4458 15308
ind 15284
= 0 265
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 263 15315
imp 15316 89
imp 13772 15317
imp 440 15318
all 15319
all 15320
spec 15306 0 2716
spec 181 5 2716
imp 97 12841
imp 4518 15324
spec 12846 0 12847
spec 15325 5 15326
mp 440 15327 2716
spec 97 5 2716
mp 4458 15328 15329
mp 6786 15323 15330
intro 15331
dne 15332
intro 15333
intro 15334
gen 15335
gen 15336
mp 15321 15322 15337
intro 15338
intro 15339
mp 15309 15310 15340
mp 504 2716 2716
= 169 296
imp 15343 89
all 15344
imp 15345 89
imp 947 756
imp 15346 15347
all 15348
all 15349
imp 15350 89
all 15351
imp 15352 89
imp 14044 89
all 15354
imp 915 89
all 15356
imp 15357 89
= 327 265
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 263 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
all 15368
spec 559 234 2716
spec 15369 127 15370
spec 15358 5 15371
imp 14105 15037
imp 991 15373
all 15374
all 15375
imp 15376 89
all 15377
imp 15378 89
* 335 234
s 15380
= 169 15381
imp 15382 89
all 15383
imp 15384 89
* 1 15381
+ 15386 17
= 5 15387
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
imp 15385 15392
imp 15393 89
imp 15156 15037
imp 900 15395
all 15396
all 15397
imp 15398 89
imp 15394 15399
imp 15400 89
imp 15401 89
all 15402
= 59 375
imp 15404 89
all 15405
imp 15406 89
imp 5669 15407
imp 469 15408
all 15409
* 296 375
s 15411
= 169 15412
imp 15413 89
all 15414
imp 15415 89
* 1 15412
+ 15417 17
= 5 15418
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
imp 15416 15423
imp 15424 89
= 375 940
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
imp 938 15430
imp 15431 89
= 112 940
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
imp 938 15437
imp 15438 89
imp 15432 15439
imp 1372 15440
all 15441
all 15442
imp 15443 89
imp 15425 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 5669 15449
imp 15410 15450
imp 2743 15451
= 59 337
imp 15453 89
all 15454
imp 15455 89
imp 504 15456
imp 469 15457
all 15458
= 5 14616
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
imp 14615 15464
imp 15465 89
= 337 14098
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 14096 15471
imp 15472 89
= 112 14098
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 14096 15478
imp 15479 89
imp 15473 15480
imp 734 15481
all 15482
all 15483
imp 15484 89
imp 15466 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 14975 15490
imp 15459 15491
imp 3447 15492
all 15493
= 298 742
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 740 15499
imp 15500 89
imp 15501 756
imp 734 15502
all 15503
all 15504
imp 15505 89
imp 730 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 504 15511
imp 723 15512
imp 716 15513
all 15514
all 15515
spec 772 5 2716
spec 15516 112 15517
spec 15494 17 15518
spec 15452 1 15519
mp 583 15520 2716
= 8 337
imp 15522 89
all 15523
imp 15524 89
imp 15525 15407
imp 469 15526
spec 15527 1 2716
mp 469 15528 2716
imp 14837 108
imp 4832 15530
spec 125 1 2716
spec 124 112 15532
spec 15531 234 15533
mp 587 15534 2716
mp 5143 15535 2716
mp 14975 15529 15536
intro 15537
intro 15538
gen 15539
mp 594 15521 15540
= 5975 127
imp 15542 89
all 15543
imp 15544 89
imp 12837 108
imp 14245 15546
spec 124 375 15532
spec 15547 112 15548
* 335 337
s 15550
= 7 15551
imp 15552 89
all 15553
imp 15554 89
* 1 15551
+ 15556 5
= 298 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 15555 15562
imp 15563 89
= 8 298
imp 15565 89
all 15566
imp 15567 89
imp 15564 15568
= 8 327
imp 15570 89
all 15571
imp 15572 89
imp 947 15573
all 15574
= 8 253
imp 15576 89
all 15577
imp 15578 89
imp 14604 15579
all 15580
all 15581
spec 777 375 2716
spec 15582 234 15583
spec 15575 17 15584
spec 15569 1 15585
mp 14044 15586 2716
mp 15525 15549 15587
mp 15545 15588 2716
mp 587 15541 15589
imp 14128 15439
imp 8143 15591
all 15592
all 15593
imp 15594 89
all 15595
imp 15596 89
spec 15595 1 2716
= 5 234
imp 15599 89
= 374 337
imp 15601 89
all 15602
imp 15603 89
= 375 14717
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 14716 15609
imp 15610 89
= 127 14717
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 14716 15616
imp 15617 89
imp 15611 15618
imp 15604 15619
= 234 14098
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 14096 15625
imp 15626 89
imp 15473 15627
imp 369 15628
all 15629
spec 15630 5 2716
spec 15620 1 15631
mp 900 15632 2716
* 373 253
s 15634
= 7 15635
imp 15636 89
all 15637
imp 15638 89
* 1 15635
+ 15640 5
= 1035 15641
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15639 15646
imp 15647 89
imp 15648 15611
imp 15604 15649
imp 14152 15473
imp 369 15651
all 15652
spec 15653 5 2716
spec 15650 1 15654
mp 900 15655 2716
mp 14105 15656 2716
mp 15156 15633 15657
intro 15658
spec 14248 234 14249
spec 14255 234 14256
mp 991 15661 2716
mp 4937 15660 15662
mp 15600 15663 2716
mp 900 15659 15664
mp 15037 2716 15665
intro 15666
* 6 298
s 15668
= 169 15669
imp 15670 89
all 15671
imp 15672 89
* 1 15669
+ 15674 17
= 127 15675
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 15673 15680
imp 15681 89
subst 6339 5 234 2716 6600
* 376 327
s 15684
= 7 15685
imp 15686 89
all 15687
imp 15688 89
* 1 15685
+ 15690 5
= 253 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15689 15696
imp 15697 89
* 338 298
s 15699
= 7 15700
imp 15701 89
all 15702
imp 15703 89
* 1 15700
+ 15705 5
= 127 15706
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
imp 15704 15711
imp 15712 89
= 336 15685
imp 15714 89
all 15715
imp 15716 89
+ 15690 127
= 253 15718
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
imp 15717 15723
imp 15724 89
* 338 253
s 15726
= 297 15727
imp 15728 89
all 15729
imp 15730 89
* 1 15727
+ 15732 234
= 1035 15733
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 15731 15738
imp 15739 89
= 7 15727
imp 15741 89
all 15742
imp 15743 89
+ 15732 5
= 1035 15745
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15744 15750
imp 15751 89
imp 15752 7194
imp 15740 15753
* 299 1035
s 15755
= 169 15756
imp 15757 89
all 15758
imp 15759 89
* 1 15756
+ 15761 17
= 1156 15762
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
imp 15760 15767
imp 15768 89
= 7 15756
imp 15770 89
all 15771
imp 15772 89
+ 15761 5
= 1156 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15773 15779
imp 15780 89
imp 15781 104
imp 15769 15782
all 15783
* 373 1156
s 15785
= 169 15786
imp 15787 89
all 15788
imp 15789 89
* 1 15786
+ 15791 17
= 1119 15792
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 15790 15797
imp 15798 89
= 7 15786
imp 15800 89
all 15801
imp 15802 89
+ 15791 5
= 1119 15804
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
imp 15803 15809
imp 15810 89
imp 15811 104
imp 15799 15812
all 15813
all 15814
= 1148 685
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 683 15820
imp 15821 89
= 1148 835
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 834 15827
imp 15828 89
imp 15829 104
imp 15822 15830
all 15831
all 15832
all 15833
spec 848 327 2716
spec 15834 298 15835
spec 15815 234 15836
spec 15784 112 15837
spec 15754 1 15838
mp 15725 15839 2716
mp 15698 15840 2716
subst 15713 112 1 15841 2716
intro 15842
* 6 253
s 15844
= 169 15845
imp 15846 89
all 15847
imp 15848 89
* 1 15845
+ 15850 17
= 1035 15851
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 15849 15856
imp 15857 89
subst 12109 234 5 15683 12170
subst 15858 5 234 15859 2716
mp 15698 15843 15860
subst 15682 234 5 15683 15861
mp 15037 2716 15862
intro 15863
mp 15600 15667 15864
intro 15865
dne 15866
intro 15867
intro 15868
gen 15869
gen 15870
mp 15376 15598 15871
intro 15872
intro 15873
mp 15398 2716 2716
intro 15875
intro 15876
mp 15400 2716 15877
intro 15878
dne 15879
mp 15398 15874 15880
intro 15881
mp 15394 2716 2716
intro 15883
intro 15884
mp 15400 2716 15885
intro 15886
dne 15887
mp 15394 15882 15888
intro 15889
mp 15401 15890 2716
mp 15597 2716 15891
intro 15892
gen 15893
mp 15403 15590 15894
intro 15895
dne 15896
mp 15379 2716 15897
intro 15898
gen 15899
mp 15355 15372 15900
intro 15901
dne 15902
mp 15353 2716 15903
intro 15904
gen 15905
mp 15282 15342 15906
intro 15907
dne 15908
intro 15909
= 25 168
imp 15911 89
all 15912
imp 15913 89
imp 186 108
imp 15914 15915
spec 124 193 15532
spec 15916 17 15917
spec 102 1 2716
mp 102 15918 15919
mp 646 15920 2716
mp 504 15910 15921
intro 15922
intro 15923
gen 15924
mp 15302 15341 15925
mp 15285 15289 15926
intro 15927
intro 15928
intro 15929
gen 15930
gen 15931
gen 15932
gen 15933
mp 882 15272 15934
intro 15935
+ 693 5
= 15937 234
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 834 15942
imp 15943 89
+ 693 17
= 15945 234
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 683 15950
imp 15951 89
= 374 15381
imp 15953 89
all 15954
imp 15955 89
* 15381 1
+ 15957 112
= 15958 375
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 15956 15963
imp 15964 89
= 7 15381
imp 15966 89
all 15967
imp 15968 89
+ 15957 5
= 15970 375
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
imp 15969 15975
imp 15976 89
imp 15977 2136
imp 15965 15978
* 15412 1
+ 15980 17
= 15981 337
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15416 15986
imp 15987 89
= 7 15412
imp 15989 89
all 15990
imp 15991 89
+ 15980 5
= 15993 337
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
imp 15992 15998
imp 15999 89
imp 16000 104
imp 15988 16001
all 16002
= 805 298
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
imp 804 16008
imp 16009 89
= 528 298
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 526 16015
imp 16016 89
imp 16017 104
imp 16010 16018
all 16019
all 16020
spec 824 127 2716
spec 16021 258 16022
spec 16003 5 16023
spec 15979 1 16024
+ 15386 5
= 375 16026
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
imp 15969 16031
imp 16032 89
imp 16033 15977
* 736 1
+ 16035 5
= 16036 337
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
imp 740 16041
imp 16042 89
imp 749 16043
all 16044
= 298 265
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
imp 263 16050
imp 16051 89
= 542 298
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 263 16057
imp 16058 89
imp 16052 16059
all 16060
all 16061
spec 829 127 2716
spec 16062 112 16063
spec 16045 17 16064
spec 16034 5 16065
mp 692 16066 2716
mp 15952 16025 16067
spec 16034 1 16065
mp 842 16069 2716
mp 15944 16068 16070
intro 16071
intro 16072
gen 16073
gen 16074
gen 16075
gen 16076
gen 16077
mp 849 15936 16078
intro 16079
mp 263 2716 2716
intro 16081
intro 16082
mp 271 2716 16083
intro 16084
dne 16085
mp 263 2716 16086
mp 269 2716 2716
intro 16088
intro 16089
mp 271 2716 16090
intro 16091
dne 16092
spec 15947 1 2716
* 651 5
+ 16095 17
= 16096 1
subst 12174 127 265 2716 12313
= 16096 42
= 693 684
spec 66 259 2716
spec 16100 1 16101
refl 542
law 16103
subst 16099 541 264 16102 16104
subst 16097 265 127 16098 16105
mp 543 16094 16106
intro 16107
mp 15949 2716 16108
intro 16109
gen 16110
mp 268 16093 16111
intro 16112
dne 16113
mp 546 16087 16114
intro 16115
intro 16116
gen 16117
gen 16118
gen 16119
gen 16120
mp 830 16080 16121
intro 16122
imp 791 89
all 16124
+ 786 17
= 787 16126
= 12289 15090
imp 16128 7104
spec 12297 17 12298
spec 16129 786 16130
+ 9486 127
= 16132 1
+ 8327 112
+ 9486 112
= 16134 16135
imp 504 2136
imp 121 16137
spec 214 5 2716
spec 16138 1 16139
= 374 296
imp 16141 89
all 16142
imp 16143 89
+ 1376 112
= 16145 375
+ 8327 127
= 16147 375
imp 16148 204
imp 16146 16149
imp 5205 16150
+ 377 127
= 16152 337
+ 9880 234
= 16154 337
imp 16155 204
imp 16153 16156
imp 5342 16157
all 16158
= 3438 299
imp 16160 89
all 16161
imp 16162 89
+ 339 234
= 16164 298
+ 9729 17
= 16166 298
imp 16167 204
imp 16165 16168
imp 16163 16169
all 16170
all 16171
+ 300 112
= 16173 327
* 299 1
+ 16175 17
= 16176 327
imp 16177 204
imp 16174 16178
imp 6235 16179
all 16180
all 16181
all 16182
= 787 253
= 790 253
imp 16185 204
imp 16184 16186
imp 785 16187
all 16188
all 16189
all 16190
all 16191
spec 799 234 2716
spec 16192 127 16193
spec 16183 17 16194
spec 16172 112 16195
spec 16159 1 16196
spec 16151 5 16197
mp 16144 16198 2716
mp 791 16199 2716
mp 788 16200 2716
mp 108 16140 16201
= 16132 375
= 16134 375
imp 16204 504
imp 16203 16205
imp 5808 16206
+ 377 234
= 16208 337
+ 9880 127
= 16210 337
imp 16211 204
imp 16209 16212
imp 5938 16213
all 16214
+ 339 375
= 16216 298
imp 16217 16168
imp 6097 16218
all 16219
all 16220
spec 16183 112 16194
spec 16221 17 16222
spec 16215 5 16223
spec 16207 1 16224
mp 785 16225 2716
mp 788 16226 2716
mp 791 16227 2716
mp 204 16202 16228
subst 6339 5 1 16229 6600
subst 2426 1 5 16230 4742
refl 16126
law 16232
subst 16136 5 1 16231 16233
= 1 16145
refl 790
law 16236
subst 16235 790 234 2716 16237
subst 12158 790 16126 16234 16238
subst 16133 234 16126 16239 2716
mp 16127 16131 16240
mp 5647 2716 16241
intro 16242
gen 16243
mp 16125 2716 16244
intro 16245
dne 16246
mp 37 2716 16247
intro 16248
gen 16249
mp 808 2716 16250
intro 16251
dne 16252
intro 16253
mp 816 2716 2716
intro 16255
intro 16256
mp 818 2716 16257
intro 16258
dne 16259
mp 816 16254 16260
intro 16261
mp 526 2716 2716
intro 16263
intro 16264
mp 818 2716 16265
intro 16266
dne 16267
mp 526 16262 16268
intro 16269
mp 819 16270 2716
intro 16271
mp 809 2716 2716
intro 16273
intro 16274
mp 811 2716 16275
intro 16276
dne 16277
mp 809 16272 16278
intro 16279
mp 804 2716 2716
intro 16281
intro 16282
mp 811 2716 16283
intro 16284
dne 16285
mp 804 16280 16286
intro 16287
mp 812 16288 2716
intro 16289
intro 16290
gen 16291
gen 16292
gen 16293
gen 16294
mp 825 16123 16295
intro 16296
s 16132
+ 16298 1
= 16299 16132
imp 16300 89
all 16301
imp 16302 89
spec 181 787 2716
+ 16145 1
= 16305 16132
imp 16306 89
all 16307
imp 16308 89
= 16299 16145
imp 16310 89
all 16311
imp 16312 89
+ 9489 234
s 16314
+ 16315 1
+ 9485 127
= 16316 16317
imp 16318 89
all 16319
imp 16320 89
+ 16317 1
= 16322 5
imp 16323 89
all 16324
imp 16325 89
= 16316 5
imp 16327 89
all 16328
imp 16329 89
imp 16326 16330
imp 16321 16331
* 338 127
+ 16333 375
s 16334
+ 16335 1
= 16336 17
imp 16337 89
all 16338
imp 16339 89
= 16336 5
imp 16341 89
all 16342
imp 16343 89
imp 108 16344
imp 16340 16345
all 16346
s 787
spec 125 16348 2716
spec 16347 790 16349
spec 16332 787 16350
+ 9486 296
+ 16352 1
= 16353 16145
imp 16354 89
all 16355
imp 16356 89
= 16299 16352
imp 16358 89
all 16359
imp 16360 89
+ 9489 376
= 16316 16362
imp 16363 89
all 16364
imp 16365 89
+ 16362 1
= 16367 5
imp 16368 89
all 16369
imp 16370 89
imp 16371 16330
imp 16366 16372
+ 786 335
spec 16347 16374 16349
spec 16373 790 16375
+ 9486 335
+ 16377 1
= 16378 16352
imp 16379 89
all 16380
imp 16381 89
= 16299 16377
imp 16383 89
all 16384
imp 16385 89
+ 9489 296
= 16316 16387
imp 16388 89
all 16389
imp 16390 89
+ 16387 1
= 16392 5
imp 16393 89
all 16394
imp 16395 89
imp 16396 16330
imp 16391 16397
+ 786 373
spec 16347 16399 16349
spec 16398 16374 16400
= 16348 16399
= 16298 1
imp 16403 16330
spec 110 16348 2716
spec 16404 16399 16405
= 1 16377
addS 786 112
law 16408
refl 16399
law 16410
subst 16407 16399 16348 16409 16411
mp 16402 16406 16412
mp 16386 16401 16413
+ 9486 1
= 16415 9486
imp 16416 89
all 16417
imp 16418 89
+ 9489 1
= 16420 9489
imp 16421 89
all 16422
imp 16423 89
+ 9489 5
= 16392 16425
imp 16426 89
all 16427
imp 16428 89
imp 5664 16429
imp 16424 16430
+ 16333 1
= 16432 16333
imp 16433 89
all 16434
imp 16435 89
+ 16333 17
+ 16437 1
+ 16333 5
= 16438 16439
imp 16440 89
all 16441
imp 16442 89
imp 108 16443
imp 16436 16444
all 16445
+ 14419 1
= 16447 112
imp 16448 89
all 16449
imp 16450 89
+ 14419 17
+ 16452 1
= 16453 135
imp 16454 89
all 16455
imp 16456 89
imp 108 16457
imp 16451 16458
all 16459
all 16460
spec 144 786 2716
spec 16461 786 16462
spec 16446 373 16463
spec 16431 335 16464
spec 92 786 2716
mp 16419 16465 16466
mp 785 16467 2716
mp 16382 16414 16468
mp 16361 16376 16469
+ 1376 1
= 16471 16145
imp 16472 89
all 16473
imp 16474 89
= 16353 1376
imp 16476 89
all 16477
imp 16478 89
= 16367 9485
imp 16480 89
all 16481
imp 16482 89
+ 9485 1
= 16484 5
imp 16485 89
all 16486
imp 16487 89
imp 16488 16371
imp 16483 16489
+ 16333 338
+ 16491 1
= 16492 17
imp 16493 89
all 16494
imp 16495 89
= 16492 5
imp 16497 89
all 16498
imp 16499 89
imp 108 16500
imp 16496 16501
all 16502
spec 125 16374 2716
spec 16503 789 16504
spec 16490 790 16505
* 296 168
+ 16507 1
= 16508 1376
imp 16509 89
all 16510
imp 16511 89
= 16353 16507
imp 16513 89
all 16514
imp 16515 89
* 376 373
= 16367 16517
imp 16518 89
all 16519
imp 16520 89
+ 16517 1
= 16522 5
imp 16523 89
all 16524
imp 16525 89
imp 16526 16371
imp 16521 16527
* 335 6
spec 16503 16529 16504
spec 16528 789 16530
= 16374 16529
= 16352 1
imp 16533 16371
spec 110 16374 2716
spec 16534 16529 16535
= 1 16507
mulS 335 5
law 16538
refl 16529
law 16540
subst 16537 16529 16374 16539 16541
mp 16532 16536 16542
mp 16516 16531 16543
= 16522 377
imp 16545 89
all 16546
imp 16547 89
imp 12841 16548
imp 13004 16549
= 1097 338
imp 16551 89
all 16552
imp 16553 89
+ 8330 1
= 16555 339
imp 16556 89
all 16557
imp 16558 89
imp 108 16559
imp 16554 16560
all 16561
* 299 17
+ 16563 1
= 16564 148
imp 16565 89
all 16566
imp 16567 89
imp 108 16568
imp 5409 16569
all 16570
all 16571
spec 157 335 2716
spec 16572 335 16573
spec 16562 6 16574
spec 16550 1 16575
mp 13000 16576 13038
mp 186 16577 2716
mp 16512 16544 16578
mp 16479 16506 16579
= 790 790
spec 16473 17 2716
mp 16581 16582 16237
intro 16583
mp 16475 16580 16584
mp 16357 16470 16585
mp 16313 16351 16586
= 790 787
= 16145 1
imp 16589 16326
spec 110 790 2716
spec 16590 787 16591
= 1 16132
refl 787
law 16594
subst 16593 787 234 2716 16595
subst 16589 234 787 16596 2716
mp 16588 16592 16597
mp 16309 16587 16598
mp 16303 16304 16599
intro 16600
mp 186 16601 13236
intro 16602
dne 16603
intro 16604
intro 16605
intro 16606
gen 16607
gen 16608
gen 16609
gen 16610
gen 16611
gen 16612
mp 800 16297 16613
intro 16614
imp 2426 89
spec 210 1 2716
spec 209 5 16617
imp 512 504
spec 206 5 2716
spec 16619 1 16620
mp 200 16621 2716
mp 204 16618 16622
imp 2136 121
spec 110 5 2716
spec 16624 1 16625
subst 2426 1 5 2716 4742
mp 104 16626 16627
mp 108 2716 16628
intro 16629
mp 16616 16623 16630
intro 16631
gen 16632
gen 16633
mp 781 16615 16634
intro 16635
+ 5 264
= 16637 127
spec 4830 264 2716
* 5 651
+ 17 16640
= 16641 1
= 25 42
spec 15 5 2716
spec 16643 264 16644
subst 16642 265 127 16098 16645
mp 16638 16639 16646
intro 16647
mp 4832 2716 16648
intro 16649
gen 16650
mp 268 16093 16651
intro 16652
dne 16653
intro 16654
gen 16655
gen 16656
gen 16657
gen 16658
mp 778 16636 16659
intro 16660
* 6 234
s 16662
* 16663 1
* 15381 17
s 16665
= 16664 16666
imp 16667 89
all 16668
imp 16669 89
imp 6571 16670
all 16671
imp 16672 89
all 16673
imp 204 591
imp 469 16675
all 16676
* 6 375
s 16678
* 16679 1
* 14031 17
s 16681
= 16680 16682
imp 16683 89
all 16684
imp 16685 89
imp 646 16686
all 16687
imp 16688 89
all 16689
imp 16690 89
imp 16677 16691
imp 583 16692
spec 665 17 2716
spec 16693 5 16694
mp 716 16695 2716
mp 723 16696 2716
+ 15386 112
= 5 16698
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
imp 15956 16703
imp 16704 89
imp 915 15037
imp 900 16706
all 16707
all 16708
imp 16709 89
imp 16705 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
s 16095
* 650 234
+ 16717 17
* 16716 16718
+ 234 16719
= 16720 685
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
imp 683 16725
imp 16726 89
* 15412 112
s 16728
* 15411 337
+ 16730 127
* 16729 16731
+ 337 16732
= 16733 742
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 740 16738
imp 16739 89
imp 749 16740
imp 734 16741
all 16742
all 16743
imp 16744 89
imp 16727 16745
imp 16746 89
s 541
* 258 127
+ 16749 5
* 16748 16750
+ 127 16751
spec 16713 16752 2716
= 25 650
imp 16754 89
all 16755
imp 16756 89
imp 121 14254
spec 175 5 2716
spec 16758 258 16759
= 128 650
imp 16761 89
all 16762
imp 16763 89
imp 14837 121
imp 4131 16765
= 128 17
imp 16767 89
all 16768
imp 16769 89
imp 108 853
imp 16770 16771
all 16772
spec 125 5 2716
spec 16773 112 16774
spec 16766 258 16775
mp 4799 16776 2716
+ 13935 1
= 16778 650
imp 16779 89
all 16780
imp 16781 89
= 128 13935
imp 16783 89
all 16784
imp 16785 89
* 51 234
= 4971 16787
imp 16788 89
all 16789
imp 16790 89
+ 16787 1
= 16792 5
imp 16793 89
all 16794
imp 16795 89
imp 16796 14837
imp 16791 16797
= 1104 17
imp 16799 89
all 16800
imp 16801 89
imp 108 14844
imp 16802 16803
all 16804
spec 125 112 2716
spec 16805 9514 16806
spec 16798 258 16807
= 112 9514
imp 7194 14837
spec 110 112 2716
spec 16810 9514 16811
= 1 13935
spec 56 112 2716
refl 9514
law 16815
subst 16813 9514 112 16814 16816
mp 16809 16812 16817
mp 16786 16808 16818
= 16792 786
imp 16820 89
all 16821
imp 16822 89
imp 14837 16823
imp 8189 16824
= 456 296
imp 16826 89
all 16827
imp 16828 89
+ 9511 1
= 16830 1376
imp 16831 89
all 16832
imp 16833 89
imp 108 16834
imp 16829 16835
all 16836
= 16830 148
imp 16838 89
all 16839
imp 16840 89
imp 108 16841
imp 716 16842
all 16843
all 16844
spec 157 51 2716
spec 16845 168 16846
spec 16837 112 16847
spec 16825 112 16848
mp 4558 16849 8198
spec 92 112 2716
mp 6404 16850 16851
mp 16782 16819 16852
mp 16764 16777 16853
mp 16757 16760 16854
mp 683 2716 16855
* 1 16750
+ 16857 127
* 16858 259
+ 16859 5
= 16752 16860
spec 16722 16858 2716
s 693
* 16863 16718
+ 234 16864
* 1 16718
+ 16866 234
* 16867 651
+ 16868 17
= 16865 16869
s 15957
* 15380 375
+ 16872 5
* 16871 16873
+ 375 16874
* 1 16873
+ 16876 375
* 16877 15381
+ 16878 5
= 16875 16879
all 16880
s 15980
* 15411 17
+ 16883 5
* 16882 16884
+ 17 16885
* 1 16884
+ 16887 17
* 16888 15412
+ 16889 5
= 16886 16890
all 16891
all 16892
spec 678 258 2716
spec 16893 127 16894
spec 16881 5 16895
spec 16870 1 16896
mp 16861 16862 16897
intro 16898
mp 16724 16856 16899
intro 16900
mp 16727 2716 16901
= 16035 16732
imp 16903 89
all 16904
imp 16905 89
* 14579 1
= 16907 5
imp 16908 89
all 16909
imp 16910 89
+ 298 5
= 16912 14616
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 14615 16917
imp 16918 89
imp 16911 16919
imp 14623 16920
+ 16872 112
* 16666 16922
= 169 14625
imp 16924 89
all 16925
imp 16926 89
+ 14630 17
= 327 16928
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 16927 16933
imp 16934 89
* 14625 1
= 16936 5
imp 16937 89
all 16938
imp 16939 89
+ 327 5
= 16941 16928
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
imp 16927 16946
imp 16947 89
imp 16940 16948
imp 16935 16949
all 16950
= 169 15164
imp 16952 89
all 16953
imp 16954 89
+ 15169 17
= 253 16956
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
imp 16955 16961
imp 16962 89
* 15164 1
= 16964 5
imp 16965 89
all 16966
imp 16967 89
+ 253 5
= 16969 16956
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
imp 16955 16974
imp 16975 89
imp 16968 16976
imp 16963 16977
all 16978
all 16979
= 1035 685
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
imp 683 16985
imp 16986 89
+ 1035 5
= 16988 685
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
imp 683 16993
imp 16994 89
imp 697 16995
imp 16987 16996
all 16997
all 16998
all 16999
spec 711 375 2716
spec 17000 234 17001
spec 16980 5 17002
spec 16951 1 17003
spec 16921 16923 17004
mp 749 17005 2716
= 16035 16729
imp 17007 89
all 17008
imp 17009 89
* 376 337
s 17011
* 17012 127
s 17013
= 16907 17014
imp 17015 89
all 17016
imp 17017 89
* 17014 5
= 16907 17019
imp 17020 89
all 17021
imp 17022 89
imp 17018 17023
= 16936 17
imp 17025 89
all 17026
imp 17027 89
= 16936 69
imp 17029 89
all 17030
imp 17031 89
imp 17028 17032
all 17033
spec 489 16663 2716
spec 17034 16666 17035
spec 17024 16922 17036
* 6 337
s 17038
* 17039 1
= 17040 17014
imp 17041 89
all 17042
imp 17043 89
imp 2852 17044
spec 17045 5 2716
mp 734 17046 2716
mp 17010 17037 17047
mp 16906 17006 17048
intro 17049
intro 17050
gen 17051
gen 17052
mp 16744 16902 17053
intro 17054
mp 16747 16753 17055
intro 17056
mp 16715 2716 17057
intro 17058
gen 17059
mp 16674 16697 17060
intro 17061
dne 17062
intro 17063
intro 17064
intro 17065
gen 17066
gen 17067
gen 17068
gen 17069
mp 773 16661 17070
intro 17071
mp 683 2716 2716
intro 17073
intro 17074
mp 691 2716 17075
intro 17076
dne 17077
mp 683 2716 17078
mp 689 2716 2716
intro 17080
intro 17081
mp 691 2716 17082
intro 17083
dne 17084
+ 375 17
= 17086 16698
imp 17087 89
all 17088
imp 17089 89
= 15957 17
imp 17091 89
all 17092
+ 15417 127
= 1467 17094
imp 17095 89
all 17096
imp 17097 89
* 8 15381
+ 17099 112
= 17086 17100
spec 17096 8 2716
* 18 15412
+ 17103 127
= 15090 17104
* 5 15381
+ 17106 112
subst 11996 375 17107 2716 12105
* 17 15412
+ 17109 127
+ 17110 1
= 17111 17104
* 15412 5
= 1 17113
refl 15957
law 17115
subst 17114 15957 17 2716 17116
subst 5675 17 15957 17117 5677
+ 17110 17113
= 17119 1
* 1 10149
+ 7220 112
+ 10150 17122
+ 5 17123
+ 10678 17124
+ 17121 17125
+ 1 17126
= 1 17104
= 17104 1
+ 10150 7220
+ 5 17130
+ 10678 17131
+ 17121 17132
+ 1 17133
+ 17134 112
+ 10170 7222
+ 17 17136
+ 8018 17137
+ 11386 17138
+ 5 17139
+ 17140 127
= 17141 1
+ 17133 112
+ 1 17143
+ 17139 127
+ 5 17145
= 17146 8
= 17145 1
+ 17132 112
+ 17121 17149
+ 17138 127
+ 11386 17151
+ 11386 1
= 17152 17153
= 17151 1
+ 17131 112
+ 10678 17156
+ 17137 127
+ 8018 17158
+ 8018 1
= 17159 17160
= 17158 1
+ 17130 112
+ 5 17163
+ 17136 127
+ 17 17165
= 17166 25
+ 17136 1
+ 7222 1
+ 10170 17169
= 17168 17170
+ 10307 5
+ 17172 1
+ 10307 8
= 17173 17174
all 17175
spec 23 10150 2716
spec 17176 7220 17177
spec 17171 112 17178
refl 17164
law 17180
subst 17167 17163 17123 17179 17181
+ 17137 1
+ 17 17168
= 17183 17184
+ 112 8
= 159 17186
all 17187
spec 23 5 2716
spec 17188 17130 17189
spec 17185 112 17190
subst 17162 17164 17124 17182 17191
refl 17157
law 17193
subst 17161 17156 17124 17192 17194
+ 17138 1
+ 8018 17183
= 17196 17197
+ 8020 5
+ 17199 1
+ 8020 8
= 17200 17201
all 17202
spec 23 10678 2716
spec 17203 17131 17204
spec 17198 112 17205
subst 17155 17157 17125 17195 17206
refl 17150
law 17208
subst 17154 17149 17125 17207 17209
+ 17139 1
+ 11386 17196
= 17211 17212
+ 11393 5
+ 17214 1
+ 11393 8
= 17215 17216
all 17217
spec 23 17121 2716
spec 17218 17132 17219
spec 17213 112 17220
subst 17148 17150 17126 17210 17221
refl 17144
law 17223
subst 17147 17143 17126 17222 17224
+ 17140 1
+ 5 17211
= 17226 17227
spec 23 1 2716
spec 22 17133 17229
spec 17228 112 17230
subst 17142 17144 17127 17225 17231
= 17104 12289
= 17103 1
+ 10149 234
+ 51 17235
* 13 17236
+ 10141 375
+ 51 17238
* 2701 17239
= 17240 1
+ 17121 10678
+ 1 17242
+ 17243 17131
+ 11386 8018
+ 5 17245
+ 17246 17137
= 17247 1
+ 17242 17131
+ 1 17249
+ 17245 17137
+ 5 17251
= 17252 8
+ 17245 1
+ 11386 17160
= 17254 17255
spec 17218 10678 17219
spec 17256 17131 17257
refl 17250
law 17259
subst 17253 17249 17133 17258 17260
+ 17246 1
+ 5 17254
= 17262 17263
spec 22 17242 17229
spec 17264 17131 17265
subst 17248 17250 17134 17261 17266
* 1 17236
* 5 17236
+ 17268 17269
* 5 17239
* 17 17239
+ 17271 17272
= 17273 1
+ 17243 17269
+ 17246 17272
= 17276 17262
= 17272 1
* 5 17235
+ 7070 17279
* 17 51
* 17 17238
+ 17281 17282
= 17283 1
+ 5 17279
+ 17 17282
= 17286 25
+ 10141 1
* 17 17288
+ 10170 70
= 17289 17290
spec 11334 10149 11335
spec 17291 234 17292
refl 17285
law 17294
subst 17287 17279 17130 17293 17295
+ 1 17282
= 17283 17297
spec 53 5 2716
refl 17280
law 17300
subst 17298 7070 5 17299 17301
subst 17284 17285 17131 17296 17302
* 17 456
+ 17281 70
= 17304 17305
spec 11334 51 11335
spec 17306 17235 17307
subst 17278 17280 17131 17303 17308
refl 17275
law 17310
subst 17277 17269 17131 17309 17311
+ 1 17272
= 17273 17313
= 17271 1
* 1 17235
+ 52 17316
* 5 17238
+ 7070 17318
= 17319 1
+ 1 17316
+ 5 17318
= 17322 8
* 5 17288
+ 11386 59
= 17324 17325
spec 74 1 2716
spec 73 10149 17327
spec 17326 234 17328
refl 17321
law 17330
subst 17323 17316 17242 17329 17331
+ 1 17318
= 17319 17333
refl 17317
law 17335
subst 17334 52 1 7073 17336
subst 17320 17321 17243 17332 17337
* 5 456
+ 7070 59
= 17339 17340
spec 73 51 17327
spec 17341 17235 17342
subst 17315 17317 17243 17338 17343
refl 17270
law 17345
subst 17314 17268 17243 17344 17346
subst 17274 17275 17244 17312 17347
* 2701 1
+ 59 70
= 17349 17350
spec 80 1 2716
spec 79 5 17352
spec 17351 17236 17353
subst 17241 17270 17244 17348 17354
subst 17241 17244 17134 17267 17355
* 13 15381
* 2701 15412
= 17358 17349
= 15412 1
+ 17235 51
+ 17238 51
= 17362 1
+ 10149 9284
+ 10141 456
+ 51 17288
= 17365 17366
+ 10172 8
+ 10172 1
+ 5 17369
= 17368 17370
all 17371
spec 34 10149 2716
spec 17372 51 17373
spec 17367 234 17374
+ 10149 9313
+ 10141 9179
= 17377 17288
refl 17376
law 17379
subst 17378 9313 9284 9316 17380
+ 17238 1
+ 10141 1104
= 17382 17383
+ 10172 5
+ 17385 1
= 17386 17368
all 17387
spec 23 10149 2716
spec 17388 234 17389
spec 17384 51 17390
subst 17363 17376 17364 17381 17391
subst 17363 17364 17236 17375 17392
s 17235
= 1 17362
+ 17235 0
s 17396
+ 17238 0
s 17398
= 17399 193
add0 17235
law 17401
refl 17397
law 17403
subst 17400 17396 17235 17402 17404
addS 17235 0
law 17406
subst 17363 17397 17394 17405 17407
refl 17361
law 17409
subst 17395 17361 17394 17408 17410
= 15412 193
= 15411 1
* 4482 234
* 9284 375
= 17415 1
+ 234 10149
spec 9314 10149 9315
+ 16787 10149
* 51 375
+ 17420 10141
+ 1 10141
= 17421 17422
spec 56 234 2716
refl 17419
law 17425
subst 17423 16787 234 17424 17426
= 11341 11343
spec 9575 127 9576
spec 17428 234 17429
subst 17416 17419 17417 17427 17430
subst 17416 17417 17235 17418 17431
= 15411 7213
= 296 1
+ 127 51
spec 11795 51 11796
= 1 9313
= 9313 1
s 6897
= 9320 193
add0 127
law 17441
refl 17439
law 17443
subst 17440 6897 127 17442 17444
addS 127 0
law 17446
subst 17438 17439 335 17445 17447
refl 17435
law 17449
subst 17437 17435 335 17448 17450
subst 17434 17435 4482 17436 17451
refl 15380
law 17453
subst 17433 335 4482 17452 17454
subst 17413 17414 17235 17432 17455
refl 15381
law 17457
subst 17412 15380 17235 17456 17458
subst 17360 17394 17361 17411 17459
subst 17360 17361 17236 17393 17460
refl 17357
law 17462
subst 17359 15381 17236 17461 17463
= 17103 15417
spec 16643 1 16644
refl 17099
law 17467
subst 17465 8 13 17466 17468
subst 17234 17357 17237 17464 17469
subst 17234 17237 17134 17356 17470
refl 17100
law 17472
subst 17233 17099 17134 17471 17473
subst 17129 17135 17127 17232 17474
subst 17128 17100 17127 17475 17473
+ 17124 17243
+ 7222 127
+ 10170 17478
+ 17 17479
+ 17480 17246
= 17481 1
+ 10678 17123
+ 17121 17483
+ 1 17484
+ 5 17485
+ 8018 17479
+ 11386 17487
+ 5 17488
+ 17 17489
= 17490 1
+ 5 17484
+ 1 17492
+ 17 17488
+ 5 17494
= 17495 8
= 17494 1
+ 5 17483
+ 17121 17498
+ 17 17487
+ 11386 17500
= 17501 17153
+ 17 17160
+ 8018 25
= 17503 17504
+ 5 113
= 17186 17506
all 17507
spec 34 5 2716
spec 17508 10678 17509
spec 17505 17123 17510
refl 17499
law 17512
subst 17502 17498 17125 17511 17513
+ 17 17153
+ 11386 25
= 17515 17516
spec 17508 17121 17509
spec 17517 17483 17518
subst 17497 17499 17126 17514 17519
refl 17493
law 17521
subst 17496 17492 17126 17520 17522
spec 17508 1 17509
spec 32 17484 17524
subst 17491 17493 17127 17523 17525
+ 17123 17243
+ 5 17527
+ 17479 17246
+ 17 17529
= 17530 25
= 17529 1
+ 10678 17122
+ 17121 17533
+ 1 17534
+ 10150 17535
+ 8018 17478
+ 11386 17537
+ 5 17538
+ 10170 17539
= 17540 1
+ 10150 17534
+ 1 17542
+ 10170 17538
+ 5 17544
= 17545 8
= 17544 1
+ 10150 17533
+ 17121 17548
+ 10170 17537
+ 11386 17550
= 17551 17153
+ 10170 17160
+ 10170 1
+ 8018 17554
= 17553 17555
+ 10307 1
+ 5 17557
= 17174 17558
all 17559
spec 34 10150 2716
spec 17560 10678 17561
spec 17556 17122 17562
refl 17549
law 17564
subst 17552 17548 17483 17563 17565
+ 10170 17153
+ 11386 17554
= 17567 17568
spec 17560 17121 17561
spec 17569 17533 17570
subst 17547 17549 17484 17566 17571
refl 17543
law 17573
subst 17546 17542 17484 17572 17574
+ 10170 8
+ 5 17554
= 17576 17577
spec 17560 1 17561
spec 17578 17534 17579
subst 17541 17543 17485 17575 17580
+ 17122 17243
+ 10150 17582
+ 17478 17246
+ 10170 17584
= 17585 17554
= 17584 1
+ 10678 112
+ 17121 17588
+ 1 17589
+ 7220 17590
+ 8018 127
+ 11386 17592
+ 5 17593
+ 7222 17594
= 17595 1
+ 7220 17589
+ 1 17597
+ 7222 17593
+ 5 17599
= 17600 8
= 17599 1
+ 7220 17588
+ 17121 17603
+ 7222 17592
+ 11386 17605
= 17606 17153
+ 7222 17160
+ 8018 17169
= 17608 17609
+ 9604 8
+ 5 9620
= 17611 17612
all 17613
spec 34 7220 2716
spec 17614 10678 17615
spec 17610 112 17616
refl 17604
law 17618
subst 17607 17603 17533 17617 17619
+ 7222 17153
+ 11386 17169
= 17621 17622
spec 17614 17121 17615
spec 17623 17588 17624
subst 17602 17604 17534 17620 17625
refl 17598
law 17627
subst 17601 17597 17534 17626 17628
+ 7222 8
+ 5 17169
= 17630 17631
spec 17614 1 17615
spec 17632 17589 17633
subst 17596 17598 17535 17629 17634
+ 112 17243
+ 7220 17636
+ 127 17246
+ 7222 17638
= 17639 17169
= 17638 1
+ 112 17242
+ 1 17642
+ 127 17245
+ 5 17644
= 17645 8
= 17644 1
+ 112 10678
+ 17121 17648
+ 127 8018
+ 11386 17650
= 17651 17153
= 128 12289
spec 15 112 2716
spec 17653 10678 17654
refl 17649
law 17656
subst 17652 17648 17588 17655 17657
+ 127 17153
+ 11386 128
= 17659 17660
+ 234 8
+ 5 4971
= 17662 17663
all 17664
spec 34 112 2716
spec 17665 17121 17666
spec 17661 10678 17667
subst 17647 17649 17589 17658 17668
refl 17643
law 17670
subst 17646 17642 17589 17669 17671
+ 5 128
= 9648 17673
spec 17665 1 17666
spec 17674 17242 17675
subst 17641 17643 17590 17672 17676
refl 17637
law 17678
subst 17640 17636 17590 17677 17679
+ 17478 1
+ 7222 128
= 17681 17682
+ 9604 5
+ 17684 1
= 17685 17611
all 17686
spec 23 7220 2716
spec 17687 112 17688
spec 17683 17243 17689
subst 17587 17637 17591 17680 17690
subst 17587 17591 17535 17635 17691
refl 17583
law 17693
subst 17586 17582 17535 17692 17694
+ 17479 1
+ 10170 17681
= 17696 17697
spec 17176 17122 17177
spec 17698 17243 17699
subst 17532 17583 17536 17695 17700
subst 17532 17536 17485 17581 17701
refl 17528
law 17703
subst 17531 17527 17485 17702 17704
+ 17480 1
+ 17 17696
= 17706 17707
spec 17188 17123 17189
spec 17708 17243 17709
subst 17482 17528 17486 17705 17710
subst 17482 17486 17127 17526 17711
+ 17124 15957
+ 17480 17113
= 17714 17706
= 17113 1
* 17236 1
* 17239 5
= 17718 1
* 17235 1
+ 55 17720
* 17238 5
+ 238 17722
= 17723 1
+ 1 17720
+ 5 17722
= 17726 8
= 17722 1
* 10149 1
+ 17729 10686
* 10141 5
+ 17731 8026
= 17732 1
+ 17121 10686
+ 11386 8026
= 17735 17153
refl 17734
law 17737
subst 17736 10686 10678 10691 17738
= 17732 11350
= 17731 1
* 127 10678
* 234 8018
= 17743 1
* 10727 234
* 7220 1
* 5 10686
= 17746 17747
spec 85 127 10683
spec 17748 234 17749
* 10649 234
* 7233 375
= 17752 7213
= 10686 10678
spec 66 127 2716
spec 17754 1 17755
refl 17751
law 17757
subst 17753 10649 10727 17756 17758
= 1 17752
spec 11065 1 11066
spec 10633 234 17761
subst 17760 17751 17742 17762 17758
subst 17744 17751 17745 17759 17763
subst 17744 17745 17121 17750 17764
* 127 10686
* 234 8026
= 17767 10686
refl 17766
law 17769
subst 17768 10686 10678 10691 17770
spec 11560 1 11561
subst 17741 17766 17742 17771 17772
subst 17741 17742 17121 17765 17773
refl 17730
law 17775
subst 17740 17729 17121 17774 17776
subst 17733 17734 17242 17739 17777
* 17238 1
+ 11558 7186
= 17779 17780
* 17385 1
+ 11584 59
= 17782 17783
all 17784
spec 80 10149 2716
spec 17785 234 17786
spec 17781 1 17787
subst 17728 17730 17242 17778 17788
refl 17725
law 17790
subst 17727 17720 17242 17789 17791
+ 1 17722
= 17723 17793
refl 17721
law 17795
subst 17794 55 1 11352 17796
subst 17724 17725 17243 17792 17797
* 17239 1
+ 55 17779
= 17799 17800
spec 9575 17235 9576
spec 17801 1 17802
subst 17719 17721 17243 17798 17803
= 17113 64
subst 17805 15381 17236 17461 17116
subst 17716 17717 17243 17804 17806
refl 17713
law 17808
subst 17715 15957 17243 17807 17809
+ 1 17113
= 17119 17811
= 17110 1
= 17110 12289
= 17109 1
= 17109 70
refl 17106
law 17817
subst 17816 15381 17236 17461 17818
subst 17815 17269 17131 17309 17819
refl 17107
law 17821
subst 17814 17106 17131 17820 17822
subst 17813 17156 17124 17192 17823
+ 17107 15957
refl 17825
law 17826
subst 17812 17107 17124 17824 17827
subst 17120 17713 17477 17810 17828
subst 17120 17477 17127 17712 17829
subst 17120 17127 17100 17476 17830
subst 17112 15957 17 17118 17831
subst 17105 17107 375 17108 17832
mp 17101 17102 17833
intro 17834
mp 17098 2716 17835
intro 17836
gen 17837
mp 17093 2716 17838
intro 17839
dne 17840
mp 17090 2716 17841
intro 17842
gen 17843
mp 688 17085 17844
intro 17845
dne 17846
mp 702 17079 17847
intro 17848
intro 17849
intro 17850
gen 17851
gen 17852
gen 17853
gen 17854
gen 17855
mp 712 17072 17856
intro 17857
+ 11989 17
* 883 17859
+ 112 17860
= 17861 1
* 1 7205
* 112 112
* 17 17864
* 1 17865
+ 17 7205
+ 5 17867
+ 17866 17868
+ 17863 17869
+ 10137 17870
+ 64 17871
* 5 17859
+ 17873 112
* 17874 335
+ 17875 17
= 1 17876
= 17876 1
+ 17866 17867
+ 17863 17879
+ 10137 17880
+ 64 17881
+ 17882 5
* 112 127
* 5 17884
* 127 127
* 112 17886
* 5 17887
+ 112 17884
+ 17888 17889
+ 17885 17890
+ 10183 17891
+ 7203 17892
+ 17893 17
= 17894 1
+ 17881 5
+ 64 17896
+ 17892 17
+ 7203 17898
= 17899 10902
= 17898 1
+ 17880 5
+ 10137 17902
+ 17891 17
+ 10183 17904
= 17905 10212
= 17904 1
+ 17879 5
+ 17863 17908
+ 17890 17
+ 17885 17910
+ 17885 1
= 17911 17912
= 17910 1
+ 17867 5
+ 17866 17915
+ 17889 17
+ 17888 17917
+ 17888 1
= 17918 17919
= 17917 1
+ 5 7205
+ 17 17922
+ 112 25
+ 17 113
= 17924 17925
all 17674
spec 34 17 2716
spec 17927 5 17928
spec 17926 7205 17929
+ 17 10880
+ 17884 17
+ 112 17932
= 17933 113
+ 17884 1
+ 1 17884
= 17935 17936
spec 15 7205 2716
spec 17937 5 17938
refl 17931
law 17940
subst 17934 10880 17922 17939 17941
+ 17889 1
+ 112 17935
= 17943 17944
spec 9650 7205 9651
spec 17945 5 17946
subst 17921 17931 17923 17942 17947
subst 17921 17923 17868 17930 17948
refl 17916
law 17950
subst 17920 17915 17868 17949 17951
+ 17890 1
+ 17888 17943
= 17953 17954
* 234 234
* 127 17956
* 17 17957
+ 17958 5
+ 17959 1
+ 17958 8
= 17960 17961
all 17962
spec 23 17866 2716
spec 17963 17867 17964
spec 17955 5 17965
subst 17914 17916 17869 17952 17966
refl 17909
law 17968
subst 17913 17908 17869 17967 17969
+ 17891 1
+ 17885 17953
= 17971 17972
* 17 10149
+ 17974 5
+ 17975 1
+ 17974 8
= 17976 17977
all 17978
spec 23 17863 2716
spec 17979 17879 17980
spec 17973 5 17981
subst 17907 17909 17870 17970 17982
refl 17903
law 17984
subst 17906 17902 17870 17983 17985
+ 17892 1
+ 10183 17971
= 17987 17988
spec 10588 17880 10589
spec 17989 5 17990
subst 17901 17903 17871 17986 17991
refl 17897
law 17993
subst 17900 17896 17871 17992 17994
+ 17893 1
+ 7203 17987
= 17996 17997
spec 11815 17881 11816
spec 17998 5 17999
subst 17895 17897 17872 17995 18000
= 17876 42
= 17875 1
+ 17863 17
+ 64 18004
* 18005 2342
+ 17885 112
+ 7203 18007
* 18008 4482
= 18009 1
+ 64 10137
+ 18011 17880
+ 7203 10183
+ 18013 1
+ 7203 10212
= 18014 18015
spec 11815 10137 11816
spec 18016 17880 18017
* 64 2342
* 18004 2342
+ 18019 18020
* 7203 4482
* 18007 4482
+ 18022 18023
= 18024 1
+ 18011 18020
+ 18013 18023
= 18027 18014
= 18023 1
+ 17863 17866
+ 18030 17867
+ 17885 17888
+ 18032 1
+ 17885 17919
= 18033 18034
spec 17979 17866 17980
spec 18035 17867 18036
* 17863 2342
* 17 2342
+ 18038 18039
* 17885 4482
* 112 4482
+ 18041 18042
= 18043 1
+ 18030 18039
+ 18032 18042
= 18046 18033
= 18042 1
+ 17281 7205
* 112 51
+ 18050 17884
= 18051 17936
spec 53 17 2716
refl 18049
law 18054
subst 18052 17281 17 18053 18055
* 112 456
+ 18050 478
= 18057 18058
* 127 8
* 127 5
+ 18061 10649
= 18060 18062
all 18063
spec 74 17 2716
spec 18064 51 18065
spec 18059 112 18066
subst 18048 18049 17867 18056 18067
refl 18045
law 18069
subst 18047 18039 17867 18068 18070
+ 1 18042
= 18043 18072
= 18041 1
* 17863 51
* 17863 112
+ 18075 18076
* 17885 51
* 17885 127
+ 18078 18079
= 18080 1
+ 17863 18076
+ 17885 18079
= 18083 17912
= 18079 1
* 7205 112
* 1 18086
* 17884 127
* 5 18088
= 18089 59
* 17884 1
* 112 10649
= 18091 18092
* 18061 1
* 127 59
= 18094 18095
all 18096
spec 86 17 2716
spec 18097 112 18098
spec 18093 112 18099
refl 18087
law 18101
subst 18090 18086 17865 18100 18102
* 17885 1
* 5 18091
= 18104 18105
spec 85 7205 10683
spec 18106 112 18107
subst 18085 18087 17866 18103 18108
refl 18082
law 18110
subst 18084 18076 17866 18109 18111
+ 1 18079
= 18080 18113
spec 53 17863 2716
refl 18077
law 18116
subst 18114 18075 17863 18115 18117
subst 18081 18082 18030 18112 18118
* 17885 456
+ 18078 18104
= 18120 18121
* 17974 8
* 17974 5
* 17974 1
+ 18124 18125
= 18123 18126
all 18127
spec 74 17863 2716
spec 18128 51 18129
spec 18122 112 18130
subst 18074 18077 18030 18119 18131
refl 18040
law 18133
subst 18073 18038 18030 18132 18134
subst 18044 18045 18031 18071 18135
* 18007 1
+ 18104 478
= 18137 18138
* 17975 1
+ 18125 59
= 18140 18141
all 18142
spec 80 17863 2716
spec 18143 17 18144
spec 18139 2342 18145
subst 18029 18040 18031 18136 18146
subst 18029 18031 17880 18037 18147
refl 18026
law 18149
subst 18028 18020 17880 18148 18150
+ 1 18023
= 18024 18152
= 18022 1
* 64 51
+ 18155 10827
* 7203 51
+ 18157 10830
= 18158 1
+ 64 10827
+ 7203 10830
= 18161 10902
refl 18160
law 18163
subst 18162 10827 10137 10872 18164
+ 1 10830
= 18158 18166
spec 53 64 2716
refl 18156
law 18169
subst 18167 18155 64 18168 18170
subst 18159 18160 18011 18165 18171
* 7203 456
+ 18157 10868
= 18173 18174
spec 11775 51 11776
spec 18175 112 18176
subst 18154 18156 18011 18172 18177
refl 18021
law 18179
subst 18153 18019 18011 18178 18180
subst 18025 18026 18012 18151 18181
* 18008 1
+ 10868 18137
= 18183 18184
spec 10884 18004 10885
spec 18185 2342 18186
subst 18010 18021 18012 18182 18187
subst 18010 18012 17882 18018 18188
* 18005 373
* 18008 335
= 18191 18183
= 335 1
+ 112 51
spec 17653 51 17654
= 1 17435
= 17435 1
s 6828
= 17439 193
add0 112
law 18200
refl 18198
law 18202
subst 18199 6828 112 18201 18203
addS 112 0
law 18205
subst 18197 18198 373 18204 18206
refl 18194
law 18208
subst 18196 18194 373 18207 18209
subst 18193 18194 2342 18195 18210
refl 18190
law 18212
subst 18192 373 2342 18211 18213
* 1 335
= 17875 18215
= 17874 1
+ 64 17863
+ 18218 17
+ 7203 17885
+ 18220 1
+ 7203 17912
= 18221 18222
spec 11815 17863 11816
spec 18223 17 18224
= 17874 15090
= 17873 1
* 1 17922
* 5 25
+ 7203 59
= 18229 18230
spec 73 5 17327
spec 18231 7205 18232
= 17873 59
= 17859 1
= 17859 42
= 10649 10727
spec 66 112 2716
spec 18237 17 18238
refl 668
law 18240
subst 18236 572 7205 18239 18241
subst 18235 10880 17922 17939 18242
refl 671
law 18244
subst 18234 668 17922 18243 18245
subst 18227 18228 18218 18233 18246
refl 672
law 18248
subst 18226 671 18218 18247 18249
subst 18217 18219 18005 18225 18250
refl 673
law 18252
subst 18216 672 18005 18251 18253
subst 18003 18190 18006 18214 18254
subst 18003 18006 17882 18189 18255
refl 674
law 18257
subst 18002 673 17882 18256 18258
subst 17878 17883 17872 18001 18259
subst 17877 674 17872 18260 18258
+ 17866 17922
+ 17863 18262
+ 10137 18263
+ 64 18264
+ 17 18265
+ 17 17884
+ 17888 18267
+ 17885 18268
+ 10183 18269
+ 7203 18270
+ 112 18271
= 18272 1
+ 17 18264
+ 64 18274
+ 112 18270
+ 7203 18276
= 18277 10902
= 18276 1
+ 17 18263
+ 10137 18280
+ 112 18269
+ 10183 18282
= 18283 10212
= 18282 1
+ 17 18262
+ 17863 18286
+ 112 18268
+ 17885 18288
= 18289 17912
= 18288 1
+ 17866 17923
+ 112 18267
+ 17888 18293
= 18294 17919
refl 18292
law 18296
subst 18295 17923 17868 17930 18297
+ 112 17919
+ 17888 113
= 18299 18300
spec 17927 17866 17928
spec 18301 17922 18302
subst 18291 18292 17869 18298 18303
refl 18287
law 18305
subst 18290 18286 17869 18304 18306
+ 112 17912
+ 17885 113
= 18308 18309
spec 17927 17863 17928
spec 18310 18262 18311
subst 18285 18287 17870 18307 18312
refl 18281
law 18314
subst 18284 18280 17870 18313 18315
+ 112 10212
+ 10183 113
= 18317 18318
spec 17927 10137 17928
spec 18319 18263 18320
subst 18279 18281 17871 18316 18321
refl 18275
law 18323
subst 18278 18274 17871 18322 18324
+ 112 10902
+ 7203 113
= 18326 18327
spec 17927 64 17928
spec 18328 18264 18329
subst 18273 18275 17872 18325 18330
= 17861 113
= 17860 1
+ 1 7237
+ 51 18334
* 18335 17922
+ 5 10147
+ 51 18337
* 18338 18267
= 18339 1
+ 10137 18030
+ 64 18341
+ 17922 18342
+ 10183 18032
+ 7203 18344
+ 18267 18345
= 18346 1
+ 17866 7205
+ 17863 18348
+ 10137 18349
+ 64 18350
+ 5 18351
+ 17888 17884
+ 17885 18353
+ 10183 18354
+ 7203 18355
+ 17 18356
= 18357 1
+ 5 18350
+ 64 18359
+ 17 18355
+ 7203 18361
= 18362 10902
= 18361 1
+ 5 18349
+ 10137 18365
+ 17 18354
+ 10183 18367
= 18368 10212
= 18367 1
+ 5 18348
+ 17863 18371
+ 17 18353
+ 17885 18373
= 18374 17912
+ 17 17919
+ 17888 25
= 18376 18377
spec 17508 17866 17509
spec 18378 7205 18379
refl 18372
law 18381
subst 18375 18371 18262 18380 18382
+ 17 17912
+ 17885 25
= 18384 18385
spec 17508 17863 17509
spec 18386 18348 18387
subst 18370 18372 18263 18383 18388
refl 18366
law 18390
subst 18369 18365 18263 18389 18391
+ 17 10212
+ 10183 25
= 18393 18394
spec 17508 10137 17509
spec 18395 18349 18396
subst 18364 18366 18264 18392 18397
refl 18360
law 18399
subst 18363 18359 18264 18398 18400
+ 17 10902
+ 7203 25
= 18402 18403
spec 17508 64 17509
spec 18404 18350 18405
subst 18358 18360 18265 18401 18406
+ 7205 18342
+ 5 18408
+ 17884 18345
+ 17 18410
= 18411 25
= 18410 1
+ 7205 18341
+ 64 18414
+ 17884 18344
+ 7203 18416
= 18417 10902
= 18416 1
+ 7205 18030
+ 10137 18420
+ 17884 18032
+ 10183 18422
= 18423 10212
= 18422 1
+ 7205 17866
+ 17863 18426
+ 17884 17888
+ 17885 18428
= 18429 17912
spec 17937 17866 17938
refl 18427
law 18432
subst 18430 18426 18348 18431 18433
+ 17884 17912
+ 17885 17935
= 18435 18436
+ 10149 8
+ 10149 1
+ 5 18439
= 18438 18440
all 18441
spec 34 7205 2716
spec 18442 17863 18443
spec 18437 17866 18444
subst 18425 18427 18349 18434 18445
refl 18421
law 18447
subst 18424 18420 18349 18446 18448
+ 17884 10212
+ 10183 17935
= 18450 18451
spec 18442 10137 18443
spec 18452 18030 18453
subst 18419 18421 18350 18449 18454
refl 18415
law 18456
subst 18418 18414 18350 18455 18457
+ 17884 10902
+ 7203 17935
= 18459 18460
spec 18442 64 18443
spec 18461 18341 18462
subst 18413 18415 18351 18458 18463
refl 18409
law 18465
subst 18412 18408 18351 18464 18466
+ 18267 1
+ 17 17935
= 18468 18469
spec 17188 7205 17189
spec 18470 18342 18471
subst 18347 18409 18352 18467 18472
subst 18347 18352 18265 18407 18473
* 51 17922
* 18334 17922
+ 18475 18476
* 51 18267
* 18337 18267
+ 18478 18479
= 18480 1
+ 17922 18476
+ 18267 18479
= 18483 18468
= 18479 1
+ 10137 17866
+ 18218 18486
+ 10183 17888
+ 18220 18488
= 18489 1
+ 17863 18486
+ 64 18491
+ 17885 18488
+ 7203 18493
= 18494 10902
+ 17885 10212
+ 10183 17912
= 18496 18497
+ 17974 1
+ 5 18499
= 17977 18500
all 18501
spec 34 17863 2716
spec 18502 10137 18503
spec 18498 17866 18504
refl 18492
law 18506
subst 18495 18491 18341 18505 18507
spec 18223 18486 18224
subst 18490 18492 18342 18508 18509
* 7237 17922
+ 18228 18511
* 5 18267
* 10147 18267
+ 18513 18514
= 18515 1
+ 18218 18511
+ 18220 18514
= 18518 18221
= 18514 1
* 7237 5
* 7237 7205
+ 18521 18522
* 10147 17
* 10147 17884
+ 18524 18525
= 18526 1
+ 10137 18522
+ 10183 18525
= 18529 10212
= 18525 1
* 112 7205
* 1 18532
* 127 17884
* 5 18534
= 18535 59
= 18534 1
* 572 112
* 11989 127
= 18539 10727
refl 18538
law 18541
subst 18540 572 7205 18239 18542
= 1 18539
* 11989 1
* 127 478
= 18545 18546
spec 10634 17 10635
spec 18547 112 18548
subst 18544 18538 18532 18549 18542
subst 18537 18538 18086 18543 18550
subst 18537 18086 17865 18100 18551
refl 18533
law 18553
subst 18536 18532 17865 18552 18554
* 10147 1
* 5 10649
= 18556 18557
spec 85 112 10683
spec 18558 7205 18559
subst 18531 18533 17866 18555 18560
refl 18528
law 18562
subst 18530 18522 17866 18561 18563
+ 1 18525
= 18526 18565
= 18524 1
* 1 148
* 5 146
= 18569 59
spec 18237 5 18238
refl 18568
law 18572
subst 18570 148 10136 18571 18573
spec 18558 5 18559
subst 18567 18568 10137 18574 18575
refl 18523
law 18577
subst 18566 18521 10137 18576 18578
subst 18527 18528 18486 18564 18579
* 10147 25
+ 18524 18556
= 18581 18582
* 7198 8
* 7198 5
* 7198 1
+ 18585 18586
= 18584 18587
all 18588
spec 74 7237 2716
spec 18589 5 18590
spec 18583 7205 18591
subst 18520 18523 18486 18580 18592
refl 18517
law 18594
subst 18519 18511 18486 18593 18595
+ 1 18514
= 18515 18597
refl 18512
law 18599
subst 18598 18228 18218 18233 18600
subst 18516 18517 18487 18596 18601
* 18337 1
+ 59 18556
= 18603 18604
spec 79 7237 17352
spec 18605 17922 18606
subst 18485 18512 18487 18602 18607
subst 18485 18487 18342 18510 18608
refl 18482
law 18610
subst 18484 18476 18342 18609 18611
+ 1 18479
= 18480 18613
= 18478 1
* 51 7205
+ 238 18616
* 51 17884
+ 9511 18618
= 18619 1
+ 5 18616
+ 17 18618
= 18622 25
spec 56 7205 2716
refl 18621
law 18625
subst 18623 18616 7205 18624 18626
+ 1 18618
= 18619 18628
refl 18617
law 18630
subst 18629 238 5 10971 18631
subst 18620 18621 17922 18627 18632
* 51 25
+ 9511 55
= 18634 18635
spec 10804 5 10805
spec 18636 7205 18637
subst 18615 18617 17922 18633 18638
refl 18477
law 18640
subst 18614 18475 17922 18639 18641
subst 18481 18482 18343 18612 18642
* 18338 1
+ 55 18603
= 18644 18645
spec 9575 18334 9576
spec 18646 17922 18647
subst 18340 18477 18343 18643 18648
subst 18340 18343 18265 18474 18649
* 18335 668
* 18338 17859
= 18652 18644
refl 18651
law 18654
subst 18653 668 17922 18243 18655
* 1 17859
= 17860 18657
= 883 1
+ 18334 51
+ 18337 51
= 18661 1
+ 51 7237
+ 1 18663
+ 5 456
= 18665 9211
spec 34 1 2716
spec 33 51 18667
spec 18666 7237 18668
+ 7237 51
+ 1 18670
+ 10147 51
+ 5 18672
= 18673 8
+ 10147 1
+ 1 10147
= 18675 18676
spec 15 7237 2716
spec 18677 51 18678
refl 18671
law 18680
subst 18674 18670 18663 18679 18681
+ 18337 1
+ 5 18675
= 18683 18684
spec 22 7237 17229
spec 18685 51 18686
subst 18662 18671 18664 18682 18687
subst 18662 18664 18335 18669 18688
s 18334
= 1 18661
+ 18334 0
s 18692
+ 18337 0
s 18694
= 18695 193
add0 18334
law 18697
refl 18693
law 18699
subst 18696 18692 18334 18698 18700
addS 18334 0
law 18702
subst 18662 18693 18690 18701 18703
refl 18660
law 18705
subst 18691 18660 18690 18704 18706
= 883 193
= 786 1
* 2342 1
* 4482 5
= 18711 1
+ 55 478
+ 238 18061
= 18714 1
+ 1 478
+ 5 18061
= 18717 8
spec 18237 1 18238
refl 18716
law 18720
subst 18718 478 7237 18719 18721
+ 1 18061
= 18714 18723
refl 18713
law 18725
subst 18724 55 1 11352 18726
subst 18715 18716 18334 18722 18727
* 4482 1
+ 55 10649
= 18729 18730
spec 9575 112 9576
spec 18731 1 18732
subst 18712 18713 18334 18728 18733
= 786 64
refl 527
law 18736
subst 18735 373 2342 18211 18737
subst 18709 18710 18334 18734 18738
refl 667
law 18740
subst 18708 527 18334 18739 18741
subst 18659 18690 18660 18707 18742
subst 18659 18660 18335 18689 18743
refl 669
law 18745
subst 18658 667 18335 18744 18746
subst 18333 18651 18336 18656 18747
subst 18333 18336 18265 18650 18748
refl 670
law 18750
subst 18332 669 18265 18749 18751
subst 17862 18266 17872 18331 18752
subst 17862 17872 674 18261 18753
gen 18754
gen 18755
gen 18756
gen 18757
mp 679 17858 18758
intro 18759
imp 646 16670
all 18761
imp 18762 89
all 18763
imp 18764 89
imp 204 18765
all 18766
spec 18766 1 2716
spec 92 1 2716
mp 92 18768 18769
intro 18770
imp 526 16670
all 18772
imp 18773 89
all 18774
imp 18775 89
imp 602 18776
imp 18766 18777
all 18778
imp 1230 657
all 18780
imp 18781 89
all 18782
imp 18783 89
imp 97 18784
ind 18766
* 6 112
s 18787
* 18788 1
* 259 0
s 18790
= 18789 18791
imp 18792 89
all 18793
imp 18794 89
imp 1230 18795
all 18796
spec 18782 0 2716
spec 181 1 2716
imp 97 186
imp 440 18800
imp 108 12841
imp 1731 18802
all 18803
spec 125 193 2716
spec 18804 0 18805
spec 18801 1 18806
mp 1230 18807 2716
mp 97 18808 4705
mp 180 18799 18809
intro 18810
dne 18811
intro 18812
gen 18813
mp 18797 18798 18814
intro 18815
intro 18816
mp 18785 18786 18817
spec 15916 5 15917
mp 102 18819 15919
mp 602 18820 2716
mp 204 2716 18821
* 15412 17
s 18823
= 16680 18824
imp 18825 89
all 18826
imp 18827 89
imp 6613 18828
all 18829
imp 18830 89
all 18831
imp 18832 89
* 607 5
= 18834 16871
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
* 736 5
= 18841 16882
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 6571 18848
imp 6404 18849
imp 15410 18850
imp 2743 18851
imp 14975 15456
imp 469 18853
all 18854
* 902 5
s 16907
= 18856 18857
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 602 18864
imp 4832 18865
imp 18855 18866
imp 3447 18867
all 18868
= 59 298
imp 18870 89
all 18871
imp 18872 89
imp 587 18873
imp 469 18874
all 18875
* 934 5
* 14699 1
s 18878
= 18877 18879
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
imp 602 18886
imp 598 18887
imp 18876 18888
imp 3519 18889
all 18890
all 18891
spec 623 112 2716
spec 18892 17 18893
spec 18869 17 18894
spec 18852 5 18895
mp 583 18896 2716
mp 594 18897 2716
spec 92 17 2716
mp 6348 18898 18899
mp 955 18900 2716
= 7 296
imp 18902 89
all 18903
imp 18904 89
* 17012 17
s 18906
= 17040 18907
imp 18908 89
all 18909
imp 18910 89
imp 18905 18911
all 18912
imp 18913 89
all 18914
imp 18915 89
= 7 376
imp 18917 89
all 18918
imp 18919 89
* 15669 1
* 15700 17
s 18922
= 18921 18923
imp 18924 89
all 18925
imp 18926 89
imp 18920 18927
all 18928
imp 18929 89
all 18930
imp 18931 89
* 127 18907
+ 18933 17
* 17012 18934
s 18935
= 17040 18936
imp 18937 89
all 18938
imp 18939 89
imp 18905 18940
all 18941
* 17 16871
+ 18943 1
spec 18930 18944 2716
* 934 1
= 18946 5
imp 18947 89
all 18948
imp 18949 89
s 17113
* 16729 18951
* 112 18951
+ 18953 5
* 15412 18954
s 18955
= 1 18936
* 17012 1
s 18958
* 127 18959
+ 18960 1
* 17012 18961
s 18962
* 17014 18959
= 18963 18964
* 15700 1
s 18966
* 5 18967
+ 18968 1
* 15700 18969
s 18970
* 15700 5
s 18972
* 18973 18967
= 18971 18974
all 18975
spec 634 15412 2716
spec 18976 112 18977
spec 18965 5 18978
refl 18956
law 18980
subst 18957 18956 18952 18979 18981
imp 3378 89
* 17014 18907
= 17040 18984
imp 18985 89
all 18986
imp 18987 89
* 15700 234
s 18989
= 18946 18990
imp 18991 89
all 18992
imp 18993 89
* 18990 5
= 18946 18995
imp 18996 89
all 18997
imp 18998 89
imp 18994 18999
= 16964 17
imp 19001 89
all 19002
imp 19003 89
= 16964 69
imp 19005 89
all 19006
imp 19007 89
imp 19004 19008
all 19009
* 193 375
s 19011
spec 489 19012 2716
spec 19010 16729 19013
spec 19000 18951 19014
= 18921 18990
imp 19016 89
all 19017
imp 19018 89
imp 2852 19019
spec 19020 1 2716
spec 209 127 16617
spec 492 1 2716
spec 491 127 19023
mp 18905 19024 2716
mp 5669 19022 19025
mp 18983 19026 2716
mp 2058 19021 19027
mp 17044 19015 19028
mp 18988 2716 19029
intro 19030
* 15700 112
s 19032
* 18990 19033
= 18921 19034
imp 19035 89
all 19036
imp 19037 89
subst 2426 1 127 2716 4742
* 376 298
s 19040
* 19041 1
= 19042 5
imp 19043 89
all 19044
imp 19045 89
* 18951 16729
= 1 18984
* 17014 1
* 1 17014
= 19049 19050
spec 66 16729 2716
spec 19051 18951 19052
refl 18952
law 19054
subst 19048 18952 19047 19053 19055
* 14669 1
= 19057 18907
imp 19058 89
all 19059
imp 19060 89
= 19042 19033
imp 19062 89
all 19063
imp 19064 89
* 19033 5
= 19042 19066
imp 19067 89
all 19068
imp 19069 89
imp 19065 19070
* 338 327
s 19072
* 19073 1
= 19074 17
imp 19075 89
all 19076
imp 19077 89
= 19074 69
imp 19079 89
all 19080
imp 19081 89
imp 19078 19082
all 19083
spec 489 14640 2716
spec 19084 18951 19085
spec 19071 16729 19086
* 14640 17
= 19088 18951
spec 19059 17 2716
mp 19089 19090 2716
intro 19091
mp 19061 19087 19092
subst 19046 19047 18952 19056 19093
subst 19038 127 1 19039 19094
mp 18988 2716 19095
intro 19096
mp 18983 19031 19097
intro 19098
dne 19099
subst 18950 18952 18956 18982 19100
intro 19101
gen 19102
mp 18942 18945 19103
intro 19104
mp 18932 2716 19105
intro 19106
gen 19107
mp 18837 2716 19108
intro 19109
dne 19110
mp 18916 2716 19111
intro 19112
gen 19113
mp 18840 18901 19114
intro 19115
dne 19116
mp 18833 2716 19117
intro 19118
gen 19119
mp 18764 18822 19120
intro 19121
dne 19122
intro 19123
intro 19124
gen 19125
mp 18779 18818 19126
mp 18767 18771 19127
intro 19128
intro 19129
gen 19130
gen 19131
mp 666 18760 19132
intro 19133
s 148
* 17 19135
+ 19136 5
* 112 19137
s 19138
= 19139 1
* 17 17
* 5 19141
* 1 19142
+ 10913 7203
+ 19143 19144
+ 51 19145
s 572
* 19147 19135
= 1 19148
= 19148 1
+ 51 7203
+ 51 10913
* 19151 19152
+ 51 7205
+ 51 10136
* 19154 19155
= 19156 1
+ 19143 7203
+ 19152 19158
* 5 17865
+ 19160 7205
+ 19155 19161
= 19162 1
+ 10913 19158
+ 51 19164
+ 10136 19161
+ 51 19166
= 19167 456
+ 19160 1
+ 10136 19169
+ 10136 1
+ 19160 19171
= 19170 19172
+ 10182 8
+ 10182 1
+ 5 19175
= 19174 19176
all 19177
spec 34 10913 2716
spec 19178 19143 19179
spec 19173 7203 19180
refl 19165
law 19182
subst 19168 19164 19145 19181 19183
+ 19155 1
+ 51 19171
= 19185 19186
spec 9213 10913 9214
spec 19187 19158 19188
subst 19163 19165 19146 19184 19189
* 51 19152
* 7203 19152
+ 19191 19192
* 51 19155
* 7205 19155
+ 19194 19195
= 19196 1
+ 19152 19192
+ 19155 19195
= 19199 19185
= 19195 1
+ 7203 19143
+ 7205 1
+ 1 7205
= 19203 19204
spec 15 7203 2716
spec 19205 19143 19206
* 7203 10913
+ 18157 19208
* 7205 51
* 7205 10136
+ 19210 19211
= 19212 1
+ 7203 19208
+ 7205 19211
= 19215 19203
= 19211 1
* 1 19141
* 5 19218
* 5 17864
* 17 19220
= 19221 1
* 64 19141
spec 10870 19141 10871
* 59 19141
* 69 17864
* 1 17864
= 19226 19227
refl 19225
law 19229
subst 19228 59 64 10916 19230
= 1 19226
spec 84 19141 10921
subst 19232 19225 19219 19233 19230
subst 19222 19225 19223 19231 19234
subst 19222 19223 19143 19224 19235
* 17 10913
* 5 19237
* 112 10136
* 17 19239
= 19240 70
= 19239 1
* 10913 17
* 10136 1
* 5 478
= 19244 19245
spec 85 17 10683
spec 19246 17 19247
* 70 17
* 148 112
= 19250 7237
spec 7260 1 7261
refl 19249
law 19253
subst 19251 70 10913 19252 19254
= 1 19250
spec 18097 1 18098
spec 7228 17 19257
subst 19256 19249 19237 19258 19254
subst 19242 19249 19243 19255 19259
subst 19242 19243 19218 19248 19260
refl 19238
law 19262
subst 19241 19237 19218 19261 19263
spec 7271 10913 7272
subst 19217 19238 19219 19264 19265
subst 19217 19219 19143 19236 19266
refl 19214
law 19268
subst 19216 19208 19143 19267 19269
+ 1 19211
= 19212 19271
spec 53 7203 2716
refl 19209
law 19274
subst 19272 18157 7203 19273 19275
subst 19213 19214 19202 19270 19276
* 7205 456
+ 19210 7269
= 19278 19279
* 17884 8
* 17884 5
+ 19282 18091
= 19281 19283
all 19284
spec 74 7203 2716
spec 19285 51 19286
spec 19280 10913 19287
subst 19201 19209 19202 19277 19288
subst 19201 19202 19158 19207 19289
refl 19198
law 19291
subst 19200 19192 19158 19290 19292
+ 1 19195
= 19196 19294
= 19194 1
* 51 51
* 51 10913
+ 19297 19298
* 51 10136
+ 19297 19300
= 19301 1
+ 51 19298
+ 51 19300
= 19304 456
spec 56 10913 2716
refl 19303
law 19307
subst 19305 19298 10913 19306 19308
+ 1 19300
= 19301 19310
spec 56 51 2716
refl 19299
law 19313
subst 19311 19297 51 19312 19314
subst 19302 19303 19152 19309 19315
* 51 456
+ 19297 55
= 19317 19318
spec 10804 51 10805
spec 19319 10913 19320
subst 19296 19299 19152 19316 19321
refl 19193
law 19323
subst 19295 19191 19152 19322 19324
subst 19197 19198 19159 19293 19325
* 19154 1
+ 55 7269
= 19327 19328
spec 9575 7203 9576
spec 19329 19152 19330
subst 19157 19193 19159 19326 19331
subst 19157 19159 19146 19190 19332
* 19151 625
* 19154 19135
= 19335 19327
= 19135 1
+ 10913 51
+ 1 10136
= 19171 19339
spec 15 10913 2716
spec 19340 51 19341
s 10913
+ 10136 51
= 1 19344
= 19344 1
+ 10913 0
s 19347
+ 10136 0
s 19349
= 19350 193
add0 10913
law 19352
refl 19348
law 19354
subst 19351 19347 10913 19353 19355
addS 10913 0
law 19357
subst 19346 19348 19343 19356 19358
refl 19338
law 19360
subst 19345 19338 19343 19359 19361
= 19135 193
refl 625
law 19364
subst 19363 70 10913 19252 19365
subst 19337 19343 19338 19362 19366
subst 19337 19338 19152 19342 19367
refl 19334
law 19369
subst 19336 625 19152 19368 19370
* 1 19135
= 19148 19372
= 19147 1
+ 7203 51
spec 19205 51 19206
s 7203
+ 7205 51
= 1 19378
= 19378 1
+ 7203 0
s 19381
+ 7205 0
s 19383
= 19384 193
add0 7203
law 19386
refl 19382
law 19388
subst 19385 19381 7203 19387 19389
addS 7203 0
law 19391
subst 19380 19382 19377 19390 19392
refl 19375
law 19394
subst 19379 19375 19377 19393 19395
= 19147 193
refl 630
law 19398
subst 19397 69 7203 7262 19399
subst 19374 19377 19375 19396 19400
subst 19374 19375 19151 19376 19401
refl 631
law 19403
subst 19373 630 19151 19402 19404
subst 19150 19334 19153 19371 19405
subst 19150 19153 19146 19333 19406
subst 19149 631 19146 19407 19404
+ 19145 51
+ 10136 7205
+ 19160 19410
+ 19411 51
= 19412 1
+ 51 19144
+ 19143 19414
+ 19160 456
+ 51 19169
= 19416 19417
* 17 17887
+ 19419 8
+ 19419 1
+ 5 19421
= 19420 19422
all 19423
spec 34 19143 2716
spec 19424 51 19425
spec 19418 19144 19426
+ 19144 51
+ 19143 19428
+ 19410 51
+ 19160 19430
= 19431 19169
= 19430 1
+ 10913 19151
+ 10136 456
= 19435 19186
spec 19178 51 19179
spec 19436 7203 19437
+ 10913 19375
+ 10136 19378
= 19440 19171
refl 19439
law 19442
subst 19441 19375 19151 19376 19443
+ 19410 1
+ 10136 19203
= 19445 19446
+ 10182 5
+ 19448 1
= 19449 19174
all 19450
spec 23 10913 2716
spec 19451 7203 19452
spec 19447 51 19453
subst 19433 19439 19434 19444 19454
subst 19433 19434 19414 19438 19455
refl 19429
law 19457
subst 19432 19428 19414 19456 19458
+ 19411 1
+ 19160 19445
= 19460 19461
+ 19419 5
+ 19463 1
= 19464 19420
all 19465
spec 23 19143 2716
spec 19466 19144 19467
spec 19462 51 19468
subst 19413 19429 19415 19459 19469
subst 19413 19415 19146 19427 19470
s 19145
= 1 19412
+ 19145 0
s 19474
+ 19411 0
s 19476
= 19477 193
add0 19145
law 19479
refl 19475
law 19481
subst 19478 19474 19145 19480 19482
addS 19145 0
law 19484
subst 19413 19475 19472 19483 19485
refl 19409
law 19487
subst 19473 19409 19472 19486 19488
= 19139 193
= 19138 1
* 1 7203
+ 19492 5
+ 1 19493
* 17 19494
* 5 7205
+ 19496 17
+ 5 19497
* 112 19498
= 19499 1
* 17 19493
+ 70 19501
* 112 19497
+ 148 19503
= 19504 1
+ 10913 19501
+ 10136 19503
= 19507 19171
= 19503 1
* 17 19492
+ 19510 69
* 112 19496
+ 19512 572
= 19513 1
+ 19143 69
+ 19160 572
= 19516 19169
refl 19515
law 19518
subst 19517 69 7203 7262 19519
+ 1 572
= 19513 19521
= 19512 1
* 17 7203
* 1 19524
* 5 18532
= 19526 59
= 18532 1
* 7203 17
spec 7271 17 7272
* 69 17
= 18538 7237
refl 19531
law 19533
subst 19532 69 7203 7262 19534
= 1 18538
* 572 1
* 112 70
= 19537 19538
spec 18097 5 18098
spec 19539 17 19540
subst 19536 19531 19524 19541 19534
subst 19528 19531 19529 19535 19542
subst 19528 19529 19142 19530 19543
refl 19525
law 19545
subst 19527 19524 19142 19544 19546
* 10913 7203
spec 19246 7203 19247
* 70 7203
* 148 7205
= 19551 17863
refl 19550
law 19553
subst 19552 70 10913 19252 19554
= 1 19551
spec 7228 7203 19257
subst 19556 19550 19510 19557 19554
subst 19523 19550 19548 19555 19558
subst 19523 19548 19525 19549 19559
subst 19523 19525 19143 19547 19560
refl 19511
law 19562
subst 19522 19510 19143 19561 19563
subst 19514 19515 19158 19520 19564
+ 19496 1
* 112 19566
+ 19512 478
= 19567 19568
spec 18064 19492 18065
spec 19569 5 19570
subst 19509 19511 19158 19565 19571
refl 19506
law 19573
subst 19508 19501 19158 19572 19574
+ 1 19503
= 19504 19576
refl 19502
law 19578
subst 19577 70 10913 19252 19579
subst 19505 19506 19164 19575 19580
spec 18064 1 18065
spec 11333 19493 19582
subst 19500 19502 19164 19581 19583
subst 19500 19164 19145 19181 19584
= 19138 478
= 19137 1
+ 19493 1
+ 19497 5
= 19589 1
+ 19492 13
+ 19496 8
+ 5 19566
= 19592 19593
* 17 17884
+ 19595 8
+ 19595 1
+ 5 19597
= 19596 19598
all 19599
spec 34 19492 2716
spec 19600 1 19601
spec 19594 5 19602
+ 19492 8
+ 19496 18
= 19605 19566
refl 19604
law 19607
subst 19606 8 13 17466 19608
+ 19497 1
+ 19496 25
= 19610 19611
+ 19595 5
+ 19613 1
= 19614 19596
all 19615
spec 23 19492 2716
spec 19616 5 19617
spec 19612 1 19618
subst 19590 19604 19591 19609 19619
subst 19590 19591 19494 19603 19620
= 19137 13
= 19136 1
* 5 19152
* 17 19155
= 19625 1
+ 5 19492
spec 16643 19492 16644
* 5 10913
+ 7070 19629
* 17 10136
+ 17281 19631
= 19632 1
+ 5 19629
+ 17 19631
= 19635 25
= 19631 1
* 64 17
spec 10870 17 10871
* 59 17
* 69 112
= 19641 7237
refl 19640
law 19643
subst 19642 59 64 10916 19644
= 1 19641
spec 84 17 10921
subst 19646 19640 19629 19647 19644
subst 19637 19640 19638 19645 19648
subst 19637 19638 19492 19639 19649
refl 19634
law 19651
subst 19636 19629 19492 19650 19652
+ 1 19631
= 19632 19654
refl 19630
law 19656
subst 19655 7070 5 17299 19657
subst 19633 19634 19627 19653 19658
spec 17306 10913 17307
subst 19626 19630 19627 19659 19660
subst 19626 19627 19493 19628 19661
= 19136 70
refl 626
law 19664
subst 19663 625 19152 19368 19665
subst 19623 19624 19493 19662 19666
refl 627
law 19668
subst 19622 626 19493 19667 19669
subst 19587 19588 19494 19621 19670
refl 628
law 19672
subst 19586 627 19494 19671 19673
subst 19491 19495 19145 19585 19674
refl 629
law 19676
subst 19490 628 19145 19675 19677
subst 19140 19472 19409 19489 19678
subst 19140 19409 19146 19471 19679
subst 19140 19146 631 19408 19680
gen 19681
gen 19682
gen 19683
mp 635 19134 19684
intro 19685
* 14031 5
* 14640 1
s 19688
= 19687 19689
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
= 58 234
imp 19697 89
all 19698
spec 15409 193 2716
spec 460 1 2716
mp 460 19700 19701
imp 853 186
imp 15276 19703
spec 18804 17 18805
spec 19704 112 19705
+ 193 5
= 19707 17
spec 644 5 2716
+ 6 17
= 19710 1
+ 51 13
+ 168 5
= 1 19713
= 19713 1
+ 51 17
+ 19716 5
= 19717 1
+ 51 18
= 19719 456
refl 9211
law 19721
subst 19720 8 13 17466 19722
+ 19716 1
+ 51 25
= 19724 19725
spec 9213 5 9214
spec 19726 1 19727
subst 19718 9211 19712 19723 19728
= 19713 13
= 168 1
spec 16643 51 16644
+ 17 51
= 1 19733
= 19733 1
s 6820
= 19736 193
refl 4437
law 19738
subst 19737 4436 5 7065 19739
addS 5 0
law 19741
subst 19735 4437 6 19740 19742
refl 4431
law 19744
subst 19734 4431 6 19743 19745
subst 19731 4431 9209 19732 19746
refl 7
law 19748
subst 19730 6 9209 19747 19749
subst 19715 9210 19712 19729 19750
subst 19714 7 19712 19751 19749
+ 456 5
spec 9213 1 9214
spec 9212 5 19754
= 19710 42
refl 19707
law 19757
subst 19756 193 456 4450 19758
subst 19711 19753 19712 19755 19759
subst 19711 19712 7 19752 19760
subst 19711 7 17 2716 19761
mp 19708 19709 19762
intro 19763
mp 646 19706 19764
mp 1770 19765 2716
mp 6571 19702 19766
* 15551 5
s 19057
= 19768 19769
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
* 14031 1
* 14030 14030
* 14030 19778
s 19779
= 19777 19780
imp 19781 89
all 19782
= 456 14030
imp 19784 89
all 19785
imp 19786 89
spec 570 603 2716
spec 8195 234 8196
mp 4558 19789 8198
mp 3447 19790 2716
mp 19787 19788 19791
* 296 298
s 19793
* 19794 5
s 19042
= 19795 19796
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
* 335 17
* 335 15550
* 19804 19805
+ 19806 5
* 15551 19807
= 19808 19769
imp 19809 89
all 19810
imp 19811 89
* 373 14030
* 12260 19813
+ 19814 1
spec 19801 19815 2716
* 14031 19815
* 14640 19814
s 19818
= 19817 19819
spec 19810 19814 2716
= 19808 1
* 14031 19814
+ 19823 19777
* 15551 19806
+ 19825 19768
= 19826 1
+ 19823 19780
* 15550 15550
* 15550 19829
s 19830
+ 19825 19831
= 19832 1
* 735 19814
s 19834
+ 19823 19835
* 14578 19806
s 19837
+ 19825 19838
= 19839 1
+ 14031 735
* 19841 19814
s 19842
+ 15551 14578
* 19844 19806
s 19845
* 1 19806
s 19847
= 19846 19848
= 1 14669
= 14669 1
+ 373 168
* 19852 375
s 19853
+ 335 373
* 19855 337
s 19856
= 19857 1
+ 14030 735
s 19859
= 1 19844
+ 15551 1
+ 15550 1
s 19863
= 19862 19864
spec 11 14030 2716
spec 19865 735 19866
refl 19841
law 19868
subst 19861 19841 19860 19867 19869
= 19857 193
* 19855 1
+ 789 527
= 19872 19873
+ 296 5
* 19875 1
+ 8327 59
= 19876 19877
all 19878
spec 80 373 2716
spec 19879 168 19880
spec 19874 375 19881
refl 19854
law 19883
subst 19871 19853 19859 19882 19884
subst 19858 19860 19841 19870 19885
s 7998
= 14669 19887
s 1455
= 1 19855
addS 373 17
law 19891
refl 19852
law 19893
subst 19890 19852 19889 19892 19894
= 296 193
+ 335 112
= 1 19897
refl 1455
law 19899
subst 19898 1455 127 2716 19900
refl 335
law 19902
subst 19896 127 1455 19901 19903
subst 17434 19889 19852 19895 19904
refl 14640
law 19906
subst 19888 335 19852 19905 19907
subst 19851 19854 19841 19886 19908
subst 19850 14640 19841 19909 19907
refl 19843
law 19911
subst 19849 19841 14640 19910 19912
+ 19823 19834
s 19914
+ 19825 19837
s 19916
= 19917 193
= 1 19845
* 19844 1
* 15551 1
* 14578 1
+ 19921 19922
= 19920 19923
+ 19794 5
* 19925 1
* 19794 1
+ 19927 59
= 19926 19928
all 19929
spec 80 14031 2716
spec 19930 735 19931
spec 19924 19814 19932
refl 19842
law 19934
subst 19919 19842 19914 19933 19935
refl 19915
law 19937
subst 19918 19914 19842 19936 19938
addS 19823 19834
law 19940
subst 19840 19915 19843 19939 19941
subst 19840 19843 19819 19913 19942
+ 19825 193
= 19832 19944
= 1 19837
= 19837 1
* 168 12260
* 375 19813
* 19948 19949
* 337 19805
* 1 19951
= 19952 19830
* 373 19804
= 1 19954
= 19954 1
* 373 273
* 335 13798
= 19958 789
refl 19957
law 19960
subst 19959 273 375 2716 19961
+ 19496 10136
+ 7203 19963
+ 5 19964
= 1 19958
= 19958 1
+ 5 7203
* 2342 19968
* 4482 17867
= 19970 1
+ 19968 19963
+ 17867 1
+ 17 19203
= 19973 19974
spec 17188 7203 17189
spec 19975 19963 19976
* 51 19968
* 112 19968
+ 19978 19979
* 51 17867
* 127 17867
+ 19981 19982
= 19983 1
+ 19968 19979
+ 17867 19982
= 19986 19973
= 19982 1
+ 10136 19496
+ 1 10182
= 19175 19990
spec 15 10136 2716
spec 19991 19496 19992
* 112 7203
+ 148 19994
* 127 7205
+ 146 19996
= 19997 1
+ 10136 19994
+ 10182 19996
= 20000 19175
= 19996 1
* 5 572
* 17 11989
= 20004 70
refl 20003
law 20006
subst 20005 572 7205 18239 20007
* 10136 17
* 10182 1
* 17 10649
= 20010 20011
spec 7229 112 7230
spec 20012 17 20013
* 148 17
* 146 112
= 20016 7237
refl 20015
law 20018
subst 20017 148 10136 18571 20019
= 1 20016
* 146 1
* 127 70
= 20022 20023
spec 10634 5 10635
spec 20024 17 20025
subst 20021 20015 19994 20026 20019
subst 20002 20015 20009 20020 20027
subst 20002 20009 20003 20014 20028
subst 20002 20003 19496 20008 20029
refl 19999
law 20031
subst 20001 19994 19496 20030 20032
+ 1 19996
= 19997 20034
refl 19995
law 20036
subst 20035 148 10136 18571 20037
subst 19998 19999 19989 20033 20038
* 127 25
+ 146 10649
= 20040 20041
* 234 8
+ 7233 10686
= 20043 20044
all 20045
spec 74 112 2716
spec 20046 5 20047
spec 20042 7203 20048
subst 19988 19995 19989 20039 20049
subst 19988 19989 19963 19993 20050
refl 19985
law 20052
subst 19987 19979 19963 20051 20053
+ 1 19982
= 19983 20055
= 19981 1
* 51 7203
+ 238 20058
+ 9511 18616
= 20060 1
+ 5 20058
+ 17 18616
= 20063 25
spec 56 7203 2716
refl 20062
law 20066
subst 20064 20058 7203 20065 20067
+ 1 18616
= 20060 20069
refl 20059
law 20071
subst 20070 238 5 10971 20072
subst 20061 20062 19968 20068 20073
spec 18636 7203 18637
subst 20057 20059 19968 20074 20075
refl 19980
law 20077
subst 20056 19978 19968 20076 20078
subst 19984 19985 19972 20054 20079
spec 18731 19968 18732
subst 19971 19980 19972 20080 20081
subst 19971 19972 19965 19977 20082
* 2342 273
* 4482 13798
= 20085 18729
= 13798 1
* 19716 5
* 2342 17
= 20089 1
+ 238 69
+ 9511 572
= 20092 1
+ 5 69
+ 17 572
= 20095 25
refl 20094
law 20097
subst 20096 69 7203 7262 20098
= 20092 19521
refl 20091
law 20101
subst 20100 238 5 10971 20102
subst 20093 20094 19968 20099 20103
= 18710 18713
spec 9575 17 9576
spec 20105 5 20106
subst 20090 20091 19968 20104 20107
= 13798 10913
= 373 1
spec 15091 51 15092
= 1 18194
= 18194 1
= 18198 193
add0 17
law 20115
refl 19736
law 20117
subst 20114 6820 17 20116 20118
addS 17 0
law 20120
subst 20113 19736 168 20119 20121
refl 19733
law 20123
subst 20112 19733 168 20122 20124
subst 20110 19733 19716 20111 20125
refl 273
law 20127
subst 20109 168 19716 20126 20128
subst 20087 20088 19968 20108 20129
refl 20084
law 20131
subst 20086 273 19968 20130 20132
* 1 13798
= 19958 20134
subst 20135 373 2342 18211 19961
subst 19967 20084 19969 20133 20136
subst 19967 19969 19965 20083 20137
subst 19966 19957 19965 20138 19961
+ 5 10136
* 19716 20140
+ 17 10182
* 2342 20142
= 20143 1
+ 7203 19496
+ 20140 20145
+ 7205 19595
+ 20142 20147
= 20148 1
+ 10136 20145
+ 5 20150
+ 10182 20147
+ 17 20152
= 20153 25
= 20152 1
+ 7203 19989
+ 10182 19595
+ 7205 20157
= 20158 19203
refl 20156
law 20160
subst 20159 19989 19963 19993 20161
+ 10182 19203
+ 7205 19175
= 20163 20164
+ 10138 8
+ 10138 1
+ 5 20167
= 20166 20168
all 20169
spec 34 10136 2716
spec 20170 7203 20171
spec 20165 19496 20172
subst 20155 20156 19964 20162 20173
refl 20151
law 20175
subst 20154 20150 19964 20174 20176
+ 20142 1
+ 17 19175
= 20178 20179
spec 17188 10136 17189
spec 20180 20145 20181
subst 20149 20151 19965 20177 20182
* 51 20140
* 17 20140
+ 20184 20185
* 51 20142
* 112 20142
+ 20187 20188
= 20189 1
+ 20140 20185
+ 20142 20188
= 20192 20178
= 20188 1
+ 69 19631
* 112 10182
+ 572 20196
= 20197 1
+ 7203 19631
+ 7205 20196
= 20200 19203
= 20196 1
* 7203 112
spec 7271 112 7272
* 572 127
= 20205 10727
refl 19641
law 20207
subst 20206 69 7203 7262 20208
= 1 20205
spec 19539 112 19540
subst 20210 19641 19631 20211 20208
subst 20202 19641 20203 20209 20212
subst 20202 20203 19496 20204 20213
refl 20199
law 20215
subst 20201 19631 19496 20214 20216
+ 1 20196
= 20197 20218
refl 20195
law 20220
subst 20219 69 7203 7262 20221
subst 20198 20199 20145 20217 20222
* 112 25
+ 572 478
= 20224 20225
spec 18064 5 18065
spec 20226 10136 20227
subst 20194 20195 20145 20223 20228
refl 20191
law 20230
subst 20193 20185 20145 20229 20231
+ 1 20188
= 20189 20233
= 20187 1
+ 238 19300
* 51 10182
+ 9511 20237
= 20238 1
+ 5 19300
+ 17 20237
= 20241 25
spec 56 10136 2716
refl 20240
law 20244
subst 20242 19300 10136 20243 20245
+ 1 20237
= 20238 20247
refl 20236
law 20249
subst 20248 238 5 10971 20250
subst 20239 20240 20140 20246 20251
spec 18636 10136 18637
subst 20235 20236 20140 20252 20253
refl 20186
law 20255
subst 20234 20184 20140 20254 20256
subst 20190 20191 20146 20232 20257
spec 20105 20140 20106
subst 20144 20186 20146 20258 20259
subst 20144 20146 19965 20183 20260
* 19716 12260
* 2342 19804
= 20263 18710
= 19804 1
* 2342 5
* 4482 17
= 20267 1
+ 238 148
+ 9511 146
= 20270 1
+ 5 148
+ 17 146
= 20273 25
refl 20272
law 20275
subst 20274 148 10136 18571 20276
+ 1 146
= 20270 20278
refl 20269
law 20280
subst 20279 238 5 10971 20281
subst 20271 20272 20140 20277 20282
spec 18731 5 18732
subst 20268 20269 20140 20283 20284
= 19804 10913
refl 12260
law 20287
subst 20286 373 2342 18211 20288
subst 20265 20266 20140 20285 20289
refl 20262
law 20291
subst 20264 12260 20140 20290 20292
* 1 19804
= 19954 20294
refl 19948
law 20296
subst 20295 168 19716 20126 20297
subst 19956 20262 20141 20293 20298
subst 19956 20141 19965 20261 20299
subst 19956 19965 19957 20139 20300
subst 19956 19957 14030 19962 20301
subst 19955 19948 14030 20302 20297
* 15550 1
= 20304 19830
= 1 19951
= 19951 1
* 375 373
* 20308 14030
* 337 335
* 20310 15550
* 1 15550
= 20311 20312
spec 8012 373 8013
refl 20309
law 20315
subst 20313 20308 14030 20314 20316
= 1 20311
* 20310 1
* 337 789
= 20319 20320
spec 8043 373 8044
spec 20321 14030 20322
subst 20318 20309 19949 20323 20316
subst 20307 20309 19778 20317 20324
refl 19949
law 20326
subst 20306 19949 19778 20325 20327
refl 19779
law 20329
subst 20305 19778 19949 20328 20330
subst 19953 14030 19948 20303 20331
* 19804 1
* 14578 20333
* 19954 7185
= 20334 20335
* 14624 59
* 786 11186
= 20337 20338
all 20339
* 9486 59
* 1376 70
= 20341 20342
all 20343
all 20344
spec 578 168 2716
spec 20345 375 20346
spec 20340 12260 20347
spec 20336 19813 20348
subst 19947 19950 19779 20332 20349
refl 19834
law 20351
subst 19946 19834 19779 20350 20352
refl 19828
law 20354
subst 19945 19779 19834 20353 20355
subst 19833 19836 19819 19943 20356
+ 19825 1
= 19826 20358
refl 19824
law 20360
subst 20359 19777 19780 2716 20361
subst 19827 19828 19819 20357 20362
+ 19806 1
* 15551 20364
+ 19825 19921
= 20365 20366
* 19794 8
+ 19795 19927
= 20368 20369
all 20370
spec 74 14031 2716
spec 20371 19814 20372
spec 20367 1 20373
subst 19822 19824 19819 20363 20374
mp 19820 19821 20375
intro 20376
mp 19812 19816 20377
intro 20378
mp 19803 2716 20379
intro 20380
gen 20381
mp 19783 19792 20382
intro 20383
dne 20384
mp 19776 2716 20385
intro 20386
gen 20387
mp 19699 19767 20388
intro 20389
dne 20390
mp 19696 2716 20391
intro 20392
gen 20393
mp 601 2716 20394
intro 20395
dne 20396
intro 20397
intro 20398
intro 20399
intro 20400
gen 20401
gen 20402
gen 20403
gen 20404
mp 624 19686 20405
intro 20406
* 11989 69
= 20408 1
* 112 83
* 112 69
* 127 20411
= 20412 1
* 112 10869
* 146 148
= 1 20415
spec 20024 70 20025
refl 574
law 20418
subst 20416 574 20414 20417 20419
= 20412 10649
= 20411 1
* 17 148
= 1 20423
= 20423 1
= 20423 70
refl 10869
law 20427
subst 20426 70 10913 19252 20428
subst 20425 19629 19492 19650 20429
subst 20424 10869 19492 20430 20428
* 17 64
= 19994 1
* 1 69
= 20003 59
refl 20434
law 20436
subst 20435 69 7203 7262 20437
* 10913 5
spec 19246 5 19247
* 70 5
= 20015 10913
refl 20441
law 20443
subst 20442 70 10913 19252 20444
= 1 20015
spec 7228 5 19257
subst 20446 20441 20432 20447 20444
subst 20433 20441 20439 20445 20448
subst 20433 20439 20434 20440 20449
subst 20433 20434 19492 20438 20450
= 20411 478
refl 83
law 20453
subst 20452 59 64 10916 20454
subst 20422 20432 19492 20451 20455
subst 20422 19492 10869 20431 20456
refl 20410
law 20458
subst 20421 83 10869 20457 20459
subst 20413 20414 574 20420 20460
spec 18547 59 18548
subst 20409 20410 574 20461 20462
gen 20463
gen 20464
gen 20465
gen 20466
mp 579 20407 20467
intro 20468
spec 561 1 2716
mp 469 20470 2716
* 17 19141
s 20472
= 1403 20473
imp 20474 89
all 20475
imp 20476 89
s 59
* 6 20478
= 20479 565
spec 20475 20478 2716
s 64
* 193 20482
* 1 1
* 1 20484
s 20485
= 20483 20486
subst 6339 5 193 2716 6600
* 6 5
s 20489
* 4192 20490
= 20491 1
+ 20484 20485
+ 20484 20493
+ 20484 20494
+ 1 20495
+ 1 20496
+ 1 20497
+ 51 20498
+ 51 20499
* 193 193
* 193 20501
s 20502
* 6 6
* 6 20504
s 20505
= 1 20506
= 20506 1
+ 20499 51
+ 563 564
+ 563 20510
+ 563 20511
+ 5 20512
+ 5 20513
+ 5 20514
+ 51 20515
+ 20516 51
= 20517 1
+ 20498 51
+ 51 20519
+ 20515 51
+ 51 20521
= 20522 456
= 20521 1
+ 51 20497
+ 1 20525
spec 18666 20497 18668
+ 20497 51
+ 1 20528
+ 20514 51
+ 5 20530
= 20531 8
= 20530 1
+ 51 20496
+ 1 20534
spec 18666 20496 18668
+ 20496 51
+ 1 20537
+ 20513 51
+ 5 20539
= 20540 8
= 20539 1
+ 51 20495
+ 1 20543
spec 18666 20495 18668
+ 20495 51
+ 1 20546
+ 20512 51
+ 5 20548
= 20549 8
= 20548 1
+ 51 20494
+ 20484 20552
+ 563 456
+ 563 1
+ 51 20555
= 20554 20556
+ 19141 8
+ 19141 1
+ 5 20559
= 20558 20560
all 20561
spec 34 20484 2716
spec 20562 51 20563
spec 20557 20494 20564
+ 20494 51
+ 20484 20566
+ 20511 51
+ 563 20568
= 20569 20555
= 20568 1
+ 51 20493
+ 20484 20572
spec 20557 20493 20564
+ 20493 51
+ 20484 20575
+ 20510 51
+ 563 20577
= 20578 20555
= 20577 1
+ 51 20485
+ 20484 20581
spec 20557 20485 20564
+ 20485 51
+ 20484 20584
+ 564 51
+ 563 20586
= 20587 20555
+ 564 1
+ 1 564
= 20589 20590
spec 15 20485 2716
spec 20591 51 20592
refl 20585
law 20594
subst 20588 20584 20581 20593 20595
+ 20510 1
+ 563 20589
= 20597 20598
+ 19141 5
+ 20600 1
= 20601 20558
all 20602
spec 23 20484 2716
spec 20603 20485 20604
spec 20599 51 20605
subst 20580 20585 20582 20596 20606
subst 20580 20582 20572 20583 20607
refl 20576
law 20609
subst 20579 20575 20572 20608 20610
+ 20511 1
+ 563 20597
= 20612 20613
spec 20603 20493 20604
spec 20614 51 20615
subst 20571 20576 20573 20611 20616
subst 20571 20573 20552 20574 20617
refl 20567
law 20619
subst 20570 20566 20552 20618 20620
+ 20512 1
+ 563 20612
= 20622 20623
spec 20603 20494 20604
spec 20624 51 20625
subst 20551 20567 20553 20621 20626
subst 20551 20553 20543 20565 20627
refl 20547
law 20629
subst 20550 20546 20543 20628 20630
+ 20513 1
+ 5 20622
= 20632 20633
spec 22 20495 17229
spec 20634 51 20635
subst 20542 20547 20544 20631 20636
subst 20542 20544 20534 20545 20637
refl 20538
law 20639
subst 20541 20537 20534 20638 20640
+ 20514 1
+ 5 20632
= 20642 20643
spec 22 20496 17229
spec 20644 51 20645
subst 20533 20538 20535 20641 20646
subst 20533 20535 20525 20536 20647
refl 20529
law 20649
subst 20532 20528 20525 20648 20650
+ 20515 1
+ 5 20642
= 20652 20653
spec 22 20497 17229
spec 20654 51 20655
subst 20524 20529 20526 20651 20656
subst 20524 20526 20499 20527 20657
refl 20520
law 20659
subst 20523 20519 20499 20658 20660
+ 20516 1
+ 51 20652
= 20662 20663
spec 9213 20498 9214
spec 20664 51 20665
subst 20518 20520 20500 20661 20666
s 20499
= 1 20517
+ 20499 0
s 20670
+ 20516 0
s 20672
= 20673 193
add0 20499
law 20675
refl 20671
law 20677
subst 20674 20670 20499 20676 20678
addS 20499 0
law 20680
subst 20518 20671 20668 20679 20681
refl 20509
law 20683
subst 20669 20509 20668 20682 20684
= 20506 193
= 20505 1
+ 1 20484
+ 1 20688
+ 51 20689
* 456 20690
+ 5 563
+ 5 20692
+ 51 20693
* 9209 20694
= 20695 1
+ 1 20494
+ 20690 20697
+ 5 20511
+ 20694 20699
= 20700 1
+ 20689 20697
+ 51 20702
+ 20693 20699
+ 51 20704
= 20705 456
= 20704 1
+ 20688 20697
+ 1 20708
+ 20692 20699
+ 5 20710
= 20711 8
= 20710 1
+ 20484 20697
+ 1 20714
+ 563 20699
+ 5 20716
= 20717 8
+ 563 8
+ 5 20555
= 20719 20720
spec 20562 1 20563
spec 20721 20494 20722
refl 20715
law 20724
subst 20718 20714 20496 20723 20725
+ 20692 1
= 20727 20720
spec 22 20484 17229
spec 20728 20697 20729
subst 20713 20715 20497 20726 20730
refl 20709
law 20732
subst 20712 20708 20497 20731 20733
+ 20693 1
+ 5 20727
= 20735 20736
spec 22 20688 17229
spec 20737 20697 20738
subst 20707 20709 20498 20734 20739
refl 20703
law 20741
subst 20706 20702 20498 20740 20742
+ 20694 1
+ 51 20735
= 20744 20745
spec 9213 20689 9214
spec 20746 20697 20747
subst 20701 20703 20499 20743 20748
* 51 20690
* 1 20690
+ 20750 20751
* 51 20694
* 5 20694
+ 20753 20754
= 20755 1
+ 20690 20751
+ 20694 20754
= 20758 20744
= 20754 1
* 1 20689
+ 52 20761
* 5 20693
+ 7070 20763
= 20764 1
+ 1 20761
+ 5 20763
= 20767 8
= 20763 1
* 1 20688
+ 20484 20770
* 5 20692
+ 563 20772
= 20773 20555
* 5 8
+ 563 59
= 20775 20776
spec 73 1 17327
spec 20777 20484 20778
refl 20771
law 20780
subst 20774 20770 20493 20779 20781
spec 20777 20688 20778
subst 20769 20771 20494 20782 20783
refl 20766
law 20785
subst 20768 20761 20494 20784 20786
+ 1 20763
= 20764 20788
refl 20762
law 20790
subst 20789 52 1 7073 20791
subst 20765 20766 20697 20787 20792
spec 17341 20689 17342
subst 20760 20762 20697 20793 20794
refl 20757
law 20796
subst 20759 20751 20697 20795 20797
+ 1 20754
= 20755 20799
= 20753 1
* 51 20689
+ 19297 20802
* 51 20693
+ 19297 20804
= 20805 1
+ 51 20802
+ 51 20804
= 20808 456
= 20804 1
* 51 20688
+ 55 20811
* 51 20692
+ 238 20813
= 20814 1
+ 1 20811
+ 5 20813
= 20817 8
= 20813 1
* 51 20484
+ 55 20820
* 51 563
+ 238 20822
= 20823 1
+ 1 20820
+ 5 20822
= 20826 8
spec 56 20484 2716
refl 20825
law 20829
subst 20827 20820 20484 20828 20830
+ 1 20822
= 20823 20832
refl 20821
law 20834
subst 20833 55 1 11352 20835
subst 20824 20825 20688 20831 20836
spec 10804 1 10805
spec 10803 20484 20838
subst 20819 20821 20688 20837 20839
refl 20816
law 20841
subst 20818 20811 20688 20840 20842
+ 1 20813
= 20814 20844
refl 20812
law 20846
subst 20845 55 1 11352 20847
subst 20815 20816 20689 20843 20848
spec 10803 20688 20838
subst 20810 20812 20689 20849 20850
refl 20807
law 20852
subst 20809 20802 20689 20851 20853
+ 1 20804
= 20805 20855
refl 20803
law 20857
subst 20856 19297 51 19312 20858
subst 20806 20807 20690 20854 20859
spec 19319 20689 19320
subst 20801 20803 20690 20860 20861
refl 20752
law 20863
subst 20800 20750 20690 20862 20864
subst 20756 20757 20698 20798 20865
spec 9575 1 9576
spec 9574 20690 20867
subst 20696 20752 20698 20866 20868
subst 20696 20698 20499 20749 20869
* 456 20501
* 9209 20504
= 20872 9572
= 20504 1
* 456 456
* 9209 9209
= 20876 1
+ 456 20688
spec 9212 20688 19754
* 1 456
+ 19317 20880
* 51 9209
* 5 9209
+ 20882 20883
= 20884 1
+ 456 20880
+ 9209 20883
= 20887 9210
= 20883 1
+ 52 20484
+ 7070 563
+ 1 563
= 20891 20892
refl 20890
law 20894
subst 20893 52 1 7073 20895
spec 17341 1 17342
subst 20889 20890 20688 20896 20897
refl 20886
law 20899
subst 20888 20880 20688 20898 20900
+ 1 20883
= 20884 20902
= 20882 1
+ 19297 238
= 20905 1
+ 51 55
+ 51 238
= 20908 456
refl 20907
law 20910
subst 20909 55 1 11352 20911
+ 1 238
= 20905 20913
refl 19318
law 20915
subst 20914 19297 51 19312 20916
subst 20906 20907 456 20912 20917
spec 19319 1 19320
subst 20904 19318 456 20918 20919
refl 20881
law 20921
subst 20903 19317 456 20920 20922
subst 20885 20886 20878 20901 20923
spec 9574 456 20867
subst 20877 20881 20878 20924 20925
subst 20877 20878 20690 20879 20926
* 456 193
* 9209 6
= 20929 9572
refl 20928
law 20931
subst 20930 193 456 4450 20932
* 1 6
= 20504 20934
refl 20501
law 20936
subst 20935 193 456 4450 20937
subst 20874 20928 20875 20933 20938
subst 20874 20875 20690 20927 20939
refl 20871
law 20941
subst 20873 20501 20690 20940 20942
* 1 20504
= 20505 20944
refl 20502
law 20946
subst 20945 193 456 4450 20947
subst 20687 20871 20691 20943 20948
subst 20687 20691 20499 20870 20949
refl 20503
law 20951
subst 20686 20502 20499 20950 20952
subst 20508 20668 20509 20685 20953
subst 20508 20509 20500 20667 20954
subst 20507 20503 20500 20955 20952
+ 51 456
+ 51 20688
* 20957 20958
+ 51 9209
+ 51 20692
* 20960 20961
= 20962 1
+ 1 20697
+ 51 20964
+ 20958 20965
+ 5 20699
+ 51 20967
+ 20961 20968
= 20969 1
+ 20688 20965
+ 51 20971
+ 20692 20968
+ 51 20973
= 20974 456
= 20973 1
+ 20484 20965
+ 1 20977
+ 563 20968
+ 5 20979
= 20980 8
= 20979 1
+ 20484 20964
+ 51 20983
+ 563 20967
+ 51 20985
= 20986 456
= 20985 1
spec 20721 20697 20722
subst 20988 20715 20497 20726 20989
refl 20984
law 20991
subst 20987 20983 20497 20990 20992
spec 20557 20964 20564
subst 20982 20984 20525 20993 20994
refl 20978
law 20996
subst 20981 20977 20525 20995 20997
spec 20728 20965 20729
subst 20976 20978 20526 20998 20999
subst 20976 20526 20499 20527 21000
refl 20972
law 21002
subst 20975 20971 20499 21001 21003
+ 20961 1
+ 51 20727
= 21005 21006
spec 9213 20688 9214
spec 21007 20965 21008
subst 20970 20972 20500 21004 21009
* 51 20958
* 456 20958
+ 21011 21012
* 51 20961
* 9209 20961
+ 21014 21015
= 21016 1
+ 20958 21012
+ 20961 21015
= 21019 21005
= 21015 1
+ 1 20493
+ 20958 21022
+ 5 20510
+ 20961 21024
= 21025 1
+ 20688 21022
+ 51 21027
+ 20692 21024
+ 51 21029
= 21030 456
= 21029 1
+ 20484 21022
+ 1 21033
+ 563 21024
+ 5 21035
= 21036 8
spec 20721 20493 20722
refl 21034
law 21039
subst 21037 21033 20697 21038 21040
spec 20728 21022 20729
subst 21032 21034 20964 21041 21042
refl 21028
law 21044
subst 21031 21027 20964 21043 21045
spec 21007 21022 21008
subst 21026 21028 20965 21046 21047
* 1 20958
+ 21011 21049
* 5 20961
+ 21014 21051
= 21052 1
+ 20958 21049
+ 20961 21051
= 21055 21005
= 21051 1
+ 52 20770
+ 7070 20772
= 21059 1
+ 1 20770
+ 5 20772
= 21062 8
refl 21061
law 21064
subst 21063 20770 20493 20779 21065
+ 1 20772
= 21059 21067
refl 21058
law 21069
subst 21068 52 1 7073 21070
subst 21060 21061 21022 21066 21071
spec 17341 20688 17342
subst 21057 21058 21022 21072 21073
refl 21054
law 21075
subst 21056 21049 21022 21074 21076
+ 1 21051
= 21052 21078
= 21014 1
+ 19297 20811
+ 19297 20813
= 21082 1
+ 51 20811
+ 51 20813
= 21085 456
refl 21084
law 21087
subst 21086 20811 20688 20840 21088
= 21082 20844
refl 21081
law 21091
subst 21090 19297 51 19312 21092
subst 21083 21084 20958 21089 21093
spec 19319 20688 19320
subst 21080 21081 20958 21094 21095
refl 21050
law 21097
subst 21079 21011 20958 21096 21098
subst 21053 21054 21023 21077 21099
spec 9574 20958 20867
subst 21021 21050 21023 21100 21101
subst 21021 21023 20965 21048 21102
refl 21018
law 21104
subst 21020 21012 20965 21103 21105
+ 1 21015
= 21016 21107
refl 21013
law 21109
subst 21108 21011 20958 21096 21110
subst 21017 21018 20966 21106 21111
* 20960 1
+ 55 9572
= 21113 21114
spec 9575 456 9576
spec 21115 20958 21116
subst 20963 21013 20966 21112 21117
subst 20963 20966 20500 21010 21118
* 193 1
s 21120
* 20957 21121
* 20960 20490
= 21123 21113
= 20490 1
+ 20688 51
+ 20692 51
= 21127 1
+ 51 20484
+ 1 21129
spec 18666 20484 18668
+ 20484 51
+ 1 21132
+ 563 51
+ 5 21134
= 21135 8
= 20555 20892
spec 15 20484 2716
spec 21137 51 21138
refl 21133
law 21140
subst 21136 21132 21129 21139 21141
spec 20728 51 20729
subst 21128 21133 21130 21142 21143
subst 21128 21130 20958 21131 21144
s 20688
= 1 21127
+ 20688 0
s 21148
+ 20692 0
s 21150
= 21151 193
add0 20688
law 21153
refl 21149
law 21155
subst 21152 21148 20688 21154 21156
addS 20688 0
law 21158
subst 21128 21149 21146 21157 21159
refl 21126
law 21161
subst 21147 21126 21146 21160 21162
= 20490 193
= 20489 1
* 456 1
* 9209 5
= 21167 1
+ 55 20484
+ 238 563
= 21170 20892
refl 21169
law 21172
subst 21171 55 1 11352 21173
spec 9574 1 20867
subst 21168 21169 20688 21174 21175
= 20489 64
refl 21120
law 21178
subst 21177 193 456 4450 21179
subst 21165 21166 20688 21176 21180
refl 21121
law 21182
subst 21164 21120 20688 21181 21183
subst 21125 21146 21126 21163 21184
subst 21125 21126 20958 21145 21185
refl 21122
law 21187
subst 21124 21121 20958 21186 21188
* 1 20490
= 20491 21190
s 193
= 4192 1
+ 456 51
+ 9209 51
= 21195 1
+ 51 4428
+ 51 4431
= 21198 456
refl 21197
law 21200
subst 21199 4428 456 4430 21201
spec 9212 51 19754
subst 21196 21197 20957 21202 21203
s 456
= 1 21195
+ 456 0
s 21207
+ 9209 0
s 21209
= 21210 193
add0 456
law 21212
refl 21208
law 21214
subst 21211 21207 456 21213 21215
addS 456 0
law 21217
subst 21196 21208 21205 21216 21218
refl 21194
law 21220
subst 21206 21194 21205 21219 21221
= 4192 193
refl 21192
law 21224
subst 21223 193 456 4450 21225
subst 21193 21205 21194 21222 21226
subst 21193 21194 20957 21204 21227
* 21192 21121
refl 21229
law 21230
subst 21191 21192 20957 21228 21231
subst 20492 21122 20959 21189 21232
subst 20492 20959 20500 21119 21233
subst 20492 20500 20503 20956 21234
subst 20487 193 5 20488 21235
mp 20480 20481 21236
intro 21237
mp 20477 2716 21238
intro 21239
gen 21240
mp 196 20471 21241
intro 21242
dne 21243
intro 21244
gen 21245
mp 571 20469 21246
intro 21247
spec 7116 1 7117
mp 469 21249 2716
mp 4699 21250 4743
intro 21251
mp 192 4755 21252
intro 21253
gen 21254
mp 562 21248 21255
intro 21256
imp 549 89
all 21258
= 15937 17
imp 21260 89
all 21261
imp 21262 89
imp 21263 89
imp 834 21264
imp 21265 89
imp 21266 89
all 21267
imp 21268 89
* 193 5
spec 539 21270 2716
spec 21269 17 21271
imp 842 89
all 21273
imp 21274 89
spec 21273 1 2716
imp 15944 842
* 604 1
+ 21278 5
= 21279 375
imp 21280 89
all 21281
imp 21282 89
imp 21283 89
imp 13763 21284
imp 21285 89
imp 21286 13772
all 21287
= 542 337
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 263 21293
imp 21294 89
= 337 265
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
imp 263 21300
imp 21301 89
imp 21295 21302
all 21303
all 21304
spec 553 112 2716
spec 21305 17 21306
spec 21288 5 21307
spec 21277 1 21308
mp 549 21309 2716
mp 272 21276 21310
intro 21311
mp 21275 2716 21312
intro 21313
gen 21314
mp 21259 21272 21315
intro 21316
dne 21317
gen 21318
gen 21319
gen 21320
mp 560 21257 21321
intro 21322
mp 548 2716 16083
intro 21324
dne 21325
mp 263 2716 21326
mp 546 2716 2716
intro 21328
intro 21329
mp 548 2716 21330
intro 21331
dne 21332
spec 687 1 2716
= 1 16096
subst 21335 542 127 2716 16104
subst 12223 542 265 16105 21336
mp 266 21334 21337
intro 21338
mp 689 2716 21339
intro 21340
gen 21341
mp 545 21333 21342
intro 21343
dne 21344
mp 269 21327 21345
intro 21346
intro 21347
gen 21348
gen 21349
gen 21350
gen 21351
mp 554 21323 21352
intro 21353
= 528 168
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
imp 526 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
imp 538 21364
all 21365
= 7 168
imp 21367 89
all 21368
imp 21369 89
+ 1403 5
= 21371 0
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
imp 21370 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
ind 538
+ 58 0
= 21383 0
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
imp 460 21388
imp 21389 89
spec 21379 0 2716
mp 460 2716 19701
* 193 0
+ 21393 0
= 21394 0
spec 21385 0 2716
* 6 0
+ 21397 0
= 21398 1
mul0 193
law 21400
add0 21393
law 21402
subst 21399 21393 0 21401 21403
mp 21395 21396 21404
intro 21405
mp 21387 21392 21406
intro 21407
mp 21390 21391 21408
intro 21409
mp 21381 21382 21410
+ 789 5
= 21412 373
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
imp 6613 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
mp 532 2716 2716
intro 21423
intro 21424
mp 534 2716 21425
intro 21426
dne 21427
+ 8327 5
= 21429 335
imp 21430 89
all 21431
imp 21432 89
imp 21433 89
imp 18905 21434
imp 21435 89
imp 21436 89
all 21437
imp 21438 89
= 6 373
imp 21440 89
= 4359 335
imp 21442 89
all 21443
imp 21444 89
+ 789 168
= 21446 373
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 21445 21451
imp 21452 89
spec 21437 6 2716
imp 19731 89
imp 21455 5603
imp 12841 21456
spec 210 6 2716
spec 21457 373 21458
mp 15293 21459 2716
mp 21441 21460 2716
mp 21445 2716 21461
+ 527 6
= 21463 168
spec 21448 1 2716
+ 786 168
= 21466 1
s 528
s 16126
= 21469 193
refl 21468
law 21471
subst 21470 528 17 2716 21472
addS 527 5
law 21474
subst 21467 21468 168 21473 21475
mp 21464 21465 21476
intro 21477
mp 21450 21462 21478
intro 21479
mp 21453 21454 21480
intro 21481
mp 21439 2716 21482
intro 21483
+ 789 0
= 21485 373
imp 21486 89
all 21487
imp 21488 89
imp 21489 89
imp 8189 21490
imp 21491 89
spec 21437 0 2716
spec 460 112 2716
mp 8189 2716 21494
* 373 193
+ 21496 0
= 21497 168
spec 21487 193 2716
+ 16529 0
= 21500 1
+ 527 373
= 16374 1
+ 64 1
+ 64 168
= 21504 21505
= 1 335
= 1 168
refl 6
law 21509
subst 21508 6 373 2716 21510
refl 373
law 21512
subst 21507 373 6 21511 21513
+ 58 6
refl 21515
law 21516
subst 21506 6 373 21514 21517
subst 21503 21463 168 21476 21518
mulS 373 1
law 21520
add0 21496
law 21522
subst 21501 21496 21502 21521 21523
subst 21501 21502 168 21519 21524
mp 21498 21499 21525
intro 21526
mp 21489 21495 21527
intro 21528
mp 21492 21493 21529
intro 21530
mp 21439 2716 21531
intro 21532
mp 21441 21484 21533
intro 21534
dne 21535
mp 21439 2716 21536
intro 21537
gen 21538
mp 531 21428 21539
intro 21540
dne 21541
intro 21542
mp 534 2716 16265
intro 21544
dne 21545
mp 526 21543 21546
mp 21422 2716 21547
intro 21548
gen 21549
mp 537 2716 21550
intro 21551
dne 21552
intro 21553
gen 21554
mp 21366 21411 21555
gen 21556
mp 540 21354 21557
intro 21558
imp 5608 508
imp 469 21560
all 21561
imp 21562 512
imp 21563 89
imp 21564 89
imp 469 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
imp 520 21570
all 21571
imp 4330 508
imp 469 21573
all 21574
imp 21575 200
imp 21576 89
imp 21577 89
imp 469 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
ind 520
= 59 168
imp 21585 89
all 21586
imp 21587 89
imp 4330 21588
imp 469 21589
all 21590
imp 102 89
imp 21591 21592
imp 21593 89
imp 21594 89
imp 460 21595
imp 21596 89
spec 21581 193 2716
spec 181 0 2716
imp 108 469
imp 465 21600
all 21601
spec 125 51 2716
spec 21602 1 21603
spec 21601 0 21604
mp 469 21605 2716
mp 4330 21606 2716
mp 4276 21599 21607
intro 21608
dne 21609
intro 21610
intro 21611
gen 21612
mp 21591 2716 21613
mp 102 21614 15919
intro 21615
mp 21594 21392 21616
intro 21617
mp 21597 21598 21618
intro 21619
mp 21583 21584 21620
= 8 335
imp 21622 89
all 21623
imp 21624 89
imp 21625 508
imp 469 21626
all 21627
imp 853 89
imp 21628 21629
imp 21630 89
imp 21631 89
imp 469 21632
imp 21633 89
imp 21634 89
all 21635
imp 21636 89
* 5 168
= 456 21638
imp 21639 89
all 21640
imp 21641 89
* 17 373
= 59 21643
imp 21644 89
all 21645
imp 21646 89
imp 5608 21647
imp 469 21648
all 21649
= 113 21638
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
imp 21650 21655
imp 21656 89
imp 21657 89
imp 21642 21658
imp 21659 89
spec 21635 20934 2716
spec 476 1 2716
spec 475 6 21662
mp 469 21663 2716
spec 460 5 2716
mp 4368 21664 21665
mp 21642 2716 21666
imp 21508 89
= 70 112
imp 21669 89
all 21670
imp 21671 89
= 70 148
imp 21673 89
all 21674
imp 21675 89
imp 21672 21676
spec 489 1 2716
spec 488 5 21678
spec 21677 168 21679
imp 587 639
imp 469 21681
spec 21682 1 2716
mp 469 21683 2716
spec 491 17 19023
spec 209 168 16617
mp 5608 21686 2716
mp 21668 21687 2716
mp 526 21685 21688
mp 504 21684 21689
mp 508 21680 21690
mp 21647 2716 21691
intro 21692
= 64 21638
spec 21645 5 2716
= 10913 21643
subst 2426 1 168 2716 4742
* 1 373
= 527 21698
spec 66 168 2716
spec 21699 5 21700
subst 21696 168 1 21697 21701
mp 21694 21695 21702
intro 21703
mp 21647 2716 21704
intro 21705
mp 21668 21693 21706
intro 21707
dne 21708
intro 21709
intro 21710
gen 21711
mp 21650 2716 21712
= 8 21638
imp 21714 89
all 21715
imp 21716 89
spec 15083 1 15084
spec 16772 20934 21718
mp 121 21719 2716
spec 499 1 2716
spec 498 6 21721
mp 4368 21722 21665
mp 21717 21720 21723
mp 21654 21713 21724
intro 21725
mp 21657 21667 21726
intro 21727
mp 21660 21661 21728
intro 21729
intro 21730
mp 121 2716 2716
intro 21732
intro 21733
mp 513 2716 21734
intro 21735
dne 21736
mp 121 21731 21737
intro 21738
mp 511 2716 2716
intro 21740
intro 21741
mp 513 2716 21742
intro 21743
dne 21744
mp 511 21739 21745
intro 21746
mp 514 2716 2716
intro 21748
intro 21749
mp 516 2716 21750
intro 21751
dne 21752
mp 514 21747 21753
intro 21754
mp 516 2716 15254
intro 21756
dne 21757
mp 469 21755 21758
intro 21759
mp 517 21760 2716
mp 21637 2716 21761
intro 21762
gen 21763
mp 519 2716 21764
intro 21765
dne 21766
intro 21767
gen 21768
mp 21572 21621 21769
gen 21770
mp 522 21559 21771
intro 21772
+ 17281 1
= 21774 69
imp 21775 89
all 21776
imp 21777 89
= 25 17281
imp 21779 89
all 21780
imp 21781 89
= 113 18050
imp 21783 89
all 21784
imp 21785 89
+ 18050 1
= 21787 5
imp 21788 89
all 21789
imp 21790 89
imp 21791 121
imp 21786 21792
spec 16773 7070 16774
spec 21793 59 21794
= 5 7070
spec 16624 7070 16625
= 1 17281
refl 7070
law 21799
subst 21798 7070 5 17299 21800
mp 21796 21797 21801
mp 21782 21795 21802
= 21787 148
imp 21804 89
all 21805
imp 21806 89
imp 469 21807
imp 6348 21808
= 147 18061
imp 21810 89
all 21811
imp 21812 89
imp 108 21813
imp 6404 21814
all 21815
= 4971 112
imp 21817 89
all 21818
imp 21819 89
+ 7208 1
= 21821 148
imp 21822 89
all 21823
imp 21824 89
imp 108 21825
imp 21820 21826
all 21827
all 21828
spec 157 5 2716
spec 21829 5 21830
spec 21816 51 21831
spec 21809 1 21832
mp 6791 21833 15287
mp 469 21834 2716
mp 21778 21803 21835
intro 21836
gen 21837
gen 21838
mp 500 21773 21839
intro 21840
+ 19733 1
= 21842 4431
imp 21843 89
all 21844
imp 21845 89
= 9647 18
imp 21847 89
all 21848
imp 21849 89
imp 21850 16770
all 21851
spec 166 5 2716
spec 21852 1 21853
spec 164 51 21854
= 169 4431
imp 21856 89
all 21857
imp 21858 89
= 21842 168
imp 21860 89
all 21861
imp 21862 89
+ 18194 1
= 21864 373
imp 21865 89
all 21866
imp 21867 89
= 21864 5
imp 21869 89
all 21870
imp 21871 89
imp 12841 21872
imp 21868 21873
+ 17435 1
= 21875 17
imp 21876 89
all 21877
imp 21878 89
= 21875 5
imp 21880 89
all 21881
imp 21882 89
imp 108 21883
imp 21879 21884
all 21885
spec 125 4431 2716
spec 21886 6 21887
spec 21874 4428 21888
= 4431 6
imp 19735 21872
spec 110 4431 2716
spec 21891 6 21892
subst 21508 6 9209 19747 21510
subst 19735 9209 6 21894 19732
mp 21890 21893 21895
mp 21863 21889 21896
= 7 4431
imp 21898 89
all 21899
imp 21900 89
= 374 168
imp 21902 89
all 21903
imp 21904 89
imp 186 12841
imp 21905 21906
spec 12846 193 12847
spec 21907 4428 21908
mp 173 21909 2716
= 193 4428
imp 4427 186
spec 110 193 2716
spec 21912 4428 21913
subst 4432 4428 456 4430 4448
subst 4427 456 4428 21915 4450
mp 21911 21914 21916
mp 21901 21910 21917
mp 21859 21897 21918
mp 21846 21855 21919
intro 21920
gen 21921
gen 21922
mp 493 21841 21923
intro 21924
= 10649 572
imp 21926 89
all 21927
imp 21928 89
* 112 64
= 21930 69
spec 21927 64 2716
* 127 7203
= 21933 1
* 478 5
* 18061 17
= 21936 10913
refl 21935
law 21938
subst 21937 478 17 2716 21939
= 1 21936
spec 10634 1 10635
spec 18096 5 21942
subst 21941 21935 21930 21943 21939
subst 21934 21935 69 21940 21944
mp 21931 21932 21945
intro 21946
mp 21929 2716 21947
intro 21948
gen 21949
mp 481 2716 21950
intro 21951
dne 21952
intro 21953
gen 21954
gen 21955
gen 21956
mp 490 21925 21957
intro 21958
+ 19297 1
= 21960 69
imp 21961 89
all 21962
imp 21963 89
= 456 19297
imp 21965 89
all 21966
imp 21967 89
= 21960 5
imp 21969 89
all 21970
imp 21971 89
imp 21972 469
imp 21968 21973
spec 21602 19297 21603
spec 21974 59 21975
= 51 19297
= 51 1
imp 21978 469
spec 110 51 2716
spec 21979 19297 21980
= 1 19297
refl 19297
law 21983
subst 21982 19297 51 19312 21984
mp 21977 21981 21985
mp 21968 21976 21986
= 21960 148
imp 21988 89
all 21989
imp 21990 89
imp 469 21991
imp 716 21992
= 16830 18061
imp 21994 89
all 21995
imp 21996 89
imp 108 21997
imp 583 21998
all 21999
spec 16845 5 16846
spec 22000 51 22001
spec 21993 1 22002
mp 465 22003 2716
mp 469 22004 2716
mp 21964 21987 22005
intro 22006
intro 22007
gen 22008
gen 22009
mp 477 21959 22010
intro 22011
imp 97 460
spec 175 0 2716
spec 22013 1 22014
mp 97 22015 4705
gen 22016
mp 461 22012 22017
intro 22018
= 51 245
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
imp 243 22024
imp 22025 89
= 51 265
imp 22027 89
all 22028
imp 22029 89
imp 22030 89
imp 263 22031
imp 22032 89
= 51 284
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
imp 282 22038
imp 22039 89
imp 22033 22040
imp 440 22041
all 22042
all 22043
imp 22026 89
imp 22044 22045
imp 22046 89
imp 22047 89
imp 22026 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
spec 453 51 2716
s 19297
= 237 22055
imp 22056 89
all 22057
imp 22058 89
* 1 22055
+ 22060 51
= 51 22061
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
imp 22059 22066
imp 22067 89
* 168 51
s 22069
= 7 22070
imp 22071 89
all 22072
imp 22073 89
* 1 22070
+ 22075 5
= 51 22076
imp 22077 89
all 22078
imp 22079 89
imp 22080 89
imp 22074 22081
imp 22082 89
* 276 51
s 22084
= 275 22085
imp 22086 89
all 22087
imp 22088 89
* 1 22085
+ 22090 273
= 51 22091
imp 22092 89
all 22093
imp 22094 89
imp 22095 89
imp 22089 22096
imp 22097 89
imp 22083 22098
imp 440 22099
all 22100
all 22101
imp 22068 89
imp 22102 22103
imp 22104 89
imp 22105 89
imp 22068 22106
imp 22107 89
spec 22051 51 2716
+ 236 0
= 22110 22055
spec 22057 0 2716
= 22110 1
+ 51 51
= 1 22055
= 22055 1
= 1 22114
= 22114 1
+ 51 0
s 22119
= 22120 193
refl 22120
law 22122
subst 22121 22119 51 6621 22123
addS 51 0
law 22125
subst 22118 22120 236 22124 22126
refl 22114
law 22128
subst 22117 22114 236 22127 22129
= 22055 193
refl 22055
law 22132
subst 22131 19297 51 19312 22133
subst 22116 236 22114 22130 22134
subst 22115 22055 22114 22135 22133
+ 22114 0
add0 22114
law 22138
= 22110 4434
refl 22110
law 22141
subst 22140 236 22114 22130 22142
subst 22113 22137 22114 22139 22143
subst 22113 22114 22055 22136 22144
mp 22111 22112 22145
intro 22146
mp 22059 2716 22147
* 0 22055
+ 22149 51
= 51 22150
spec 22063 0 2716
= 1 22150
= 22150 1
+ 0 51
spec 3 51 2716
= 22150 4428
= 22149 1
* 0 22114
spec 49 22114 2716
= 22149 48
refl 22149
law 22162
subst 22161 22055 22114 22135 22163
subst 22158 22159 0 22160 22164
refl 22150
law 22166
subst 22157 22149 0 22165 22167
subst 22154 22155 51 22156 22168
subst 22153 22150 51 22169 22167
mp 22151 22152 22170
intro 22171
mp 22065 22148 22172
intro 22173
mp 22068 2716 22174
mp 22102 2716 15337
mp 22068 22176 22174
intro 22177
mp 22105 22175 22178
intro 22179
mp 22108 22109 22180
intro 22181
mp 22053 22054 22182
intro 22183
mp 455 22019 22184
intro 22185
intro 4708
mp 232 2716 22187
spec 12846 1 12847
spec 18803 5 22189
mp 186 22190 2716
mp 204 22191 2716
mp 6786 15323 22192
intro 22193
dne 22194
intro 22195
mp 430 22188 22196
intro 22197
intro 22198
gen 22199
gen 22200
mp 436 22186 22201
intro 22202
imp 117 89
= 221 220
* 112 193
= 220 22206
imp 22207 5649
imp 1770 22208
= 22206 221
= 112 5
imp 22210 22211
imp 16770 22212
all 22213
spec 226 5 2716
spec 22214 17 22215
spec 22209 1 22216
imp 21629 587
spec 206 17 2716
spec 22218 5 22219
mp 22204 22220 2716
mp 598 22217 22221
* 112 6
= 1 22223
refl 220
law 22225
subst 22224 220 221 2716 22226
mp 22205 22222 22227
subst 6339 5 17 22228 6600
mp 37 2716 22229
intro 22230
= 22206 220
imp 22232 5647
imp 132 22233
* 127 193
= 22235 221
= 127 5
imp 22236 22237
imp 15080 22238
all 22239
spec 226 17 2716
spec 22240 5 22241
spec 22234 1 22242
mp 117 22243 2716
mp 222 22244 2716
mp 37 2716 22245
intro 22246
mp 22204 22231 22247
intro 22248
dne 22249
intro 22250
gen 22251
gen 22252
gen 22253
mp 230 22203 22254
intro 22255
= 20934 0
= 127 128
= 1 6897
refl 6828
law 22260
subst 22259 6828 112 18201 22261
subst 22258 0 1 4743 22262
subst 7194 113 17 2716 22263
intro 22264
= 21504 0
= 10902 0
imp 22267 191
spec 218 64 2716
spec 22268 1 22269
+ 7203 5
= 22271 1
= 1 21638
mulS 1 5
law 22274
refl 20934
law 22276
subst 22273 20934 21504 22275 22277
subst 22272 20934 0 2716 22278
mp 22266 22270 22279
mp 191 22265 22280
intro 22281
+ 22223 20934
+ 22223 0
= 22283 22284
+ 1 21638
= 22286 4434
= 21638 0
imp 22287 22288
+ 1 21643
= 22290 13
= 21643 5
imp 22291 22292
all 22293
spec 46 20934 2716
spec 22294 0 22295
spec 22289 22223 22296
* 127 168
+ 22298 21638
= 22299 1
* 113 6
* 9646 168
= 22302 1
* 17 6
* 112 168
= 22305 1
+ 22298 0
= 1 22307
add0 22223
law 22309
refl 22284
law 22311
subst 22308 22284 22223 22310 22312
= 1 22298
refl 22223
law 22315
subst 22314 22223 22304 2716 22316
subst 22306 22223 22284 22313 22317
* 1 168
= 22302 22319
refl 22301
law 22321
subst 22320 113 17 2716 22322
subst 22303 22304 22284 22318 22323
+ 10136 112
+ 64 22325
+ 1 22326
= 1 22302
* 15090 9209
* 3073 19716
= 22330 1
+ 1 64
+ 22332 22325
+ 19968 1
+ 5 10902
= 22334 22335
spec 22 64 17229
spec 22336 22325 22337
* 1 9209
* 112 9209
+ 22339 22340
* 5 19716
* 127 19716
+ 22342 22343
= 22344 1
+ 22332 22340
+ 19968 22343
= 22347 22334
= 22343 1
+ 112 10136
spec 17653 10136 17654
+ 18050 148
* 127 51
+ 22353 146
= 22354 1
+ 112 148
+ 127 146
= 22357 128
refl 22356
law 22359
subst 22358 148 10136 18571 22360
= 22354 20278
spec 53 112 2716
refl 22352
law 22364
subst 22362 18050 112 22363 22365
subst 22355 22356 22350 22361 22366
* 127 456
+ 22353 10649
= 22368 22369
spec 20046 51 20047
spec 22370 5 22371
subst 22349 22352 22350 22367 22372
subst 22349 22350 22325 22351 22373
refl 22346
law 22375
subst 22348 22340 22325 22374 22376
+ 1 22343
= 22344 22378
= 22342 1
+ 52 64
+ 7070 7203
+ 1 7203
= 22382 22383
refl 22381
law 22385
subst 22384 52 1 7073 22386
spec 17341 5 17342
subst 22380 22381 22332 22387 22388
refl 22341
law 22390
subst 22379 22339 22332 22389 22391
subst 22345 22346 22333 22377 22392
* 3073 1
+ 59 10649
= 22394 22395
spec 79 112 17352
spec 22396 9209 22397
subst 22331 22341 22333 22393 22398
subst 22331 22333 22327 22338 22399
* 15090 6
* 3073 168
= 22402 22394
refl 22401
law 22404
subst 22403 6 9209 19747 22405
spec 17653 1 17654
subst 22320 113 15090 22407 22322
subst 22303 22401 22329 22406 22408
subst 22303 22329 22327 22400 22409
subst 22328 22301 22327 22410 22322
+ 22325 22332
+ 10182 127
+ 22413 19968
= 22414 1
+ 64 112
+ 1 22416
+ 10136 22417
+ 7203 127
+ 5 22419
+ 10182 22420
= 22421 1
+ 10136 22416
+ 1 22423
+ 10182 22419
+ 5 22425
= 22426 8
+ 10182 10902
+ 7203 19175
= 22428 22429
spec 20170 64 20171
spec 22430 112 22431
refl 22424
law 22433
subst 22427 22423 22326 22432 22434
spec 20170 1 20171
spec 19177 22416 22436
subst 22422 22424 22327 22435 22437
+ 112 22332
+ 10136 22439
+ 127 19968
+ 10182 22441
= 22442 19175
= 22441 1
+ 112 64
+ 1 22445
+ 127 7203
+ 5 22447
= 22448 8
spec 17653 64 17654
refl 22446
law 22451
subst 22449 22445 22416 22450 22452
spec 17674 64 17675
subst 22444 22446 22417 22453 22454
refl 22440
law 22456
subst 22443 22439 22417 22455 22457
+ 22413 1
+ 10182 128
= 22459 22460
+ 10138 5
+ 22462 1
= 22463 20166
all 22464
spec 23 10136 2716
spec 22465 112 22466
spec 22461 22332 22467
subst 22415 22440 22418 22458 22468
subst 22415 22418 22327 22438 22469
+ 22325 20934
+ 22413 21638
= 22472 22459
= 21638 1
= 21638 59
subst 22475 6 9209 19747 22277
subst 22474 22339 22332 22389 22476
refl 22471
law 22478
subst 22473 20934 22332 22477 22479
= 22299 22286
= 22298 1
= 22298 10649
subst 22483 6 9209 19747 22316
subst 22482 22340 22325 22374 22484
refl 22283
law 22486
subst 22481 22223 22325 22485 22487
subst 22300 22471 22412 22480 22488
subst 22300 22412 22327 22470 22489
subst 22300 22327 22301 22411 22490
subst 22300 22301 22284 22324 22491
mp 22285 22297 22492
mp 22257 22282 22493
mp 5647 2716 22494
intro 22495
gen 22496
mp 116 2716 22497
intro 22498
dne 22499
intro 22500
intro 22501
gen 22502
gen 22503
gen 22504
mp 227 22256 22505
intro 22506
+ 5 193
= 22508 0
imp 22509 4198
imp 217 22510
all 22511
= 4434 0
imp 22513 231
ind 217
mp 22514 22515 22187
= 9 0
nz 8
law 22518
= 2235 1
+ 17 6
= 1 22521
addS 5 1
law 22523
refl 22508
law 22525
subst 22522 22508 9 22524 22526
subst 22520 22508 0 2716 22527
mp 22517 22519 22528
intro 22529
dne 22530
intro 22531
intro 22532
gen 22533
mp 22512 22516 22534
gen 22535
mp 219 22507 22536
intro 22537
spec 14248 1 14249
mp 108 22539 2716
mp 187 22540 2716
mp 186 22190 22541
mp 204 22542 2716
mp 6786 15323 22543
intro 22544
dne 22545
intro 22546
intro 22547
gen 22548
gen 22549
mp 215 22538 22550
intro 22551
spec 1763 1 2716
= 5732 1
= 1 133
refl 135
law 22556
subst 22555 135 17 2716 22557
subst 5675 17 135 22558 5677
= 5732 128
+ 51 15090
+ 112 193
+ 127 6
= 1 22563
= 22563 1
+ 112 456
+ 127 9209
= 22567 1
+ 51 113
+ 51 9646
= 22570 456
refl 22569
law 22572
subst 22571 113 15090 22407 22573
+ 127 456
+ 51 128
= 22575 22576
spec 17665 51 17666
spec 22577 1 22578
subst 22568 22569 22561 22574 22579
= 22563 128
refl 22562
law 22582
subst 22581 193 456 4450 22583
subst 22565 22566 22561 22580 22584
subst 22564 22562 22561 22585 22583
+ 2342 1
+ 4482 5
= 22588 1
+ 4482 1
= 22590 22576
spec 9213 112 9214
spec 22591 1 22592
subst 22589 22569 22561 22574 22593
= 5732 13
refl 374
law 22596
subst 22595 373 2342 18211 22597
subst 22554 22587 22561 22594 22598
subst 22554 22561 22562 22586 22599
subst 22560 193 5 20488 22600
subst 22554 135 17 22559 22601
mp 1728 22553 22602
intro 22603
mp 1765 2716 22604
intro 22605
gen 22606
mp 196 4756 22607
intro 22608
dne 22609
mp 1731 2716 22610
intro 22611
= 112 113
= 1 6828
refl 6820
law 22615
subst 22614 6820 17 20116 22616
subst 22613 0 1 4743 22617
subst 5651 25 5 2716 22618
mp 37 2716 22619
intro 22620
dne 22621
mp 1731 2716 22622
intro 22623
mp 192 22612 22624
intro 22625
dne 22626
mp 1731 2716 22627
intro 22628
gen 22629
mp 107 2716 22630
intro 22631
dne 22632
intro 22633
intro 22634
gen 22635
gen 22636
mp 211 22552 22637
intro 22638
imp 1314 5576
all 22640
imp 206 22641
all 22642
imp 97 89
imp 22644 4330
all 22645
ind 206
mp 97 2716 4705
intro 22648
dne 22649
intro 22650
gen 22651
mp 22646 22647 22652
spec 175 1 2716
spec 174 17 22654
spec 22218 1 2716
= 336 6
imp 22657 89
all 22658
imp 22659 89
imp 853 22660
spec 175 17 2716
spec 22661 1 22662
mp 121 22663 2716
subst 5656 193 5 20488 22664
mp 1731 2716 22665
intro 22666
mp 512 22656 22667
mp 504 22655 22668
subst 21625 193 5 20488 22669
mp 4636 2716 22670
intro 22671
gen 22672
mp 196 4756 22673
intro 22674
dne 22675
mp 5576 2716 22676
intro 22677
spec 97 6 2716
subst 5608 0 1 4743 22679
mp 5576 2716 22680
intro 22681
mp 192 22678 22682
intro 22683
dne 22684
intro 22685
gen 22686
intro 22687
gen 22688
mp 22643 22653 22689
mp 207 22639 22690
intro 22691
imp 4198 89
= 6 193
imp 22694 89
all 22695
imp 22696 89
imp 22693 22697
imp 198 22698
all 22699
imp 231 89
= 0 193
imp 22702 89
all 22703
imp 22704 89
imp 22701 22705
ind 198
mp 231 2716 4708
intro 22708
dne 22709
intro 22710
mp 22706 22707 22711
= 193 193
spec 22695 1 2716
mp 22713 22714 4452
intro 22715
intro 22716
intro 22717
gen 22718
mp 22700 22712 22719
mp 199 22692 22720
intro 22721
spec 110 1 2716
spec 109 5 22723
subst 6339 5 1 2716 6600
mp 2426 22724 22725
mp 204 22191 22726
mp 6786 15323 22727
intro 22728
intro 22729
gen 22730
gen 22731
mp 190 22722 22732
intro 22733
nz 1
law 22735
= 22508 4436
+ 1 6
= 22738 4434
= 6 0
imp 22739 22740
+ 1 168
= 22742 13
= 168 5
imp 22743 22744
all 22745
spec 46 193 2716
spec 22746 0 22747
spec 22741 5 22748
= 22521 1
= 1 6820
refl 4436
law 22752
subst 22751 4436 5 7065 22753
subst 19715 5 4436 22754 2716
+ 17 9209
= 22756 1
+ 17 456
= 22758 19725
spec 17508 51 17509
spec 22759 1 22760
subst 22757 9211 19712 19723 22761
= 22521 25
subst 22763 193 456 4450 22526
subst 22750 18665 19712 22762 22764
subst 22750 19712 7 19752 22765
subst 22750 7 4436 22755 22766
mp 22737 22749 22767
mp 4198 22736 22768
mp 89 2716 22769
intro 22770
gen 22771
mp 179 2716 22772
intro 22773
dne 22774
intro 22775
gen 22776
mp 182 22734 22777
intro 22778
spec 21903 1 2716
+ 373 5
= 22781 193
= 1 135
refl 25
law 22784
subst 22783 25 5 2716 22785
subst 6339 5 25 22786 6600
= 22781 1
+ 51 42
s 25
s 135
= 1 22791
= 22791 1
+ 42 51
+ 2835 51
= 22795 1
+ 1 19716
spec 18666 17 18668
+ 1 19733
+ 5 18194
= 22800 8
refl 22799
law 22802
subst 22801 19733 19716 20111 22803
+ 2835 1
= 22805 17506
spec 22 17 17229
spec 22806 51 22807
subst 22796 22799 22797 22804 22808
subst 22796 22797 22789 22798 22809
s 42
= 1 22795
+ 42 0
s 22813
+ 2835 0
s 22815
= 22816 193
add0 42
law 22818
refl 22814
law 22820
subst 22817 22813 42 22819 22821
addS 42 0
law 22823
subst 22796 22814 22811 22822 22824
refl 22794
law 22826
subst 22812 22794 22811 22825 22827
= 22791 193
spec 15091 1 15092
refl 22790
law 22831
subst 22829 25 42 22830 22832
subst 22793 22811 22794 22828 22833
subst 22793 22794 22789 22810 22834
subst 22792 22790 22789 22835 22832
+ 2342 5
= 22837 1
+ 51 135
= 22839 456
refl 19725
law 22841
subst 22840 25 42 22830 22842
= 22587 22569
spec 9213 17 9214
spec 22844 1 22845
subst 22838 19725 22789 22843 22846
= 22781 13
refl 169
law 22849
subst 22848 168 19716 20126 22850
subst 22788 19724 22789 22847 22851
subst 22788 22789 22790 22836 22852
subst 22782 25 5 22787 22853
mp 170 22780 22854
intro 22855
mp 21905 2716 22856
intro 22857
gen 22858
mp 107 2716 22859
intro 22860
dne 22861
intro 22862
gen 22863
gen 22864
mp 176 22779 22865
intro 22866
spec 130 1 2716
+ 113 5
= 22869 18
= 9647 113
= 9646 112
imp 22871 22872
= 14786 8
= 14785 5
imp 22874 22875
all 22876
spec 40 113 2716
spec 22877 17 22878
spec 22873 5 22879
+ 9646 17
= 22881 1
+ 1 2835
+ 133 5
= 1 22884
= 22884 1
+ 3333 5
= 22887 1
+ 5 15090
spec 32 112 17524
+ 17 9646
= 22891 25
refl 17506
law 22893
subst 22892 113 15090 22407 22894
+ 3333 1
+ 17 128
= 22896 22897
spec 17188 112 17189
spec 22898 1 22899
subst 22888 17506 22889 22895 22900
subst 22888 22889 22883 22890 22901
= 22884 13
spec 17653 5 17654
refl 159
law 22905
subst 22903 135 2835 22904 22906
subst 22886 22805 22883 22902 22907
subst 22885 159 22883 22908 22906
+ 15090 5
+ 3073 17
= 22911 1
+ 1 135
+ 5 133
= 22914 8
refl 22913
law 22916
subst 22915 135 2835 22904 22917
+ 3073 1
= 22919 17673
spec 22 112 17229
spec 22920 5 22921
subst 22912 22913 22883 22918 22922
= 22881 42
refl 22869
law 22925
subst 22924 113 15090 22407 22926
subst 22882 22910 22883 22923 22927
subst 22882 22883 159 22909 22928
subst 22882 159 18 2716 22929
mp 22870 22880 22930
mp 114 22868 22931
intro 22932
mp 132 2716 22933
intro 22934
gen 22935
mp 162 2716 22936
intro 22937
dne 22938
intro 22939
gen 22940
gen 22941
gen 22942
mp 167 22867 22943
intro 22944
+ 10638 1
= 22946 146
imp 22947 89
all 22948
imp 22949 89
+ 10640 1
= 22951 10638
imp 22952 89
all 22953
imp 22954 89
+ 10136 10649
+ 10638 22956
= 22957 146
spec 22953 22956 2716
+ 10182 64
+ 10640 22960
= 22961 7237
= 1 17086
refl 698
law 22964
subst 22963 698 127 2716 22965
subst 12174 127 698 22966 12313
* 17086 5
+ 10182 22968
+ 10640 22969
* 17086 1
= 22970 22971
= 1 9646
refl 113
law 22974
subst 22973 113 17 2716 22975
subst 5675 17 113 22976 5677
= 22970 1
+ 10136 10138
+ 10678 22979
+ 64 22980
* 698 113
* 17086 9646
= 1 22983
= 22983 1
* 3308 15090
+ 17 375
* 22987 3073
= 22988 1
+ 64 10136
+ 10678 10138
+ 22990 22991
+ 7203 10182
+ 8018 10155
+ 22993 22994
= 22995 1
+ 10136 22991
+ 64 22997
+ 10182 22994
+ 7203 22999
= 23000 10902
+ 10182 17160
+ 8018 19175
= 23002 23003
spec 20170 10678 20171
spec 23004 10138 23005
refl 22998
law 23007
subst 23001 22997 22980 23006 23008
+ 22993 1
= 23010 22429
spec 11815 10136 11816
spec 23011 22991 23012
subst 22996 22998 22981 23009 23013
* 5 15090
* 234 15090
+ 23015 23016
* 17 3073
* 375 3073
+ 23018 23019
= 23020 1
+ 22990 23016
+ 22993 23019
= 23023 23010
= 23019 1
+ 10686 10638
+ 8026 10640
= 23027 1
+ 10678 10638
+ 8018 10640
= 23030 17160
refl 23029
law 23032
subst 23031 10638 10138 10643 23033
+ 1 10640
= 23027 23035
refl 23026
law 23037
subst 23036 10686 10678 10691 23038
subst 23028 23029 22991 23034 23039
* 375 8
+ 8026 7186
= 23041 23042
spec 10766 1 10767
spec 23043 112 23044
subst 23025 23026 22991 23040 23045
refl 23022
law 23047
subst 23024 23016 22991 23046 23048
+ 1 23019
= 23020 23050
= 23018 1
+ 59 10136
+ 69 10182
= 23054 19990
refl 23053
law 23056
subst 23055 59 64 10916 23057
spec 72 112 11336
subst 23052 23053 22990 23058 23059
refl 23017
law 23061
subst 23051 23015 22990 23060 23062
subst 23021 23022 22992 23049 23063
* 22987 1
+ 70 7186
= 23065 23066
spec 10950 234 10951
spec 23067 15090 23068
subst 22989 23017 22992 23064 23069
subst 22989 22992 22981 23014 23070
* 3308 113
* 22987 9646
= 23073 23065
refl 23072
law 23075
subst 23074 113 15090 22407 23076
* 1 9646
= 22983 23078
spec 9314 5 9315
refl 22982
law 23081
subst 23079 698 3308 23080 23082
subst 22985 23072 22986 23077 23083
subst 22985 22986 22981 23071 23084
subst 22984 22982 22981 23085 23082
+ 10678 10136
+ 64 23087
+ 10138 23088
+ 8018 10182
+ 7203 23090
+ 10155 23091
= 23092 1
+ 10138 23087
+ 64 23094
+ 10155 23090
+ 7203 23096
= 23097 10902
= 23096 1
+ 10138 10136
+ 10678 23100
+ 10155 10182
+ 8018 23102
= 23103 17160
+ 10155 1
+ 1 10155
= 23105 23106
spec 15 10138 2716
spec 23107 10136 23108
refl 23101
law 23110
subst 23104 23100 22979 23109 23111
+ 10155 17160
+ 8018 23105
= 23113 23114
+ 10176 8
+ 10176 1
+ 5 23117
= 23116 23118
all 23119
spec 34 10138 2716
spec 23120 10678 23121
spec 23115 10136 23122
subst 23099 23101 22980 23112 23123
refl 23095
law 23125
subst 23098 23094 22980 23124 23126
+ 10155 10902
+ 7203 23105
= 23128 23129
spec 23120 64 23121
spec 23130 23087 23131
subst 23093 23095 22981 23127 23132
* 698 1
+ 10136 23134
+ 10138 23135
+ 10155 22969
= 23137 23105
= 22969 1
+ 64 10678
+ 10136 23140
+ 7203 8018
+ 10182 23142
= 23143 1
+ 10136 10678
+ 64 23145
+ 10182 8018
+ 7203 23147
= 23148 10902
spec 19991 10678 19992
refl 23146
law 23151
subst 23149 23145 23087 23150 23152
spec 22430 10678 22431
subst 23144 23146 23088 23153 23154
= 22969 19175
= 22968 1
* 3308 1
* 22987 5
= 23159 1
+ 59 10686
+ 69 8026
= 23162 1
+ 64 10686
+ 7203 8026
= 23165 10902
refl 23164
law 23167
subst 23166 10686 10678 10691 23168
= 23162 11350
refl 23161
law 23171
subst 23170 59 64 10916 23172
subst 23163 23164 23140 23169 23173
spec 23067 1 23068
subst 23160 23161 23140 23174 23175
= 22968 64
refl 23134
law 23178
subst 23177 698 3308 23080 23179
subst 23157 23158 23140 23176 23180
refl 23135
law 23182
subst 23156 23134 23140 23181 23183
subst 23139 23141 23088 23155 23184
refl 23136
law 23186
subst 23138 23135 23088 23185 23187
+ 1 22969
= 22970 23189
+ 10638 23135
refl 23191
law 23192
subst 23190 10638 10138 10643 23193
subst 22978 23136 23089 23188 23194
subst 22978 23089 22981 23133 23195
subst 22978 22981 22982 23086 23196
subst 22972 113 17 22977 23197
subst 22962 698 127 22967 23198
mp 22958 22959 23199
intro 23200
mp 22955 2716 23201
intro 23202
gen 23203
mp 116 2716 23204
intro 23205
dne 23206
mp 22950 2716 23207
intro 23208
gen 23209
mp 131 2716 23210
intro 23211
dne 23212
intro 23213
intro 23214
gen 23215
gen 23216
gen 23217
gen 23218
mp 158 22945 23219
intro 23220
+ 1033 1
= 23222 133
imp 23223 89
all 23224
imp 23225 89
+ 5207 1
= 23227 1033
imp 23228 89
all 23229
imp 23230 89
+ 1033 8
= 23232 133
spec 23229 8 2716
+ 5207 18
= 23235 15090
+ 17086 1
= 23235 23237
= 23235 1
+ 112 234
+ 5 23240
+ 1 23241
+ 698 113
+ 17086 9646
= 1 23244
= 23244 1
+ 3308 15090
+ 22987 3073
= 23248 1
+ 1 23240
+ 5 23250
spec 32 23240 17524
+ 234 15090
+ 5 23253
+ 375 3073
+ 17 23255
= 23256 25
= 23255 1
+ 1 1033
+ 5 5207
= 23260 8
spec 9314 112 9315
refl 23259
law 23263
subst 23261 1033 23240 23262 23264
+ 375 8
+ 5 1104
= 23266 23267
spec 9175 1 9176
spec 23268 112 23269
subst 23258 23259 23250 23265 23270
refl 23254
law 23272
subst 23257 23253 23250 23271 23273
+ 22987 1
+ 17 1104
= 23275 23276
spec 17188 234 17189
spec 23277 15090 23278
subst 23249 23254 23251 23274 23279
subst 23249 23251 23242 23252 23280
+ 3308 113
+ 22987 9646
= 23283 23275
refl 23282
law 23285
subst 23284 113 15090 22407 23286
+ 1 9646
= 23244 23288
refl 23243
law 23290
subst 23289 698 3308 23080 23291
subst 23246 23282 23247 23287 23292
subst 23246 23247 23242 23281 23293
subst 23245 23243 23242 23294 23291
+ 23240 13
+ 127 375
+ 23297 2701
= 23298 1
+ 1 3308
+ 112 23300
+ 5 22987
+ 127 23302
= 23303 1
+ 112 3308
+ 1 23305
+ 127 22987
+ 5 23307
= 23308 8
+ 127 25
= 23310 22897
spec 17665 5 17666
spec 23311 234 23312
refl 23306
law 23314
subst 23309 23305 23241 23313 23315
spec 17674 3308 17675
subst 23304 23306 23242 23316 23317
+ 234 13
+ 112 23319
+ 375 2701
+ 127 23321
= 23322 128
= 23321 1
+ 1 698
+ 5 17086
= 23326 8
refl 23325
law 23328
subst 23327 698 3308 23080 23329
spec 23268 5 23269
subst 23324 23325 23300 23330 23331
refl 23320
law 23333
subst 23323 23319 23300 23332 23334
+ 23297 1
+ 127 1104
= 23336 23337
+ 698 1
= 23339 17662
all 23340
spec 23 112 2716
spec 23341 234 23342
spec 23338 13 23343
subst 23299 23320 23301 23335 23344
subst 23299 23301 23242 23318 23345
+ 23240 8
+ 23297 18
= 23348 23336
refl 23347
law 23350
subst 23349 8 13 17466 23351
+ 1 18
= 23235 23353
refl 23232
law 23355
subst 23354 1033 23240 23262 23356
subst 23239 23347 23296 23352 23357
subst 23239 23296 23242 23346 23358
subst 23239 23242 23243 23295 23359
subst 23238 113 17 22977 23360
subst 23236 698 127 22967 23361
mp 23233 23234 23362
intro 23363
mp 23231 2716 23364
intro 23365
gen 23366
mp 116 2716 23367
intro 23368
dne 23369
mp 23226 2716 23370
intro 23371
gen 23372
mp 131 2716 23373
intro 23374
dne 23375
intro 23376
intro 23377
gen 23378
gen 23379
gen 23380
gen 23381
mp 145 23221 23382
intro 23383
= 9648 17
spec 21818 8 2716
+ 234 18
= 23387 1
= 23387 13
= 1 14785
subst 23390 9646 112 2716 14914
subst 3378 112 9646 23391 5133
+ 1 3073
+ 14785 5
= 1 23394
= 23394 1
+ 15087 5
= 23397 1
+ 5 12289
spec 32 127 17524
+ 17 698
= 23401 25
spec 11795 1 11796
refl 17673
law 23404
subst 23402 128 12289 23403 23405
+ 15087 1
+ 17 4971
= 23407 23408
spec 17188 127 17189
spec 23409 1 23410
subst 23398 17673 23399 23406 23411
subst 23398 23399 23393 23400 23412
= 23394 13
spec 11795 5 11796
refl 9647
law 23416
subst 23414 9646 3073 23415 23417
subst 23396 22919 23393 23413 23418
subst 23395 9647 23393 23419 23417
+ 127 13
+ 234 2701
= 23422 1
+ 5 14785
= 23424 8
refl 23288
law 23426
subst 23425 9646 3073 23415 23427
all 23268
spec 34 127 2716
spec 23429 1 23430
spec 17664 5 23431
subst 23423 23288 23393 23428 23432
= 23387 4971
refl 9648
law 23435
subst 23434 8 13 17466 23436
subst 23388 23421 23393 23433 23437
subst 23388 23393 9647 23420 23438
subst 23389 9646 112 23392 23439
subst 23388 113 17 22977 23440
mp 23385 23386 23441
intro 23442
mp 21820 2716 23443
intro 23444
gen 23445
mp 116 2716 23446
intro 23447
dne 23448
mp 16770 2716 23449
intro 23450
gen 23451
mp 116 2716 23452
intro 23453
dne 23454
intro 23455
intro 23456
gen 23457
gen 23458
gen 23459
mp 126 23384 23460
intro 23461
= 4436 1
spec 106 0 2716
= 6820 1
subst 23465 5 1 2716 7065
mp 23463 23464 23466
intro 23467
intro 23468
gen 23469
gen 23470
mp 111 23462 23471
intro 23472
= 4428 193
spec 100 51 2716
subst 4433 456 193 4453 4430
mp 23474 23475 23476
intro 23477
gen 23478
mp 103 23473 23479
intro 23480
spec 95 1 2716
spec 3 1 2716
mp 3 23482 23483
intro 23484
gen 23485
mp 98 23481 23486
intro 23487
= 4434 1
spec 90 0 2716
mp 23489 23490 4440
intro 23491
gen 23492
mp 93 23488 23493
intro 23494
* 69 193
* 17 221
= 23496 23497
imp 84 23498
all 23499
* 1 0
* 5 23501
= 404 23502
ind 84
* 69 0
= 23505 1
* 5 0
* 17 0
= 23508 70
= 1 23507
mul0 1
law 23511
refl 23501
law 23513
subst 23510 23501 0 23512 23514
refl 23507
law 23516
subst 23509 0 23501 23515 23517
= 1 23508
mul0 5
law 23520
subst 23519 23507 0 23521 23517
subst 4699 23507 23502 23518 23522
mul0 59
law 23524
subst 23506 0 23502 23523 23525
mp 23503 23504 23526
* 572 6
= 23528 1
+ 82 69
* 572 5
+ 23531 572
= 23532 1
+ 83 69
+ 20411 572
= 23535 1
+ 59 5
* 17 23537
+ 69 17
* 112 23539
= 23540 478
= 1 22304
mulS 5 1
law 23543
refl 221
law 23545
subst 23542 221 23537 23544 23546
refl 23538
law 23548
subst 23541 23537 221 23547 23549
= 1 23540
+ 69 1
* 112 23552
+ 20411 478
= 23553 23554
spec 18064 59 18065
spec 23555 5 23556
subst 23551 23538 23534 23557 23549
subst 23536 23538 23497 23550 23558
= 23532 19521
refl 23530
law 23561
subst 23560 82 83 2716 23562
subst 23533 23534 23497 23559 23563
mulS 69 1
law 23565
subst 23529 23530 23497 23564 23566
intro 23567
gen 23568
mp 23500 23527 23569
gen 23570
gen 23571
mp 87 23495 23572
intro 23573
* 8261 5
= 23575 1
* 1 18
* 5 8261
= 23578 1
+ 10913 64
+ 10136 7203
= 23581 1
+ 70 64
+ 148 7203
+ 148 1
= 23584 23585
spec 66 1 2716
spec 65 5 23587
refl 23583
law 23589
subst 23586 64 59 23588 23590
= 23581 22383
spec 65 17 23587
refl 23580
law 23594
subst 23592 10913 70 23593 23595
subst 23582 23583 77 23591 23596
* 5 113
+ 10136 59
= 23598 23599
spec 73 17 17327
spec 23600 5 23601
subst 23579 23580 77 23597 23602
* 8261 1
* 1 8261
= 23604 23605
spec 66 18 2716
spec 23606 1 23607
subst 23576 23577 77 23603 23608
gen 23609
gen 23610
gen 23611
mp 81 23574 23612
intro 23613
* 17 22508
+ 69 220
= 23615 23616
imp 72 23617
all 23618
* 5 4434
+ 59 23507
= 23620 23621
ind 72
* 17 4436
= 23624 1
= 69 1
+ 59 0
+ 69 0
= 23628 23552
refl 23627
law 23630
subst 23629 0 23507 23522 23631
= 1 23628
add0 59
law 23634
subst 23633 23627 59 23635 23631
subst 23626 23627 23621 23632 23636
= 23624 70
refl 23620
law 23639
subst 23638 4434 1 4440 23640
subst 23625 59 23621 23637 23641
mp 23622 23623 23642
* 112 22521
= 23644 1
* 17 9
* 112 2235
= 23647 1
+ 68 17
* 112 18
+ 23650 112
= 23651 1
+ 71 17
+ 572 148
+ 23654 112
= 23655 1
+ 70 17
+ 69 23657
+ 148 112
+ 572 23659
+ 572 1
= 23660 23661
mulS 17 1
law 23663
subst 22224 220 23657 23664 22226
refl 23658
law 23666
subst 23662 23657 220 23665 23667
+ 23654 1
+ 572 23585
= 23669 23670
+ 11989 5
+ 23672 1
+ 11989 8
= 23673 23674
all 23675
spec 23 69 2716
spec 23676 70 23677
spec 23671 17 23678
subst 23656 23658 23616 23668 23679
= 23651 15090
refl 23649
law 23682
subst 23681 68 71 2716 23683
subst 23652 23653 23616 23680 23684
mulS 17 8
law 23686
subst 23648 23649 23616 23685 23687
= 23644 478
refl 23615
law 23690
subst 23689 22508 9 22524 23691
subst 23645 23646 23616 23688 23692
intro 23693
gen 23694
mp 23619 23643 23695
gen 23696
gen 23697
mp 75 23614 23698
intro 23699
= 221 21270
imp 65 23701
all 23702
= 23501 48
ind 65
= 23507 1
* 0 5
= 1 23707
spec 49 1 2716
refl 48
law 23710
subst 23708 48 0 23709 23711
subst 23706 0 48 23712 23512
mp 23704 23705 23713
= 22304 1
= 23539 1
+ 64 5
= 1 14264
spec 62 1 2716
spec 61 5 23719
refl 21270
law 23721
subst 23718 21270 23717 23720 23722
= 23539 42
refl 23537
law 23725
subst 23724 59 64 2716 23726
subst 23716 23717 21270 23723 23727
subst 23715 23537 21270 23728 23544
intro 23729
gen 23730
mp 23703 23714 23731
gen 23732
mp 67 23700 23733
intro 23734
* 6 193
+ 221 193
= 23736 23737
imp 61 23738
all 23739
+ 23501 0
= 21393 23741
ind 61
= 21397 1
+ 23507 0
= 1 23745
add0 23501
law 23747
refl 23741
law 23749
subst 23746 23741 23501 23748 23750
subst 4699 23501 23741 23751 23515
subst 23744 0 23741 23752 21401
mp 23742 23743 23753
* 168 6
= 23755 1
+ 273 168
= 23757 1
+ 60 6
+ 69 5
+ 23760 168
= 23761 1
+ 60 5
s 23763
+ 23760 17
s 23765
= 23766 1
+ 23537 1
s 23768
+ 23539 5
s 23770
= 23771 1
+ 23537 193
+ 23539 6
= 23774 22738
refl 23773
law 23776
subst 23775 23537 221 23547 23777
= 1 23774
addS 23537 1
law 23780
subst 23779 23773 23769 23781 23777
subst 23772 23773 23737 23778 23782
= 23766 193
+ 23760 1
+ 23552 5
= 23785 23786
+ 668 1
+ 23661 5
= 23788 23789
all 23790
spec 29 59 2716
spec 23791 1 23792
spec 23787 5 23793
refl 23764
law 23795
subst 23784 23763 23768 23794 23796
subst 23767 23769 23737 23783 23797
addS 60 5
law 23799
subst 23762 23764 23737 23798 23800
= 23757 22742
subst 23802 58 60 2716 21517
subst 23758 23759 23737 23801 23803
mulS 6 1
law 23805
subst 23756 21515 23737 23804 23806
intro 23807
gen 23808
mp 23740 23754 23809
gen 23810
mp 63 23735 23811
intro 23812
* 51 193
= 23814 193
imp 56 23815
all 23816
* 51 0
= 23818 0
ind 56
mul0 51
law 23821
mp 23819 23820 23822
* 51 6
= 23824 1
+ 55 51
+ 238 51
= 23827 1
+ 55 0
s 23829
+ 238 0
s 23831
= 23832 1
s 55
= 239 193
refl 23834
law 23836
subst 23835 55 1 2716 23837
= 23832 193
add0 55
law 23840
refl 23830
law 23842
subst 23839 23829 55 23841 23843
subst 23833 23834 193 23838 23844
addS 55 0
law 23846
subst 23828 23830 193 23845 23847
mulS 51 1
law 23849
subst 23825 23826 193 23848 23850
intro 23851
gen 23852
mp 23817 23823 23853
mp 57 23813 23854
intro 23855
= 7070 1
+ 23501 1
+ 23507 5
= 23859 1
= 23859 13
refl 23858
law 23862
subst 23861 23501 0 23512 23863
subst 23860 2 1 23483 23864
mulS 1 0
law 23866
subst 23857 23858 1 23865 23867
gen 23868
mp 54 23856 23869
intro 23870
* 0 193
= 23872 0
imp 49 23873
all 23874
* 0 0
= 23876 0
ind 49
mul0 0
law 23879
mp 23877 23878 23880
* 0 6
= 23882 1
+ 48 0
+ 23707 0
= 23885 1
add0 48
law 23887
subst 23886 48 0 2716 23888
mulS 0 1
law 23890
subst 23883 23884 0 23889 23891
intro 23892
gen 23893
mp 23875 23881 23894
mp 50 23871 23895
intro 23896
= 113 25
imp 23898 5647
= 128 8
imp 23900 22237
all 23901
spec 40 17 2716
spec 23902 5 23903
spec 23899 1 23904
= 135 1
spec 14 5 4429
subst 2836 13 8 23907 2716
subst 23906 42 8 23908 22830
mp 36 23905 23909
intro 23910
gen 23911
gen 23912
gen 23913
mp 47 23897 23914
intro 23915
+ 17 193
= 23917 22508
imp 23918 37
imp 38 23919
all 23920
= 4436 4434
imp 23922 104
ind 38
subst 23465 4434 1 4440 2716
subst 2136 4436 1 23925 22754
intro 23926
mp 23923 23924 23927
= 22790 9
inj 25 8
law 23930
+ 112 6
= 23932 1
subst 23933 22508 9 22524 2716
= 1 23932
addS 17 1
law 23936
refl 23917
law 23938
subst 23935 23917 22790 23937 23939
subst 22793 23917 9 23934 23940
mp 23929 23931 23941
mp 36 2716 23942
intro 23943
intro 23944
gen 23945
mp 23921 23928 23946
gen 23947
gen 23948
mp 41 23916 23949
intro 23950
+ 112 18
= 23952 1
+ 8261 5
= 23954 1
+ 2701 1
+ 3427 1
= 23957 17925
spec 17188 17 17189
spec 23958 1 23959
= 23954 13
spec 15091 5 15092
refl 19
law 23963
subst 23961 18 2701 23962 23964
subst 23955 23956 31 23960 23965
= 1 23954
+ 8261 1
= 23968 17924
spec 9650 5 9651
spec 23969 1 23970
subst 23967 19 20 23971 23964
subst 23953 19 31 23966 23972
gen 23973
gen 23974
gen 23975
mp 35 23951 23976
intro 23977
+ 17 13
+ 135 17
= 1 23980
spec 9650 1 9651
spec 17187 5 23982
refl 26
law 23984
subst 23981 26 23979 23983 23985
= 23952 113
refl 20
law 23988
subst 23987 8 13 17466 23989
subst 23953 23979 26 23986 23990
subst 23955 20 26 23991 23971
gen 23992
gen 23993
gen 23994
mp 30 23978 23995
intro 23996
+ 18 193
+ 17 22508
= 23998 23999
imp 21 24000
all 24001
+ 8 0
+ 5 4434
= 24003 24004
ind 21
+ 18 0
= 24007 1
= 18 25
= 1 4436
refl 4434
law 24011
subst 24010 4434 1 4440 24012
subst 24009 1 4434 24013 6625
add0 8
law 24015
subst 24008 8 24004 24014 24016
mp 24005 24006 24017
+ 8261 6
= 24019 1
s 19
s 23954
= 24022 1
s 20
s 23952
= 24025 1
+ 17 9
+ 112 2235
= 24028 113
refl 24027
law 24030
subst 24029 9 22508 22527 24031
= 1 24028
addS 17 8
law 24034
subst 24033 24027 24024 24035 24031
subst 24026 24027 23999 24032 24036
= 24022 193
refl 24021
law 24039
subst 24038 19 20 2716 24040
subst 24023 24024 23999 24037 24041
addS 18 1
law 24043
subst 24020 24021 23999 24042 24044
intro 24045
gen 24046
mp 24002 24018 24047
gen 24048
gen 24049
mp 24 23997 24050
intro 24051
= 22508 19707
imp 14 24053
all 24054
= 4434 2
ind 14
= 1 13247
refl 2
law 24059
subst 24058 2 1 23483 24060
subst 23463 1 2 24061 4440
mp 24056 24057 24062
s 13
= 1 19710
spec 11 1 2716
spec 10 5 24066
subst 24065 19707 24064 24067 19758
= 2235 193
refl 9
law 24070
subst 24069 8 13 2716 24071
subst 22520 24064 19707 24068 24072
subst 22750 9 19707 24073 22524
intro 24074
gen 24075
mp 24055 24063 24076
gen 24077
mp 16 24052 24078
intro 24079
+ 6 193
s 22508
= 24081 24082
imp 10 24083
all 24084
+ 193 0
= 24086 4435
ind 10
+ 6 0
= 24089 1
subst 22694 1 4434 24013 4452
add0 193
law 24092
subst 24090 193 4435 24091 24093
mp 24087 24088 24094
+ 168 6
= 24096 1
s 7
s 19713
= 24099 1
s 9
s 2235
= 24102 193
refl 24101
law 24104
subst 24103 9 22508 22527 24105
= 24099 193
refl 24098
law 24108
subst 24107 7 9 2716 24109
subst 24100 24101 24082 24106 24110
addS 6 1
law 24112
subst 24097 24098 24082 24111 24113
intro 24114
gen 24115
mp 24085 24095 24116
gen 24117
mp 12 24080 24118
intro 24119
+ 0 193
= 24121 193
imp 3 24122
all 24123
+ 0 0
= 24125 0
ind 3
mp 24126 24127 6721
+ 0 6
= 24129 1
s 2
s 13247
= 24132 193
refl 24131
law 24134
subst 24133 2 1 2716 24135
addS 0 1
law 24137
subst 24130 24131 193 24136 24138
intro 24139
gen 24140
mp 24124 24128 24141
mp 4 24120 24142"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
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
    (link Peanis.Theory.pa target part10.rest 11 result11 bodyOk))))))))))))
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
